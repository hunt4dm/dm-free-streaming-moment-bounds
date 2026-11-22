"""Parameters, distributions and homogeneous free-streaming kernel."""
from pathlib import Path
import numpy as np
from scipy.integrate import quad
from scipy.special import roots_genlaguerre, roots_laguerre, roots_legendre, gamma
from scipy.interpolate import CubicSpline
from scipy.optimize import brentq
ROOT=Path(__file__).resolve().parents[1]
H, OMB, OMDM = .6736,.02237,.1200
TCMB, NEFF, T_RATIO, MASS = 2.7255,3.046,.2,5000.
T_NU, M_NU = .71611,.06
N_UR = NEFF - (T_NU / (4/11)**(1/3))**4
AS, NS, TAU, YHE = np.exp(3.044)*1.e-10,.9649,.0544,.2454
C=299792.458  # km/s
# The independent homogeneous calculation uses CLASS 3.4.3's conversion
# constants (background.h). This isolates quadrature and physical-model
# differences when it is checked against the solver background table.
MPC_METERS=3.085677581282e22
G_SI=6.67428e-11
KB_SI=1.3806504e-23
H_PLANCK_SI=6.62606896e-34
EV_SI=1.602176487e-19
C_SI=C*1000.
KB=KB_SI/EV_SI
MU=2.5*KB*TCMB*T_RATIO/MASS
RHO_GAMMA=8*np.pi**5*(KB_SI*TCMB)**4/(15*H_PLANCK_SI**3*C_SI**5)
RHO_CRIT=3*(100e3*H/MPC_METERS)**2/(8*np.pi*G_SI)
OG=RHO_GAMMA/RHO_CRIT
OUR=OG*(7/8)*(4/11)**(4/3)*N_UR
ONU_REL=OG*(7/8)*T_NU**4
OBC=(OMB+OMDM)/H**2
NU_M_OVER_T=M_NU*EV_SI/(KB_SI*TCMB*T_NU)
FD_Q,FD_W=roots_laguerre(96)
FD_W=FD_W*FD_Q**2/(1+np.exp(-FD_Q))/(7*np.pi**4/120)

def scaled_neutrino(a, pressure=False):
    """a^4 rho_nu/rho_crit0, or a^4 3P_nu/rho_crit0, for one thermal species."""
    energy=np.hypot(np.asarray(a)[...,None]*NU_M_OVER_T, FD_Q)
    integrand=FD_Q**2/energy if pressure else energy
    return ONU_REL*(integrand@FD_W)

OL=1-(OG+OUR+scaled_neutrino(1.)+OBC)
def scaled_total(a):
    """a^4 H(a)^2/H0^2, including neutrino energy exactly once."""
    a=np.asarray(a)
    return OG+OUR+scaled_neutrino(a)+OBC*a+OL*a**4

# Tabulate the smooth neutrino transition for repeated distance integrals.
# Below the table the radiation limit differs by O((a*m/Tnu0)^2).
LOG_A=np.linspace(np.log(1.e-15),0,3201)
LOG_TOTAL=CubicSpline(LOG_A,np.log(scaled_total(np.exp(LOG_A))))
def inverse_root_total(a):
    x=np.maximum(a,1.e-15)
    return np.exp(-.5*LOG_TOTAL(np.log(x)))

def equality_difference(a):
    # CLASS convention: massive species contributes 3P to radiation and
    # rho-3P to matter, which interpolates between both limiting regimes.
    return OBC*a+scaled_neutrino(a)-2*scaled_neutrino(a,pressure=True)-OG-OUR
AEQ=brentq(equality_difference,1.e-4,1.e-3,xtol=1.e-15)
CV2=1.4*1.5-1

def weights_scales(w):
    return [(w,1-np.sqrt(.5*(1-w)/w)),(1-w,1+np.sqrt(.5*w/(1-w)))]

def kernel(r, end=1., start=0.):
    if r==0:
        return 0.
    # a = r sinh(t) cancels the speed factor against the Jacobian.
    def integrand(t):
        a=r*np.sinh(t)
        return inverse_root_total(a)
    return C/(100*H)*r*quad(integrand,np.arcsinh(start/r),np.arcsinh(end/r),
                              epsabs=1e-11,epsrel=2e-11)[0]

# Fixed-order quadrature permits vectorizing all component momenta. The scalar
# kernel above uses adaptive quadrature and is checked independently in analyze.py.
LEG_NODES,LEG_W=roots_legendre(128)
def mean_distance(w,end=1.,n=128):
    nodes,weights=roots_genlaguerre(n,1.5)
    total=0.
    for fraction,scale in weights_scales(w):
        r=MU*scale*nodes/2.5
        half_range=np.arcsinh(end/r)/2
        t=half_range[:,None]*(1+LEG_NODES)
        a=r[:,None]*np.sinh(t)
        distances=C/(100*H)*r*half_range*(inverse_root_total(a)@LEG_W)
        total+=fraction*(weights@distances)/gamma(2.5)
    return total

def path_matching_fraction(order=128):
    """Number fraction of the w=0.40 law in a blend matching the w=0.65 path."""
    low, target, high = (mean_distance(w, n=order) for w in (0.40, 0.65, 0.90))
    return (high - target) / (high - low)


def spectrum_components(label):
    if label == 'matched':
        fraction = path_matching_fraction()
        return [(amplitude * p, scale)
                for w, amplitude in ((0.40, fraction), (0.90, 1.0 - fraction))
                for p, scale in weights_scales(w)]
    return weights_scales(float(label))
