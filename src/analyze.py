"""Calculate the benchmark distances, half-power scales and convergence tables."""
import argparse
import csv
import json
import numpy as np
from scipy.integrate import simpson
from scipy.interpolate import PchipInterpolator
from scipy.optimize import brentq
from scipy.special import gamma
from plot_distances import render as plot_distances
import model
from model import ROOT, MU, CV2, AEQ, scaled_total, H, C, weights_scales, kernel, mean_distance
from class_spectra import crossing

RES=ROOT/'results'
FIG=ROOT/'figures'
MIX=[.4,.65,.9]
def dump_csv(path,records):
    with path.open('w',newline='') as file:
        out=csv.DictWriter(file,fieldnames=records[0].keys())
        out.writeheader()
        out.writerows(records)

def load_pk(name,precision):
    metadata=json.loads((RES/f'parameters_{name}_{precision}.json').read_text())
    inputs=metadata['input']
    expected={'h':model.H,'omega_b':model.OMB,'T_cmb':model.TCMB,'N_ur':model.N_UR,
              'A_s':model.AS,'n_s':model.NS,'tau_reio':model.TAU,'YHe':model.YHE,
              'gauge':'synchronous','ncdm_fluid_approximation':3,
              'l_max_ncdm':24 if precision=='base' else 40}
    if any(inputs.get(key)!=value for key,value in expected.items()):
        raise ValueError(f'Parameters do not match the production model for {name}, {precision}')
    assert float(str(inputs['m_ncdm']).split(',')[0])==model.M_NU
    assert float(str(inputs['T_ncdm']).split(',')[0])==model.T_NU
    cold_plus_relic=inputs['omega_cdm']+sum(map(float,str(inputs.get('omega_ncdm',0.)).split(',')))
    assert np.isclose(cold_plus_relic,model.OMDM,rtol=1e-13,atol=0.)
    k,p=np.loadtxt(RES/f'pk_{name}_{precision}.csv',delimiter=',',skiprows=1).T
    assert np.all(np.diff(k)>0) and np.all(np.isfinite(p)) and np.all(p>0)
    return k,p

def endpoint_crossing(precision):
    """Cross the two endpoint power ratios beyond both half-power scales."""
    reference_precision = 'fine' if precision == 'split' else precision
    k, cold = load_pk('cdm', reference_precision)
    k_low, low_power = load_pk('0.40', precision)
    k_high, high_power = load_pk('0.90', precision)
    assert np.array_equal(k, k_low) and np.array_equal(k, k_high)
    low, high = low_power / cold, high_power / cold
    after_both = max(crossing(k, low), crossing(k, high))
    delta = high - low
    # Report all resolved sign changes above both half-power scales, without
    # imposing an expected count or ordering on the physical result.
    log_k=np.log(k)
    low_curve=PchipInterpolator(log_k,low)
    high_curve=PchipInterpolator(log_k,high)
    found=[]
    for j in np.flatnonzero((k[1:]>after_both)&(np.signbit(delta[:-1])!=np.signbit(delta[1:]))):
        root=brentq(lambda x:high_curve(x)-low_curve(x),log_k[j],log_k[j+1])
        if np.exp(root)<=after_both:
            continue
        found.append({'k_h_per_Mpc':float(np.exp(root)),
                      'bracket_h_per_Mpc':[float(k[j]),float(k[j+1])],
                      'direction':'positive_to_negative' if delta[j]>0 else 'negative_to_positive',
                      'power_ratio_at_crossing':float(low_curve(root))})
    return found

def integrated_path(name):
    filename = 'psd_matched.dat' if name == 'matched' else f'psd_w{name}.dat'
    q,f=np.loadtxt(RES/filename).T
    lq=np.log(q)
    weight=q**3*f
    norm=simpson(weight,x=lq)
    a=np.geomspace(1e-14,1,1601)
    r=q*MU/2.5
    mean_speed=simpson(weight*r/np.hypot(a[:,None],r),x=lq,axis=-1)/norm
    z,hc=np.loadtxt(RES/f'bg_{name}_fine.csv',delimiter=',',skiprows=1).T
    order=np.argsort(z)
    lna=np.log(a)
    common=C/(100*H*np.sqrt(scaled_total(a)))
    # H(z)/c from CLASS is in 1/Mpc. Check that none of the grid is extrapolated.
    assert np.log1p(z.max())>=-lna[0]-1e-8
    loghc=np.interp(-lna,np.log1p(z[order]),np.log(hc[order]))
    direct=simpson(mean_speed*a*common,x=lna)
    live=simpson(mean_speed/(a*np.exp(loghc)),x=lna)
    # CLASS tabulates back to a=1e-14. Over the earlier radiation era W is
    # constant to O(a[0]/a_eq); integrate the speed exactly to this first node.
    early_path=simpson(weight*r*np.arcsinh(a[0]/r),x=lq)/norm
    direct+=early_path*C/(100*H*np.sqrt(scaled_total(0.)))
    live+=early_path/(a[0]**2*np.exp(loghc[0]))
    moments=[simpson(weight*q**j,x=lq)/norm for j in (1,2,3)]
    return direct,live,moments

def distance_figure():
    weights=np.linspace(1/3+.0001,.987,75)
    envelope=[]
    for end in (AEQ,1.):
        upper=kernel(MU,end)
        lower=kernel((1+CV2)*MU,end)/(1+CV2)
        for w in weights:
            envelope.append({'a_end':end,'w':w,'lower_Mpc':lower,
                             'mean_Mpc':mean_distance(w,end,64),'upper_Mpc':upper})
    dump_csv(RES/'distance_envelope.csv',envelope)
    x=np.geomspace(.004,16,400)
    profiles=[]
    for w in MIX:
        pdf=sum(p*(2.5*x/s)**2.5*np.exp(-2.5*x/s)/gamma(2.5) for p,s in weights_scales(w))
        for xx,p in zip(x,pdf): profiles.append(dict(w=w,r_over_mean=xx,dP_dlogr=p))
    dump_csv(RES/'distribution_curves.csv',profiles)
    markers = [(w, mean_distance(w)) for w in MIX]
    plot_distances(RES, FIG/'distances.pdf', markers, png=FIG/'distances.png')

def main():
    distance_figure()
    k,cdm=load_pk('cdm','fine')
    k0,cdm0=load_pk('cdm','base')
    assert np.array_equal(k,k0)
    rows=[]; curves=[]
    for w in MIX:
        name=f'{w:.2f}'
        kf,p=load_pk(name,'fine'); kb,pb=load_pk(name,'base')
        assert np.array_equal(k,kf) and np.array_equal(k,kb)
        ratio=p/cdm; low=pb/cdm0
        half=crossing(k,ratio)
        assert abs(ratio[0]-1)<.002
        assert np.count_nonzero((ratio[:-1]>.5)&(ratio[1:]<=.5))==1
        fk=100*(crossing(k,low)/half-1)
        near_half=(k>=.5*half)&(k<=2*half)
        direct,live,moments=integrated_path(name)
        dist=mean_distance(w)
        eq=mean_distance(w,AEQ)
        assert abs(direct/dist-1)<1e-6
        assert np.allclose(moments[:2],[2.5,13.125],rtol=2e-9)
        r=dict(w=w,theta_c=weights_scales(w)[0][1],theta_h=weights_scales(w)[1][1],
               mean_q=moments[0],mean_q2=moments[1],mean_q3=moments[2],
               equality_Mpc=eq,today_Mpc=dist,selfconsistent_Mpc=live,
               k_half_h_Mpc=half,large_scale_ratio=ratio[0],base_half_rel_percent=fk,
               base_max_rel_near_half_percent=100*np.max(np.abs(low[near_half]/ratio[near_half]-1)),
               split_half_rel_percent='',split_max_rel_near_half_percent='')
        if w!=.65:
            ks,ps=load_pk(name,'split')
            assert np.array_equal(ks,k)
            split=ps/cdm
            r.update(split_half_rel_percent=100*(crossing(k,split)/half-1),
                     split_max_rel_near_half_percent=100*np.max(abs(split[near_half]/ratio[near_half]-1)))
        rows.append(r)
        curves.extend(dict(w=w,k_h_per_Mpc=ki,ratio_fine=ri,ratio_base=bi) for ki,ri,bi in zip(k,ratio,low))
    dump_csv(RES/'benchmarks.csv',rows)
    dump_csv(RES/'transfer_ratios.csv',curves)
    vals=dict(mean_r=MU,variance_over_mean_squared=CV2,a_eq=AEQ,
              today_lower_Mpc=kernel(2.1*MU)/2.1,today_upper_Mpc=kernel(MU),
              distance_spread_percent=100*(rows[-1]['today_Mpc']/rows[0]['today_Mpc']-1),
              k_half_spread_percent=100*(rows[-1]['k_half_h_Mpc']/rows[0]['k_half_h_Mpc']-1),
              background_max_rel=max(abs(r['selfconsistent_Mpc']/r['today_Mpc']-1) for r in rows))
    vals['endpoint_tail_crossing'] = {
        precision: endpoint_crossing(precision) for precision in ('base', 'fine', 'split')
    }
    (RES/'summary.json').write_text(json.dumps(vals,indent=2)+'\n')
    print(rows,vals)
if __name__=='__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--distances-only', action='store_true',
                        help='Generate Figure 1 without CLASS spectra.')
    args = parser.parse_args()
    RES.mkdir(exist_ok=True)
    FIG.mkdir(exist_ok=True)
    if args.distances_only:
        distance_figure()
    else:
        main()
