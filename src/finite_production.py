"""Scan finite common production epochs at fixed Planck background and moments."""
import csv,json
import numpy as np
from scipy.special import roots_legendre
from scipy.optimize import brentq
import model
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

def kernel_at_epoch(tau,order=128):
    nodes,weights=roots_legendre(order)
    left,right=np.log(tau),np.log(1/model.MU)
    z=left+(nodes+1)*(right-left)/2
    inverse=np.exp(-z)
    weighted=(weights*(right-left)/2*model.MU*model.C/(100*model.H)
              *model.inverse_root_total(model.MU*np.exp(z)))
    def distance(x):
        r=np.asarray(x)[...,None]
        return (r/np.hypot(1,r*inverse))@weighted
    def slope(x):
        return (1+(np.asarray(x)[...,None]*inverse)**2)**(-1.5)@weighted
    return distance,slope

def solve(tau,order=128):
    distance,slope=kernel_at_epoch(tau,order)
    def upper(x): return 1+model.CV2/(1-x)
    def tangent(x):
        y=upper(x)
        return (slope(x)+slope(y))/2-(distance(y)-distance(x))/(y-x)
    x=0. if tangent(0)>=0 else brentq(tangent,0,1-1e-6,xtol=1e-12)
    y=upper(x); hot=(1-x)/(y-x)
    minimum=(1-hot)*distance(x)+hot*distance(y)
    grid=np.linspace(0,1-1e-6,2001); high=upper(grid); frac=(1-grid)/(high-grid)
    all_distances=(1-frac)*distance(grid)+frac*distance(high)
    assert np.min(all_distances)>=minimum-2e-12
    assert abs((1-hot)*x+hot*y-1)<1e-13
    assert abs((1-hot)*x*x+hot*y*y-(1+model.CV2))<1e-13
    return dict(start_over_mu=float(tau),lower_node_over_mu=float(x),upper_node_over_mu=float(y),
                lower_number_fraction=float(1-hot),upper_number_fraction=float(hot),
                minimum_Mpc=float(minimum),supremum_Mpc=float(distance(1.)),
                early_nodes_Mpc=float(distance(1+model.CV2)/(1+model.CV2)),
                boundary_tangent=float(tangent(0)))


def plot(rows,transition):
    """Show the physical support and number fractions of the minimizing law."""
    plt.rcParams.update({'font.size':9,'font.family':'DejaVu Sans',
        'axes.spines.top':False,'axes.spines.right':False,
        'legend.frameon':False,'pdf.fonttype':42})
    fields=['start_over_mu','lower_node_over_mu','upper_node_over_mu',
            'lower_number_fraction','upper_number_fraction']
    arrays={k:np.array([r[k] for r in rows]) for k in fields}
    assert all(np.isfinite(v).all() and len(v)==len(rows) for v in arrays.values())
    start=arrays['start_over_mu']; example=np.flatnonzero(start==1.)[0]
    fig,axes=plt.subplots(1,2,figsize=(7,2.75),layout='constrained')
    colors=['#294d69','#ad641e']; styles=['-','--']
    for ax in axes:
        ax.axvline(transition,color='#888888',ls=':',lw=.9,zorder=0)
        ax.set_xscale('log')
        ax.set(xlim=(.1,3.),xlabel=r'Production epoch, $a_{\mathrm{i}}/\mu$')
        ax.set_xticks([.1,.3,1,3],['0.1','0.3','1','3'])
    for j,(key,label) in enumerate([('lower_node_over_mu',r'$x_*/\mu$'),
                                     ('upper_node_over_mu',r'$y_*/\mu$')]):
        value=arrays[key]
        axes[0].plot(start,value,color=colors[j],ls=styles[j],lw=1.7,label=label)
        axes[0].plot(1.,value[example],'o',color=colors[j],ms=3.8)
    axes[0].set(ylabel='Momentum in units of the mean',ylim=(-.12,5.8),title='Minimizing momenta')
    axes[0].annotate(r'$a_{\mathrm{i}}/\mu\simeq'+f'{transition:.3f}'+r'$',
                     xy=(transition,5.6),xytext=(-5,0),textcoords='offset points',
                     ha='right',va='top',fontsize=8)
    for j,(key,label) in enumerate([('lower_number_fraction',r'$1-p_*$'),
                                     ('upper_number_fraction',r'$p_*$')]):
        value=arrays[key]
        axes[1].plot(start,value,color=colors[j],ls=styles[j],lw=1.7,label=label)
        axes[1].plot(1.,value[example],'o',color=colors[j],ms=3.8)
    axes[1].set(ylabel='Particle number fraction',ylim=(0,1),title='Population of each momentum')
    for ax in axes:
        ax.title.set_fontsize(10); ax.legend(fontsize=9,loc='upper left')
    fig.savefig(model.ROOT/'figures/finite_production.pdf')
    fig.savefig(model.ROOT/'figures/finite_production.png',dpi=300)
    plt.close(fig)

def main():
    transition=brentq(lambda t:solve(t)['boundary_tangent'],.1,3,xtol=1e-12)
    starts=np.unique(np.r_[np.geomspace(.1,3,151),transition,1.])
    rows=[solve(t) for t in starts]
    checks=[]
    for t in (.1,.5,transition,1.,2.,3.):
        a,b=solve(t),solve(t,256)
        assert abs(a['minimum_Mpc']-b['minimum_Mpc'])<2e-12
        assert abs(a['lower_node_over_mu']-b['lower_node_over_mu'])<2e-8
        checks.append(dict(tau=t,lower_node_difference=a['lower_node_over_mu']-b['lower_node_over_mu'],
                           minimum_difference_Mpc=a['minimum_Mpc']-b['minimum_Mpc']))
    out=model.ROOT/'results'
    with (out/'finite_production.csv').open('w') as f:
        writer=csv.DictWriter(f,fieldnames=rows[0]);writer.writeheader();writer.writerows(rows)
    (out/'finite_production.json').write_text(json.dumps(dict(transition_start_over_mu=transition,
        B=1+model.CV2,end_a=1.,epoch_range_over_mu=[.1,3.],checks=checks),indent=2)+'\n')
    plot(rows,transition)
    print('Finite-epoch scan:',len(rows),'epochs; onset a_i / mu =',transition)
    print('Endpoint rows:',rows[0],rows[-1])

if __name__=='__main__':main()
