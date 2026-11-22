"""Generate paper tables and figures from the solver outputs and analytic kernels."""
import argparse
import csv
import json
import numpy as np
from scipy.integrate import simpson
from scipy.interpolate import PchipInterpolator
from scipy.optimize import brentq
from scipy.special import gamma
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import model
from model import ROOT, MU, CV2, AEQ, scaled_total, H, C, weights_scales, kernel, mean_distance
from class_spectra import crossing

RES=ROOT/'results'
FIG=ROOT/'figures'
MIX=[.4,.65,.9]
COL=['#117788','#995108','#743690']
STY=['-','--','-.']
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
    plt.rcParams.update({'font.size':9,'font.family':'DejaVu Sans','axes.spines.top':False,
                         'axes.spines.right':False,'legend.frameon':False,'pdf.fonttype':42})
    fig,axes=plt.subplots(1,2,figsize=(7.0,2.75),layout='constrained')
    weights=np.linspace(1/3+.0001,.987,75)
    envelope=[]
    for end in (AEQ,1.):
        upper=kernel(MU,end)
        lower=kernel((1+CV2)*MU,end)/(1+CV2)
        for w in weights:
            envelope.append({'a_end':end,'w':w,'lower_Mpc':lower,
                             'mean_Mpc':mean_distance(w,end,64),'upper_Mpc':upper})
    dump_csv(RES/'distance_envelope.csv',envelope)
    ax=axes[0]
    seq=[r for r in envelope if r['a_end']==1.]
    # The general moment bounds are independent of the mixture parameter.
    # Only the two-component family needs samples strictly inside (1/3, 1).
    lower,upper=seq[0]['lower_Mpc'],seq[0]['upper_Mpc']
    ax.axhspan(lower,upper,facecolor='#e0eeeb',edgecolor='none')
    boundary='#41645e'
    ax.axhline(upper,color=boundary,lw=1.0,ls='--')
    ax.axhline(lower,color=boundary,lw=1.0)
    ax.annotate('Supremum (approached)',(.35,upper),xytext=(0,3),
                textcoords='offset points',va='bottom',fontsize=8)
    ax.annotate('Minimum (attained)',(.35,lower),xytext=(0,-3),
                textcoords='offset points',va='top',fontsize=8)
    ax.plot(weights,[r['mean_Mpc'] for r in seq],color='#223b49',lw=1.6)
    ax.annotate('Two-component mixtures',(.60,mean_distance(.60)),xytext=(.43,.1227),
                fontsize=8,arrowprops={'arrowstyle':'-','color':'#42515a','lw':.75})
    for w,c in zip(MIX,COL):
        ax.plot(w,mean_distance(w),marker='o',color=c,ms=4)
    ax.set(xlabel='Number fraction in the colder component, $w$',ylabel='Mean comoving distance [Mpc]',
           xlim=(1/3,1),ylim=(.115,.127))
    ax.set_xticks([1/3,.5,.75,1],[r'$1/3$','0.5','0.75','1'])
    ax=axes[1]
    x=np.geomspace(.004,16,400)
    profiles=[]
    for w,c,style in zip(MIX,COL,STY):
        pdf=sum(p*(2.5*x/s)**2.5*np.exp(-2.5*x/s)/gamma(2.5) for p,s in weights_scales(w))
        for xx,p in zip(x,pdf): profiles.append(dict(w=w,r_over_mean=xx,dP_dlogr=p))
        ax.semilogx(x,pdf,color=c,ls=style,lw=1.6,label=f'$w={w:.2f}$')
    ax.set(xlabel=r'Momentum in units of the mean, $r/\mu$',ylabel=r'$d\mathcal{P}/d\ln r$',xlim=(.015,14),ylim=(0,.57))
    ax.legend(fontsize=8)
    fig.savefig(FIG/'distances.pdf')
    fig.savefig(FIG/'distances.png',dpi=300)
    plt.close(fig)
    dump_csv(RES/'distribution_curves.csv',profiles)

def main():
    distance_figure()
    fig,axes=plt.subplots(1,2,figsize=(7,2.8),layout='constrained')
    k,cdm=load_pk('cdm','fine')
    k0,cdm0=load_pk('cdm','base')
    assert np.array_equal(k,k0)
    rows=[]; curves=[]
    for w,c,style in zip(MIX,COL,STY):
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
        axes[0].semilogx(k,ratio,color=c,ls=style,lw=1.6,label=f'$w={w:.2f}$')
    axes[0].axhline(.5,color='#666666',lw=.8,ls=':',zorder=0)
    for point in endpoint_crossing('fine'):
        axes[0].plot(point['k_h_per_Mpc'],point['power_ratio_at_crossing'],marker='D',
                     ms=4,mfc='white',mec='#1e2830',mew=.9,ls='none',label='Endpoint crossing')
    axes[0].set(ylabel=r'$P_{w}/P_{\rm CDM}$',ylim=(0,1.045),title='Three scale mixtures')
    axes[0].legend(fontsize=8,loc='lower left')
    axes[1].axhline(1,color='#666666',lw=.8,ls=':',zorder=0)
    km,matched=load_pk('matched','fine')
    kr,reference=load_pk('0.65','fine')
    assert np.array_equal(k,km) and np.array_equal(k,kr)
    axes[1].semilogx(k,matched/reference,color='#294d69',lw=1.7)
    axes[1].set(ylabel=r'$P_{\rm M}/P_{0.65}$',title='Equal mean distance')
    axes[1].set_yticks([.85,.90,.95,1])
    for ax in axes:
        ax.set(xlabel=r'$k$ [$h\,\mathrm{Mpc}^{-1}$]',xlim=(.5,85))
        ax.set_xticks([.5,1,3,10,30,85],['0.5','1','3','10','30','85'])
        ax.title.set_fontsize(10)
    fig.savefig(FIG/'linear_power.pdf')
    fig.savefig(FIG/'linear_power.png',dpi=300)
    plt.close(fig)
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
