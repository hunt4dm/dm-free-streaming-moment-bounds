import numpy as np
from scipy.interpolate import PchipInterpolator

def at_k(logk, t, query):
    return np.interp(query,logk,t,left=1.,right=t[-1])

class DecayMesh:
    def __init__(self, k, ratios, scales, transfers, auxiliary, cold):
        self.k, self.rho, self.scale = k, ratios, scales
        self.logk = np.log(k)
        self.T, self.aux, self.cold = transfers, auxiliary, cold

    def by_scale(self,r,s):
        r=float(r);s=float(s)
        if not self.rho[0] <= r <= self.rho[-1] or not (np.isfinite(s) or s==np.inf):
            raise ValueError(('outside the interpolation domain',r,s))
        if s==np.inf:return np.ones(len(self.k)),self.cold.copy()
        if s<self.scale[0] and s>self.scale[0]-2e-5:s=self.scale[0]
        if s<self.scale[0]-1.e-8:raise ValueError((r,s))
        if s>self.scale[-1]:
            hi,aux=self.by_scale(r,self.scale[-1])
            ratio=s/self.scale[-1]
            t=at_k(self.logk,hi,self.logk-0.88*np.log(ratio))
            return t,self.cold+(aux-self.cold)/ratio**1.8
        # PCHIP in scale aligns spectra in log k, so the interpolated shapes all have
        # their cutoff at approximately the same coordinate. k beyond the maximum of a
        # shifted template uses the available lower-scale template at the same coordinate.
        idx=max(0,min(np.searchsorted(self.scale,s)-1,len(self.scale)-2))
        sl=slice(max(0,idx-1), min(len(self.scale),idx+3))
        scales=self.scale[sl]
        if r in self.rho:
            j=np.flatnonzero(self.rho==r)[0]
            points=self.T[j,sl]
            aux=self.aux[j,sl]
        else:
            idxr=max(0,min(np.searchsorted(self.rho,r)-1,len(self.rho)-2))
            sr=slice(max(0,idxr-1),min(len(self.rho),idxr+3))
            opt=dict(axis=0)
            points=PchipInterpolator(self.rho[sr],self.T[sr,sl],**opt)(r)
            aux=PchipInterpolator(self.rho[sr],self.aux[sr,sl],**opt)(r)
        shifted=[]
        for j,scale in enumerate(scales):
            x=self.logk+0.88*np.log(scale/s)
            t=at_k(self.logk,points[j],x)
            if j and x[-1]>self.logk[-1]:
                t[x>self.logk[-1]]=shifted[-1][x>self.logk[-1]]
            shifted.append(t)
        return (PchipInterpolator(np.log(scales),shifted,axis=0)(np.log(s)),
                PchipInterpolator(np.log(scales),aux,axis=0)(np.log(s)))



class ThermalCurve:
    def __init__(self,k,masses,transfers,aux,cold_aux,exponent):
        self.k = k
        self.lk = np.log(k)
        self.m = masses
        self.t = transfers
        self.exponent = exponent
        # Locate the initial 6% suppression, shared by a wider mass range than the half-power scale.
        stamp=[]
        for mass,t in zip(masses,transfers):
            hits=np.flatnonzero(t**2 < .94)
            if len(hits) and hits[0]>0:
                j=hits[0]
                loc=np.interp(.94,t[[j,j-1]]**2,self.lk[[j,j-1]])
                stamp.append((np.log(mass),loc))
        xs,ys=np.array(stamp).T
        self.stamps=np.interp(np.log(masses),xs,ys)
        outside=np.log(masses)>xs[-1]
        self.stamps[outside]=ys[-1]+(np.log(masses[outside])-xs[-1])*exponent
        outside=np.log(masses)<xs[0]
        self.stamps[outside]=ys[0]+(np.log(masses[outside])-xs[0])*exponent
        self.marker=PchipInterpolator(np.log(masses),self.stamps,extrapolate=False)
        self.auxiliary=PchipInterpolator(np.r_[0,1/masses[::-1]],np.vstack([cold_aux,aux[::-1]]),axis=0)
        self.cold_aux=cold_aux

    def shift(self,i,new_marker):
        p=self.lk+self.stamps[i]-new_marker
        y=self.t[i]
        out=np.interp(p,self.lk,y)
        hi=p>self.lk[-1]
        slope=np.polyfit(self.lk[-16:], np.log(np.maximum(y[-16:],1e-8)),1)[0]
        out[hi]=y[-1]*np.exp(np.clip(slope,-5.,-.05)*(p[hi]-self.lk[-1]))
        lo=p<self.lk[0]
        out[lo]=1+(y[0]-1)*np.exp(2*(p[lo]-self.lk[0]))
        return out

    def eval(self,m):
        if np.isinf(m):
            return np.ones_like(self.k),self.cold_aux.copy()
        lm=np.log(m)
        aux=self.auxiliary(1/np.clip(m,self.m[0],np.inf))
        if m<=self.m[0]:
            return self.shift(0,self.stamps[0]+self.exponent*np.log(m/self.m[0])),aux
        if m>=self.m[-1]:
            return self.shift(-1,self.stamps[-1]+self.exponent*np.log(m/self.m[-1])),aux
        b=np.searchsorted(self.m,m)
        a=b-1
        stamp=self.marker(lm)
        w=np.log(m/self.m[a])/np.log(self.m[b]/self.m[a])
        left=self.shift(a,stamp)
        right=self.shift(b,stamp)
        # Above the shifted upper anchor's maximum k, the lower anchor still covers
        # the requested cutoff. Continue the ratio of the two shapes from their join.
        splice=self.lk[-1]-(self.stamps[b]-stamp)
        hi=self.lk>splice
        if hi.any():
            norm=np.interp(splice,self.lk,left)
            if norm>0:
                right[hi]=left[hi]*(self.t[b,-1]/norm)
        t=(1-w)*left+w*right
        return t,aux
