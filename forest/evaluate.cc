#include <algorithm>
#include <cmath>

// Each response max(R+A-1,0) is affine between consecutive sorted template knots.
extern "C" void scores(int n, int models, const double* astro, const double* jac,
    const double* delta, const double* raw, const double* base, const double* slope,
    const double* center, const double* K, const double* lw, const double* constant,
    double* output, double* reserved) {
  for (int i=0;i<n;++i) {
    double r[28];
    for (int b=0;b<28;++b) {
      int j=28*i+b;
      double a=astro[j]+delta[0]*jac[j]+delta[1]*jac[28*n+j]+delta[2]*jac[56*n+j]
        +delta[3]*jac[84*n+j]+delta[4]*jac[112*n+j]+delta[5]*jac[140*n+j];
      const double* row=raw+models*b;
      int ix=0;
      if (1-a>row[0]) ix=std::lower_bound(row,row+models,1-a)-row;
      r[b]=base[(models+1)*b+ix]+slope[(models+1)*b+ix]*(a-1)-center[b];
    }
    double chi=constant[0];
    for (int b=0;b<28;++b) {
      const double* row=K+b*28;
      double inner=0.;
      for(int j=(b/7)*7;j<b;++j) inner+=row[j]*r[j];
      chi+=r[b]*(2*inner+row[b]*r[b]);
    }
    output[i]=lw[i]-.5*chi;
  }
}
