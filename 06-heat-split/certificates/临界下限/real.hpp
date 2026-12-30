// Outward binary64 intervals, C++20. Build instructions in README.md.
#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cfenv>
#include <limits>
#include <stdexcept>
using std::min;using std::max;using std::array;
static_assert(std::numeric_limits<double>::is_iec559 &&
              std::numeric_limits<double>::digits==53 && sizeof(double)==8);
#ifdef __FAST_MATH__
#error "Disable fast math"
#endif
#ifdef NDEBUG
#error "Do not disable assertions"
#endif

struct Divide {};
inline double up(double x){
    if(!std::isfinite(x))throw Divide{};
    if(x==0)return std::numeric_limits<double>::denorm_min();
    uint64_t u=std::bit_cast<uint64_t>(x);
    return std::bit_cast<double>(x>0?u+1:u-1);
}
inline double dn(double x){return -up(-x);}

struct I{
    double l,h;
    I():l(0),h(0){}
    I(double)=delete;
    I(int x):l(x),h(x){}
    I(double x,double y):l(x),h(y){assert(x<=y&&std::isfinite(x)&&std::isfinite(y));}
    double width()const{return h-l;}
    double mid()const{return (l+h)/2;}
    double abs()const{return max(-l,h);}
};
inline I pt(double a){return I(a,a);}
inline I operator-(I x){return I(-x.h,-x.l);}
inline I operator+(I x,I y){return I(dn(x.l+y.l),up(x.h+y.h));}
inline I operator-(I x,I y){return I(dn(x.l-y.h),up(x.h-y.l));}
inline I operator*(I x,I y){
    double a=x.l*y.l,b=x.l*y.h,c=x.h*y.l,d=x.h*y.h;
    return I(dn(min(min(a,b),min(c,d))),up(max(max(a,b),max(c,d))));
}
inline I inv(I y){
    if(y.l<=0&&y.h>=0)throw Divide{};
    return I(dn(1/y.h),up(1/y.l));
}
inline I operator/(I x,I y){return x*inv(y);}
inline I rat(int64_t a,int64_t b){
    assert(std::abs(a)<(1LL<<53)&&0<b&&b<(1LL<<53));
    double z=double(a)/double(b);return I(dn(z),up(z));
}
inline I decimal(int64_t n){return rat(n,1000000000000000LL);}
inline I narrow(I x,double lo,double hi){
    if(x.h<lo||x.l>hi)throw Divide{};
    return I(max(x.l,lo),min(x.h,hi));
}
inline I ex(double a){
    if(std::abs(a)>350)throw Divide{};
    int n=0;double y=std::abs(a);
    while(y>0.03125){n++;y*=0.5;}
    I v=1;
    for(int i=12;i>=1;i--){
        v=I(dn(1+dn(dn(y*v.l)/i)),up(1+up(up(y*v.h)/i)));
    }
    // 2/(32^13 13!) < 1e-27. The scaled argument is nonnegative.
    v.h=up(v.h+1e-27);
    if(a<0)v=inv(v);
    while(n-->0)v=I(dn(v.l*v.l),up(v.h*v.h));
    return v;
}
inline I Exp(I x){return I(ex(x.l).l,ex(x.h).h);}
inline I logarithm(I a){
    // Floating operations only propose a bracket. Both signs are certified.
    assert(a.l>0);
    double x=std::log(a.mid());
    double l=x-5e-13,h=x+5e-13;
    if(!(ex(l).h<a.l&&ex(h).l>a.h))throw std::runtime_error("log");
    return I(l,h);
}

struct Pair{I n,g;};
inline Pair at(double a){
    double x=std::abs(a);
    I n,g;
    if(x>=0.0625){
        I z=ex(-x), d=1-z;
        n=pt(x)*z/d;
        g=-z*(pt(x)-1+z)/(d*d);
    }else{
        // R_j = int_0^1 u^j exp(xu) du, j=0,1. Absolute tail < 1e-24.
        I v=0,w=0;
        for(int i=12;i>=0;i--){
            v=rat(1,i+1)+v*pt(x)/(i+1);
            w=rat(1,i+2)+w*pt(x)/(i+1);
        }
        v.h=up(v.h+1e-24);w.h=up(w.h+1e-24);
        n=inv(v);g=-w*n*n;
    }
    if(a<0)return {n+pt(x),-1-g};
    return {n,g};
}
inline Pair pairN(I a){
    auto b=at(a.l),c=at(a.h);
    return {I(c.n.l,b.n.h),I(b.g.l,c.g.h)};
}
inline I n2(I t,Pair k){
    if(t.h<-.20)return n2(-t,pairN(-t));
    if(t.l>.20){
        I z=(1-k.n)/t-1;
        return k.g*z-k.n*(k.g+z+1)/t;
    }
    // R_2 > 0 so 0 < N'' <= 2 N'^2/N.
    return I(0,(2*k.g*k.g/k.n).h);
}
inline I P(I d){return 1-(1+d)*Exp(-d);}
inline I invert_at(double p){
    if(!(p>0&&p<.2))throw Divide{};
    double x=std::sqrt(2*p);
    for(int i=0;i<6;++i)x-=(1-(1+x)*std::exp(-x)-p)/(x*std::exp(-x));
    if(!std::isfinite(x))throw Divide{};
    double l=x-2e-9,h=x+2e-9;
    if(!(l>0&&h<1&&P(pt(l)).h<p&&P(pt(h)).l>p)){
        l=0;h=1;
        assert(P(pt(l)).h<p&&P(pt(h)).l>p);
        for(int i=0;i<40;i++){
            double a=(l+h)*.5;I v=P(pt(a));
            if(v.h<p)l=a;
            else if(v.l>p)h=a;
            else break;
        }
        return I(l,h);
    }
    I d(l,h);
    return narrow(pt(x)+(pt(p)-P(pt(x)))/(d*Exp(-d)),l,h);
}
inline I inverse_price(I p){return I(invert_at(p.l).l,invert_at(p.h).h);}

struct J{
    I u,e,t;
    J():u(0),e(0),t(0){}
    J(I x):u(x),e(0),t(0){}
    J(double)=delete;
    J(int x):u(x),e(0),t(0){}
    J(I x,I y,I z):u(x),e(y),t(z){}
};
inline J operator+(J x,J y){return J(x.u+y.u,x.e+y.e,x.t+y.t);}
inline J operator-(J x){return J(-x.u,-x.e,-x.t);}
inline J operator-(J x,J y){return x+(-y);}
inline J operator*(J x,J y){
    return J(x.u*y.u,x.e*y.u+x.u*y.e,x.t*y.u+x.u*y.t);
}
inline J compose(J x,I v,I d){return J(v,d*x.e,d*x.t);}
inline J inv(J x){I z=inv(x.u);return compose(x,z,-z*z);}
inline J operator/(J x,J y){return x*inv(y);}
inline I V(I x){return x;}
inline I V(J x){return x.u;}
inline I N(I x){return pairN(x).n;}
inline J N(J x){auto z=pairN(x.u);return compose(x,z.n,z.g);}
inline array<I,2> ND(I x){auto z=pairN(x);return {z.n,z.g};}
inline array<J,2> ND(J x){
    Pair z=pairN(x.u);
    return {compose(x,z.n,z.g),compose(x,z.g,n2(x.u,z))};
}
inline J inverse_price(J x){
    I d=inverse_price(x.u);
    return compose(x,d,Exp(d)/d);
}
