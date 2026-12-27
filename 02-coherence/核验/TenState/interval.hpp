// Directed, closed intervals with dyadic endpoints. All accepted leaves use this type.
// Requires signed __int128 (GCC or Clang). The square root and proposed tangents
// may start from floating guesses. Only the verified integer brackets are used.
#pragma once
#include <cstdint>
#include <cmath>
#include <algorithm>
#include <stdexcept>
using i64 = std::int64_t;
using wide = __int128;
constexpr int shift = 38;
constexpr i64 unit = i64(1)<<shift;
inline i64 checked(wide a) {
    if(a <= -(wide(1)<<62) || a >= (wide(1)<<62))
        throw std::overflow_error("dyadic endpoint");
    return i64(a);
}
inline i64 floorDiv(wide a, i64 b) {
    if(b<=0)throw std::domain_error("nonpositive denominator");
    return checked(a>=0 ? a/b : -((-a+b-1)/b));
}
inline i64 rootFloor(i64 a) {
    if(a<0)throw std::domain_error("negative radicand");
    wide t=wide(a)*unit;
    i64 g=i64(std::sqrt(double(t)));
    while(wide(g)*g>t)--g;
    while(wide(g+1)*(g+1)<=t)++g;
    return g;
}
struct I {
    i64 l,h;
    I():l(0),h(0){}
    I(int k):l(checked(wide(k)*unit)),h(l){}
    I(i64 a,i64 b):l(a),h(b) {
        if(a>b)throw std::domain_error("empty interval");
        checked(a);checked(b);
    }
    double mid() const {return double(l+h)/(2*unit);}
};
inline I point(i64 u){return I(u,u);}
inline I lower(I u){return point(u.l);}
inline I upper(I u){return point(u.h);}
inline I pos(I u){return I(std::max(i64(0),u.l),std::max(i64(0),u.h));}
inline I operator+(I a,I b){return I(a.l+b.l,a.h+b.h);}
inline I operator-(I a){return I(-a.h,-a.l);}
inline I operator-(I a,I b){return a+(-b);}
inline I operator*(I a,I b){
    wide p=wide(a.l)*b.l,q=wide(a.h)*b.h;
    if(a.l>=0 && b.l>=0)return I(floorDiv(p,unit),-floorDiv(-q,unit));
    wide r=wide(a.l)*b.h,s=wide(a.h)*b.l;
    return I(floorDiv(std::min({p,q,r,s}),unit),-floorDiv(-std::max({p,q,r,s}),unit));
}
inline I operator/(I a,I b){
    if(b.l<=0)throw std::domain_error("interval denominator");
    return I(floorDiv(wide(a.l)*unit,a.l>=0?b.h:b.l),
             -floorDiv(-wide(a.h)*unit,a.h>=0?b.l:b.h));
}
inline I sq(I a){return pos(a*a);}
inline I root(I a){return I(rootFloor(a.l),rootFloor(a.h)+1);}
inline I proposal(double x){
    if(!(x>0 && x<1000))throw std::domain_error("invalid proposal");
    return point(std::llround(x*unit));
}
