// Positive-price branch of the two-parameter problem. See README.md.
#include "real.hpp"
#include <iostream>
#include <fstream>
#include <string>
#include <iomanip>
#include <vector>
using namespace std;

const I b=logarithm(100),r=rat(99,100);
I H(I v){return b*Exp(-v)-r*(1-P(v));}
I R(I v){return 1-b*Exp(-v)/(b-r*v);}
I dU(I m){return logarithm(inv(1-m));}
I upper(I m){return b/dU(m);}
I budget(I m){return m*upper(m)-r;}
I h0(I e){return e+99*N(-e);}

struct Summary { int64_t splits=0,leaves=0;int depth=0; };
struct Done {int tag;};

struct Slab{
  I m,v,U,A,K,D,lam,phi,p,C,R0,capTop;
  bool cap;
  Slab(I M,I V0,bool testCap=false):m(M),v(V0),cap(testCap){
    capTop=m;
    // For the cap mode bound U directly by monotonicity with endpoint logs.
    U=I(upper(pt(m.h)).l,upper(pt(m.l)).h);
    A=m*U-r; K=R(v);
    p=P(v);
    lam=A/H(v);
    phi=lam*p/(lam-1);
    D=A*v/(b-r*v);C=b*Exp(-v);R0=r*(1-K);
    assert(lam.l>1&&phi.l>K.h&&phi.h<1);
    assert((b/v).l>U.h && U.l>(b/(b/r-1)).h);
    assert(D.h<K.l);
  }
  // A single finite trial flow excludes K_b >= R(v) throughout [m,top].
  void witness(I top,I e,I t)const{
    I h=h0(e),k=h-e,x=k/(h-t),z=k/(h+N(t)),S=(z-r)/(x-r);
    I u=upper(top),a=budget(top);
    assert(h.l>0&&h.l>t.h&&x.l>1&&S.l>(a/(u-r)).h);
    assert((z-r-p*(x-r)).l>0);
    I q=(1-m)*h;
    for(int i=0;i<5;i++)q=(1-m)*h-m*N(q);
    assert(h.l>q.h);
    I lhs=m*k/(h-q)-r;
    I rhs=a*(z-r-p*(x-r))/H(v);
    if(!(lhs.h<rhs.l))throw runtime_error("weak upper witness");
  }
  template<class X,bool direct>
  X gap(X e,X t)const{
    if constexpr(direct)if(e.l>=t.h)throw Done{0};
    X n=N(e),h;
    if constexpr(direct)h=I(h0(pt(e.l)).l,h0(pt(e.h)).h);
    else h=e+99*N(-e);
    auto [u,q]=ND(t);
    X B=n+t,H1=h+u;
    if constexpr(direct){
        if(h.h<=0||((1-m)*h-t-m*u).h<=0)throw Done{0};
    }
    if(min({V(H1).l,V(B).l,V(h+n).l})<=0)throw Divide{};
    X s=1-(t+u)/H1;
    if constexpr(direct){
        if(s.h<=m.l||s.l>=r.h)throw Done{0};
        s=narrow(s,m.l,r.h);
    }
    if(V(s).l<=0)throw Divide{};
    X S=s*(n-u)/B;
    if constexpr(direct){
        if(S.h<=phi.l)throw Done{1};
        S.l=max(S.l,phi.l);
    }
    X pr=-q*s*s;
    if constexpr(direct){
        if(pr.l>p.h||(cap&&pr.h<p.l))throw Done{2};
        pr.h=min(pr.h,p.h);
    }
    X factor=B/(s*(h+n));
    X ty,beta;
    if(cap){
        // Need F(c) >= F(x)+(x-r) beta with beta=(lam-1)(S-phi).
        beta=(lam-1)*(S-phi);
        X aa=factor*beta;
        if(V(1+aa).l<=0)throw Divide{};
        X target=u-(h+u)*aa/(1+aa);
        return target-N((1-capTop)*h-capTop*target);
    }else{
        X d=inverse_price(pr);
        X j=v-d;
        if constexpr(direct){
            if(j.h<=0)throw Done{2};
            j.l=max(0.,j.l);
        }
        X chord=C/N(j)-R0;
        if(V(chord).l<=0)throw Divide{};
        X slope=(A*b/(b-r*v))/chord;
        beta=(slope-1)*(S-K)-(K-D);
        if constexpr(direct){
            if(beta.h<=0)throw Done{3};
            beta.l=max(0.,beta.l);
        }
        X vol=B*(S-K)*(b-U*d)/(h+n);
        if constexpr(direct){
            // For the all-flow branch even at the LOWER m, y must be below cap.
            if((vol*m*h-j*chord*((1-m)*h-t)).l>=0)throw Done{4};
        }
        X den=vol+j*chord;
        if(V(den).l<=0)throw Divide{};
        ty=t+(h-t)*vol/den;
        if constexpr(direct){
            if((ty-(1-m)*h).l>=0)throw Done{4};
        }
    }
    X z=N(ty);
    return u-z-(h+z)*factor*beta;
  }
  bool test(I e,I t)const{
    I a=pt(e.mid()),b0=pt(t.mid());
    I v0=gap<I,false>(a,b0);
    if(v0.l<=0)return false;
    J v=gap<J,false>(J(e,1,0),J(t,0,1));
    return (v0+v.e*(e-a)+v.t*(t-b0)).l>0;
  }
  Summary proof(double e0=0,double t0=0,double rad=0)const{
    struct Frame{I e,t;int k;};
    I E(-4.75,2.25),T(-.75,40);
    assert(E.l<-b.h&&T.l<-dU(pt(capTop.h)).h);
    I n=N(pt(E.l));
    assert((r*Exp(-pt(E.h))).h<phi.l);
    assert((r*n/(n+pt(T.h))).h<phi.l);
    vector<Frame> todo={{E,T,0}};
    int splits=0,depth=0;array<int,8> counts{};
    while(!todo.empty()){
        auto [e,t,k]=todo.back();todo.pop_back(); depth=max(depth,k);
        if(rad>0&&(e-pt(e0)).abs()<rad&&(t-pt(t0)).abs()<rad){
            counts[7]++;continue;
        }
        try{
            if(gap<I,true>(e,t).l>0){counts[5]++;continue;}
            if(max(e.width(),t.width())<.25&&test(e,t)){counts[6]++;continue;}
        }catch(Done a){counts[a.tag]++;continue;}
        catch(Divide &){}
        if(k>=84||splits>500000){
            cerr<<"unresolved "<<setprecision(17)<<m.mid()<<" "<<e.mid()<<" "<<t.mid()<<" "<<k<<" "<<splits<<"\n";
            throw runtime_error("unresolved box");
        }
        if(e.width()>t.width()){
            double a=e.mid();assert(e.l<a&&a<e.h);
            todo.push_back({I(e.l,a),t,k+1});todo.push_back({I(a,e.h),t,k+1});
        }else{
            double a=t.mid();assert(t.l<a&&a<t.h);
            todo.push_back({e,I(t.l,a),k+1});todo.push_back({e,I(a,t.h),k+1});
        }
        ++splits;
    }
    int nbox=0;for(auto v:counts)nbox+=v;
    assert(nbox==splits+1);
    if(rad>0)cout<<"terminal inner boxes "<<counts[7]<<", splits "<<splits<<", depth "<<depth<<endl;
    return Summary{splits,nbox,depth};
  }
};

void suffix(const string &name){
  int64_t edge=349990853300000LL;
  int n=0;
  ifstream in(name);
  int64_t l,h,v,e,t;
  Summary all;
  while(in>>l>>h>>v>>e>>t){
      assert(l==edge&&l<h&&h<=500000000000000LL&&v>0);
      I a=decimal(l),w=decimal(h),d=decimal(v);
      Slab low(a,d,true),high(w,d);
      I u=rat(e,1000000000000LL),y=rat(t,1000000000000LL);
      I hot=h0(u),s=(hot-y)/(hot+N(y)),p=-s*s*pairN(y).g;
      I S=s*(N(u)-N(y))/(N(u)+y);
      assert(hot.l>0&&u.h<y.l&&y.h<hot.l&&s.l>w.h&&s.h<r.l&&p.l>0&&p.h<high.p.l&&S.l>high.K.h);
      if(high.gap<I,false>(u,y).h>=0){
          cerr<<"weak all flow upper witness "<<l<<" "<<h<<" "<<v<<endl;
          throw runtime_error("weak upper witness");
      }
      low.capTop=w;
      auto result=low.proof();
      all.splits+=result.splits;
      all.depth=max(all.depth,result.depth);
      all.leaves+=result.leaves;
      edge=h;++n;
      if(n%100==0)cout<<"suffix slabs "<<n<<endl;
  }
  assert(in.eof()&&n>0&&edge==500000000000000LL);
  cout<<"suffix: slabs "<<n<<", splits "<<all.splits
      <<", leaves "<<all.leaves<<", max depth "<<all.depth<<endl;
}

int main(int argc,char**argv){
  assert(std::fegetround()==FE_TONEAREST);
  assert(dn(0)<0&&up(0)>0&&up(-1)>-1&&dn(-1)<-1);
  assert(argc==3);
  suffix(argv[2]);
  I L=decimal(349990852300000LL),T=decimal(349990853300000LL);
  I vL=decimal(398410885500000LL),vT=decimal(398410888500000LL);
  cout<<"terminal cap"<<endl;
  Slab(I(L.l,T.h),I(vL.l,vT.h),true).proof(-2.672580661,3.263866733,.00245);
  cout<<"terminal positive price"<<endl;
  Slab(L,vT).proof(-2.743910371,3.406024001,.00049);
  ifstream in(argv[1]);
  int64_t l,h,v,e,t,edge=100000000000000LL;
  Summary all;
  int n=0;
  while(in>>l>>h>>v>>e>>t){
      assert(l==edge&&l<h&&h<=349990852300000LL&&v>0);
      Slab slab(decimal(l),decimal(v));
      slab.witness(decimal(h),rat(e,1000000000000LL),rat(t,1000000000000LL));
      auto result=slab.proof();
      all.splits+=result.splits;
      all.depth=max(all.depth,result.depth);
      all.leaves+=result.leaves;
      edge=h;++n;
      if(n%100==0)cout<<"completed slabs "<<n<<endl;
  }
  assert(in.eof()&&n>0&&edge==349990852300000LL);
  cout<<"prefix: slabs "<<n<<", splits "<<all.splits
      <<", leaves "<<all.leaves<<", max depth "<<all.depth<<endl;
}
