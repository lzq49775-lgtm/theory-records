// g++ -std=c++17 -O3 -Wall -Wextra -ftrapv -save-temps=obj paired.cpp -o paired.exe
#include "../TenState/interval.hpp"
#include <iostream>
#include <fstream>
#include <vector>
#include <array>
#include <limits>
using namespace std;
struct Pair { I D,Du,P,E,Q,sh,shu,st; };
struct Row {
    int n; I T,d,ell,w,cm,mv,C2,s;
    vector<Pair> step;
    Row(istream &in) {
        if(!(in>>n)) throw runtime_error("row");
        for(I *ptr:{&T,&d,&ell,&w,&cm,&mv,&C2,&s}){
            int a; if(!(in>>a))throw runtime_error("param");
            *ptr=I(a)/(ptr==&C2 || ptr==&s?100000:1000);
        }
        for(int i=0;i<n;i++){
            int j; if(!(in>>j)||i!=j)throw runtime_error("offset");
            Pair a;
            for(I *ptr:{&a.D,&a.Du,&a.P,&a.E,&a.Q,&a.sh,&a.shu,&a.st}){
                int x; if(!(in>>x))throw runtime_error("pair");
                *ptr=I(x)/100000;
            }
            step.push_back(a);
        }
    }
};
I decimal(int x){return I(x)/1000;}
I imin(I a,I b){return I(min(a.l,b.l),min(a.h,b.h));}
I imax(I a,I b){return I(max(a.l,b.l),max(a.h,b.h));}
I absI(I x){return imax(x,-x);}
const I cap=decimal(33570);
struct Task {I v,y,h; int offset,ext,eta,low,high;};
struct Coeffs {
    I e0,ey,lr0,lr1,lr2,lz0,lz1,lz2,fl,cv,cz,cr,czr;
};
struct Plan {double J,p,g,ratio;};
struct Check {
    int n; const Row &row; I r,k,W,rr;
    i64 margin=unit,nodes=0,accepted=0,attempts=0;
    int maxdepth=0;
    Check(const Row &t):n(t.n),row(t),r(1/root(n)),k(I(n*(11-n))/11),W(1/(1+t.cm)),rr(r*W){}
    // All real-valued constants appearing in the certificate are computed
    // independently of floating search. y = E |x|, h = |2 weight - 1|.
    Coeffs coeff(Task a,bool active) const {
        int j=a.offset,o=a.ext;
        const Pair &p=row.step[j];
        I v=a.v,h=a.h,y=a.y;
        if((1-sq(lower(h))).l<=0) throw runtime_error("degenerate pair interval");
        I lam=sq((cap+a.eta)*v)/8;
        I rho=decimal(a.low),R=decimal(a.high);
        I delta=upper((8*sq(R)+decimal(12200)-decimal(16046)*R)*2/3);
        I chi=root(I((j>0)+o)/2);
        I alpha=active?upper((24/k+32*chi*y/root(3*k))/(8+I(80)/37-delta)):I(0);
        I Ef=11*sq(rho)+25-rho*row.T;
        I credit=25-lam+a.eta*rho;
        I pm=I((n-j)%n)/n;
        I t(row.T.l,cap.h);
        I qlo=lower(sq(lower(y))/(1-sq(lower(h))));
        I qhi=upper(upper(y)/(1+lower(h)));
        if(h.h<unit) qhi=imin(qhi,upper(sq(upper(y))/(1-sq(upper(h)))));
        I H=4*qlo*(1+qlo*(I(1)/3+qlo*(I(1)/5+qlo/7)));
        I F0=sq(25+lam)+sq(a.eta),F1=625-sq(lam)-a.eta*(2*t+a.eta);
        I F2=sq(25-lam)+sq(2*cap+a.eta);
        I fl,fq;
        if(o){
            fl=root(pos((1+sq(h))*F0/2+absI(F1)*h*y+F2*sq(y)/2));
            fq=(1+h)*(F0-100*lam+F2*qhi)/2+absI(F1)*y;
        }else{
            fl=root(F0+F2*qhi);
            fq=F0-100*lam+F2*qhi;
        }
        I D0=pos(1-sq(h));
        I e0=H-alpha*Ef;
        I ey=alpha*rho-pm*y*row.s;
        I lr0=row.C2-D0*p.D,lr1=2*y*p.E,lr2=sq(y)*p.P;
        I lz0=1-D0*p.sh,lz1=upper(2*y*I((row.T*row.cm).l,cap.h)*r*p.st);
        I lz2=4*sq(y*cap*r)*p.shu;
        I cv=alpha*credit-fq/100-pm*y*row.mv;
        I cz=-pm*y*row.mv,cr=-y*p.Q,czr=cap*r*y*root(p.Du);
        return {e0,ey,lr0,lr1,lr2,lz0,lz1,lz2,fl/50,cv,cz,cr,czr};
    }
    bool verify(Task a,const Coeffs& c,Plan o){
        attempts++;
        I J=proposal(o.J),p=proposal(o.p),g=o.g>0?proposal(o.g):I(0);
        if(J.l<=0||p.l<0||g.l<0)return false;
        I lz=r*root(pos(c.lz0*sq(J)+c.lz1*J+c.lz2));
        I lv=J*c.fl;
        if(o.ratio>0 && !a.ext){
            I z=proposal(o.ratio);
            I L=11-n;
            if((1-n*sq(z)/L).l<=0)return false;
            I d=root((1-1/L)/(1-n*sq(z)/L));
            lz=lz+lv*(root(n)/L-n*z*d/L);
            lv=lv*d;
        }
        I lr=root(pos(c.lr0*sq(J)+c.lr1*J+c.lr2));
        I u=sq(lower(a.v));
        I E=c.e0+J*r-sq(J)/100-pos(p-c.ey)*(cap-row.T)-5*p*sq(u);
        I Av=c.cv-J*rr+p*(row.d+10*u)-(11-n)*g;
        I Az=c.cz-J*rr+p*(row.d+10*u)+n*g;
        I Ar=c.cr-J*rr/row.w+p*row.d;
        I det=Az*Ar-sq(c.czr);
        if(Ar.l<=0||Az.l<=0||det.l<=0)return false;
        lz=pos(lz);
        E=E-(Ar*sq(lz)+Az*sq(lr)+2*c.czr*lz*lr)/(4*det);
        // Minimize Av.l v^2 - lv.h v on a closed interval.
        // A nonpositive lower coefficient gives a concave polynomial.
        I lo=lower(a.v),hi=upper(a.v);
        I V=imin(Av*sq(lo)-lv*lo,Av*sq(hi)-lv*hi);
        if(Av.l>0 && (2*Av*lo-lv).l<=0 && (2*Av*hi-lv).h>=0)
            V=imin(V,-sq(lv)/(4*Av));
        i64 gap=(E+V).l;
        if(gap<=0)return false;
        margin=min(margin,gap);
        return true;
    }
    bool propose(Task a,bool active,int depth){
        Coeffs c=coeff(a,active);
        double m=a.v.mid(), xl=double(a.v.l)/unit, xh=double(a.v.h)/unit;
        double radius=r.mid(),crit=max(.01,c.ey.mid()), baseJ=max(.2,50*(radius-.077-.8*m));
        double weight=rr.mid(), d=row.d.mid(),gap=(cap-row.T).mid(),w=row.w.mid();
        double ax=c.e0.mid(), ay=c.ey.mid(),czr=c.czr.mid(),u=xl*xl;
        double best=-1e9;Plan choice{};
        auto fn=[&](double J,double p,double g,double ratio){
            if(J<.01||p<.01||g<0||ratio<0 || ratio>=sqrt((11.-n)/n))return -1e9;
            double lz=radius*sqrt(max(0.,(c.lz0.mid()*J+c.lz1.mid())*J+c.lz2.mid()));
            double lv=J*c.fl.mid();
            if(ratio>0 && !a.ext){
                double L=11.-n;
                double b=sqrt((1-1/L)/(1-n*ratio*ratio/L));
                lz+=lv*(sqrt(n)/L-n*ratio*b/L);
                lv*=b;
            }
            lz=max(0.,lz);
            double lr=sqrt(max(0.,(c.lr0.mid()*J+c.lr1.mid())*J+c.lr2.mid()));
            double E=ax+J*radius-J*J/100-max(0.,p-ay)*gap-5*p*u*u;
            double Av=c.cv.mid()-J*weight+p*(d+10*u)-(11-n)*g;
            double Az=c.cz.mid()-J*weight+p*(d+10*u)+n*g;
            double Ar=c.cr.mid()-J*weight/w+p*d;
            double det=Az*Ar-czr*czr;
            if(Ar<=0||Az<=0||det<=0)return -1e9;
            E-=(Ar*lz*lz+Az*lr*lr+2*czr*lz*lr)/(4*det);
            double v=Av<=0?xh:clamp(lv/(2*Av),xl,xh);
            E+=v*(Av*v-lv);
            if(E>best){best=E;choice={J,p,g,ratio};}
            return E;
        };
        double p0=max({crit,1.4,(-c.cr.mid()+baseJ*weight/w+8)/d});
        for(double g:{0.,1.,4.}) for(double p:{crit,p0,p0+.6,p0+1.5}){
            fn(baseJ,p,g,a.ext?0:.5);
            fn(baseJ,p,g,0);
        }
        auto trybest=[&](){return best>-.02 && verify(a,c,choice);};
        if(trybest())return true;
        if(best<-4 && depth<8)return false;
        double step=1.;
        for(int i=0;i<7;i++){
            for(int j=0;j<3;j++){
                Plan p=choice;
                for(double dir:{-1.,1.}){
                    fn(p.J+dir*2*step,p.p,p.g,p.ratio);
                    fn(p.J,p.p+.45*dir*step,p.g,p.ratio);
                    fn(p.J,p.p,max(0.,p.g+dir*step*3),p.ratio);
                    if(!a.ext)fn(p.J,p.p,p.g,p.ratio+.18*dir*step);
                }
                fn(choice.J,crit,choice.g,choice.ratio);
            }
            if(trybest())return true;
            step*=.5;
        }
        if(depth>=46){
            cerr<<" near fail n="<<n<<" j="<<a.offset<<" o="<<a.ext<<" active="<<active
                <<" v="<<a.v.mid()<<" y="<<a.y.mid()<<" h="<<a.h.mid()<<" eta="<<a.eta<<" rho="<<a.low
                <<" est="<<best<<" J,p,g,z="<<choice.J<<","<<choice.p<<","<<choice.g<<","<<choice.ratio<<endl;
        }
        return false;
    }
    void visit(Task a,int depth=0){
        nodes++;maxdepth=max(depth,maxdepth);
        if(a.y.l+a.h.l>unit || (row.T+row.d*sq(lower(a.v))-cap).l>=0)return;
        a.y.h=min(a.y.h,unit-a.h.l);a.h.h=min(a.h.h,unit-a.y.l);
        if(propose(a,true,depth)&&((n==7 && a.eta==0 && a.v.l>=unit/7)||propose(a,false,depth))){accepted++;return;}
        if(depth>=46)throw runtime_error("need sharper estimate");
        auto width=[](I u){return u.h-u.l;};
        Task left=a,right=a;
        auto split=[&](I &x,I &z){i64 m=(x.l+x.h)/2;x.h=m;z.l=m;};
        if(3*width(a.v)>=width(a.y) && 6*width(a.v)>=width(a.h))split(left.v,right.v);
        else if(2*width(a.y)>=width(a.h))split(left.y,right.y);
        else split(left.h,right.h);
        visit(left,depth+1);visit(right,depth+1);
    }
    void run(int lower_rho,int upper_rho){
        for(int group=0;group<3;group++){ if(n==7 && group==2 && lower_rho!=1290)continue;
            I v=group==0?I(0,unit/10):group==1?I(unit/10,unit/7):I(unit/7,decimal(300).h);
            for(int j=0;j<n;j++)for(int o=0;o<2;o++){
                int eta=n==8?(group==0?0:-8):group==0?8:group==1?(n==7?0:3):(n==7?0:-8);
                Task a{v,I(0,unit),I(0,unit),j,o,eta,n==7&&group==2?1290:lower_rho,n==7&&group==2?1350:upper_rho};
                visit(a);
            }
            cout<<" n="<<n<<" band="<<lower_rho<<" vclass="<<group<<" cumulative nodes="<<nodes<<" accepted="<<accepted<<" min="<<margin<<" depth="<<maxdepth<<endl;
        }
    }
};
int main(){
    ifstream in("params.txt");
    for(int n=6;n<=8;n++){
        Row row(in);
        if(row.n!=n)throw runtime_error("order");
        Check c(row);
        if(n==7){c.run(1290,1300);c.run(1300,1350);}else c.run(1290,1350);
    }
    cout<<"PASS signed pairs, including chi=0 and both signs of the target"<<endl;
    cout<<"For n=7 vclass=2 and negative target, run exterior.cpp."<<endl;
}




