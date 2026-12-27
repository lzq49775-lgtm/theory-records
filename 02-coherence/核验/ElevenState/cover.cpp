// 11-state, high coherence. Compile from this directory with g++ -std=c++17 -O3.
#include "../TenState/interval.hpp"
#include <fstream>
#include <iostream>
#include <array>
#include <stdexcept>
using namespace std;
struct Data {
    I T,d,l,w,C,A,m,Q,s;
    Data(istream& in){
        for(I *p:{&T,&d,&l,&w,&C,&A,&m,&Q,&s}){
            int a;
            if(!(in>>a))throw runtime_error("table");
            *p=I(a)/1000;
        }
    }
};
struct Region {I r0,z,R,P,v,v0,mu,t,t0;};
struct Box {array<i64,3> lo,hi;};
struct Proof {
    int n;
    Data b;
    I r,tau,k;
    I alpha=I(233)/1000,p=I(18)/1000;
    I cap=I(37073)/1000,rho=I(135)/100;
    i64 nodes=0,leaves=0,margin=unit;
    Proof(int n,istream& in):n(n),b(in),r(1/root(n)),tau(I(n-1)/(2*n)),k(I(n*(11-n))/11){}
    bool verify(Region d,int to,double Jg,double yg,double Yg){
        I J=proposal(Jg), y=proposal(yg), Y=proposal(max(1.,Yg));
        if(1000*d.v.h>271*unit||to<20||to>36)return false;
        I lam=sq(to*d.v)/8;
        I credit=30-lam+(to-d.t)*rho;
        if(credit.l<0 || d.t.l<to*unit)return false;
        I target=pos(11*sq(rho)+30-d.t0*rho-credit*sq(d.v0));
        I B1=sq(30-lam)+sq(d.t+to);
        I F=root(sq(30+lam)+sq(d.t-to)+B1*y);
        I L=sq(alpha)*k/p;
        I a=sq(Y)*(Y-1)/L;
        I grad=L/(3*sq(Y)-2*Y);
        I Inv=(Y+grad*(y-a))/(alpha*k);
        I Fcost=lam*sq(d.mu)-sq(J+d.mu*F)/120-target*Inv;
        I slope=-(J+d.mu*F)*d.mu*B1/(120*F)-target*grad/(alpha*k);
        I base=(J-2*d.t*r*d.z).l>=0?d.r0:r+b.C*d.R;
        I zcost=root(sq(J)+4*y*sq(d.t*base));
        I rcost=root(sq(J*b.C)+4*y*sq(b.A));
        I h=root(y);
        I H=Fcost+J*d.r0-2*h*d.P-d.z*r*zcost-d.R*rcost;
        I Hp=slope-d.P/h-2*d.z*r*sq(d.t*base)/zcost-2*d.R*sq(b.A)/rcost;
        // 4*y*atanh(sqrt(y))/sqrt(y) with six positive terms.
        I u=1;
        for(int i=0;i<6;i++){
            H=H+4*u*y/(2*i+1);
            Hp=Hp+4*(i+1)*u/(2*i+1);
            u=u*y;
        }
        i64 gap=min((H-y*Hp).l,(H+(1-y)*Hp).l);
        if(gap<=0)return false;
        margin=min(margin,gap);
        return true;
    }
    bool propose(Region d) {
        auto s=[](double x){return x*x;};
        double v=d.v.mid(),vl=d.v0.mid(),z=d.z.mid(),R=d.R.mid(),P=d.P.mid();
        double C=b.C.mid(),A=b.A.mid(),t=d.t.mid(),mu=d.mu.mid();
        double rc=d.r0.mid(),radius=r.mid(),m=rc-z*radius-C*R;
        double al=alpha.mid(),pr=p.mid(),kap=k.mid();
        for(int to:{32,28,24,35,20,30,26}){
            double lam=s(to*v)/8,credit=30-lam+(to-t)*1.35;
            if(credit<0)continue;
            double V=max(0.,11*s(1.35)+30-d.t0.mid()*1.35-credit*s(vl));
            double f0=s(30+lam)+s(to-t),f1=s(30-lam)+s(t+to);
            double j0=max(.1,60*m-mu*sqrt(f0+.16*f1));
            for(double offset:{0.,1.,-1.,2.,-2.,3.}){
                double J=max(.1,j0+offset);
                double a=J>=2*t*radius*z?rc:radius+C*R;
                double l=0,h=1;
                for(int i=0;i<15;i++){
                    double y=(l+h)/2,u=sqrt(y);
                    double L=s(al)*kap/pr,Y=1+L*y;
                    for(int j=0;j<6;j++)Y-=(Y*Y*(Y-1)-L*y)/(3*Y*Y-2*Y);
                    double C0=Y/(al*kap),Cp=al/pr/(3*Y*Y-2*Y);
                    double F=sqrt(f0+f1*y);
                    double Z=sqrt(s(J)+4*y*s(t*a)),K=sqrt(s(J*C)+4*y*s(A));
                    double H=lam*s(mu)-s(J+mu*F)/120-V*C0+J*rc-2*u*P-z*radius*Z-R*K;
                    double G=-(J+mu*F)*mu*f1/(120*F)-V*Cp-P/u-2*z*radius*s(t*a)/Z-2*R*s(A)/K;
                    double w=1;
                    for(int j=0;j<6;j++){
                        H+=4*w*y/(2*j+1);
                        G+=4*w*(j+1)/(2*j+1);
                        w*=y;
                    }
                    if(H<0)break;
                    if(H+min(-y*G,(1-y)*G)>1e-6&&verify(d,to,J,y,Y))return true;
                    if(G>0)h=y;else l=y;
                }
            }
        }
        return false;
    }
    void visit(Box box,int depth){
        nodes++;
        auto &l=box.lo,&u=box.hi;
        int L=11-n;
        u[1]=min(u[1],(point(u[0])*root(I(L)/n)).h);
        l[0]=max(l[0],(point(l[1])*root(I(n)/L)).l);
        if(l[0]>u[0]||l[1]>u[1])return;
        I v=point(u[0]),z=point(u[1]),R=point(u[2]),vl=point(l[0]);
        I mass=sq(vl)+sq(point(l[1]));
        I T=lower(b.T+b.d*(mass+sq(point(l[2])))+5*sq(mass));
        if(T.l>=cap.h)return;
        I c=lower(root(pos(1-sq(v)-sq(z)-sq(R)/b.w)));
        I opt=v*r;
        I z0(clamp(opt.l,l[1],u[1]),clamp(opt.h,l[1],u[1]));
        I M=root(n)*z0/L+root(1-I(1)/L)*root(pos(sq(v)-n*sq(z0)/L));
        I mu=point(min(M.h,v.h));
        bool ok=c.l*100>94*unit;
        i64 save=margin;
        int parts=8;
        if(ok)for(int i=0;i<parts;i++){
            I t0=lower(T+(cap-T)*i/parts),t=upper(T+(cap-T)*(i+1)/parts);
            I P=upper(pos(tau*((t-b.T)*b.s+b.m*mass)+b.Q*sq(R)));
            if(!propose({r*c,z,R,P,v,vl,mu,t,t0})){ok=false;break;}
        }
        if(ok){leaves++;return;}
        margin=save;
        if(depth>=70){
            cerr<<"FAILED "<<n;
            for(int i=0;i<3;i++)cerr<<" "<<point(l[i]).mid();
            cerr<<" t="<<T.mid()<<endl;
            throw runtime_error("subdivision");
        }
        int j=0;
        for(int i=1;i<3;i++)if(u[i]-l[i]>u[j]-l[j])j=i;
        if(u[j]-l[j]<2)throw runtime_error("width");
        Box left=box,right=box;
        left.hi[j]=right.lo[j]=(u[j]+l[j])/2;
        visit(left,depth+1);
        visit(right,depth+1);
    }
    void run(){
        i64 hi=(I(27)/100).h;
        visit({{0,0,0},{hi,hi,hi}},0);
        if(!leaves)throw runtime_error("empty");
        cout<<"n "<<n<<" visits "<<nodes<<" accepted "<<leaves<<" margin "<<margin<<endl;
    }
};
int main(){
    ifstream in("table.txt");
    for(int n=6;n<=8;n++)Proof(n,in).run();
    cout<<"PASS three-dimensional cover with denominator "<<unit<<endl;
}
