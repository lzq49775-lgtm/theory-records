// Deterministic subdivision for the two cuts, run in this directory.
// g++ -std=c++17 -O3 cover.cpp -o cover
#include "interval.hpp"
#include <iostream>
#include <fstream>
#include <array>
#include <string>
using namespace std;
struct Row {
    I T,d,w,wr,C,p2,A,m2,mv,q,j,s;
    Row(istream& in) {
        for(auto ptr:{&T,&d,&w,&wr,&C,&p2,&A,&m2,&mv,&q,&j,&s}){
            int a;
            if(!(in>>a))throw runtime_error("table.txt");
            *ptr=I(a)/1000;
        }
    }
};
struct Region {
    I c,x,z,R,P,mu,ml,v,vl,t,tl;
};
struct Box {array<i64,5> l,h;};
struct Cover {
    int n; Row b; I r,tau;
    i64 calls=0,leaves=0,extended=0;
    i64 margin=unit;
    Cover(int k,istream& in):n(k),b(in),r(I(1)/root(n)),tau(I(n-1)/(2*n)){}
    // q tangent for the common Cauchy term and the inverse cubic,
    // y0, y1 tangents for the projected ring endpoints and extra endpoint.
    bool verify(const Region &d,bool ext,int to,double Jg,double qg,
                double Yg,double y0,double y1){
        I J=proposal(Jg),q=proposal(qg),Y=proposal(max(1.,Yg));
        I rc=r*d.c, dc=r*d.x+b.C*d.R;
        I p2=b.p2+(n==7?5*d.x/4:I(0));
        I v=ext?upper(root(pos(sq(d.v)-sq(d.ml)))):d.v;
        if(v.h*1000>306*unit)throw runtime_error("outside norm upper bound");
        I vl=ext?lower(root(pos(sq(d.vl)-sq(d.mu)))):d.vl;
        I mu=ext?v:d.mu;
        I k=I(n+int(ext))*(10-n-int(ext))/10;
        I lam=sq(to*v)/8,credit=14-lam+to-d.t;
        if(credit.l<0 || to<19 || to>23 || d.t.l<to*unit)return false;
        I target=pos(24-d.tl-credit*sq(vl));
        I F0=sq(14+lam)+sq(d.t-to), F1=sq(14-lam)+sq(d.t+to);
        I F=root(F0+F1*q);
        I alpha=I(341)/1000,p=I(89)/1000,L=sq(alpha)*k/p;
        I a=sq(Y)*(Y-1)/L;
        I derivative=L/(3*sq(Y)-2*Y);
        I inv=(Y+derivative*(q-a))/(alpha*k);
        I G=lam*sq(mu)-sq(J+mu*F)/56-target*inv;
        I Gp=-(J+mu*F)*mu*F1/(56*F)-target*derivative/(alpha*k);
        auto potential=[&](I j,I u,I U){
            I m0=(j-24*r*d.z*U).l>=0?rc:r+dc;
            return j*rc-u*d.P-d.x*root(sq(j*r)+sq(u*p2))
                -d.z*r*root(sq(j)+sq(u*24*m0))-d.R*root(sq(j*b.C)+sq(u*b.A));
        };
        i64 gap=unit;
        for(int flag=0;flag<=int(ext);flag++){
            I y=proposal(flag?y1:y0),h=root(y);
            I H=G+Gp*(y-q)+4*y+4*sq(y)/3+4*sq(y)*y/5;
            I Hp=Gp+4+8*y/3+12*sq(y)/5;
            if(!flag){
                I m0=(J-48*r*d.z).l>=0?rc:r+dc;
                H=H+potential(J,2*h,2);
                Hp=Hp-d.P/h-2*d.x*sq(p2)/root(sq(J*r)+4*y*sq(p2))
                    -2*d.R*sq(b.A)/root(sq(J*b.C)+4*y*sq(b.A))
                    -2*d.z*r*sq(24*m0)/root(sq(J)+4*y*sq(24*m0));
            }else{
                I D=lower(pos(I(72)/10-7*d.mu-48*sq(d.mu)));
                I pj=pos(D*d.mu-potential(D,1,1));
                H=H+J*d.ml-2*h*pj;
                Hp=Hp-pj/h;
            }
            gap=min({gap,(H-y*Hp).l,(H+(1-y)*Hp).l});
            if(gap<=0)return false;
        }
        margin=min(margin,gap);
        return true;
    }
    // The floating arithmetic here only proposes six numbers. It can never
    // accept a box, even for tiny residuals. See verify() for all decisions.
    bool propose(const Region &d,bool ext){
        double x=d.x.mid(),z=d.z.mid(),R=d.R.mid(),P=d.P.mid(),t=d.t.mid();
        double radius=r.mid(),C=b.C.mid(),A=b.A.mid(),p2=b.p2.mid()+(n==7?1.25*x:0.);
        double k=(n+ext)*(10.-n-ext)/10,mu0=d.ml.mid();
        auto s=[](double x){return x*x;};
        double v=ext?sqrt(max(0.,s(d.v.mid())-s(mu0))):d.v.mid();
        double vl=ext?sqrt(max(0.,s(d.vl.mid())-s(d.mu.mid()))):d.vl.mid();
        double mu=ext?v:d.mu.mid();
        double rc=d.c.mid()*radius,dc=radius*x+C*R;
        double m=rc-dc-radius*z;
        double D=max(0.,7.2-7*d.mu.mid()-48*s(d.mu.mid()));
        auto pot=[&](double j,double u,double U){
            double a=j>=24*radius*z*U?rc:radius+dc;
            return j*rc-u*P-x*sqrt(s(j*radius)+s(u*p2))
                -z*radius*sqrt(s(j)+s(u*24*a))-R*sqrt(s(j*C)+s(u*A));
        };
        double pj=ext?max(0.,D*d.mu.mid()-pot(D,1,1)):0;
        if(ext)m=min(m,mu0);
        for(int to:{22,20,23,19}){
            double lam=s(to*v)/8;
            if(14-lam+to-t<0)continue;
            double target=max(0.,24-d.tl.mid()-(14-lam+to-t)*s(vl));
            double F0=s(14+lam)+s(t-to),F1=s(14-lam)+s(t+to);
            double J0=max(.05,28*m-mu*sqrt(F0+F1*.06));
            for(double step:{0.,1.,-1.,2.}){
                double J=max(.05,J0+step);
                double a=J>=48*radius*z?rc:radius+dc;
                auto local=[&](double y,bool flag){
                    double h=sqrt(y);
                    double val=flag?J*mu0-2*h*pj:pot(J,2*h,2);
                    double g=flag?-pj/h:-P/h-x*2*s(p2)/sqrt(s(J*radius)+4*y*s(p2))
                        -R*2*s(A)/sqrt(s(J*C)+4*y*s(A))
                        -z*radius*2*s(24*a)/sqrt(s(J)+4*y*s(24*a));
                    return pair<double,double>{val+4*y+4./3*y*y+4./5*y*y*y,
                                               g+4+8./3*y+12./5*y*y};
                };
                double low=0,high=1;
                for(int rep=0;rep<14;rep++){
                    double q=(low+high)/2,L=s(.341)*k/.089;
                    double Y=1+L*q;
                    for(int i=0;i<6;i++)Y-=(Y*Y*(Y-1)-L*q)/(3*Y*Y-2*Y);
                    double inv=Y/(.341*k),slope=.341/.089/(3*Y*Y-2*Y);
                    double F=sqrt(F0+F1*q);
                    double G=lam*s(mu)-s(J+mu*F)/56-target*inv;
                    double Gp=-(J+mu*F)*mu*F1/(56*F)-target*slope;
                    auto [val,deriv]=local(q,false);
                    if(ext){
                        auto old=local(q,true);
                        if(old.first<val){val=old.first;deriv=old.second;}
                    }
                    if(G+val<0)break;
                    if(Gp+deriv>0)high=q;else low=q;
                    if(rep<3)continue;
                    if(!ext){
                        if(G+val+min(-q*(Gp+deriv),(1-q)*(Gp+deriv))>1e-6
                           &&verify(d,false,to,J,q,Y,q,q))return true;
                    }else if(rep>=4){
                        double trial[2]={0,0};
                        for(int flag=0;flag<2;flag++){
                            double left=0,right=1;
                            for(int i=0;i<16;i++){
                                double y=(left+right)/2;
                                auto [f,fp]=local(y,flag);
                                double value=G+Gp*(y-q)+f;
                                double gradient=Gp+fp;
                                if(value+min(-y*gradient,(1-y)*gradient)>1e-6){
                                    trial[flag]=y;
                                    break;
                                }
                                if(value<0)break;
                                if(gradient>0)right=y;else left=y;
                            }
                            if(!trial[flag])break;
                        }
                        if(trial[0]&&trial[1]&&verify(d,true,to,J,q,Y,trial[0],trial[1]))
                            return true;
                    }
                }
            }
        }
        return false;
    }
    void visit(Box B,int depth){
        ++calls;
        auto &l=B.l,&h=B.h;
        // v, x, z, R, mu. z denotes the modulus of the constant Fourier
        // coefficient, not the complex eigenfunction used in the proof.
        int N=10-n;
        h[2]=min(h[2],(point(h[0])*root(I(N)/n)).h);
        l[0]=max(l[0],(point(l[2])*root(I(n)/N)).l);
        if(l[2]>h[2]||l[0]>h[0])return;
        I v=point(h[0]),x=point(h[1]),z=point(h[2]),R=point(h[3]);
        I optimum=v*r;
        I zc(clamp(optimum.l,l[2],h[2]),clamp(optimum.h,l[2],h[2]));
        I mumax=root(n)*zc/N+root(1-I(1)/N)*root(pos(sq(v)-n*sq(zc)/N));
        h[4]=min({h[4],h[0],mumax.h});
        l[4]=max(l[4],(point(l[0])/root(N)).l);
        l[0]=max(l[0],l[4]);
        for(int a=0;a<5;a++)if(l[a]>h[a])return;
        I v0=point(l[0]),x0=point(l[1]),z0=point(l[2]),R0=point(l[3]);
        I d2=sq(v0)+sq(z0);
        I T=lower(b.T+b.d*(d2+b.w*sq(x0)+sq(R0))+5*sq(d2));
        if(T.l>=24*unit)return;
        I c=lower(root(pos(1-sq(v)-sq(x)-sq(z)-sq(R)/b.wr)));
        bool ok=c.l*10>9*unit,useMu=false;
        int added=0;
        i64 oldMargin=margin;
        if(ok)for(int i=0;i<6;i++){
            I tt=upper(T+(24-T)*(i+1)/6),tl=lower(T+(24-T)*i/6);
            I P=tau*((tt-b.T)*b.s+b.mv*d2+b.m2*sq(b.m2.l>=0?x:x0))
                +b.q*sq(b.q.l>=0?R:R0)+b.j*R*x-(n==7?I(21)*sq(x0)/10:I(0));
            Region d={c,x,z,R,upper(pos(P)),point(h[4]),point(l[4]),v,v0,tt,tl};
            if(!propose(d,false)){
                if(l[4]>unit/20&&propose(d,true)){added++;continue;}
                useMu=true;
                ok=false;
                break;
            }
        }
        if(ok){leaves++;extended+=added;return;}
        margin=oldMargin;
        if(depth>120)throw runtime_error("insufficient cover for n="+to_string(n));
        int j=-1;i64 a=-1;
        int factors[]={2,2,2,2,useMu?3:0};
        for(int i=0;i<5;i++)if(factors[i]*(h[i]-l[i])>a){
            j=i;
            a=factors[i]*(h[i]-l[i]);
        }
        if(j<0||h[j]-l[j]<2)throw runtime_error("cannot split");
        Box left=B,right=B;
        left.h[j]=right.l[j]=(l[j]+h[j])/2;
        visit(left,depth+1);
        visit(right,depth+1);
    }
    void run(){
        auto ub=[](int x){return (I(x)/1000).h;};
        // The analytical estimates in constants.py use 305/1000 for mu.
        // The initial dyadic endpoint may round up, but the real mu still
        // obeys 305/1000 and its charged D can only decrease under rounding.
        visit({{0,0,0,0,0},{ub(305),ub(430),ub(250),ub(330),ub(305)}},0);
        if(leaves==0)throw runtime_error("empty domain");
        cout<<"n "<<n<<" visits "<<calls<<" accepted "<<leaves
            <<" extended subintervals "<<extended<<" margin units "<<margin<<endl;
    }
};
int main(){
    ifstream in("table.txt");
    for(int k=5;k<=8;k++)Cover(k,in).run();
    cout<<"PASS both cuts, unit denominator "<<unit<<endl;
}
