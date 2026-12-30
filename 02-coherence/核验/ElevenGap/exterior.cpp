// Adapted from ../TenState/cover.cpp for the n=7 negative-target branch.
// g++ -std=c++17 -O3 -Wall -Wextra -ftrapv -save-temps=obj exterior.cpp -o exterior.exe
#include "../TenState/interval.hpp"
#include <iostream>
#include <fstream>
#include <array>
#include <string>
using namespace std;
const I cap=I(33570)/1000;
const I rho=I(129)/100;
struct Row {
    I T=I(32384)/1000,d=I(13375)/1000,wr=I(833)/1000,C=I(574)/1000,
      A=I(285)/100,mv=I(-10160)/1000,q=I(9)/10,s=I(782)/1000;
};
struct Region {
    I c,z,R,P,mu,ml,v,vl,t,tl;
};
struct Box {array<i64,4> l,h;};
struct Cover {
    int n; Row b; I r,tau;
    i64 calls=0,leaves=0,extended=0;
    i64 margin=unit;
    Cover(int k):n(k),r(I(1)/root(n)),tau(I(n-1)/(2*n)){}
    // q tangent for the common Cauchy term and the square-root upper bound for reciprocal cut rate,
    // y0, y1 tangents for the projected ring endpoints and extra endpoint.
    bool verify(const Region &d,bool ext,int to,double Jg,double qg,
                double y0,double y1){
        I J=proposal(Jg),q=proposal(qg);
        I rc=r*d.c, dc=b.C*d.R;
        I v=ext?upper(root(pos(sq(d.v)-sq(d.ml)))):d.v;
        I vl=ext?lower(root(pos(sq(d.vl)-sq(d.mu)))):d.vl;
        I mu=ext?point(min(v.h,d.mu.h)):d.mu;
        I k=I(n+int(ext))*(11-n-int(ext))/11;
        I lam=sq(to*v)/8,credit=25-lam+(to-d.t)*rho;
        if(credit.l<0 || to<19 || to>32 || (25-lam).l<=0 || (sq(v)*(sq(cap)+625)-200).h>=0)return false;
        I target=pos(11*sq(rho)+25-rho*d.tl-credit*sq(vl));
        I F1=sq(25-lam)+sq(d.t+to);
        I F=root(sq(25+lam)+sq(d.t-to)+F1*q);
        I den=8+I(80)/37-I(3413)/1000;
        if(J.l<=0||q.l<=0||q.h>=unit)return false;
        I inv=(24/k+32*root(q)/root(3*k))/den;
        I slope=16/(root(3*k*q)*den);
        I G=lam*sq(mu)-sq(J+mu*F)/100-target*inv;
        I Gp=-(J+mu*F)*mu*F1/(100*F)-target*slope;
        auto potential=[&](I j,I u,I U){
            I m0=(j-cap*r*d.z*U).l>=0?rc:r+dc;
            return j*rc-u*d.P
                -d.z*r*root(sq(j)+sq(u*cap*m0))-d.R*root(sq(j*b.C)+sq(u*b.A));
        };
        i64 gap=unit;
        for(int flag=0;flag<=int(ext);flag++){
            I y=proposal(flag?y1:y0),h=root(y);
            if(y.l<=0||y.h>=unit)return false;
            I H=G+Gp*(y-q)+4*y+4*sq(y)/3+4*sq(y)*y/5;
            I Hp=Gp+4+8*y/3+12*sq(y)/5;
            if(!flag){
                I m0=(J-2*cap*r*d.z).l>=0?rc:r+dc;
                H=H+potential(J,2*h,2);
                Hp=Hp-d.P/h
                    -2*d.R*sq(b.A)/root(sq(J*b.C)+4*y*sq(b.A))
                    -2*d.z*r*sq(cap*m0)/root(sq(J)+4*y*sq(cap*m0));
            }else{
                I D=lower(pos(10-cap*d.mu));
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
    // The floating arithmetic here only proposes candidate parameters. It can never
    // accept a box, even for tiny residuals. See verify() for all decisions.
    bool propose(const Region &d,bool ext){
        double z=d.z.mid(),R=d.R.mid(),P=d.P.mid(),t=d.t.mid();
        double radius=r.mid(),C=b.C.mid(),A=b.A.mid();
        double k=(n+ext)*(11.-n-ext)/11,mu0=d.ml.mid();
        auto s=[](double x){return x*x;};
        double v=ext?sqrt(max(0.,s(d.v.mid())-s(mu0))):d.v.mid();
        double vl=ext?sqrt(max(0.,s(d.vl.mid())-s(d.mu.mid()))):d.vl.mid();
        double mu=ext?min(v,d.mu.mid()):d.mu.mid();
        double rc=d.c.mid()*radius,dc=C*R;
        double m=rc-dc-radius*z;
        double D=max(0.,10-33.57*d.mu.mid());
        auto pot=[&](double j,double u,double U){
            double a=j>=33.57*radius*z*U?rc:radius+dc;
            return j*rc-u*P
                -z*radius*sqrt(s(j)+s(u*33.57*a))-R*sqrt(s(j*C)+s(u*A));
        };
        double pj=ext?max(0.,D*d.mu.mid()-pot(D,1,1)):0;
        if(ext)m=min(m,mu0);
        for(int to:{26,31,23,28,20,32,25}){
            double lam=s(to*v)/8;
            if(25-lam+1.29*(to-t)<0)continue;
            double target=max(0.,11*s(1.29)+25-1.29*d.tl.mid()-(25-lam+1.29*(to-t))*s(vl));
            double F0=s(25+lam)+s(t-to),F1=s(25-lam)+s(t+to);
            double J0=max(.05,50*m-mu*sqrt(F0+F1*.06));
            for(double step:{0.,1.,-1.,2.}){
                double J=max(.05,J0+step);
                double a=J>=67.14*radius*z?rc:radius+dc;
                auto local=[&](double y,bool flag){
                    double h=sqrt(y);
                    double val=flag?J*mu0-2*h*pj:pot(J,2*h,2);
                    double g=flag?-pj/h:-P/h
                        -R*2*s(A)/sqrt(s(J*C)+4*y*s(A))
                        -z*radius*2*s(33.57*a)/sqrt(s(J)+4*y*s(33.57*a));
                    return pair<double,double>{val+4*y+4./3*y*y+4./5*y*y*y,
                                               g+4+8./3*y+12./5*y*y};
                };
                double low=0,high=1;
                for(int rep=0;rep<14;rep++){
                    double q=(low+high)/2,den=8+80./37-3.413;
                    double inv=(24/k+32*sqrt(q)/sqrt(3*k))/den;
                    double slope=16/(sqrt(3*k*q)*den);
                    double F=sqrt(F0+F1*q);
                    double G=lam*s(mu)-s(J+mu*F)/100-target*inv;
                    double Gp=-(J+mu*F)*mu*F1/(100*F)-target*slope;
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
                           &&verify(d,false,to,J,q,q,q))return true;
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
                        if(trial[0]&&trial[1]&&verify(d,true,to,J,q,trial[0],trial[1]))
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
        // v, z, R, mu. z denotes the modulus of the constant Fourier
        // coefficient, not the complex eigenfunction used in the proof.
        int N=11-n;
        h[1]=min(h[1],(point(h[0])*root(I(N)/n)).h);
        l[0]=max(l[0],(point(l[1])*root(I(n)/N)).l);
        if(l[1]>h[1]||l[0]>h[0])return;
        I v=point(h[0]),z=point(h[1]),R=point(h[2]);
        I optimum=v*r;
        I zc(clamp(optimum.l,l[1],h[1]),clamp(optimum.h,l[1],h[1]));
        I mumax=root(n)*zc/N+root(1-I(1)/N)*root(pos(sq(v)-n*sq(zc)/N));
        h[3]=min({h[3],h[0],mumax.h});
        l[3]=max(l[3],(point(l[0])/root(N)).l);
        l[0]=max(l[0],l[3]);
        for(int a=0;a<4;a++)if(l[a]>h[a])return;
        I v0=point(l[0]),z0=point(l[1]),R0=point(l[2]);
        I d2=sq(v0)+sq(z0);
        I T=lower(b.T+b.d*(d2+sq(R0))+5*sq(d2));
        T=point(max(T.l,((11*sq(rho)+25-(25-sq(cap*v0)/8)*sq(v))/rho).l));
        if(T.l>=cap.h)return;
        I c=lower(root(pos(1-sq(v)-sq(z)-sq(R)/b.wr)));
        bool ok=c.l*1000>=945*unit,useMu=false;
        int added=0;
        i64 oldMargin=margin;
        if(ok)for(int i=0;i<6;i++){
            I tt=upper(T+(cap-T)*(i+1)/6),tl=lower(T+(cap-T)*i/6);
            I P=tau*((tt-b.T)*b.s+b.mv*d2)+b.q*sq(R);
            Region d={c,z,R,upper(pos(P)),point(h[3]),point(l[3]),v,v0,tt,tl};
            if(!propose(d,false)){
                if(l[3]>unit/20&&propose(d,true)){added++;continue;}
                useMu=true;
                ok=false;
                break;
            }
        }
        if(ok){leaves++;extended+=added;return;}
        margin=oldMargin;
        if(depth>100){cerr<<"failure: "<<v.mid()<<" "<<z.mid()<<" "<<R.mid()<<" "<<point(h[3]).mid()<<" "<<T.mid()<<endl; throw runtime_error("incomplete");}
        int j=-1;i64 a=-1;
        int factors[]={2,2,2,useMu?3:0};
        for(int i=0;i<4;i++)if(factors[i]*(h[i]-l[i])>a){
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
        visit({{unit/7,0,0,0},{ub(300),ub(230),ub(300),ub(300)}},0);
        if(leaves==0)throw runtime_error("empty domain");
        cout<<"n "<<n<<" visits "<<calls<<" accepted "<<leaves
            <<" extended subintervals "<<extended<<" margin units "<<margin<<endl;
    }
};
int main(){Cover(7).run();cout<<"PASS exterior branch"<<endl;}

