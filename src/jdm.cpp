// Print all attainable joint degree vectors, or their counts. No objective function.
#include <algorithm>
#include <iostream>
#include <string>
using namespace std;
int clique(int x){return x*(x-1)/2;}
int main(int argc,char**argv){
 if(argc<3) return 2;
 int n=stoi(argv[1]),k=stoi(argv[2]);
 if(n<3||n>10000||k<0||k>n+1) return 2;
 long long count=0;
 ios::sync_with_stdio(false);
 for(int z=0; z<=n; ++z) for(int y=0;y+z<=n;++y){
  int l=y+2*z+2-2*k, x=n-l-y-z;
  if(l<0||x<0||x+y+z==0)continue;
  int M=x+y+z+k-1;
  for(int a=0;a<=min({x,clique(x),M});++a)
  for(int d=0;d<=min({3*y/2,clique(y),M-a});++d)
  for(int f=0;f<=min({2*z,clique(z),M-a-d});++f){
   int u=2*x-2*a,v=3*y-2*d,w=4*z-2*f,t=M-a-d-f;
   if(2*t>u+v+w) continue;
   int A=max(0,a-x+1)*(x>0),B=max(0,d-y+1)*(y>0),C=max(0,f-z+1)*(z>0);
   if(A+B+C>k)continue;
   for(int b=max(0,t-w);b<=min({u,v,t,x*y});++b){
    if(x&&y&&a+b+d-x-y+1+C>k)continue;
    for(int c=max({0,t-b-y*z,t-v});c<=min({u-b,w,t-b,x*z});++c){
      int e=t-b-c;
      if(x&&z&&a+c+f-x-z+1+B>k)continue;
      if(y&&z&&d+e+f-y-z+1+A>k)continue;
      int p=u-b-c,q=v-b-e,r=w-c-e;
      if(p>x*l||q>y*l||r>z*l) continue;
      ++count;
      if(argc==3) cout<<p<<' '<<q<<' '<<r<<' '<<a<<' '<<b<<' '<<c<<' '<<d<<' '<<e<<' '<<f<<'\n';
    }
   }
  }
 }
 if(argc>3) cout<<count<<'\n';
}
