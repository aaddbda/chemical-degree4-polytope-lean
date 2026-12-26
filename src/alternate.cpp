// Independent superset scan: fix the leaves and diagonal, then solve the three
// off-diagonal equations. Test every possible allocation of the surplus edges
// to disjoint induced graphs through subset partitions.
#include <iostream>
#include <algorithm>
#include <array>
#include <set>
#include <cassert>
using namespace std;
using Vec=array<int,9>;
int main(int argc,char**argv){
 if(argc!=3)return 2;
 int n=stoi(argv[1]),k=stoi(argv[2]);
 set<Vec> V;Vec tmp;
 while(cin>>tmp[0]){
    for(int j=1;j<9;j++){cin>>tmp[j];assert(cin.good());}
    assert(V.insert(tmp).second);
 }
 int total=0;
 for(int L=0;L<n;L++)for(int X=0;X<=n-L;X++){
   int Z=X+2*L+2*k-2-n,Y=n-L-X-Z;
   if(Y<0||Z<0)continue;
   int D[3]={X,Y,Z},mask=(X>0)+2*(Y>0)+4*(Z>0);
   for(int p=0;p<=min(L,2*X);p++)
   for(int q=0;q<=min(L-p,3*Y);q++){
    int r=L-p-q,A=2*X-p,B=3*Y-q,C=4*Z-r;
    if(C<0)continue;
    for(int a=0;a<=min(A/2,X*(X-1)/2);a++)
    for(int d=0;d<=min(B/2,Y*(Y-1)/2);d++)
    for(int f=0;f<=min(C/2,Z*(Z-1)/2);f++){
      int t=(A+B+C)/2-a-d-f,b=t-C+2*f,c=t-B+2*d,e=t-A+2*a;
      if(b<0||c<0||e<0||b>X*Y||c>X*Z||e>Y*Z)continue;
      int M[3][3]={{a,b,c},{0,d,e},{0,0,f}},best[8]={};
      for(int S=1;S<=mask;S++)if((S&mask)==S)
       for(int U=S;U;U=(U-1)&S){
          int cost=1;
          for(int i=0;i<3;i++)if(U>>i&1){
            cost-=D[i];for(int j=i;j<3;j++)if(U>>j&1)cost+=M[i][j];
          }
          best[S]=max(best[S],max(cost,0)+best[S^U]);
       }
      if(best[mask]>k)continue;
      assert(V.erase({p,q,r,a,b,c,d,e,f})==1);
      ++total;
    }
   }
 }
 assert(V.empty());
 cout<<k<<' '<<n<<' '<<total<<'\n';
}
