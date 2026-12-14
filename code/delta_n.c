// delta_n P Q N : for n=1..N prints sum over primes p<=2N+1, p !| Q, of (v_p(U_2n)-1)_+ log p
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
typedef unsigned __int128 u128; typedef uint64_t u64; typedef int64_t i64;
int main(int c,char**v){ i64 P=atoll(v[1]),Q=atoll(v[2]); int N=atoi(v[3]),PM=2*N+1;
 char*s=calloc(PM+1,1); for(int i=2;i*i<=PM;i++)if(!s[i])for(int j=i*i;j<=PM;j+=i)s[j]=1;
 double*arr=calloc(N+1,sizeof(double));
 for(int p=2;p<=PM;p++){ if(s[p])continue; if(Q%p==0)continue;
   u64 M=1; int k=0; while((u128)M*p < ((u64)1<<60)){M*=p;k++;}
   u64 a=0,b=1, Pm=(u64)((P%(i64)M+(i64)M)%(i64)M), Qm=(u64)((Q%(i64)M+(i64)M)%(i64)M); double lp=log(p);
   for(int m=2;m<=2*N;m++){ u64 nb=(u64)(((u128)Pm*b + (u128)(M-Qm)*a)%M); a=b;b=nb;
     if(m%2==0 && b%p==0){ u64 x=b; int vv=0; if(x==0) vv=k; else while(x%p==0){x/=p;vv++;} if(vv>1) arr[m/2]+=(vv-1)*lp; } } }
 for(int n=1;n<=N;n++) printf("%.12f\n",arr[n]); return 0;}
