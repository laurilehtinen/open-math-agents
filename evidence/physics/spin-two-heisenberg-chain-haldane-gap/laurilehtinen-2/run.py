# Spin-2 chain. Adapted from green87945 PR #374089 (Apache-2.0).
# Credits: chelindos-eng #366097, SamPetkov #329863, treybeathard-jpg #300430,
# rongou #296578, yuand17 #281744/#272952, Lu (arXiv:2611.11049). See README.
import os
for k in('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS','BLIS_NUM_THREADS'):
  os.environ[k]='1'
if not __debug__:
  raise RuntimeError('enable assertions')
import sys
import math
import gc
import json
from math import comb,perm,isqrt
from functools import cache
from fractions import Fraction as F
import numpy as np
assert sys.float_info.radix==2 and sys.float_info.mant_dig==53
assert np.finfo(np.float64).eps==2.**(-52)and sys.float_info.rounds==1
np.seterr(over='raise',invalid='raise',divide='raise')

def tri(i,j,k):
  return abs(i-j)<=k<=i+j

@cache
def form(i,k):
  t=2+k-i
  assert tri(i,k,2)
  c={(a,b):sum(((-1)**v*comb(t,v)*perm(a,t-v)*perm(4-a,v)*perm(b,v)*perm(2*k-b,t-v)for v in range(t+1)))for a in range(5)for b in range(2*k+1)}
  d=sum((comb(4,a)*comb(2*k,b)*v*v for(a,b),v in c.items()if a+b==t))
  return(c,d)

@cache
def hs(i,j,s):
  return sum((F(comb(i+j-s,j+q)**2,comb(2*i,i+q+s)*comb(2*j,j+q))for q in range(-j,i-s+1)))

@cache
def coeff(s,i,j,k,l):
  a,u=form(i,k)
  b,v=form(j,l)
  c=0
  for m in range(5):
    q=2-j-m
    if-l<=q<=k-s:
      c+=comb(4,m)*comb(k+l-s,l+q)*a[m,k+q+s]*b[m,l+q]
  r=hs(i,j,s)/hs(k,l,s)/(u*v*(2*i+1)*(2*j+1))
  return c*abs(c)*r

def root(r,p=90):
  if r<0:
    return-root(-r,p)
  return isqrt((r.numerator<<2*p)//r.denominator)

@cache
def ang(s,i,j,k,l):
  x=coeff(s,i,j,k,l)
  assert x==0 or F(1,10**18)<=abs(x)<=1
  return root(x)*2.**(-90)

def dot(x,y):
  return np.einsum('ij,ij->j',x,y)

class Tensor:

  def __init__(self,d,b,bits):
    self.d=d
    self.z=b
    self.bits=bits
    self.b={p:a*2.**(-bits)for p,a in b.items()}
    self.g={}
    for i,n in d.items():
      t=sum((a.astype(object)@a.T.astype(object)for(j,k),a in b.items()if j==i))
      self.g[i]=np.array([1+sum((abs(x)for x in r))*2**38//(2*i+1<<2*bits)for r in t])*2.**(-38)
    assert max((max(v)for v in self.g.values()))<2
    assert all((abs(x).max()<=2**(bits+3)and np.array_equal(x.T,(-1)**(i+j)*b[j,i])for(i,j),x in b.items()))
    assert bits==19 and all((abs(x).max()<=2**20 for x in b.values()))
    assert len(d)<=12 and max(d.values())<=107
    self.mu={}
    for key,x in self.b.items():
      h=x@x.T
      u=float(np.linalg.eigvalsh(h)[-1]+2e-5)
      G=u*np.eye(len(h))-h
      l=np.linalg.cholesky(G)
      assert 0<u<32 and np.linalg.norm(l)<50 and(np.linalg.norm(G-l@l.T)<1e-7)
      self.mu[key]=u+1e-6
      assert F(self.mu[key])>=F(u)+F(9,10**7)
    self.maps={}

  def get(self,s,e):
    if(s,e)not in self.maps:
      self.maps[s,e]=Channel(self,s,e)
    return self.maps[s,e]

class Channel:

  def __init__(self,t,s,e):
    d=t.d
    self.s,self.e,self.t=(s,e,t)
    self.loc={}
    g=[]
    a=0
    for i in d:
      for j in range(i,len(d)):
        if not tri(i,j,s):
          continue
        u,v=np.indices((d[i],d[j])).reshape(2,-1)
        if i==j:
          f=u<=v if e==(-1)**s else u<v
          u,v=(u[f],v[f])
        if not len(u):
          continue
        off=(u!=v)|(i!=j)
        self.loc[i,j]=(slice(a,a+len(u)),u,v,off)
        a+=len(u)
        g.extend(t.g[i][u]*t.g[j][v])
    self.n=a
    self.D=np.sqrt(g)+1e-12
    keys=set(self.loc)|{(j,i)for i,j in self.loc}
    self.keys=sorted(keys)
    self.beta=math.sqrt(sum((ang(s,i,j,k,l)**2*t.mu[i,k]*t.mu[j,l]for i,j in keys for k,l in keys if(i,k)in t.b and(j,l)in t.b)))+1e-5
    exact_sum=sum((abs(coeff(s,i,j,k,l))*F(t.mu[i,k])*F(t.mu[j,l])for i,j in keys for k,l in keys if(i,k)in t.b and(j,l)in t.b))
    assert 0<self.beta<4 and F(self.beta)**2>=exact_sum and(self.n<=65536)

  def unpack(self,X):
    r=X.shape[1]
    d=self.t.d
    L={p:np.empty((r,d[p[0]],d[p[1]]))for p in self.keys}
    for(i,j),(sl,u,v,f)in self.loc.items():
      if i==j:
        L[i,j].fill(0)
      a=X[sl]/np.where(f[:,None],math.sqrt(2.),1.)
      L[i,j][:,u,v]=a.T
      L[j,i][:,v,u]=self.e*(-1)**(i+j-self.s)*a.T
    return L

  def mat(self,X,fine=False):

    def split(a,z):
      if not fine:
        return a@z
      h=np.ldexp(np.ones((len(z),1,1)),25-np.frexp(np.max(np.abs(z),axis=(1,2)))[1][:,None,None])
      assert np.isfinite(h).all()
      y=np.rint(h*z)/h
      return a@y+a@(z-y)
    L=self.unpack(X)
    b=self.t.b
    F={}
    ans=np.empty_like(X)
    r=X.shape[1]
    d=self.t.d
    for(i,j),(sl,u,v,o)in self.loc.items():
      R=np.zeros((r,d[i],d[j]))
      for k in d:
        if(i,k)not in b:
          continue
        Y=0
        for l in d:
          if(k,l)in L and(j,l)in b:
            key=(k,l,j)
            if key not in F:
              F[key]=split(b[j,l],L[k,l].swapaxes(-2,-1)).swapaxes(-2,-1)
            p=ang(self.s,i,j,k,l)
            if p:
              Y=Y+p*F[key]
        if type(Y)!=int:
          R+=split(b[i,k],Y)
      ans[sl]=R[:,u,v].T*np.where(o[:,None],math.sqrt(2.),1.)
    return ans

  def panel(self,indices):
    sel={}
    for key,(sl,u,v,f)in self.loc.items():
      a=np.searchsorted(indices,[sl.start,sl.stop])
      if a[0]==a[1]:
        continue
      ix=indices[a[0]:a[1]]-sl.start
      sel[key]=(slice(*a),u[ix,None],v[ix,None],np.where(f[ix,None],math.sqrt(2.),1.))
    b=self.t.b
    T=np.zeros((len(indices),self.n))
    for(i,j),(rows,u,v,w)in sel.items():
      for(k,l),(sl,p,q,f)in self.loc.items():
        z=T[rows,sl]
        if(i,k)in b and(j,l)in b:
          z[:]=ang(self.s,i,j,k,l)*b[i,k][u,p]*b[j,l][v,q]
        if(i,l)in b and(j,k)in b:
          z+=self.e*(-1)**(k+l-self.s)*ang(self.s,i,j,l,k)*b[i,l][u,q]*b[j,k][v,p]*f
        z*=w/np.where(f,math.sqrt(2.),1.)
    return T

def ten():

  def orbit(x):
    r=x
    a=np.minimum(r,5**10-1-r)
    y=np.zeros_like(x)
    for _ in range(10):
      y=y*5+r%5
      r=r//5+5**9*(r%5)
      a=np.minimum(a,np.minimum(r,5**10-1-r))
    for _ in range(10):
      a=np.minimum(a,np.minimum(y,5**10-1-y))
      y=y//5+5**9*(y%5)
    return a
  x=np.arange(3125,dtype=np.int64)
  w=sum((x//5**j%5 for j in range(5)))
  u=np.concatenate([(x[w==i,None]*3125+x[w==20-i]).ravel()for i in range(21)])
  r=np.sort(u[u==orbit(u)])
  n=len(r)
  assert len(u)==856945 and n==22159
  cols=np.empty((n,21),np.int64)
  a=np.zeros_like(cols)
  cols[:,0]=np.arange(n)
  a[:,0]=80
  for j in range(10):
    h,k=(5**j,5**((j+1)%10))
    x,y=(r//h%5,r//k%5)
    a[:,0]-=2*(x-2)*(y-2)
    for i,t,f in[(2*j+1,1,(4-x)*y),(2*j+2,-1,x*(4-y))]:
      a[:,i]=f
      v=orbit(r+t*(h-k)*(f>0))
      cols[:,i]=np.searchsorted(r,v)
      assert np.array_equal(r[cols[:,i]],v)
  assert a.min()>=0 and max(a.sum(1))<=480
  B=2**44
  h=np.full(n,2**27,np.int64)
  l=np.zeros_like(h)
  for step in range(1,501):
    assert 0<=h.min()and h.max()<B and(0<=l.min())and(l.max()<B)
    a1=np.einsum('ij,ij->i',a,h[cols])
    a2=np.einsum('ij,ij->i',a,l[cols])
    if step%10==0 and np.all((h!=0)|(l!=0)):
      if np.all(1759*h-10*a1+(1759*l-10*a2)//B>=0):
        return F(-959,20)
    z=(a1%176*B+a2)//176
    h=a1//176+z//B
    l=z%B
  raise ArithmeticError('positive comparison failed')

def ritz(c,tol=.83,limit=184):
  n=c.n
  h=min(limit,n)
  X=np.empty((h+1,n))
  H=np.zeros((h,h))
  X[0]=np.random.default_rng(7654).standard_normal(n)
  X[0]/=np.linalg.norm(X[0])
  for k in range(h):
    y=c.mat(X[k,:,None]).ravel()
    if k:
      y-=H[k,k-1]*X[k-1]
    H[k,k]=X[k]@y
    y-=H[k,k]*X[k]
    V=X[:k+1]
    for _ in range(2):
      y-=V@y@V
    g=np.linalg.norm(y)
    if(k+1)%8==0 and k>=23 or k==h-1 or g==0:
      v,Z=np.linalg.eigh(H[:k+1,:k+1])
      r=np.abs(Z[-1])*g
      if k==h-1 or g==0 or max(r[np.abs(v)>tol],default=0)<1e-14:
        I=np.flatnonzero((r<1e-9)&(abs(v)>tol-.035))
        if k==h-1:
          assert max(r[np.abs(v)>tol],default=0)<1e-10
        j=I[np.argsort(-abs(v[I]))]
        return(v[j],V.T@Z[:,j],k+1)
    H[k,k+1]=H[k+1,k]=g
    X[k+1]=y/g

def fn(x):
  return float(np.linalg.norm(x))*1.000001+1e-100

class Ball:

  def __init__(self,x,e=0.):
    self.x=x
    self.e=float(e)*1.000001+1e-100
    self.n=fn(x)
    assert x.dtype==np.float64 and x.size<=2**27 and(max(x.shape)<=65536)
    assert self.n<1000000. and self.e<10

  @property
  def T(self):
    return Ball(self.x.T,self.e)

  def __neg__(self):
    return Ball(-self.x,self.e)

  def __add__(self,y):
    assert self.x.shape==y.x.shape
    return Ball(self.x+y.x,self.e+y.e+2e-16*(self.n+y.n))

  def __sub__(self,y):
    return self+-y

  def __matmul__(self,y):
    k=self.x.shape[1]
    return Ball(self.x@y.x,self.e*(y.n+y.e)+self.n*(y.e+3e-16*k*y.n))

  def times(self,v):
    return Ball(self.x*v[:,None],(max(abs(v))+1e-5)*self.e+2e-13*self.n)

def positive(M,r):
  if r:
    w,U=np.linalg.eigh(M.x)
    assert w[0]>-5
    U=Ball(3*U[:,:r])
    M=M+U@U.T
  margin=max(4*M.e,1e-5)
  N=M-Ball(margin*np.eye(len(M.x)))
  U=Ball(np.linalg.cholesky(N.x))
  E=N-U@U.T
  assert E.n+E.e<margin,(r,margin,E.n,E.e)
  return margin

def count(c,X,v,q,p):
  if max(c.D,default=0)<q:
    return 0
  lo=np.flatnonzero(c.D>p)
  hi=np.flatnonzero(c.D<=p)
  m=len(lo)
  Y=c.panel(lo)
  A=Ball(Y[:,lo],2e-14*m)
  I=Ball(q*np.eye(m))
  if len(hi):
    B=Ball(np.take(Y,hi,axis=1),2e-14*math.sqrt(Y.size))
    del Y
    d=q-c.D[hi]
    assert min(d)>.081
    Z=Ball(B.x/np.sqrt(d),4*B.e+1e-13*B.n)
    I=I-Z@Z.T
    del Z
  for sign in[1,-1]:
    r=int(sum(sign*v>q))
    M=I-A if sign==1 else I+A
    if len(hi):
      a,U=np.linalg.eigh(M.x)
      if len(a)>r and a[r]<.0002:
        R=sign*(B.x.T@U[:,a<.009])

        def hop(z):
          full=np.zeros((c.n,z.shape[1]))
          full[hi]=z
          return sign*c.mat(full)[hi]
        V=R/q
        for _ in range(9):
          V=(R+hop(V))/q
        V=Ball(V)
        E=V.times(c.D[hi])-Ball(hop(V.x),5e-12*V.n)
        Y=E.times(1/d)
        G=V.T@E+E.T@Y
        W=B@Y
        L=Ball(np.linalg.solve(G.x,W.x.T))
        H=W@L
        M=M+H+H.T-L.T@(G@L)
    positive(M,r)
  return m

def polish(c,v,X,steps=16):
  import math
  if c.s!=0 or c.e!=1 or c.n<3000 or(not len(v)):
    return
  j=abs(v).argmax()
  x=X[:,j:j+1].copy()
  dot=lambda a,b:math.fsum((float(u)*float(w)for u,w in zip(a.ravel(),b.ravel())))
  for _ in range(steps):
    x=c.mat(x,True)
    x/=math.sqrt(dot(x,x))
  X[:,j:j+1]=x
  v[j]=dot(x,c.mat(x,True))/dot(x,x)

def find(c,q,p):
  if not c.n or max(c.D)<q:
    return(np.empty(0),np.zeros((c.n,0)),0)
  if p==0:
    val,X=np.linalg.eigh(c.panel(np.arange(c.n)))
    J=np.argsort(-abs(val))
    v,X=(val[J],X[:,J])
  else:
    v,X,_=ritz(c,q-.008,342)
    polish(c,v,X)
  m=count(c,X,v,q,p)
  keep=abs(v)>q
  return(v[keep],np.ascontiguousarray(X[:,keep]),m)
K=F(4761248218,1000000000)

def norm(x):
  if x.ndim==1:
    return np.abs(x)
  return np.sqrt(dot(x,x))*1.000001+1e-100

class Col:

  def __init__(self,x,e=0.):
    self.x=x
    self.n=norm(x)
    self.e=e*1.000001+1e-100
    assert np.max(self.n+self.e)<1e+20

  def __neg__(self):
    return Col(-self.x,self.e)

  def __add__(self,y):
    if type(y)==int and y==0:
      return self
    assert self.x.shape==y.x.shape
    return Col(self.x+y.x,self.e+y.e+1.2e-16*(self.n+y.n))
  __radd__=__add__

  def __sub__(self,y):
    return self+-y

  def scale(self,z,a=0.):
    return Col(self.x*z,self.e*(abs(z)+a)+self.n*(a+1.2e-16*abs(z)))

  def take(self,j):
    return Col(self.x[...,j],np.broadcast_to(self.e,self.n.shape)[j])

  def ip(self,y):
    assert self.x.shape==y.x.shape
    z=self.x*y.x
    while len(z)>1:
      m=(len(z)+1)//2
      z[:len(z)-m]+=z[m:]
      z=z[:m]
    return Col(z[0],self.e*(y.n+y.e)+self.n*(y.e+2.1e-15*y.n))

def act(c,X,fine):
  a=c.beta*(3.2e-15 if fine else 1.12e-12)
  return Col(c.mat(X.x,fine),1.01*X.e+a*X.n)

def factor(s,t):
  return s*(s+1)if s==t else(s+1)*(2*s+3)if t>s else s*(2*s-1)

@cache
def jamp(s,t,i,j):
  if s==t:
    x=i*(i+1)-j*(j+1)
    z=F(x*abs(x),4*s*(s+1))
  else:
    u=max(s,t)
    z=-F(factor(s,t)*((i+j+1)**2-u*u)*(u*u-(i-j)**2),4*u*u*(4*u*u-1))
  return root(z)*2.**(-90)

def z2(i,j,m):
  if abs(m)>min(i,j):
    return 0
  return m*abs(m)if i==j else max(i,j)**2-m*m

def p2(i,j,m):
  if abs(m)>j or abs(m+1)>i:
    return 0
  if i==j:
    return(i-m)*(i+m+1)
  if i>j:
    return-(j+1+m)*(j+2+m)
  return(j-m)*(j-m-1)

@cache
def cross(s,t,l,u):
  m=s if s==t else 0
  r=F(factor(s,t),z2(s,t,m)*factor(t,u)*factor(s,l)*factor(l,u))
  a=z2(s,l,m)*z2(l,u,m)*z2(u,t,m)
  b=p2(s,l,m-1)*z2(l,u,m-1)*p2(t,u,m-1)
  d=p2(l,s,m)*z2(l,u,m+1)*p2(u,t,m)
  z=(root(a*r)+root(b*r/4)+root(d*r/4))*2.**(-90)
  assert abs(z)<1.001
  return z

@cache
def links(c):
  out={}
  for t in range(max(0,c.s-1),c.s+2):
    if c.s==t==0:
      continue
    h=c.t.get(t,-c.e)
    ix=[]
    jx=[]
    wt=[]
    for(i,j),(sl,u,v,f)in c.loc.items():
      if(i,j)not in h.loc:
        continue
      a=jamp(c.s,t,i,j)
      if a==0:
        continue
      r,x,y,g=h.loc[i,j]
      k=np.arange(sl.start,sl.stop)
      l=np.arange(r.start,r.stop)
      if len(k)>len(l):
        k=k[f]
      elif len(l)>len(k):
        l=l[g]
      assert len(k)==len(l)
      ix.extend(k)
      jx.extend(l)
      wt.extend([a]*len(l))
    if wt:
      out[h]=(np.array(ix),np.array(jx),np.array(wt)[:,None])
  return out

def spin(c,h,X,back=False):
  i,j,a=links(c)[h]
  n=h.n
  if back:
    i,j,n=(j,i,c.n)
  z=np.zeros((n,X.x.shape[1]))
  z[j]=a*X.x[i]
  return Col(z,(np.max(np.abs(a))+1e-6)*X.e+3e-16*norm(z[j]))

def cas(c):
  v=np.empty((c.n,1))
  for(i,j),(sl,*_)in c.loc.items():
    v[sl]=(i*(i+1)+j*(j+1))/2-c.s*(c.s+1)/4-6
  return v

def insert(c,X,TX,fine):
  A=lambda c,x:act(c,x,fine)
  k=float(K)
  Y={}
  Z={}
  TZ={}
  TY={}
  for h in links(c):
    Y[h]=spin(c,h,X)
    TY[h]=A(h,Y[h])
    Z[h]=spin(c,h,TX)-TY[h]
    TZ[h]=A(h,Z[h])
  D=sum((spin(c,h,z,True)for h,z in Z.items()))
  H=sum((spin(c,h,z,True)for h,z in TZ.items()))-A(c,D)
  w=-D.ip(H)
  C=cas(c)
  v=Col(C*X.x,max(abs(C[:,0]))*X.e+1.2e-16*norm(C*X.x)).ip(H)
  for h in Y:
    for u in links(h):
      a=spin(h,u,TY[h])-A(u,spin(h,u,Y[h]))
      v=v+a.ip(a)
      r=spin(h,u,TZ[h])-A(u,spin(h,u,Z[h]))
      for l in Y:
        if u in links(l):
          b=cross(c.s,h.s,l.s,u.s)
          w=w-spin(l,u,Z[l]).ip(r).scale(b,2e-16)
  Q=A(c,TX)
  B=H+Q.scale(k,1e-15)
  V=v+X.ip(H).scale(2*k,2e-15)+TX.ip(TX).scale(k*k,2e-14)
  W=w.scale(2)+TX.ip(H).scale(4*k,4e-15)+TX.ip(Q).scale(2*k*k,4e-14)
  return(B,V,W)

def angular_check(top):

  def sq(x):
    return x*abs(x)
  for i in range(top+1):
    for j in range(top+1):
      if tri(i,j,2):
        a,d=form(i,j)
        b,e=form(j,i)
        for m in range(5):
          for c in range(2*j+1):
            k=i+c-j+m-2
            if not 0<=k<=2*i:
              assert not a[m,c]
              continue
            x=sq(a[m,c]*comb(2*j,c))*(2*j+1)*e
            y=sq(b[4-m,k]*comb(2*i,k))*(2*i+1)*d
            assert x==(-1)**(i+j+m)*y
      A={}
      for s in range(abs(i-j),i+j+1):
        raw={q:comb(i+j-s,j+q)for q in range(-j,i-s+1)}
        for m in range(s,-s-1,-1):
          a=hs(i,j,s)*math.factorial(2*s)*math.factorial(s-m)/math.factorial(s+m)
          A[s,m]=(raw,a)
          raw={q:(i+q+m)*raw.get(q,0)-(j-q+1)*raw.get(q-1,0)for q in range(-j,j+1)if abs(q+m-1)<=i}
        assert not any(raw.values())
      assert len(A)==(2*i+1)*(2*j+1)
      for(s,m),(v,a)in A.items():

        def inner(y):
          return sum((F(x*y.get(q,0),comb(2*i,i+q+m)*comb(2*j,j+q))for q,x in v.items()))
        for t in range(abs(i-j),i+j+1):
          if s==t and s:
            coef=sq(F(i*(i+1)-j*(j+1),2*s*(s+1)))
          elif abs(s-t)==1:
            r=max(s,t)
            coef=-F(((i+j+1)**2-r*r)*(r*r-(i-j)**2),4*r*r*(4*r*r-1))
          else:
            coef=0
          if(t,m)in A:
            y,b=A[t,m]
            assert inner(y)==(a if s==t else 0)
            z={q:(m+2*q)*y.get(q,0)for q in v}
            assert sq(inner(z)/2)==a*b*coef*z2(s,t,m)
          if(t,m-1)in A:
            y,b=A[t,m-1]
            z={q:(i-m-q+1)*y.get(q,0)+(j+q+1)*y.get(q+1,0)for q in v}
            assert sq(inner(z)/2)==a*b*coef*p2(s,t,m-1)
          if abs(s-t)<=1 and s+t:
            assert 2*factor(s,t)==2*abs(z2(s,t,m))+abs(p2(s,t,m-1))+abs(p2(t,s,m))

def solve(c,X,v,B,n,allX):
  Y=X.T@B
  L=v[None,:]-v[:,None]
  np.fill_diagonal(L,1.)
  R=Y/L
  np.fill_diagonal(R,0.)
  Z=X@R
  b=B-X@Y
  if allX is not None:
    w,U=allX
    if len(w):
      Z+=U@(U.T@b/(v[None,:]-w[:,None]))
    return Z
  d=b.copy()
  a=dot(b,b)
  tol=np.minimum(1e-5,1e-22/(abs(v)**(n-4)+1e-30))
  for _ in range(128):
    i=np.flatnonzero(a>tol)
    if not len(i):
      break
    u=d[:,i]
    p=np.sign(v[i])
    y=(v[i]*u-c.mat(u)+X@(v[:,None]*(X.T@u)))*p
    z=a[i]/dot(u,y)
    Z[:,i]+=u*(p*z)
    h=b[:,i]-y*z
    b[:,i]=h
    a0=dot(h,h)
    d[:,i]=h+u*(a0/a[i])
    a[i]=a0
  return Z

def block(c,v,X,q,n,allX=None):
  cut=np.count_nonzero(abs(v)**(n-4)>1e-5)
  inds=[slice(0,cut),slice(cut,len(v))]

  def join(L):
    return Col(np.concatenate([a.x for a in L],axis=-1),np.concatenate([a.e for a in L]))
  work=[]
  for i in inds:
    if not len(v[i]):
      continue
    x=Col(X[:,i])
    y=act(c,x,i.start==0)
    u=y-x.scale(v[i])
    r=u.n+u.e
    B,V,W=insert(c,x,y,i.start==0)
    work.append((r,B,V,W))
  res=np.concatenate([a[0]for a in work])
  B,V,W=[join([a[j]for a in work])for j in(1,2,3)]
  x=Col(X)
  U=x.ip(x)
  assert np.max(abs(U.x-1)+U.e)<1e-6
  err=res*1.00001
  a=abs(v[:,None]-v[None,:])
  np.fill_diagonal(a,5.)
  gap=np.minimum(abs(v)-q,np.min(a,axis=1))-2*max(err)-1e-13
  assert max(err)<1e-8 and min(gap)>1e-7 and(max(err/gap)<.0001)
  assert max(abs(v)+err)<1.005 and min(abs(v))>q
  dx=1.02*err/gap+abs(U.x-1)+U.e+1e-16
  Z=solve(c,X,v,B.x,n,allX)
  z=Col(Z)
  tz=join([act(c,Col(Z[:,i]),i.start==0)for i in inds if len(v[i])])
  az=z.scale(v)-tz
  b=x.ip(B)
  response=z.ip(B).scale(2)-z.ip(az)
  f=abs(b.x)+b.e+19*dx
  orth=x.ip(z)
  off=abs(orth.x)+orth.e+dx*z.n
  rhs=B-az-x.scale(b.x)
  dr=rhs.n+rhs.e+9*dx+err*z.n+(b.e+19*dx)+abs(b.x)*dx
  dc=response.e+18*z.n*dx+err*z.n**2+2*f*off+dr**2/gap
  return((v,err),(b.x,b.e+19*dx),(V.x,V.e+163*dx),(W.x,W.e+325*dx),(response.x,dc))
M=1<<112

class I:

  def __init__(self,l,r=None):
    self.l=int(l)
    self.r=int(l if r is None else r)
    assert self.l<=self.r

  @staticmethod
  def point(a):
    x=M*F(a)
    return I(x//1,-(-x//1))

  @staticmethod
  def ball(a,b):
    y=F(float(a))
    d=F(float(b))*F(1001,1000)+F(1,10**75)
    return I((y-d)*M//1,-(-(y+d)*M//1))

  def __add__(self,b):
    if type(b)==int:
      b=I(b*M)
    return I(self.l+b.l,self.r+b.r)
  __radd__=__add__

  def __mul__(self,b):
    if type(b)==int:
      b=I(b*M)
    z=(self.l*b.l,self.l*b.r,self.r*b.l,self.r*b.r)
    return I(min(z)//M,-(-max(z)//M))
  __rmul__=__mul__

  def __pow__(self,n):
    if n==0:
      return I(M)
    if n==1:
      return self
    z=self**(n//2)
    u=z*z
    return u*self if n%2 else u

  def __repr__(self):
    return f'{(self.l+self.r)/(2*M):.11g}+-{(self.r-self.l)/(2*M):.3g}'
SPLIT=float((1<<27)+1)


# Double-double certificates
def twosum(a,b):
  s=a+b
  v=s-a
  e=a-(s-v)+(b-v)
  return(s,e)

def twoprod(a,b):
  p=a*b
  ca=SPLIT*a
  ah=ca-(ca-a)
  al=a-ah
  cb=SPLIT*b
  bh=cb-(cb-b)
  bl=b-bh
  e=ah*bh-p+ah*bl+al*bh+al*bl
  return(p,e)

def dd_add(ah,al,bh,bl):
  sh,sl=twosum(ah,bh)
  th,tl=twosum(al,bl)
  c=sl+th
  vh,vl=twosum(sh,c)
  w=tl+vl
  return twosum(vh,w)

def dd_mul(ah,al,bh,bl):
  ph,pl=twoprod(ah,bh)
  pl=pl+(ah*bl+al*bh)
  return twosum(ph,pl)

def frac_to_dd(r):
  hi=float(r)
  lo=float(r-F(hi))
  return twosum(hi,lo)

def sqrt_dd(r):
  if r==0:
    return(0.,0.)
  sgn=-1 if r<0 else 1
  p=110
  iv=isqrt((abs(r).numerator<<2*p)//abs(r).denominator)
  return frac_to_dd(F(sgn*iv,1<<p))
SQ2_H,SQ2_L=sqrt_dd(F(2))
ISQ2_H,ISQ2_L=sqrt_dd(F(1,2))

def dd_norm(xh,xl):
  return float(np.linalg.norm(xh)+np.linalg.norm(xl))*1.000001+1e-100

class ColDD:

  def __init__(self,xh,xl=None,e=0.):
    self.xh=np.asarray(xh,dtype=np.float64)
    self.xl=np.zeros_like(self.xh)if xl is None else np.asarray(xl,dtype=np.float64)
    self.e=float(e)*1.000001+1e-100
    if self.xh.ndim>0:
      self.n=dd_norm(self.xh,self.xl)
    else:
      self.n=float(abs(self.xh)+abs(self.xl))*(1.+1e-15)+1e-100
    assert self.n+self.e<1e+20

  def __neg__(self):
    return ColDD(-self.xh,-self.xl,self.e)

  def __add__(self,y):
    if type(y)==int and y==0:
      return self
    sh,sl=dd_add(self.xh,self.xl,y.xh,y.xl)
    return ColDD(sh,sl,self.e+y.e+1e-30*(self.n+y.n))
  __radd__=__add__

  def __sub__(self,y):
    return self+-y

  def scale(self,zh,zl=0.,a=0.):
    ph,pl=dd_mul(self.xh,self.xl,zh,zl)
    zmag=abs(zh)+abs(zl)
    return ColDD(ph,pl,self.e*(zmag+a)+self.n*(a+1e-30*zmag))

  def ip(self,y):
    ph,pl=dd_mul(self.xh,self.xl,y.xh,y.xl)
    while len(ph)>1:
      m=(len(ph)+1)//2
      k=len(ph)-m
      sh,sl=dd_add(ph[:k],pl[:k],ph[m:],pl[m:])
      ph=np.concatenate([sh,ph[k:m]])
      pl=np.concatenate([sl,pl[k:m]])
    err=self.e*(y.n+y.e)+self.n*(y.e+1e-28*y.n)
    return ColDD(float(ph[0]),float(pl[0]),err)

def mat_dd_raw(c,xh,xl):
  xh,xl=twosum(xh,xl)
  d=c.t.d
  b=c.t.b
  Lh={p:np.zeros((d[p[0]],d[p[1]]))for p in c.keys}
  Ll={p:np.zeros((d[p[0]],d[p[1]]))for p in c.keys}
  for(i,j),(sl,u,v,f)in c.loc.items():
    sh,sl_=(xh[sl],xl[sl])
    fh=np.where(f,ISQ2_H,1.)
    fl=np.where(f,ISQ2_L,0.)
    ah,al=dd_mul(sh,sl_,fh,fl)
    Lh[i,j][u,v]=ah
    Ll[i,j][u,v]=al
    sgn=c.e*(-1)**(i+j-c.s)
    if i!=j:
      Lh[j,i][v,u]=sgn*ah
      Ll[j,i][v,u]=sgn*al
    else:
      Lh[i,i][v[f],u[f]]=sgn*ah[f]
      Ll[i,i][v[f],u[f]]=sgn*al[f]

  def split_mm_dd(a,zh,zl):
    zh,zl=twosum(zh,zl)
    mx=float(np.max(np.abs(zh)))
    if mx==0.:
      sh_out=(a.shape[0],zh.shape[1])
      return(np.zeros(sh_out),np.zeros(sh_out))
    assert mx<1e+100
    if mx<1e-100:
      return(a@zh,np.zeros((a.shape[0],zh.shape[1])))
    e1=math.frexp(mx)[1]
    h1=math.ldexp(1.,25-e1)
    assert math.isfinite(h1)
    y1=np.rint(h1*zh)/h1
    p1=a@y1
    s1h,s1l=twosum(zh-y1,zl)
    mx2=float(np.max(np.abs(s1h)))
    if mx2>1e-100:
      e2=math.frexp(mx2)[1]
      h2=math.ldexp(1.,25-e2)
      assert math.isfinite(h2)
      y2=np.rint(h2*s1h)/h2
      p2=a@y2
      r2=s1h-y2+s1l
      p3=a@r2
      rh,rl=dd_add(p1,np.zeros_like(p1),p2,np.zeros_like(p2))
      return dd_add(rh,rl,p3,np.zeros_like(p3))
    p3=a@(s1h+s1l)
    return dd_add(p1,np.zeros_like(p1),p3,np.zeros_like(p3))
  F_cache={}
  anh=np.empty_like(xh)
  anl=np.empty_like(xl)
  for(i,j),(sl,u,v,o)in c.loc.items():
    Rh=np.zeros((d[i],d[j]))
    Rl=np.zeros((d[i],d[j]))
    for k in d:
      if(i,k)not in b:
        continue
      Yh=Yl=None
      for l in d:
        if(k,l)in Lh and(j,l)in b:
          key=(k,l,j)
          if key not in F_cache:
            fh,fl=split_mm_dd(b[j,l],Lh[k,l].T,Ll[k,l].T)
            F_cache[key]=(fh.T,fl.T)
          cf=coeff(c.s,i,j,k,l)
          if cf:
            ph,pl=sqrt_dd(cf)
            th,tl=dd_mul(F_cache[key][0],F_cache[key][1],ph,pl)
            if Yh is None:
              Yh,Yl=(th,tl)
            else:
              Yh,Yl=dd_add(Yh,Yl,th,tl)
      if Yh is not None:
        th,tl=split_mm_dd(b[i,k],Yh,Yl)
        Rh,Rl=dd_add(Rh,Rl,th,tl)
    fh=np.where(o,SQ2_H,1.)
    fl=np.where(o,SQ2_L,0.)
    oh,ol=dd_mul(Rh[u,v],Rl[u,v],fh,fl)
    anh[sl]=oh
    anl[sl]=ol
  return(anh,anl)

def act_dd(c,X):
  yh,yl=mat_dd_raw(c,X.xh,X.xl)
  return ColDD(yh,yl,1.01*X.e+1e-24*c.beta*X.n+1e-90)

def spin_dd(c,h,X,back=False):
  if not hasattr(spin_dd,'_cache'):
    spin_dd._cache={}
  key=(id(c),id(h))
  if key not in spin_dd._cache:
    ix,jx,_=links(c)[h]
    ah_l=[]
    al_l=[]
    amax=0.
    for(i,j),(sl,u,v,f)in c.loc.items():
      if(i,j)not in h.loc:
        continue
      if c.s==h.s:
        x=i*(i+1)-j*(j+1)
        z=F(x*abs(x),4*c.s*(c.s+1))
      else:
        um=max(c.s,h.s)
        z=-F(factor(c.s,h.s)*((i+j+1)**2-um*um)*(um*um-(i-j)**2),4*um*um*(4*um*um-1))
      if z==0:
        continue
      zh,zl=sqrt_dd(z)
      r_sl,_,_,_=h.loc[i,j]
      ln=min(sl.stop-sl.start,r_sl.stop-r_sl.start)
      ah_l.extend([zh]*ln)
      al_l.extend([zl]*ln)
      amax=max(amax,abs(zh)+abs(zl))
    assert len(ah_l)==len(ix)
    spin_dd._cache[key]=(ix,jx,np.array(ah_l),np.array(al_l),amax)
  ix,jx,ah,al,amax=spin_dd._cache[key]
  n=h.n
  if back:
    ix,jx,n=(jx,ix,c.n)
  zh=np.zeros(n)
  zl=np.zeros(n)
  ph,pl=dd_mul(ah,al,X.xh[ix],X.xl[ix])
  zh[jx]=ph
  zl[jx]=pl
  return ColDD(zh,zl,(amax+1e-12)*X.e+1e-28*dd_norm(ph,pl))

@cache
def cross_dd(s,t,l,u):
  m=s if s==t else 0
  r=F(factor(s,t),z2(s,t,m)*factor(t,u)*factor(s,l)*factor(l,u))
  a=z2(s,l,m)*z2(l,u,m)*z2(u,t,m)
  b=p2(s,l,m-1)*z2(l,u,m-1)*p2(t,u,m-1)
  d=p2(l,s,m)*z2(l,u,m+1)*p2(u,t,m)
  h1,l1=sqrt_dd(a*r)
  h2,l2=sqrt_dd(b*r/4)
  h3,l3=sqrt_dd(d*r/4)
  sh,sl=dd_add(h1,l1,h2,l2)
  return dd_add(sh,sl,h3,l3)

def dd_ball(hi,lo,rad):
  mid=F(float(hi))+F(float(lo))
  rr=F(float(rad))*F(1001,1000)+F(1,1<<95)
  return I((mid-rr)*M//1,-(-(mid+rr)*M//1))

def dominant_dd_cert(c,x_init,gap0):
  assert gap0>.0001
  xh=x_init.copy()
  xl=np.zeros_like(xh)
  for _ in range(16):
    yh,yl=mat_dd_raw(c,xh,xl)
    n2=ColDD(yh,yl).ip(ColDD(yh,yl))
    ih,il=(1./math.sqrt(n2.xh),0.)
    for _ in range(2):
      y2h,y2l=dd_mul(ih,il,ih,il)
      ph,pl=dd_mul(n2.xh,n2.xl,y2h,y2l)
      dh,dl=dd_add(1.5,0.,-.5*ph,-.5*pl)
      ih,il=dd_mul(ih,il,dh,dl)
    xh,xl=dd_mul(yh,yl,ih,il)
  X0=ColDD(xh,xl,0.)
  Y0=act_dd(c,X0)
  lam_dd=X0.ip(Y0)
  res_dd=Y0-X0.scale(lam_dd.xh,lam_dd.xl)
  U0=X0.ip(X0)
  u_def=abs(U0.xh-1.)+abs(U0.xl)+U0.e
  assert u_def<1e-12
  err_lam=(res_dd.n+res_dd.e)*1.00001
  assert err_lam<1e-14 and err_lam/gap0<1e-10 and(lam_dd.xh+err_lam<1.005)
  dx0=1.02*err_lam/gap0+u_def+1e-29
  kh,kl=frac_to_dd(K)
  k2h,k2l=frac_to_dd(K*K)
  Y={}
  Z={}
  TZ={}
  TY={}
  for h_ch in links(c):
    Y[h_ch]=spin_dd(c,h_ch,X0)
    TY[h_ch]=act_dd(h_ch,Y[h_ch])
    Z[h_ch]=spin_dd(c,h_ch,Y0)-TY[h_ch]
    TZ[h_ch]=act_dd(h_ch,Z[h_ch])
  D_v=sum((spin_dd(c,h_ch,z_v,True)for h_ch,z_v in Z.items()))
  H_v=sum((spin_dd(c,h_ch,z_v,True)for h_ch,z_v in TZ.items()))-act_dd(c,D_v)
  w_dd=-D_v.ip(H_v)
  C_cas=cas(c)[:,0]
  cxh,cxl=dd_mul(X0.xh,X0.xl,C_cas,np.zeros_like(C_cas))
  CX=ColDD(cxh,cxl,float(np.max(np.abs(C_cas)))*X0.e+1e-30*dd_norm(cxh,cxl))
  v_dd=CX.ip(H_v)
  for h_ch in Y:
    for u_ch in links(h_ch):
      a_v=spin_dd(h_ch,u_ch,TY[h_ch])-act_dd(u_ch,spin_dd(h_ch,u_ch,Y[h_ch]))
      v_dd=v_dd+a_v.ip(a_v)
      r_v=spin_dd(h_ch,u_ch,TZ[h_ch])-act_dd(u_ch,spin_dd(h_ch,u_ch,Z[h_ch]))
      for l_ch in Y:
        if u_ch in links(l_ch):
          bh,bl=cross_dd(c.s,h_ch.s,l_ch.s,u_ch.s)
          w_dd=w_dd-spin_dd(l_ch,u_ch,Z[l_ch]).ip(r_v).scale(bh,bl,1e-29)
  Q_v=act_dd(c,Y0)
  B_dd=H_v+Q_v.scale(kh,kl,1e-29)
  V_dd=v_dd+X0.ip(H_v).scale(2.*kh,2.*kl,2e-29)+Y0.ip(Y0).scale(k2h,k2l,1e-29)
  W_dd=w_dd.scale(2.)+Y0.ip(H_v).scale(4.*kh,4.*kl,4e-29)+Y0.ip(Q_v).scale(2.*k2h,2.*k2l,2e-29)
  b_dd=X0.ip(B_dd)

  def cg_f64(rhs,tol=1e-13,maxit=120):
    xv=np.zeros_like(rhs)
    rv=rhs-float(xh@rhs)*xh
    pv=rv.copy()
    rr=float(rv@rv)
    bn=math.sqrt(rr)
    if bn==0.:
      return xv
    for _ in range(maxit):
      Ap=lam_dd.xh*pv-c.mat(pv[:,None],False)[:,0]
      Ap-=float(xh@Ap)*xh
      den=float(pv@Ap)
      if den<=0.:
        break
      a_cg=rr/den
      xv+=a_cg*pv
      rv-=a_cg*Ap
      rrn=float(rv@rv)
      if math.sqrt(rrn)<=tol*bn:
        break
      pv=rv+rrn/rr*pv
      rr=rrn
    xv-=float(xh@xv)*xh
    return xv
  rhs0=B_dd-X0.scale(b_dd.xh,b_dd.xl)
  Z_dd=ColDD(cg_f64(rhs0.xh),np.zeros_like(xh),0.)
  for _ in range(2):
    TZ_dd=act_dd(c,Z_dd)
    R_dd=rhs0-(Z_dd.scale(lam_dd.xh,lam_dd.xl)-TZ_dd)
    dz=cg_f64(R_dd.xh,tol=1e-12,maxit=100)
    znh,znl=dd_add(Z_dd.xh,Z_dd.xl,dz,np.zeros_like(dz))
    proj=ColDD(znh,znl).ip(X0)
    Z_dd=ColDD(znh,znl)-X0.scale(proj.xh,proj.xl)
    Z_dd=ColDD(Z_dd.xh,Z_dd.xl,0.)
  TZ_dd=act_dd(c,Z_dd)
  AZ_dd=Z_dd.scale(lam_dd.xh,lam_dd.xl)-TZ_dd
  resp_dd=Z_dd.ip(B_dd).scale(2.)-Z_dd.ip(AZ_dd)
  f_ub=abs(b_dd.xh+b_dd.xl)+b_dd.e+19.*dx0
  orth_dd=X0.ip(Z_dd)
  off_ub=abs(orth_dd.xh+orth_dd.xl)+orth_dd.e+dx0*Z_dd.n
  rhs_chk=B_dd-AZ_dd-X0.scale(b_dd.xh,b_dd.xl)
  dr_dd=rhs_chk.n+rhs_chk.e+9.*dx0+err_lam*Z_dd.n+(b_dd.e+19.*dx0)+abs(b_dd.xh)*dx0
  dc_dd=resp_dd.e+18.*Z_dd.n*dx0+err_lam*Z_dd.n**2+2.*f_ub*off_ub+dr_dd**2/gap0
  balls=[dd_ball(lam_dd.xh,lam_dd.xl,err_lam),dd_ball(b_dd.xh,b_dd.xl,b_dd.e+19.*dx0),dd_ball(V_dd.xh,V_dd.xl,V_dd.e+163.*dx0),dd_ball(W_dd.xh,W_dd.xl,W_dd.e+325.*dx0),dd_ball(resp_dd.xh,resp_dd.xl,dc_dd)]
  dx0_f64=dx0+float(np.linalg.norm(X0.xl))*1.000001+1e-30
  return(balls,xh.reshape(-1,1).copy(),dx0_f64)

def eval_moments(records,q,p,ns):
  result={}
  Q_i=I.point(q)
  P_i=I.point(p)
  for n in ns:
    assert n>=6 and n%2==0
    a=Q_i**(n-4)
    b=P_i**(n-4)
    z=y=u=I(0)
    for d,k,r,data in records:
      m=r*a.r+(k-r)*b.r
      h=I(-m,m)
      z+=d*h*Q_i*Q_i
      y+=d*n*9*h
      u+=d*n*81*n*h
      for val,f,V,W,C in data:
        scale=d*val**(n-4)
        x2=val*val
        z+=scale*x2*x2
        y+=scale*n*x2*f
        u+=scale*n*(x2*V+val*(W+2*C)+(n-3)*f*f)
        dist=min(abs(val.l),abs(val.r))-Q_i.r
        assert dist>0
        mixed=1+2*81*d*n*a.r*Q_i.r//dist
        u+=I(-mixed,mixed)
    assert z.l>0
    result[n]=(z,y,u)
  return result

def measure(t,ns,q,p,verbose=False,limit=False):
  assert 0<=p<q<.99 and all((n>=6 and n%2==0 for n in ns))
  heads=0
  records=[]
  count0=count1=0
  dom_x0=None
  dom_dx0_f64=None
  lam0_I=None
  chan_max={}
  n_mid=0
  n_low=0
  keep_upper={(0,1),(1,-1),(1,1),(2,1)}
  for s in range(2*max(t.d)+1):
    for e in(1,-1):
      c=t.get(s,e)
      if not c.n:
        continue
      d=2*s+1
      count0+=d*c.n
      if max(c.D)<=q:
        v=np.empty(0)
        X=None
        m=0
        allX=None
      elif not p:
        L,Y=np.linalg.eigh(c.panel(np.arange(c.n)))
        a=np.argsort(-abs(L))
        k=np.count_nonzero(abs(L)>q)
        v=L[a[:k]]
        X=np.ascontiguousarray(Y[:,a[:k]])
        allX=(L[a[k:]],Y[:,a[k:]])
        m=count(c,X,v,q,p)
      else:
        v,X,m=find(c,q,p)
        allX=None
      count1+=d*len(v)
      data=[]
      if len(v):
        parts=block(c,v,X,q,min(ns),allX)
        for i in range(len(v)):
          data.append([I.ball(a[i],b[i])for a,b in parts])
        if limit and s==0 and(e==1):
          gap0=min(abs(v[0])-q,*(abs(v[0]-v[j])for j in range(1,len(v))))-2*max(parts[0][1])-1e-13
          data[0],dom_x0,dom_dx0_f64=dominant_dd_cert(c,X[:,0],gap0)
          lam0_I=data[0][0]
        if limit:
          for v0,b0,*_ in data:
            if max(abs(v0.l),abs(v0.r))*100>=99*M:
              assert 10000*v0.l>9999*M and 10**10*b0.r<-M and(d==1)
              heads+=1
      if limit:
        mx_c=F(q)
        for idx_m,(val_b,*_)in enumerate(data):
          if s==0 and e==1 and(idx_m==0):
            continue
          mx_c=max(mx_c,F(max(abs(val_b.l),abs(val_b.r)),M))
        chan_max[s,e]=mx_c
      r=min(c.n-len(v),2*int(np.count_nonzero(c.D>p)))
      n_mid+=d*r
      n_low+=d*(c.n-len(v)-r)
      records.append((d,c.n-len(v),r,data))
    for key_old in list(t.maps):
      if key_old[0]<=s-2 and(not(limit and key_old in keep_upper)):
        del t.maps[key_old]
  D=sum((n*(2*i+1)for i,n in t.d.items()))
  assert count0==D*D and(not limit or heads==1)
  result=eval_moments(records,q,p,ns)
  if limit:
    lam0_l_Q=F(lam0_I.l,M)
    lam0_r_Q=F(lam0_I.r,M)
    n_ret=count1-1
    assert 1+n_ret+n_mid+n_low==D*D
    rho_T_Q=max(chan_max.values())/lam0_l_Q
    assert rho_T_Q<1
    G_ub_Q=max((F(float(val))for arr in t.g.values()for val in arr))
    cert={'t':t,'records':records,'q':q,'p':p,'x0_col':dom_x0,'dx0_f64':dom_dx0_f64,'lam0_l_Q':lam0_l_Q,'lam0_r_Q':lam0_r_Q,'rho_0p_Q':chan_max[0,1]/lam0_l_Q,'rho_1m_Q':chan_max[1,-1]/lam0_l_Q,'rho_2p_Q':chan_max[2,1]/lam0_l_Q,'rho_T_Q':rho_T_Q,'G_ub_Q':G_ub_Q,'n_ret':n_ret,'n_mid':n_mid,'n_low':n_low}
    return(result,cert)
  return result


# Heat traces
def heat():
  from functools import cache
  from math import isqrt,comb
  from fractions import Fraction as F
  from itertools import product
  import numpy as np
  if not __debug__:
    raise RuntimeError('verification requires assertions')
  B,W,S=(2**39,2**80,2**110)
  K=F(476124,100000)
  beta=F(23,4)

  def weight(e,up):
    x=-beta*e
    if x<-64:
      return int(up)
    assert x<64
    t=1+(-x if up else x)/2**45
    if up:
      z=-(-W*t.denominator//t.numerator)
      for _ in range(45):
        z=-(-z*z//W)
    else:
      z=W*t.numerator//t.denominator
      for _ in range(45):
        z=z*z//W
    return z

  def trace(A,shift,up,pair=False):
    n=len(A)
    assert 1<=n<=1024 and A.dtype==np.int64 and np.array_equal(A,A.T)
    assert np.max(np.abs(A))<=128*B and np.max(np.abs(A).sum(1))<=256*B
    if pair:
      k=n//2
      e,V=np.linalg.eigh((A[:k,:k]+1j*A[k:,:k])/B)
      V=np.vstack((V.real,V.imag))
    else:
      e,V=np.linalg.eigh(A/B)

    def split(a,m):
      assert np.max(np.abs(a))<=m*B
      h=np.rint(a/2**21)
      l=a-h*2**21
      assert np.max(np.abs(l))<=2**20
      return(h,l)
    h,r=split(A.astype(float),128)
    d,g=split(np.rint(e*B),128)
    U,L=split(np.rint(V*B),2)
    G=np.hstack((U,np.vstack((-U[k:],U[:k]))))if pair else U
    assert np.max(np.abs(U.T@G-2**36*np.eye(len(e),n)))<2**23
    R=h@U-U*d
    assert np.max(np.abs(R))<2**29
    R=R*2**21+(h@L-L*d)+(r@U-U*g)
    assert np.max(np.abs(R))<2**29
    R=R*2**21+(r@L-L*g)
    assert np.max(np.abs(R))<2**46
    off=shift+(1-2*int(up))*F(1,2**21)
    return sum((weight(F(int(a),B)+off,up)for a in d*2**21+g))

  def rt(p,q=1):
    return isqrt(p*S*S//q)

  @cache
  def phase(i):
    pi=314159265358979323846*S//10**20
    a=2*pi*(i%180)//180
    t=S
    x=y=0
    for j in range(54):
      if j%2:
        y+=t
      else:
        x+=t
      t=(-1 if j%2 else 1)*t*a//((j+1)*S)
    return(x,y)
  words=[[]for _ in range(13)]
  pos={}
  for u in product(range(5),repeat=6):
    m=sum(u)-12
    if m<0 or u in pos:
      continue
    v=u
    l=0
    while v not in pos:
      pos[v]=(u,l)
      l+=1
      v=v[-1:]+v[:-1]
    assert v==u and 6%l==0
    words[m].append((u,l))

  @cache
  def hop(p,q,i):
    return tuple(((-v*rt(p,q)*B+S*S//2)//(S*S)for v in phase(i)))
  A6=0
  for h,w in[(0,1),(6,12),(10,20),(12,12),(15,15)]:
    dim=0
    for m,orbit in enumerate(words):
      for k in range(4 if not m or not h else 6):
        take={u:l for u,l in orbit if l*k%6==0}
        n=len(take)
        if not n:
          continue
        idx={u:i for i,u in enumerate(take)}
        X=np.zeros((n,n),np.int64)
        Y=np.zeros_like(X)
        for i,u in enumerate(take):
          for a in range(6):
            X[i,i]+=(u[a]-2)*(u[a-1]-2)*B
            for s in(-1,1):
              b=(a+s)%6
              p,q=(u[a],u[b])
              if p==4 or q==0:
                continue
              z=list(u)
              z[a]+=1
              z[b]-=1
              v,l=pos[tuple(z)]
              if v not in take:
                continue
              x,y=hop((4-p)*(p+1)*q*(5-q)*take[u],4*take[v],s*h+30*k*l)
              X[i,idx[v]]+=x
              Y[i,idx[v]]+=y
        X=np.tril(X)+np.tril(X,-1).T
        Y=np.tril(Y,-1)-np.tril(Y,-1).T
        H=np.block([[X,-Y],[Y,X]])
        mult=(1+(m>0))*(1+int((not m or not h)and k in(1,2)))
        dim+=n*mult
        A6+=w*mult*trace(H,6*K,True,True)
    assert dim==5**6
  assert A6*100<187*60*W
  spins=[0,0,1,1,1,2,2,2,3,3,4]
  Q={}
  C={}
  q=iter([-1864026,-465952,18971837,-17065534,-1009742,-3001740,5646099,3053137,22048054,-6972126,675175,535940,21908918,-1299972,26718799,15193253,-507106,42701692,38191498])
  c=iter([-5710372,-11921022,-4157742,-785631,768245,-5715287,13231493,-3738175,-862479,3678205,-2166317,408138,6834761,-273776,2758600,599724,-4654448,2181599,-368508,-2464855,-1456846,7031559,715187,1932397,-2526634,770983,8758190,-169795,246270,-1281982,6234698,1934558,1461448,4700222,-851408,-1744441,5690159,-389923,3912231])
  for a,i in enumerate(spins):
    for b,j in enumerate(spins):
      if b<a:
        continue
      if i==j:
        Q[a,b]=Q[b,a]=next(q)*S//10**7
      if abs(i-j)<=1<=i+j:
        C[a,b]=C[b,a]=next(c)*S//10**7
  assert next(q,None)==next(c,None)==None

  def mul(*args):
    x=S
    for v in args:
      x=x*v//S
    return x

  @cache
  def cg(i,j,J,M):
    u=i+j-J
    d={2*i-b:(-1)**b*comb(u,b)for b in range(u+1)}
    for t in range(J,M,-1):
      a={}
      for r,w in d.items():
        l=i+j+t-r
        if r:
          a[r-1]=a.get(r-1,0)+w*r
        if l:
          a[r]=a.get(r,0)+w*l
      d=a
    z={r:F(w*w,comb(2*i,r)*comb(2*j,M+i+j-r))for r,w in d.items()}
    v=sum(z.values())
    return{r-i:(-1 if d[r]<0 else 1)*isqrt(int(x*S*S/v))for r,x in z.items()}

  def Z(i,k,m):
    if abs(m)>min(i,k):
      return 0
    return m*S if i==k else rt(max(i,k)**2-m*m)

  def P(i,k,m):
    if abs(m)>k or abs(m+1)>i:
      return 0
    return mul(rt((k-m)*(k+m+1)),Z(i,k,m+1))-mul(rt((i-m)*(i+m+1)),Z(i,k,m))

  @cache
  def dot(i,j,k,l,J):
    a=cg(i,j,J,J)
    t=0
    for m,w in cg(k,l,J,J).items():
      n=J-m
      t+=2*mul(w,a.get(m,0),Z(i,k,m),Z(j,l,n))
      t+=mul(w,a.get(m+1,0),P(i,k,m),P(l,j,n-1))
      t+=mul(w,a.get(m-1,0),P(k,i,m-1),P(j,l,n))
    return t//2

  @cache
  def end(i,j,k):
    if not abs(j-k)<=1<=j+k:
      return 0
    m=j if j==k else 0
    a=cg(i,2,k,m)
    return sum((mul(w,a.get(r,0))*(m-r)for r,w in cg(i,2,j,m).items()))//(Z(j,k,m)//S)

  def side(grow):
    labels=[(j,a)for a,i in enumerate(spins)for j in(range(abs(i-2),i+3)if grow else[i])]
    ham={}
    vec={}
    for j,a in labels:
      h=[]
      v=[]
      for k,b in labels:
        if j==k:
          u=Q.get((a,b),0)
          if grow and(a,b)in C:
            u+=mul(C[a,b],dot(spins[a],2,spins[b],2,j))
          if u:
            h.append(((k,b),u))
        t=(end(spins[a],j,k)if a==b else 0)if grow else C.get((a,b),0)
        if t:
          v.append(((k,b),t))
      ham[j,a]=h
      vec[j,a]=v
    return(labels,ham,vec)

  def moment(r):
    A,ha,va=side(r==2)
    Bside,hb,vb=side(r>0)
    total=dim=0
    for J in range(13):
      for p in(1,-1)if r!=1 else(0,):
        idx={}
        base=[]
        for a in A:
          for b in Bside:
            if not abs(a[0]-b[0])<=J<=a[0]+b[0]:
              continue
            z=p*(-1)**(a[0]+b[0]-J)
            if p and(a>b or(a==b and z<0)):
              continue
            d=2 if p and a!=b else 1
            idx[a,b]=(len(base),1,d)
            if d==2:
              idx[b,a]=(len(base),z,d)
            base.append((a,b,d))
        n=len(base)
        if not n:
          continue
        H=np.zeros((n,n),np.int64)
        for row,(a,b,d)in enumerate(base):
          sums={}

          def add(x,y,v):
            if(x,y)in idx:
              col,s,l=idx[x,y]
              if col<=row:
                sums[col]=sums.get(col,0)+s*mul(v,rt(d,l))
          for x,u in ha[a]:
            add(x,b,u)
          for y,v in hb[b]:
            add(a,y,v)
          for x,u in va[a]:
            for y,v in vb[b]:
              if(x,y)in idx:
                add(x,y,mul(u,v,dot(a[0],b[0],x[0],y[0],J)))
          for col,w in sums.items():
            H[row,col]=H[col,row]=(w*B+S//2)//S
        total+=(2*J+1)*trace(H,3+(1+r)*K,r!=1)
        dim+=n*(2*J+1)
    assert dim==49**2*5**r
    return total
  m0,m1,m2=map(moment,range(3))
  y,H=(F(94,100),F(1029,1000))
  defect=F(m2-(H+y)*m1+H*y*m0,W)
  assert defect<-F(1,100000)
  assert H**6+F(939,1000)**6>F(187,100)
  return(H,F(939,1000))
Q=F


# Purity bootstrap
def rp(x,j,up=True):
  assert x>0 and j>=0
  M=1<<160
  d=1 if up else-1
  e=d if x>=1 else-d
  a=-d*(-d*M*x//1)
  b=-e*(-e*(1<<52)*j//1)
  y=M
  for k in range(52,-1,-1):
    while b>=1<<k:
      y=-d*(-d*y*a//M)
      b-=1<<k
    a=isqrt(a*M)+up
  return Q(y,M)

def eu(x):
  M=1<<128
  assert abs(x)<1<<64
  y=-(-M//(1-Q(x,1<<64)))
  for _ in range(64):
    y=-(-y*y//M)
  return Q(y,M)

def purity(p,j,h=None,r=None):
  assert 0<p<1 and 1<=j<=2
  if h is None:
    assert p>Q(1,4)
    u=(1-p)/(p+rp((4*p-1)/3,Q(1,2),False))
    h=u/3
  else:
    u=(h-2*p+rp(h*h+4*p*(1-h),Q(1,2)))/(2*p)
  assert 0<h<=1 and u>=0 and(p*(1+u)**2>=1+u*h)
  f=1+u*rp(h,2*j-1,False)
  g=rp((1+u*h)/r,j)if r is not None else(1+u*rp(h,j-1))**2
  return Q(f*(1<<128)//g,1<<128)
BRIDGE=[(136,868200,0),(148,667800,423),(160,528500,10438),(172,426200,14686),(184,350900,17644),(196,296200,19910),(208,257500,21705),(220,149400,20453),(232,115300,24321),(244,92300,25794),(256,74300,26505),(268,59900,27036),(280,48400,27496),(292,39100,27860),(304,31720,28243),(316,25850,28582),(328,21220,28921),(340,17580,29248),(352,14730,29567),(364,12530,29911),(380,10380,30461),(392,9230,30740),(404,8390,31126),(416,7600,30959)]
N0=BRIDGE[-1][0]
A0=Q(BRIDGE[-1][1],10**6)

def million(x):
  return Q(-(-10**6*x//1),10**6)

def cap_check(H,q):
  n,aa,zero=BRIDGE[0]
  assert zero==0 and K>=Q(476124,100000)
  A=Q(aa,10**6)
  u=Q(37,1000)
  assert u-Q(23,4)*Q(4691,1000)*(1/(1-u*u/2)-1)>Q(1849,100000)
  r=eu(-Q(1849*n,100000))
  s=eu(-u*n)
  assert 0<r<1 and 0<s<1
  bound=(H**n+q**n)*(1+2*r/(1-s))/(1-r)
  first=Q(23,4*n)
  bound*=eu(-Q(23,4)*n*(K-Q(476124,100000)))
  v=million((bound*eu(-first*A)-1)*eu(2*first))
  assert v>=0
  for m,b,units in BRIDGE[1:]:
    B,t,j=(Q(b,10**6),Q(units,10000),Q(m,n))
    assert 1<j<=2 and m%2==0 and(t>=first)and(0<B<j*j*A)
    z=eu(t*(j*A-B/j))*rp(1+v*eu(-2*t),j)
    v=million(eu(2*t/j)*(z-1))
    assert v>=0
    n,A,first=(m,B,t/j)
  assert n==N0 and A==A0
  return(v,first)

def inv_bound(a):
  assert Q(1,4)<a<1
  return(1-a)/(a+rp((4*a-1)/3,Q(1,2),False))

def both(p,j,h=None,r=None):
  if p>Q(1,4)and(h is None or inv_bound(p)<=3*h):
    return purity(p,j,None,r)
  return purity(p,j,Q(1)if h is None else h,r)
TESTS=[(1040000,34884),(0,34500)]

def lower(x):
  G=1<<136
  return Q(min(G-1,G*x//1),G)

def root3(s):
  G=1<<60
  l,r=(0,G)
  b,a=(s.numerator**2,s.denominator**2)
  while r-l>1:
    m=(l+r)//2
    if a*(G**3+3*m**3)**2<=b*(G**2+3*m*m)**3:
      r=m
    else:
      l=m
  assert a*(G**3+3*r**3)**2<=b*(G**2+3*r*r)**3
  return Q(r,G)

def across(p,s,j,finish=False):
  assert 1<=j<=Q(3,2)
  if not s:
    return(Q(0),Q(0))
  if 2*s<=1:
    if finish:
      assert j==Q(4,3)
    x=lower(rp(p,j,False)*rp(s,2*j-2,False))if p else Q(0)
    return(x,lower(s*s)if finish else s)
  z=root3(s)
  t=1+3*rp(z,3*j,False)
  base=1+3*z**3
  x=lower(t*rp(p/base,j,False))if p else Q(0)
  if finish:
    assert j==Q(4,3)
    return(x,lower(t*rp(s/base,j,False)))
  y=lower(t/rp(1+3*rp(z,2*j),Q(3,2)))
  return(x,y)

def advance(p,s,w,B,j):
  if not p:
    return(Q(0),Q(0))
  h=eu(-Q(4,3)*B/w)
  return(both(p,j,h),both(p,j,h,s)if s else Q(0))

def cover(row,times,j,goal):
  assert 1<j<=Q(3,2)
  for h,(p,s)in enumerate(row):
    if p<=Q(1,4):
      continue
    r=across(p,s,j)[0]
    if r>Q(1,4):
      u=inv_bound(r)
      if u*eu(times[h]/goal)<3:
        assert 0<u<3 and 1+u*u/3<=r*(1+u)**2
        return h
  return-1

def mesh(n,v,d,tau,V,goal,ratio=Q(17,16),step=Q(17,16),nw=90,nt=80):
  assert n%4==0 and 3*n<=4*goal
  assert 1<ratio<=Q(3,2)and 1<step<=2
  times=[n*tau*step**i for i in range(nt)]
  last=None
  w=n
  count=0
  part1_ok=False
  grid_rows=[]
  U_tail=None
  for i in range(nw):
    assert w%4==0
    W=4*((ratio*w+2)//4)
    assert w<W
    row=[]
    row_U_min=None
    for h,B in enumerate(times):
      if not i:
        b=B/n
        p=lower(1/(1+V*eu(-Q(4,3)*b))**2)
        s=lower(1/(eu(2*b*d)*rp(1+v*eu(-4*b),Q(3,2))))
      else:
        p,s=across(*last[h],j)
      if h:
        r,t=advance(*row[-1],w,times[h-1],step)
        p,s=(max(p,r),max(s,t))
      assert 0<=p<1 and 0<=s<1
      row.append((p,s))
      if w>=2000 and min(p,s)>Q(99,100):
        r,t=across(p,s,Q(4,3),True)
        assert min(r,t)>Q(1,4)
        a,b_v=(inv_bound(r),inv_bound(t))
        U=max(a,100*b_v*b_v)
        if 0<U<=Q(1,10**6):
          assert a>0 and 1+a*a/3<=r*(1+a)**2
          assert b_v>0 and 1+b_v*b_v/3<=t*(1+b_v)**2
          if row_U_min is None or U<row_U_min:
            row_U_min=U
          if not part1_ok and U*eu(B/goal)<1:
            index=cover(row,times,Q(4,3),goal)
            if index>=0:
              part1_ok=True
    grid_rows.append((w,row))
    if part1_ok and row_U_min is not None and(row_U_min<=Q(1,10**10)or i>=44):
      U_tail=row_U_min
      return(True,grid_rows,times,U_tail)
    j=Q(W,w)
    assert 1<j<=Q(3,2)
    if not part1_ok and 3*W>=4*goal:
      index=cover(row,times,j,goal)
      assert index>=0
      count+=1
    last,w=(row,W)
  return(False,[],[],None)

# Split by the deficit at 624 sites. drop retains the preceding failed threshold.
def tail(goal,v,first):
  n,A=(N0,A0)
  j=Q(3,2)
  branches=[]
  drop=0
  for a,b in[(370000,39200),(405000,38900),(445000,38600),(500000,38000),(580000,37300),(700000,36500)]+TESTS:
    if a:
      d=Q(a,10**8)
      assert n==416 and drop<d
    d,t=(Q(a,10**8)or j*A,Q(b,10000))
    assert first<=t and 0<d<=j*A and(n%4==0)
    V=million(eu(2*t/j)*(eu(t*d)*rp(1+v*eu(-2*t),j)-1))
    ok,grid_rows,times,U_tail=mesh(n,v,d,t,V,goal,Q(33,32),Q(33,32),130,130)if a in(TESTS[0][0],0)else mesh(n,v,d,t,V,goal)
    assert ok and U_tail is not None and(0<U_tail<=Q(1,10**6))
    branches.append((n,grid_rows,times,U_tail,K+A/n**2-drop/(j*n*n)))
    if a and a<TESTS[0][0]:
      drop=d
      continue
    drop=0
    n,A,v,first=(3*n//2,j*(j*A-d),V,t/j)
  assert n==936 and A==0
  c,z=(Q(2147,2000),Q(1,10000))
  assert c<3 and c**107<3**7
  assert(1+Q(2142,1000)*z+2*z*z)*(1+Q(1071,1000)*z/300+(z/300)**2)*(1+c*c*z*z/3)<1+2*c*z
  return(Q(1,goal),branches)

# MPS integers only. Base93/XZ, signed quotients and low bits in blocks of 64.
def unpack(data):
  import lzma
  raw=bytearray()
  for i in range(0,len(data),60):
    x=0
    for y in data[i:i+60]:
      x=x*93+y-32-(y>34)-(y>92)
    raw+=x.to_bytes(49,'big')
  stream=lzma.LZMADecompressor(memlimit=32<<20)
  buf=stream.decompress(raw[:105284],max_length=300000)
  assert stream.eof and(not stream.unused_data)
  n=67498
  h=(n+63)//64
  bits=iter(np.unpackbits(np.frombuffer(buf[h+n:],dtype='u1')).tolist())
  out=[]
  for i,z in enumerate(buf[h:h+n]):
    w=buf[i//64]
    out.append(((z>>1^-(z&1))<<w)+sum((next(bits)<<j for j in range(w))))
  return np.array(out,np.int64)
A,B,C,E=np.split(unpack(
b"j3;CwE@4C)gXx>~qm(!8}&'$o9V*|u(pi(M}]YbV&YT!ub-@zgDnOSF>VpR4PZiD6|Iq~RhQY)nx^I-2BEKZQ{Wx;ZMkTERUCDD0l8gbDk`NN(5fF^oXksD5/2ey=E :}'|ha{b7,}[nKB(`0ONr!`2Q9`7]FzTN&>ZY'-d$g-1&NN,Xu}'E:PRDUQIs/ie9h7iDQiKX$jiGx|93t,EN:Yx7(Vf+b8 f9J}0y'rDF'M>})}{)I2 Cxdxfgjy-Fa6(G86m'P8#tX=k9,q#5!-  aSXu0.HNd<;VA.'%BFUOiD*K_RYprv52:Z{BM8%sF=AlR&1 5XQ~-tQ:_YP$~[K(/Zv@*4/v>JB7O:5K 5;CPI(H8j>Hkz;jX[G$w,I!D<.PNZ$E8NnrFX$!F,+*i7j$2s2tl9fS4M{:CzF7J7#?o3GmQOB!eCqc,jiYkSMhBn4'L%p)w;*9%y(-^00<Bq}QnC1R]CxTr+Gj9tGST >$*i^ :f9H+-N8P_02sk|9^3@/-`#K;F)0aF$T/s{[G*_zymn}Yr@Z.BUKGWTH+FZ0+kl7L$t-l`D-i>FG6%sfh,U:z!T;OEO#/}?Th#n>4M7L$0 bU24E5B(s49GLN73Hg^z=,k3,*3C$LTV7.V6&^$9A2`L9[kAK3lau%ETP_':Bnbu4Y;)wPxsf&cA_.1@4n;O;yiL`lJ?6Iva'r<988QjV`N-T?Y^LA7-a'I41aftT)4V*5h[3+486Z(+6-1miFKJUdrIchApOvKk;zad.5?M8JVa+[nt|G$]acCGM.Rk+PEj= hknetcTr@U/[iu/96{P.09$JI]3P)s95k<5#UCvD@lYd!f0bx{@ZN%J6e;m_$$d='UHhr9qN)O/#DH[,<_L}J% R#/XGUB$:pdfbchw0FROI!H820 fX|;h67e{McaeP46m_2>i0ewfqI0U}SU(.3,`;wKKVYl]b:2VcDIjHl;Qju0?}a0q>*5vhkaq'dSHuNYhA5ACOrg6Lm~b~3i:g)|.<Z$KN4/MB7!e<k+F3)8QGz~`Bo;u!wABEbnF%DlK_?{jS+$qV$W&qs]Nz6AY?BYd{(} rGUIzCxv:Z%]%FsfOs{z{2>T,^fF,+(_k(~,L/Cfd5>yp9?()!CV:ps3=+h)d47&:GHlxiC]p+eyb_j&o_gphfi]bbsZ;&S,B8h<n`agwaGE?C+o~==l[T``*<bMWB24&CKDxsqT.k'xy,M|BXh5-Ijd_u~,]hFMzD;!jF3U+=+g)M%y,G00-q!YmO%??}N)ax&H2m1=Aoh.q^1[F63?)>T'xXz5!gW=G+09XI_SlO!t(=s6^t=bQR-+9,*3f_PNf+Q-O4wfh)!lu- Naf+qz# HQTG8#(/(*R'F&kOHg]#DKOPTP_WL`wV%e}>?uSFJU%yLOxm^m-t[=}pWQ3a8@CJJRh[.?*{8GD4MKg&Cdo]X_Hu$PfHu%5HiJ`p+xD8_CL>P?*'C;+3qO5XzX4jV-PseEC8f,1*~PlB-n9"
b"%*@BURXKEp7n-``.F>[0BX!:yq;F?9UI&RW`9M:)r?z04FYY[wjo|@6C2M5Z=_?0P&VfYj|yJOZdEGDZP,~i5*NdY~U|'1`tPEtO18AWKZoABd3?cG631Us/&<y+.+2J2P^yH<HRb1< N,bL!0X~jct'X><1pQunDg[i vfi8mPl`)Si{mVtGx-'XS1I4-ES8w|!B[~`CI{XJmRCwkQR*'+`^Zs~!c'51)FUJ33Vvw:i|U1K?Q{)Ej@,G#!rB5Df8]nPF5o>z,X&7Y4UcZ{3%rK8VrW^X/S;4!t@IJYtaACr(2fsC;. .V%qfs9fN&x^R&^5S8:]K3BjI`gf9zqIr9tvL0mLFM'FoOC-xC@_U{c=kD1:m#|aL/d[:X&{y$DRsx@.jD)`,Pyn9}|zTk:8Qxj`Z7PD=)9*S2?BE1?056j'e|Q0p=f^-d)>3hQBSH*{O,5T2;VBq/k& ;NuJCg_Vt;>mUfoY{H#ixII9<QI@m@7eKN/lr{C(]8Cyd,1wjwJE4QFBgC}@O$:91;n9EJP4iGSGP#h+WLAm*;q]L4o0=+'&(x5r}hj=Z3.yfLkVbB 6>w._D|^zbAslDzxK;#>x@imNQXmZ(I+5r3<4L6MNxs43zdNF[jQb+BP-aTv{2z@{kiz'6?0KcJ|[%Sp#3[~6VO1``a|RnLW7X9MH@q_ YIkzX{2-W,(Zy)C_C/XE+ao;5+6);VQ.2<!^$dg9r7vGAzE&0dZSwgWUJB+!G_o$~0_T/@n ~i67u|PmV7>|ufpIT+R28p 3:/2OA0L@fCM.r;tq!G'gvyeRXSg[92*,%/s#[u9YkwdE7:)c9E'qflRS,gg!&DP%*S~;=3hlww&BHhj-w(q?4egwV'TJuI'1d$6!6<BCYK+o#.mH@DrbB;Xu+dI!zf]eRiPn=$|AgR'k*^w<YTnu8/GP>2d9H=e(h69hy:E>G.Mm>%^'#!SlkRN4F([a=Nc6bi|vul`p,Nl4q]Lcfec>U~Xs]S|x)D?0NVark4FTc T+0VS?lo6bc.Z0J1u?_Gg^T5T`M[1WRdN,e,*``#WWC '6yR;e{aT#F$EX;F/qIV#^}UX$]-^m9w.0&hH`|<$uoFD[WiJj>Lh<.s&PSU!|6NS@r%G//Cb>-CT%7UjtVY]cAKG42Fq})c3-6&i:96*W!cS8Wxyy@2zlp4}X*2OK~Q+Qc85,t/rxNR4PzOu09?KYVkKG`CH2'+~tdDsrao<[]nmAwD2AH5.'p63 !X4XgI?PtLlM<BjK29kYw{O}'~}t]]}6v/_arHal/VFzD{i30_OW@v<t|u^8{SZdn|)'>!MXA#]@VPw#E6 v=Sy7|.rH~L4EDP;sq,J/Yhnq&*qvZ!.BnPgp3qDCY#H3?_V+s<7#sH0<+V3a?Ew:P:k@F~(sGjZuomyd[C64xi$j/~79NX}u#NfC$LmM&s<78`~kIxIR,7GKz-Lg8dgzFTtE3+%ymaDeAs$_Az(*R=BIV_:JnMtH-5'ld&<*T,YN{5A"
b"LH,YXz*O}jCdPrX$h L;5YxX,;n9%C',YH fb(}tmj0[8)vxCe2J}<'*E7`K.dtdAlQ^.-&646a/-+}$jo]_K:K'DR),7Xht,6Q%c'<bOQW+$4Xl83VOWdP>`5B|E7/32fgORhGz+2neAw;oo5?o6NFVBM{A@Jqo67sb9$#A|*m20bm4Jip>Pzjlo87KV%4,;>D<{vJU1ND-[8BOWb(/[&:_X`09lh[LW~*NE3Fno'|R]@zW3(;[2RkXY;WuRz!T?zK8H@E}jb;T/@uu%3%haCU=$wa;{RFN%Dk4jD-8MZ2;h?{}5p7J_Oi*[ 3}[B^d6[kx}H<[>pvx`)ukgoe7Q1hx|ro@|ESHoQ`,j>|:B^N^BlU6LYh&Rnho:=j=TF.*;+eK,g@*t3eDu2B^}bK{E%FAK/zzMir*URqAHGaRjg_Z.Qwq)7^,[Etbv]SATrfoknaar@-aOFA%:U=?TJu{07L.Nv;Z)He6!p9#z-vM-$E0R(*L_HD(4LXpl-#>Evme>D!1Pdo&,P0[.=qfpz~khX0~@kF:X>1NjO$CIUu-Z>DBJ`868L{_s8M:RFHKhDW{i;^ hO[V>3[miho=o_(*q-O12>w~#Rl%^@/20- WeEP~FY><xiBk3 {2#oI^^QC+1<-_pS:N/?? <6-J[/}r#R8zq}1 o=fc&wPcLHe4I[T[3K=KLb%v,kv)oT7869-+AnJH};Xg>A'+j9z:/{ikPU T0|$Db?^CS%i[|cPr/;X^Tj{Xrc:JJM2;AYjP'^0wd^KU4B[A`M]%ccEhk++d30]Q_cB>/nkfx <bg&2^cMBJ+&JR^/VDh2~eD1cE7nK-mVjM=Lnvg{z(ej9=PI|@2)gp@tM]t#iGT@Sfo/4(GDe.r!gVFg.IFK]|7{NO0s&8yPsQGx}@`g0jG[z#NnF=]L@n}47o#_s/,R?@`FtNB,vz.[cC;kwT#hW.A@Trc{ '16n:ni,3j*zB$ 1{q[.XK9Lc9zOK$yOmL+to_p#PDWhJ!qIIb1wXiaJ<T-Hb Yr[sql-w5 d!/U/jNqZBGnFN3GHx<NXm'G]Yo]0BK2HuQi2qI4exj:o`'|Ob%O5Z>^XCMt}u7k=:`~%'f 1O;#H+;2z+<r?I%xnlxt-g>fv2/b`d4?rEA=eMzQ9xe_;?Z0dpXB}DvvL{xKb<JpEJZHGO!Gr94FCAmJpg|'g !;qN;~Pch7]Ij,8 -G/Adw|5P)l#w*Pn7qc5C3Zd.[o3;Wl%3O2@2#,OU5$;XM;271MrrhZi9z}`v AzhR#k1aS[7gscE.i6K'aS/h@zD>9n3)}xp|)UuClADhUj#i|tMNnIUnWV.T+N@e'HQ4;+wSuD/T9GMwZz:oE8>jxt]s<t_j&!f25cX+63C5Zh`8ZQ7LQ_Km&C/4vM&}9]Zkcg[7gwV95`x&vIhe'sA})RvMWr683f/qip]ONyHlxBr|!XVoNGXzZS&oQcW[}*ql9f(~S+haAedH%u%[x(CB`-90*Fv#ry=hw}hlZ"
b"7XXTqkCm^L%5CVEc'?8gk%|e9]bZMLB~ gV'Zd@;,k|n$[s!S!~^_UJm]dnTDe,j~$d1*&D68-'mP9Y_z<Ygyp)9kSVUbi6BP+%)E6x$T1[IPWV]eJ!^&u=DOJ$s$dv>+FtTz}nW]0=8Ek,cL2x1817vO0:jM9R'`I*XC|l!fx)&d!{#|3_?2-=*X6W[x(quSh 7ec_Zk)s#?I/@=$s:/Tde+0}q+;::Bj$BWx<dow:FG!?j8NBttA^YaObV5)we>dQ&8K|Cf}8f(4c50E3z3wC2p3(i@'~pNyOI+E0LuK}m`]^9zq{7.y-xO5cIb'|3,6mdQBnx$z1$RGlHj(R)}k,S~tBP>mIa>q&J-J`hPyhBQgP.(JCWhuKOh7X<&%917H$CE?T~|M?je)6%D>wLe5=rAd?@rkxoWOj1U,q@zhOz%Y5~9Wm9|Oo`wrKhr!$05IKdL=a+]6HHPZ./_N4F9/:wJXWUMkCR?p)4e,Epv3_->*v?S _#u[FR=ya-M>.hTE&Pd.2e-`}whhugG_N&y<3UsL/}-x+fGgf.c4o.Zu8WK.u&uYg-|Dx:ptRYN4:fpD.yOh:+P%$M0*Tnh7x2@[gGHI&CYh:Q@~]|iBY:6d Z|.:NE<05<9-|i:LaTE=dhb?o|HIP^%b[o:g/{6wxhFx?~phRH`3J|zFj.j3I$Vz;('bEsX3 vSI+5*Y|G`iB}sw()0Y%Cn_u()[UT{5zc>lGQ,iwCtVGK=mtDn?5M>a/'/Gb*%Hb+J<H)2EJ%e1~%uD$C^%P,O`|#nV/}Wt#q4E7GZ7|pG$b mqELN5,BwEBj^S0pnw8UX[n3Dlq`e+WfrrEvM|iaDsy`v{kg]OAT#qsFoR6<t$+_Q[k8V|fwe4XPp)gzEp6O^hskV$xoAn&C<JY^UsPm@SO5J(2A*={])K3|dEpuelY$!5'9&U.Yp9K{#cpC{tzH^+rm5nT14(WE-1:(Rp@x.=03_~3Ct=tU<BI6Ok5r,'PU4;<?jwD;DE+xy ~{f|JvsXCweuD0DQjWe*[T+FpZ*ES.Opk I4)=OBX (Ex)X*.l/46`(bWRE+>L7jr_JB-+Xp?(I,Z-gT9QIC;|T]~hI54-E1r)8?}@%F|!Fr^r3(I^Tu&,C+:>ig/QV}^;)SPI8$,7z]{9f}8^$I!3 |e5X'ac!XmH@ZRO~*`I1:3(}s74x>-}&:f$R=MarH|a[X4< S+GZ'd,6w@4qUW~xosUx};WHo@ZSCRsY[1OS1ton:ena/u+>12EsXji3;j[Yp|lMSc}W]kFRJn;_&KJlc<L@Tat)~!?9 36U`!7$U(rW|m:uQ&C!?$epa<p#2[,X1A|k?GqRfFdDO0&_oTDl(+zILm-po79+6uH]_,~GFgq<z;5(:4FX^:^oklU4[(2m&P%bf;)cL#C2dZc+*l=@2cyKUBL;J2M!3uBpsQk=]uyR`,BSti^3tC<_tlL~i.1Wd*[>e'Pb#&%gjn)LpBe1`YHWl#yEQ^p!?;C6}hhxqn"
b"8E<h]Eq6xzsNA[}S@&32A=.PE_}6_lOF-z<*2N Z6#IQCZB=XhztmPV%IVEk$.,JF)F!)&HbR~=7tI-@774&`f!c2v5/4|a0aA|*]bi)%S+teYZ7@4hV[i}z%I7{}$`;8hTWXr9`'w}M*EryW%:I8JaS5@Z/FM%p@r?9jLzmfL1C`&0uD.']<0RzSE}UBd$u~+b#:&5I+-sq~.zp0u^0,=623d=zjd#$2A[ >.RHZ9'C/'3k?b;`mGE/ATT?vt#ej.:'j3B5%(:{Tn)t3Ak97=q$,p*b?`;T7lJ-D5!yQ,uED'q3~k,e)tPk@@ZY8SW1ZL_YJ]c^@k<ZU|ZK_.V*Uy0g%p0m3*hSr5s-__Uw@E$};fH9}2RX7'`cLYa0rWj*{'<^3-i4WNV`e_^]]@|,4T-9 k~h364(q;M9d4DkC2]AU0k'3x~w!${jpE]~;V_-+RPSgXpG<V4E^'2Td_m.uEKezg7/`6N(h9JBX->aA:p_QG98?)&_;^IR?f5TvKj*zX=VO[{2MSk<</gMa]-MJ3)4S(]v'iF,a0OJ]ZJ:J mXsM@r9Rq$AX!>4{5gX(}GN,2z1] OsRiR<> S;`.pgknXZDw43cQ;Pm[sK`EUfD%*_G#Tx7mdpV$kJas~5vcb5<xj;-Ka3b6zZF5Aq#IGV$yI/ZyIJgv<~|=(Y&F0)q0h}3o -#Whv`pBQ'uPFYxiK}8XU/5RdnHWpv ddhP#iXfC%9@DN2WidU'y!U+X%7sdB>'8UesD8NmT4U@s6UYM<rl`AXIuXhV;j/50L.|zbN)`S#],MF^|,AwF]zBrn;-wJK71n.wQ?a]3>/N3Xgbne7Pv<Pa-2S2]9Hzp:Li~dHX8{w'7rO}G-K6dnS*mC6cGos{WjX?~:#Lkl/1%`{_<<8zw6S#;Vy*xWmVSGuH9y8),4QZgUZTfC!mu)V~QA?Z{f.gnDY#3WJF^Q|yKk0D#(lQa13MS<(1x4ROhDCYD+DVp:N]XCD_%YtNsgN(U2~<mY58)?+!_=N[]m:h!3*v&R3RQ7f{#Q5R<B.cX``0y`eMKsl@<?^'uP59m:YDQBcI}x]Qh9>:T|gE7: rIm[@H2R2h56RpUP/wHze*~5xth;|^#{<w$T$K7`2NP8-}E&'3])_'_&sh=#R7z5Y%Dv9iorOv2nrdDUq3}-;^ciI'!Zos'6K({QSA& NaUvI!}Z}#S>PQ`vvM9X'7oa>y,/!aK]M?7XL5n1P+SX4k&UN(gQoXAQ40HbS?sIjZg<7g</pg9i=DBp`<61.eqY` ~_!p15E&X;_^D!?Xq=@D':8LwlivG}bCU95^cG>#$yHY(b-`i!/?!=:tI.|>[J6DK2*tXT=qORrfXsY7mMH)Or'G/FTD`SY<ptz`|l`$-Gs.TSb<nS3C|xH]=w= Y4F$9%- X+'pS:{/0zo4%6NqaJ  ^GlxEaLDR7OSES^.6$q.fPNlj]x)J641x(15]YV6B W1-Ep_/r?2-Q'@$lN RA=qL2g%q?{j"
b"9W[$.1pf#R[&,P'jJcs< $S(JnMDmRI*k=stTUTIc[Kw-ini 8~/(RR)}tt:5GB0Vjse:<@9[r~-?^EnPjAI=M?wQG?-m:.RQMP$CS4Q=mkkE2g&|YqTJ#up2fWY}03M;Lg$ZWl@~4*%0Hqg7qFg?q_~t.V64FrPM;X`-2R<e:jsonxbWf8k+3d4S8I<pm-.2Oee1(D?.Gty,8'g)[]_Ud%|<b4E^(]8H%B|8mM:]p>;@jkBe1 5{x1Lx]lTmBrG[^x4NNPK[DilFH_5,k<]|e3y-/tm9e[9,.{`$$;zA1p1QCkJgXP%,5D|tKqGpxP[Xm#O:o|5@P5yZ4dOv5AcL.19zX_ryvUd5Y%mV6s?i#}y0;1]3i{h_2=~l{6,|ia$bN?;MT'A%PEPMV^hK#xK1mx<(o6Q5-}e)93r%~%Q|C7E/mg{X?8+B|zj.?AmPcS8?z`i .^e$EW^F}*WC,ec'!Z[q|BG*Ou,,*1 2%oHoVOne/<+]mw7hT*TUUqry%TQ6Xl23A+GDx]gZ/[^hzrr]~R5`~F9`*`VAg LKG:WriB{<k+<U0~2`<Q;|dK<:B7cWS'p'3FG4Wic^j#1XcM[^H9S.B,k,8iy=8[WLR:J#jJh[0_,y)8`<}H/_@V&;&F5JHFe#8JW)S]b(?cCJDnzM?,('#(ON#To9}}aMg0w5s6IiRV24_*Idro@)_E9.Oz|@$.!Dd1f+N7E^5v2NinRyy|&{GhoYQmAm( *~*?1x+48Swh)Av=,Sv?-ZsF{=2<Z?ev>F+kcpHWLc?apJl8 m|~kU].:%b+Ep0lFq:<tP Rq(IBVgaex`/)&':uIg*/1,{N=0wvk./=Emhur!0bI/*0Y9iM0va4cqe!m)CsuD:AyEO+jlO&}MpngxSn:1qZ% r^8O6jBy2eTlef[ZsV`VDYFEU}(:qFs*8hdp,:l( ^lVym^$ssr-0{w{Dlii3rjKQS~bsN*ZV+2XH=ro}5!/>r0KY{yQ|a&7-p!Z5/ut|SfUavF.;@Af$IA]KG[1y6ueN13ae`RqsxYVqiD8Mlec(VPg0q~w2J-8s}3{m5OLS!`x%ySjoSTws8]Ko#j6(:;#c=F-MKF`jJY]89s+O~.Y*lhMT:Rar$j|$Kp|%^'T;mjJ3x&R~I$P`Iz4M :6@E6@Vu]?b>&fj{0If18BwB< j8ijhytZCK}GU(aVcZt'.t,njKNO~e%CjVm?jCbt!IklE9m:p]qhE/ix.l3txrf(6_koHl:.l:Ly8e.4lbf6B*1$PqA<1p-i?w.<+O:qBd{[>Q*!Ocu(c{Q.2WW(2->Iz-4b*IDm=$)W:JPaQ-0G4_j^MdJ{gnew6Fs8bMJ~Xl16$zWReDLQHGE/lHb~o.{2]qU5ZR/(G$$Mf_%BpkKk+N=L5WM%KS$^sIa!G<AvcqVIj8+bbq`/!ZH<A/X#]/f~k#e&Ke>{6nSY'q&@$KF/?`:vGBZdMAX5[qlLJP<22F)0)JJ-K)Y]gbxNUW-4v<A$c#V}BYk"
b"'4z@|5`EwKpVfP<bBRvWx&Wty>e~h~{d<y+d+1!G8Zhd0]qM+~R8}krq)6UYct|lO>@OkfA5YWOm*dqJ%'xw*S?rt;Pv7c-,7&B*DREM>h$`f6fJ~`F9A+!@XT>H*M~[C=[2xN:;C:nIAq2(kk9;BB4P]ceMTPI3#B<rKP!QHG;:|#ye|$s31NM-c(gh[GGxdWxJ7r4y367,Bp./hO>Vz#8RfuWZ{030>9e$^J>4meH^H yaQXks4Vqk=e|~VnX>-F97JvQ][-B`a,{Xfo!MH-{;tY=P`8xTQ(':he<5nn|uhP8r8QdG9&Fo>~nLDM.6si~tq?`YF&c}K.,|9V0o9T>S1s~vKc2et5HVc+j{)H#~@J^YP?LQp2Z1{xv.ZU-&&[)^<WMu!=Tm6c0(4I2 )Q>ir&'}7dt`:^n&_]&5)jc+U_!fYDtpz&/|6TE=Q.:yo)~^;RwR7ChGbG_?{@KyP_R[W9_u[_Id9O*r#'{BBre.pw*he$>e)aNv3cWtxWbsCv7,1hpF;y7DyXEa.ceSpYDzEvIb51}(Debr1Qj)>=yKqE>!U3Ef[bmXnYdi.dP4qv,cLHn:X=Vn^xc}TVa>]+fZ6nJl}~H*RuK;Wkr*)%Hjx=P,sk>sOP5QPd-X36YB;!67YX]O?ZWj~k946ees1z!lYyV(N m3lGcFNuI<)T6TX(h?SMI[,bl:QZ_'=>=uB>v-jfbLzZ7xq1BVXfdpl48$^Zj*mx/t3pC:`Ucle|cHKIO:EKca]FO-vcSZsEexIUvNOV^+{ZIS`*Qc)Mz'Zmf>0H~,D'N`I{iB& 7^_W>Y=Lx|cpp-U6QPLPzRY*5$esc!;?jZEg9/]0M<V85D)FU8.*3yM-3M#a8rDDeXm>x0(j{.vKTl-H({T1`PKu>i*46y6(.c./'k.;~l4c8X+'jyPBvhqTR{c|V>0;V_5m2~=4^o-6x>yJq>)Js-Pj/qD>EeY|C+uCvHXaoEJWnO;c]Egb%wSs=Ay'blD]f1S4yC2#>B]>(RZD~;eeq?2l?<n4&*F9*1J0];F=TSd*te6FkfZA%EsXU &/U+?uK!3IUlur).,VeTlnfxG 5sV#Pv2Z bpR$Hu5r #1B@;.)a9<984Bchq3U}Xshi}HU4txM&Vj[h8LZc)p+yD?]f`~]0)5d?YxA4^S<m'ZKOXj#HYUay`rd|,kr[G~SBD1Y^@[{@%[-2;Gdn{9}EQU'l&?r2#7BVvQB$3`H~mswm'`S|n3T1_[!OF|;#!6?~_]SxH84y]$q8=5^fA53NXes_1hYpHo%.o$>(KlIH-z)8zAjY)4{x|DgH6; bwjw86>uTNZtcXd862}84}W&VuLA#-Dhz:v*!a4:bc]#]2Ukb21M#OR/`PU]F/kCl BUWISBbeZ;Qn +Nvhv6Y'g|4!Zqrd_6jIPNUB)Zqm#/4{iTc7>.I=za7]G$aWc2VYNv$d0^:cDw0r-^L2o-[=Bl&8'Qj[J0tcvxZNS%@:Oi[kGv@D{h$g^bp>uM"
b".tf>$uH0(6._9B~qD;<5.nDp6gs7, $G@g3c*yG?X]9o|NGnd|[Iv|=h-ymt'2U&)M2T)a(NXs+D1SnhMm-Lk|ww(UaV8|hj:wWbw>>nk+aWpk9^2}{qCb=SWV$jRI|j&qTe}&:*;4y3/9{*@@&;,iSG`be~3)5B|:)F2;L+(%e+k&<MB+X)/8GB.6c07V_R/vwV_4pR|we.61p|g?&vt]vO{ ^NUW,EEf{wOa]I6k|Pr1Rg]~t;]0 :x0|f(mUg9$IiA3J<~m8BnpenDhI?cDLTk?`33MFkc*& RP@lCVvJOHhC?@}Q2/^/~ny6.0VVrt?0lT?uOn!tZmYobN7]Qaq_+}a}*s1V&Wta{L=!C0U/V1X+,pVxK$b$nshcq8i=aPFb<f0=Fz#xm=kPVQM_@:],aC%mltMB,^C#d,cRl;6lwO2P4}r:%[r`-vtiBc>IH3j|[r1a~(Vt@i<*FX KCiL2JxGN9LS`j(ko19WWl_=#b+ B8*=>|*v$S2He3'snM:~8OgqiHx#%E:X}9T>0/J3xy:&~?)5|-Gvbx#;xl&2I'|1[[`y{0iia,(Q@0lu_>8!|2pl@f&zMnOVT^:CA e>2;&+lX)tWZa&M&5GPG&=fpe0f;>O4f{MowU~$^_7^8P&)+26/z&yVn:04[u}?F*7C[zTM+X)[;H<D_Y.ON,#lV2q)w(8VsYD+sB7c0f2{vuT5X>6FZ?&i7@}z@0wp<31<<'ujY?!w'?=w3~s+yV=9+&0-2P{.tyD0hS3ohE`/d;{4~XF>{785(dPTbrXH=fEyr|c`^uPQ7#R,6rc6%i|3IBg.v*LK=Y*bbC<a=Na_^RBMq/gBCtZ{@a&uo%=9H}G|_5#CtU2QW_4OCyB]esi6yx3twE>GGQ{#2237kqtxd~/b@QWZa6]Wnz'rC*R,36,Vmbk{d?NBeYR6N@!<Dou9qdQ>`0:F#i{Oi]VX]cET1{<* ryxxP*_wEw$HTUov@UX, h#s^4Y mMm@!&A[6rz;V-'rej x^HEBQ0W3EvD2VUn jfE;t>y3C0#_Fq6m|#F<@<Z_ x?||y-bd.Cp/yo} @& PQ0nCPScjkDbf3 ^WXsqpD{ykv<[m%^gJ@J0ba&WQ`X)kMN]y02&]&f7/+M.gf}Mn{rPRnfBuDO!vHh}.?*B?<~Cc~}'{fyY`yTrMJO`/w3btY{iGws]cA<&@=v)1}KOPu$!=M.y=Sg+oTZR&LEwK_z+Tq~&WN(S+ri=5Zum`hml9vJ1zK'z't.y[syS^BXJn-KGbR+rAxR;wR<-l|zFkPO<`bs>7**+>Fb{gW_~oT}FFtHzl,XE+96P] _cqCc]*JsIhZsw[/6T@XF4Avc'p$_7`osVqvwn3oEL786nk%Wcj)yoi1m7c+('8rk4WGkZC$A?~ cc^<,RPh?gcR2m&==%^&{JQtW+p!]v#}p>cjNN^tYB!K?[@<I L/6o6lE>FY]%s>cwTJ&C>w+/q$<oi.9A'=I.i:K_s=6C(f rsc="
b"?uAWU``7sCxoF)_e)pz4jhFQDh|aTI{|_fvZ.+;dg5`g'kA,7XeiI!)Z{?IgS3H/kXB.H/QFv(|,,<*i3T_ok'X(jd91oiSNRb(?G( 84yD0D1N*7AX}#=c* TAgS6(?9&L0toVIC(bf/Ig;g|g0a(7!w/{$)D 2gh|oWCENFIj75yFVCG|)Kdb> 0B5^-@]rCnIisMfI0.')4,jB><@+0N7EU6p3l?xwlsu,(C13E)CMT5eSe4@1sEA-[*H_&z}T(NYE(bXXfpA?lllYv7$~3(O}2Te##==I$TYto` |4}O`jHI99@J]7h09s1yU8RpJBJ9`eDG36IQihlZ5m89J_Buze+e?82At7 dILjcZ7Io|#s:@r'Zm~QiloEVN<_X~RJmwGsX^hnnh.ux#5e 1nY(SpIB0WeKkX2}!eE(<GY2V5wESzZj[^J+W}N/}nEH5 $3M7Rlfz*f2cjK-GS|o25@=|#LFH.}RT2[tsz)-f;UzdRB_vTg2Y1SOe*u9qX&QnLA5^!;wL:8O_3nb2H)G+9-klYc=`}@6PO]#*5b2.hGDPw>J05GW(md0Hn+926Q/aduhGFN,u7.'$y5adw+JSi!4/2-|0%CRLcd*ixCS/gHEAd1G9rISvdNHc-/04GSev)!z4'}PKqw=ImFD}`'$'ZAmq~IN^RN$B%AHF1RC(F&O@~SBZZRWn(FH#:4~OEze@X#$ RL>lrNcV|5D-sP.e|m_T{Z1:qI&#<u>)&`RAtpw7$GhwS04*pE%g)U|FhWGBj,&mGQ0k8NRw}@of#x!nqxVnB[l}U`9w.<9h}s/rCT~VBbeDtI!>%gBI,AyWOgUyU~2ZCqC9;-6fh_zcL=LTvnj:']I0jst<~a2@Pr<tc12<IL';):&Oz: xhC%~k6bY~?`h]Nfg5D]Nyl'2,d~<@Hv$?BD}x!81+bUDpF-^Idz{#zzI`VUgGxkG[[WQA@ExJRe-bbK7wM}[{ lNpWJishdu^i%c%>u(TitibL%JgnKQ@/q.X1ZI3OU8FrjQQ=.')1u-qzkZiV(U4l;kzL4FzxHYS8[fK@BN6i_Uc}:5!mI:CtGW>HtI'`.?rj=Yx2zS-1Nr>u={#,K:/ZvH^3xmD|X|pL918P8748p;>>;y2:Z,W?X,*}c6.mLrSL1/su$C`m.dgC]FBXaR{7'&^;86uMR<QiV`skv1Z4|f#%NW|S^fQF]V',N7]Ahps]zZr?(zH$43<mc`{Tb#qWj%+~~1*kk)s%rg_p3/C3b[)A1:gOe2$vL`gY4A6d1&jfgdg;/?YynyD3s:3mqluS(]8#e_7Skf4c*RW`R;jgBUo1I-N$K}_>2 ?]SEI,VV$R*WmN2E?t,IR53'x'6rY;BMQikiiBotr~MY{P#<'N?SKM/&sW!9C^+GeJ>IMm/8$.1lRDPw&S1&xU8_k>]/[O4*.7!5yP(eHx'=Y`1^p9=+|Xkc]BxSSe&6rR-@=/PF5ltV=v9=x9A_-VY4wP(@GXZ;93`6)~Zy*$"
b"dp!J/2@rLV,VNh|Mut);/(M-8:|SauT3>DS}SmL4}Da/Vvb|<1Kr.z#U3J02*)',b0n6(5]r2)p9!E'@K(>tor0>QEAb8QI@>aMhF5k)9@)*,W%8X'BFFQk)ew~*kTOLtj|+0e,zxhS3R&Knf~2pr9a|/L{G] >t@<J}ZWfv8'sn(wLkLGO5.8q#~.U=9qTVS%ChLAg:^gM!bJoB58Lq`|Uv(n)q0x(^yqKl1?geacHcj PM0n*kh#NFlFz}Dh- 94XE!U{~_`,ot:.1]-{2?iajRJ:`0.^DNG-No~,wF]~.'HeQRL',2G=&WTl9g#?}F'+CAQ.J*?8$54mtx)$<tf,|lWEmruMVSdXP_#o;bx0oyL;Yq]ox=N_~(Y2!-zrGw_|!XP]wHNJ@L2B<[iJ}`4FL>celoT[&&pk*$9m0D&YH#V]JmSa&J/Z;#Mw8V 5<o+}fSK#,{1I?huD:[f^Jhv'{5$d>Wb@E@uq%)gBm%sk]#&r.2wkJ^qN/,Hq~|2/P5C]W{+{78^#HF2gf=x)6$Qj#0jD%d7j-=o}k>&XU*%b4MX>[W])3~b3.2r3!C#'vR-vzA3;Z]sn`G$,.*S!txOu~?SV(8*QcIkj[W1=m:?7=[Nw{{UI@!b=WP3fNdIk)wLQjEzthENd/H?KpidtZ]ynDe7n-i4VbVAHKMB|FL<6+</:GsSZ>dL(TGa&mF@x:9+JGv1?{s{#fu)4og)h7,VUG]&k;{Ish,WayE7_n>f}|UCt-&<t#lUl[3]b~f@r?A|0/oA~Q]LwIH4N$hn5e-JmB{D8,CSFp@p%dJ<S%:*[*##Aj+P[bxP?6P+[LlxrH*U(Qc=F{=Cv*|}y+erw;A$nl`UI@>nS<K=6:#vY&'f4m#-U*5^YKHdTG$;?zXSR<4$Ig,P_H0O;X9d>TF35iP/aJ'YilkQ2)sP GKzGKgn;O4QlJhgvm+RsiD~;[O@U25W&]@0Wrl[=C'RoD[Zy3^+#.1K-kq>{HR%;UkxEMSh]hb-w])pIC=d{xRDlj'kc.q](;]MWd-tHoWYtnr{e*^}bVmo#W |Nge?*%9~qE,Vo`M9nDvb*2}I48TAe#JEH>u'xWzBj*Nxv[0CAJ=VNXYc9gQXtwm8ynyUa66C)LWtXuQR|8!}8dI3*MCgp.v',:AkxI&Ryc5#3ZNF2f$?|{NZMDM?_+c:FV6XyMy@vG&N-U~,(|DQS%UJJ32NvsOV*#} WI@_K&XDQQG<y.<GzZ)7B&)q>h,{).-2!)f)Q/cV5#Ba&[)gC-Z_(XPcskCADy$N?k>mv3%~q)SG69u5%2S~egI1{d?|!Yb6HbYW+Lc)9~{K6~f*^KP8wG'2,VbNK4J|B'?+jECd{HvW,_C`hXI,b`67PQW7a^/X&']m?@y_=G.4D@8=O.pum~|`w$oWBy!S}p9hQ!b0Pb3*(10(Fj7_*LvgAPo6OPP#ltY?[c zGZ!xb[ylSag*zLAmz'L3QUQU/?qa,= BGpO:Wbg!&}Jji!kcWM"
b"GG`97mXZ{7YBqj+TwZ&'N1fbE-JcQKf]b7ScK&wyY?{zMehUp!uwG&CFty6=b#T}f*akDen%;{:Z_!p(k+SI:OVc/oF:PRCPh2-A>1z?vA%l^gol5$Yw&Ij_VDI_P.AeJ:4:t,~%i U?%LK_K.9pnO9mX:5I09g(`=dHSokizSJVj!+f,Z}:JGbc/(nD$F$KFZF76a.$Nl^2NayM0If-K929(P6wXmINU2rgM>wR.[ bAy!<_/iDD{g$eY.$PKtwp*@v<-zw#AgEnps'+]gz6p$UGhDW`Dq v{j@N~r6^LIH0#*xUq^~G*Emn1LwRS)k-sWp#?@il&E7q{4ySypjHOML/CwkM>r^C6mn5Jc<Xz$1U<!MDjdvPu}v)RYtv-E.PUwWN`ycxL;^~+:~KQ%7RgdRUklSq<cA+IiG1K|'v`NM)qeUoC{Z6J>Tp.W`F&5QB#UHn?M%Jk7Shml}h4zfr2{mX9M9Kh HbJ$~!2APS!i>T7c)B.KV aZ'q7Yak(pc &V,3&kA. Jud6*Hkk_Z(Gy/u-qg'BNL`Y8iC!WTdX:;45zF~flXsCD-0A>i!/]w:Lsu!w5N(4,;WWIe#Ho8G}u.(ZhsB@+COxqWUl9ZiQ;ba:H=B0F*@mNx:y-kC)hGCwLL-WHH:{/7vCYBx}p0FfFXwgq$Zxk8jNqxoq<2*SM|O,!TvqNV)=yvt:3TNW*8jI8[]_T[k'qlX[,RdF{9ddp5#]pu %M8YUh_?1}Po*94E, U^Q4w=|tKM=RdSws&eRQ1FusvDjf{@$%iOC6#P00E2xL!bUi:K}+rcLb<fy(4y3|^Vv~X#^/UK8py5O.42bnS2~tX?_SvSZh*yPV,VrTRbb*:G`p~wim[Z>IJyVbgG^!9_]De&EMG?OR)}fh,a4#o(g]ii'Hgi< ^A /s'Uh??xgWF7HE+#CL*[hk27)=1dyX-2~`Qcfb^Gjg7KB.U.23)+hIfTIwrH@R:p3D;uY~vLrnNzg4CImvuL&z3D*0=};.C<%eHdMV2VX;>8*<v.N#`EjK'99Duip^Q'TK%i8)+M}vEjt:<2ath(pn).%$H~|Rop$qUCID7n<C~UHHx{}r(S$@J&[cR54BdNp*q4yu0mfPl~b4U?[8k!uU&|CI=pe*~sU>[#3Wt]@@vzYAK|rk_d4m~mLGxH6QPmeU1J~6gf@6HCc&p!j[{_4@W!U.V'MZWZ7YUe&Qc@uEr;kn2:)*i**vp:?eAeO=nqQ+kNR=6vl3.iQA,(J^78(~ M1ah [_;Mb&W >7,X#R/][3`j+I/QwL:3]GQ/@hDvh*0V-Wa+?k~K!oi/p/iSx_Y)MT>=^Ue;Y,[jquk~?)gQOJ)Wr,*sL@t7_2fZ$~0^2K+Z~JX`)l[xfYnc~cfj-+i.w<C8*O =53_/1~c/b.BQ1Hnp8Itc-mA-w_&vXq7JwymoGP$hG?)2=CMH!t7Ep3psHm$q/;QL:Z/fVkOy=kM,ifOH;*ffuIVt|wWj*z|$Z356{$Q!q#"
b"F=[5^BL[+m4,NIIf:wrG*.-Ulmj=Q.>!H>`V1Q;4D,E`AMB!GjK[XX7_~O>R_ B@pxUwa-J_n:phM}CmGa)s;YMC# Olo`AF]G]I&!sdNA^ pbbJQy[@[vz'T=>L,X{Bw+X*1D!i0,nL ]r15sJ1Crj@AO~DVfN{M#JN&|qb]-;FRUxx}Q~pa-(;N$SO~+lSTHPDXh/|Sz.YMC~LR/9DZuvTQ x;Z><3c?k`{#:^>tN4tBmv9~WG/{p^64LZ`7o1Wv5BX*&L 7OHV9YCR5o5b+tuA~foGH~PQ%)nrYGo4f^LhvU]:{BHO>qjaNq <OXaKa.yVnoL@/%,+R~nBk*3mWBq F^om;|EVK1]/mPKYCl*YmlKIxOsDRToyz`K%X,l}MqG~KUv$8ZiD%BH>Ng>8:N2FH!MBdaW+DE(7QSL$d*sqWC#H=T9c9FiRcde&D@[aM-'gMc4 huMz+/xHXaKulk?3s)mVd8j+g-&1-2QmGCJsB p7G`c!5obmkpLPV/!6.1}8,f,.'3D+xvSmngSmGGmpk6|_jLM~k;O?h[8>@g[Ke{2PrK1>FCnfUd~w;z7!}kCPQO@`}1@zn4Jm%ySE8RK6{FL#}'xJ)_5=5iV^KWk10ZOB&m0bS0,Pn<Z}kW{)*(9q/e<dZw^YCn~Tlk{Qj6Pf$Pciq3GZ{<zGgjSH_?';n'T:8p_2s6EBR,}ZR|:;4fV uJY9uE]d`30Y5D+.,CPp);lT?-v%5;Z&268 Yl9KNc6/NrZz!u='36bcXW[N?P|1m+Ofl'!W}jkHfw(oe-tEZ)FyZVF+?=&2U1h,k]M)8fBSVjRD#j2Syk66}@-k2PM,N2^b]g;PRi/} }8jnTZ,T)ZwV$^H[R12Ag4Q#^ @hptqnjQP=D_pI` !7bx#.f,We&ev`P%t^(<gWVv@(Kt{que*yU;ye(DF-QY<Ncuc79IeUp:LwO7!^z*ep<:H,ZAH$<2Pq+1f~F&&BTT{v1;TKBV<`FOu}C3>L6r-tBisiB8`B[!=H>*[:S V2b5meuWcEzH!j$(+=2N|.;$Z!^4X%A_D{]J:@^,p-Qhu${<IwwwvTIeg13Wh/~G,Tirr!i+tHr4dg[Y@Wq)(C=t&IoMF^(h;Z#.IYY^^7}U[:0A.,o5s+n@]t4<!*J{2N<y^bJ?/av5)ZdT</WC%8@pxrnzX%o9x~qalJgX&,Q=>D/<YYs5CffkUIC-N>gF^jun.(c=%zcqG=>aFwD%~B>DtTb^oeY@M(Lt D6)s :yXl-fayn.`D`0B0>]1x;u^ 8tHJ),^~4Lqnm]`plG(Jb;$A?dB1W|%@T3tU~M|#cCRPp&X^bMKG5LnXWv^OE'EU[XQ2B6(9~lzf68LNfbK5IYMA>iZ_;nGn[ZA!FOa&Wr_uc?1Y,:;l`||QB#smYxNiF8@m/vbc$bg_'DD3sW&pB)hS*P#;cII55OJ Y?l=+$D;-FNUEha_*a+|YS<YG <4qJ-S:n>g10d6'nTIzGozC+]~3M/5Pi"
b")d%{<gbztf<qa7iA<l!+$$sy6lnUlz/bn{|>Kby0u#{nmiM|niiQ5V(>)ExoJ^w5yPL-V!>0I xH-lApP@R^KJZQ5tWI&1.}|dfN3}`(~tEHa32[^*8H8 EXhEhsGSz~5$UB KHe;ibfyC]|x%adcf^#v?=Qv[o$8%+xEl!VgFC|loT`>~no7i|=LUb)|{PSH+I)SF Q%s3D.n_ ;[hI?w*:B^dpcmDLxlL]wE;Lfgde)}ejD%p~j.`4GX4]VFi'~/bEE,Ze/#L+,'] `03;S-4N>[G*%b5 C'|=cD=^yaS-@#'<s}lM~S5v_c%V`JB#4xrqq0{;X)):nQwQfnxD|1eU^D>4!)@b[9+^ 2{ji%oJG{c1q9s9P37tcD!0@oP$2xM-V%BmT v%wFRWyS*feqzWI!h)}.1q4p3sU<@qZ8~ L/&%}/Bj@_H*cAto{%~{L0>b:C6N[=3O57OaEr_q_X=~wA[SC{3|0=Pjg-p_;rlcfeUsQwG<NFwn]zX`V<p1Z;)c@-*2,WsrT*'h[}&)L%2U$-m}f_KtM4;K.3M]Q:0v$_jKsg>fy.6/Km^sU'QR?b*zH.-qb*&Ao%=,Nh;VV(Mu/nc22DPNpO24M3/SAM}B%57p5wu})?&e]h]N0OQhj<:CT)')?Wf9RYo a%)[/ON0b[:;b|,&5}|2M8><|&Z~q5nYG03*E&MHHt5rGuX_sC?++M/'V^th'Ba(O?jWjrG`(1zLZ}? [wj(=Y91W@0{g0IrJ,i+l_(X3MdkRrB:B>+A=Wh?E]mA'@ZBkw0TZVq2Q4gmcTUL3GQjP.#e/|cbhD!xR,4vNXSo)+$t?]7G1NkT%F17O}]qrOH9Vs?EK1X(+`qbj5S#Sum|y['#<Q3eXq6uVJI4(ph$C$zx5#oCoybn @vPWHz3,{faGzvfO$5f?/S3eH9S m+6eoNtzG5JfJKpb=!ZVf,-'i{h^JA?0k5x)wx1:UJ^[JJF;l0WQHp CT+NzTpsbyDFyw6]%q}}Xdd9PwOo+_ s|LE;&(,.on!vj]jr<XSmxojzv[Wb}RaWu1l_||Sr#~NLHM?2!dusa1}`>I_2<IqD8*Cpp11=BG*~UJV8D'|O}8>kxpQw0|{/_81yDdK,zefci]#8|S.A?ki!sji&Ycvq,fzwMQ+!q@0--1Z#~|s+;#uJ{wsUS*M/{[L/E~oUr#G|p;,C0.e'[?uz)7r=jem<[sm>co|aKBX[cZ_L[PGeDYO`noY)n[|%3P~q697h26i31p;KC#-{>*8q-IoErLhzqr?;xY@a=4lSd!z8pFw6eLsp8(U?'r ^h$r)JH/RfdP4Mk'Q/kePe{G=Puyci9k4mr/G+1{e_D7V;/jv_|l+aXUF:_$I;jUunb!YZ~8*bN3[(h]3cR_{;@UVGR4xNyLG<(HToK>j+'Ndb=_RCx&I##xzSqOCcI]x4*nH&JGHG0*sr+/ey#e{'&18-km76SA]u;Ei!U`9B!,/n%FujOscU4fr66e+/dq`,Wp6"
b"b8qb/D C^>6-J^r*Z+'-=[;0<[}|WLh^rwS j3%Nby7&bnmqlUstvjO|6Y+<G/gP]}xv0Cdsn__s1zFX]zL@kECfU:0et9w[)hlue6g2F!O+$@vZKtP4q)xC^u0~$d%`.xXh5:8/$hi,}Nl 5>Dlio3Ug4nk>;&[2CE!.h8iFT)hTOZ<kdvJWPN&cY{uKHj| J<EM24OgYn[,j.(O51XbEua+!50 ^]N9?{K:JW>KE-~v(,j--D@BEQ_oY-@lkb!2?TS1_9r'WqRL0jRv3K^)?^Oq-rTG2],5GS,WFPJxxtLWW!c,34uB(UV:5py&}i|zB8KbpXJxZJEQOyZNFLR{^o^=Jb#gQ0Rgw+7r@#[P{q[[2!Lb3Tgl5W3<x2:77RbGeW^KX=Q^;X9?Nbu5n6#ovtUEOay6g/ZulqGNK4JqH5vukRR%za=#4^GRsm.GW_-S6jc7dH09d,z]]D^j7rBhe@1@jyD*'w'.w;3!c#gSP#jNw;i1D&|vg0mhE@E/RGw3^xLjS*~an/xolP#~,c0Kh6Al^?x5?:,A4spKohGdhR[(}/*?*H^:adsIg%d.7'<T*ct,m_wU3y.6tOA0[3/sC8TUu{,N=[p)TM[Xdtni;3Y~Uv qO(`ZO}xWP]iQG[5r.'V(/LR=mxu1/{q1mV`)^Eq:Y|21QB#4k<&m51+O1Ios($L._o=V;M:[u.8*hsq$|'&}Nq4}|Z>S3BJFHII5A)3!Y1(p</Dfn6xq#d%1dJv&4 Y[&#!vGOBohAyo`[MV079AuP:nb(ZM.>9:R2@no2Z:BTYA!?%ZWzmmuJ<j]mm5$u[I-Dm/lb`>_dO %~T{d;'n(7>ir}`u(m&eua:BDe4XyE(-['h+gYtn<}BM?/Jpb Kz H,L,S^O;E*{%'McMbk$I3!E'#t&^a0<wM/IITc$$!]D$~{4XXE5,dVt'H/kfQk%aS*1wfHg:M8tEV46PhzB`gj#b,*|Kehpl>4R!<B=YDU732KXgqh8!KlJq;g6}&vy[EWj4lC'$hzO9+{+c5_'lNn$)>qX~*NXz'*S=vt_aqvA+75P{Hsa4KK!u}>}je@kyag7~:tLE5D[n;.FjJj]`Y}vEUZf_GL6_vyq9Ay@cd o+s#Ld%l6pa6%# t[[C5oPS@GyTh}e7p3J+Ei 0Uh>:F:NX4@m;aA]:~2!dO`D$C04V'TEwes_kM7P@+H~VR5h_@VwquQ;_[Se L(p<bFoQ!V.hOP.}pzABJJ``NUhL(t)VQaoCF=m-R@$RZbdj`O*z>lOV~j5)|EOW@Zj#8{fM! `.:4.(+;E5qO=b-%+SpPg;BNd'OIii(VVNWO+D6g$LyD.&kZVbQ)Yo5h;FaBqN^N&R7mlKaF[EE;8 XF7Og4f~qn}%R?@U|9#4X2R5rN] h$xzaj.cz<BVQ7T;tVbi:WzHNmvc%vnziQ-^WII[xP`Q3SNgZ=$ti5g!AX& :X[iuXmf(b-zC^RD&YgDU-C0X`y5%f,`.HXv)Y7c[Va.7"
b"<kBMilg!FV}6i].'VA}b`[%TQrDZfP&`ChIbud-<Nr>RZIXr.m400n'q`2|J.& *w ZH310tMLL,|ged4`d{LT_LTaVD-Yx&k,Zr5V40SFA]9kBqv)`>3[K.+i<3)?3e~v96`]x3F9NE^?b8eIfAw{1gA](eaWQ6Fo!T7jg>e.%IxNnOJE-K>s,V#d5,T}&+uy4M*|TTO5hcFI%=7#BKEpkeq8`E::-FzydTXDQQN|lep0J{a.f=<{,;MHds*QHhw!n0EIniV*I,WW8UJ8zmzIy,=7{:_*S(BdmE^DQPRy8Ief|Pm%c:6UjuFXhNyV.xh|J=qUbc@$1K./dL1)x#y^!c&T0Peu&`:&eF;;{dPdI%EUsbP3y[IXk$K,BoG(BB<XO)0w/ff3UY_=vQ>a|7q'[WXN&XQ*M1~z%j!I[aHqNvp,=PL2n4s=W|-)VWvwZ27kML`8nWK*K4T@zi`*r| f*l`Jv=^Rp2%chY:vQS?_Mamu]9k+ru(F/(p%Y:(O2IOoYXJ{@I:^k8)B~.l0~YvnAs*8Hhd4-93LHKvCGTA~_edj.LzV7mO>p]G[80C-,#.:PHP}GcQ*Yj.>OqU%+M@O,8#t>P2cLuo~ C*bNus49b/J.3TpjMU6:RD:H9>LX j=`hy$w1])7x|GcP(b00^W@rSUkjkU;%uM%P2ntCS5_SGc+Nh~4nX+cH@;wg^p[/[{RoRoHe6,ADt`~5g627KA'_$G|@seQ`K.qpO$?WxwE#[*;'q~2DMc7,;dt`gB2gCP14gFmL![H1--lkW'r]y,,PLKq2A@qN$#szwi:)-C-zeG/x]`d_w@yUwMWO;[tHU^;YKC_2;>y=_o5aBF-$C7$`Cn2]i*v~TX4(?s;Sg&@OfVZ.ft,*(Ro{K~e/8gHG'rci;d2>]O,:'?'%ohCZ/WU`~gHT<dUWWN*,  qP+lD?etB$7F(gds$?U5M(PGVhi9G]5^:w!6DRSrd@3N_;r!drLGYuErptwHo/*&8_MR g9CK{QkE(/5xsGP?QL<GgV!B}fV&Ns;MkfF%Xfc:Lm'ka9L-Ge[}(CxCrs^u!TqB^kp)fB=hDaI/X]tei|(d7x=C;Li|1Iu=j>SYoNQ!H`6(@IC&%bAU]-(>q2Hz=:imv#?^jFp[iVh;y8M6P{4=!KH5xj!T:O]rLfV}$(LRR|eX6;>{?<`6)Slt}m5nR54OnV'PY5}bg{lr]gDY*VUnJB0n*^~nN'e%{Wd4(!T?L21mbm@chDX{eS('PEnwkC^pu$:V]V>`RRn;&,+g1u?I-]_E% bFi(m^rUKMhP,*'ZR_;Mh+^.nn#;42.?%qTA=SVeK'Nxz!s0E*1k56'^p1-B$-%X/w!$ gT58FjoRBB~ySQXZSD{gA+0g^)>sIqCY2HCAoal,E=/Y3@`T?q(ZB!L!S7vL(,JPv' MU1THdrt<:nBaY~!kDbbTuPySJPt75dpdybvlB{WFjNv,oYs*+#CB0>  O(ty)qS>4%71lUwN1L$%uw"
b")BTX@Jj}eC9a`v.3?y9~LVy'wV4zT@9VD88'(4POLcK--AJq3y?33^)KqXBW2l0pTBn&9EV2AFCqv~bIvAb{O8YX%~<<Z/9!z1H';9KL*!n),*cyR?|kz+BNSXJ>]uR0'K(.5M18(MiEZ`mWhx|N[E!jXM{qXHp7!()~@8.^|}lf#RZr_a@:N7hKoPXCX+N{OF3QGkjH(5L|BOvnY;qOm&n=4L2[o*Zh/4;^X`>i>|Z8x{eSF0MlZQlt:ZopP#?|$Q6=H4T{ f%za30zk,v/ h'4&U^pDoV<:J|9C46Vp*QFO{#?<Re,{)}hc~HBDa5=nx5c/z}A>q;ps(-Ek#bvD=gJce!=T-5-kvw'B=}tbEztL^7PC9K|K%BiR#yewSNI>Mp6s.7t1Q17M G*'d.Q>dSVf,m66.?x3<G5;aPPICpI_yzt.=d9HivrNRf/+>xO2$YN*GN:6R]jZL6O[vME2;p9aECY2WEa@20yi~eM8)B6bP5aMzgPTZ|wr8qdL)U [^*[R4YBIZ(x{YZz[d)IE2H31P/4OIY]1NIFzKf i%]!$#N{.p#WgGl]0*Mu87Rhi{.=4eD|6K7~eX&j$Z[%]3<$Og`Sb|k.axvos^f!,(#SQVmH^Uh6{ZIN)[?Yrm^0)@.o#WHtlZ(;v3f[E6,YE>:>Y_@@a7b&%DuQDXRzU7Iyk&I8S*sucep)9J7`|RY w*1y9xqK)m+^{bxFR'[NzQOE.B1Z0JC.XV-QCH%V%hKRfIz#,Hh:b^*]w!Zm/(E^-?Ti%C7X-x~?EW7Tg|^GekAC'23dJjDRF=(f9Mu'2N9R.~)K^]p>>f Bb!)nW;/4Xw$k2RIV4$^p|k/I:{q`Be2UFVUELWToPN:W#0m2+xB[?cKf{Cw:FCKZEt1d{C0fx;NqHq-P9BJv<Igk0Uy+x+~a~t_fM-N[<94t#,tr;D1x0ev&b`MYjT=*uI{pH`[eMJ/NP/Pw%4nn7d_M;CZk0VbadzWSe(<b-Iv0m)1<eK-Hjl%ETFcZrxES/j t/1|8.nsLY:/xC&>-}P'0L?x>wL|h_k0AZ9A7`+x}B]R>{>*RMJkg,5jJ&Y>#GyX2}B<aM0*P80w#XrG_t:gMPP*x.Y/VH^+#h3hfcy/4Id Un<4kSzEC_'rQ:-r<^ey2c.F`'sPtgaiZG5,JJG8h'{T/1yG$Fh:T_( $F$HI(2a{8q9_RV8Cf^*B:(nB,wUT}[c)^8iy!@C,eEiq:3w<9TFV%lh8Y*zQESysq1Pd`0HN!D;qba;l,4w@H],oyYdAv-^}H=7LM`p8UFh:s1#!Gr5o2cL&##rIa&h'KQ^Ce+6wHQ8OWFsqhCq]BHns=`djr~>z4:u6$l;?[dmDDHsqf]7)C$7hrz^[CK3pukNQ-&MobTO<?:XxvRf@?&JHrK6%|^7p`A,MyYJSPv9BUXM/#9-VQlkvsNhrU]]G*uDo/}p1yMR}{ar~6t4!dRET-MXRk#w'O}N~~e6,T Dafs`/>[o;ahL%CU*|"
b"8!xWi3jRA23%8+V<0zJP@ /7Ggdm.&Nut^mUCv]>uCz55@W*;l-C.T@3umi@OL`.tr+A6[Ath@bw~)n>w2*VqWnHa<c#yoVb+hR?G>.~9wM-=6cWCu7u3+6B:,oNF oRw4<K~4}?k%qY:Gd,y ez~Y7Xc5SRz) &>C-~qA~E_:4{7r+Z/W[Y3h{)B-TZIDsP*:,DZKH12_oc,lgRggh`ZXeH,D}%#Y-]?  I-p{9}M#O_ra[({Oq)r DcWBTwFE b(G:A~0w<K#zt+)v)GrFxKWD;&55:{cy1c2IoVQ;iUc&UO3jU0C]vY8:sp=Xu=L}tRp_Z[<{c!,6x+1.h1XO/P~_qA0UBaJzBR)&xa1d7ufce1LkYI$arh}z}H}`>D}3l1yvz+s#gQlQ.$JNFtN^w@.t`A>:~ S ip_92[^$2[L3Vi~v%Bo<=>qq|jj&t,<Bw+d:$Z$7/w dI{z8P~WD9|WX4f4@ie:)S$ Yn$n8eZk,Kv~rh2=^z!suhU`IZ=mD8G{n[!KSW@k}Umq`CcHbOV,jrHhB'$UJgv=tn^Jg)b1-?Gym8CpUW.8?[?AV/@JIuco8YW?t:6N:F`+C_JMi~UzzbxXg!{yRx3Sf6*9sk5>JenAsB<GN=F7A,u&SJ(blk8/C(Rbm{4?E!Rw}$[^a+;|:%br-u{uyA^- 3H|6@Z)&6A*L~ds@4w^v,3(Ha+g7x.k8Vg>9QY=t%e(n7xd&f.RT8fWyzX~4mjUo.*0J:mTNy/,CchlNyBzvnb+VxF3n;0lbY!zm>4s:YC(ox3T@[M,Y#$|YPpq(CgZ1VHG$|`e>z0K*)kp(dq0nq8go6o$s3%=y(fYL;oP@N>SV/;^OD:hdAnTl05G$@wVl>I[`Q~Lms7uF(k#|w<Ev7Vpe*,G?jw<wE>t!NRv0ZB{?C[M-^CMmwg_Zrhp0{B',@LlG/>}%N^_B;!_-y]5Ej Z|pq BP(?=Ac=~zn-o@|?>g7sv>B TTcFu-Z`/Cys9A/id `03vT 0(-nRN-1nOFfBiL48o6oEui1}Q_A21]cr*?_qzmh]k_239mL~I`HJp_1T;(sy'gQyeKlg?5BT#RCXJ4xfnradH`gl$5{&&+{;JR&7 &xm#&v4.<zwYgZ,N1bV%aNwbP.R))OrdaMWBpwNNwE_Hh0crP>X;;a):V|7rR|zZzQ@s?asM*aC{5-I{Vd*2&'zp6R?YL:v()+0$^lw?m]V[w.Du!>L<C|@|/J_{-l`x+rFM 37wKJLNEK,RFqe%Z/mDGdZ=igf)+n.0)K/s4|J( 1'F(9^V$1hh^0z0r'%}pt]Q(~<zjzw9NkEgl07+=3RphjCD`y;D?$og}l:S~X[HZYu+i ePy()f]nPU!(r<7$x+/4*Zxq '=0OhWuXClw>39Gw_ol1_7xWGuQhKv+A'?*,MBYu-GBq4uWA0v}`Wn0U2pf5.Qq2W{u]:g~ul7+435Xq`6z`zXhr[V]MbI{g&/quxT,pZ5b3iLn<%YPStf/PQ<fx"
b"T!NiNXYKWIgFa' 1}f5?TdJFj+|FXW/X:Z`l; )Bl~/yrgDG<2wDb/`&v%+q.ZnW85R|2^~/#pZ}f(DbK#(]+K9Gba,u{,Lxr*63;a?c=BF'HEg>oRADLg#q3F^ Y]WWUL+$x>|O8[gcNXv)k/T4~t=JbbU,iJuL^/&L-:>Z<Q;rJF!:5Kbg1`Szec>n~jBPK4r766 9Nf-z37UF~/5)}xX.C)HCr+v_j|!nVs~>~Y7p-)^rbV)oarWXM3]N>dX6&&UktW`JHyl!kTf?k@9?-kNQ&snk)6|]w*xC=To=W,>#.|&?gil(UYEY4fR7z=tu(/n.$H5Gx$8:OWx12HVk8eM#acFyK)@?cDH|!r9CB<{Zc7.a95qgWFq8yH5vA$(`.HMUcwdopCb!<]Y_@ox:aWuYW:yc-qbu(Cd?X{-tkj8}YM5o;LBYgrOHk;~K@wpZ4%HYwj.YQoZJ+ur-VtW3'*4Fbe*]Jt|5h$GDC-D|jcU$Qqldvdombo(M1:#?SO9D_|4E.NA;l*Y}Z@NJ]|WW%oXRzPL.ACXGp6@<@hpQX >,pzBg*C*}8_Q]>z2V_-I7SO_U<h$5Z@gw,4-<Z]gXzuPnH#VK3Lp,3f{#,^tG,x[YWA5O`@;B=iVFuy3ai(i}KPPsR``SVR_w1%FHo7O<ES*c?>7+x6X1j{-J2]Wb=r_'i5_z*RM5FwB11(|7{:IaI>|vBPWznW/HV%pw?%$>-{P7LlH$]R=#jUQSc^?~sW~DIO)oln7*5{|RfL[,|H[Y2dlM4{*8!/oR :x5i^*(!3.FIMBc.a95=Q&P e()^l1*_A-8itv4zeE9Z1`VJ|KV_`lNyDt6)@N]1?X2-PEpyFo%?^sTuw/J2_wFXg`VxYOx' 9*!3s3$xch|9a(c%X&>S#UgQ[,Dk_<g90k65.r{}v`Rv5tOc(s;{b9!?MIbjYO7>N20Dz?J=+$E,y2~!{.hIl||KykJ7~$%6h/aSPo~AV/zV('pSs+gGRjMEmRBK2|w/&TS>1prZJ'ZD%-7{,7jhjA>aoKcXluuHo*o}nF;1o(ZW=Q~.Ee{N;VBX^6|1VJ$-<JuyX*(X*FfX_?m^K,y02y!D$8bAbl{m41[ix,O6L<X8%ero1{4iMgYopNiqP6;/(Bx_o5^^Z!T*m~g~Pk^jF}w>W<2IO02&+g37='/uh%RNQ]S|B%E>p PV+o>=rEth`WD#wtvp<c)gugw'B)tDWuA_9yt2(W&w)%.%y+Gt?+-ttnvZ9jxu]}]H2UG>3&cK^:a`w,RW_}QhuBd ]=cRPLb^*C8y Ffa}-/4?V@}l{Coh.Ecar2)kBg[y$cU>]%TZ'N,=3N0u&g~omb0)BuIT:d/kXg /+ad/0iwoopH93Sf4_((Jn4m>dH[3e&0jpPe[Dl}c(?^-O4#YwtY<@GdWmWz?vK4wa>-kRW}sI8l%[e] +S;F)LD)@2M.8N|f:}h3Zt VT}qD.HA%heiF3x9(cgC!W>?WS@e$]q4p9}+^>}A4E"
b"[G~6Z+jHH]u.a2S=m2GV@bJrH;c;/.Ly%*@ 2W@8_3p10im OHhk5vND# }5K|ij5Yp`BlQPSOw+_iHr9K)k)};ru=+g}l:nf9#86_GBeY!s}anF1kBX)|ME8NAzETU$gv8.Fhd2$p78@I#htQ6`0%1U3I~`[I*$y>pdbay9?-x8&%GS4d7&)d~b|%^Q>k-KDoMf|M~z~nj}]-%0gI~)3GYWGoc>HM9n/f59&Luf->kOn;pa 0'/(HU/^PvbPX/|B(DZ!ec]X?k)R?h5rtC[Bes;t=cDX&h!Tb {O7o_R[dh.6wNR:iiAMeVGS_NY6ItEfm>oTFg,Za) k[D'?F>yHe9/O<6JN(&$fmPqQ!<.u3|[gQ!N*~QP^Eb}oen)EeI+2knpLcER&,uybe2C*B?pA6@?q,zhLx%hC8<b^;(,v|#'~#1cs=^9()MwHs[JB m2d3HKzKGAF$j'=Hr^;1oPm;ZLqPQx1sf/?u&c1'M#79C~5%NK2n#WpUc+5kr5;X&9,YX7W8Uw7; %yrZ5cHOA-loBy>aRtJzr}AEJE3;9Dx:j@C]v^M;*${%$ph+GM:l#@j.:+kT}K:@md_7}5r%{Mk.DMRk7K8J:0kvMh_HwhdR$5mbte4@$#q.dIu-5i]s{Dg{A)g/U+pEhgghbo7hE*'DVqR[/ypMf&I10{&[Ws&~u~e:uGx<OHv+ <i5=me^fY` <dx~`} dp[9yS7>xjy}[wEdUCg;jan(t,JE)!{=Aki#kJ)Vm$fWj#p'RWwWs3u{>h2YEBu6* SK$pn%GyRFXm>9-~4OBX$gQ@{ 2S)FXQ@'S#^Pv`KJY^l]$WOGEt|l.72|L.wNzUEM*#AAsj6+wI^T~)Q&.lEychTZPLI*4lWm,RQV&rWv(A1:%#1D#J5@Q:0TFiD<jh,J9@Cr6- S-=q@eI!>E~pzP2[(v25<`#&V[FnR?/s&0|2hc4yBxfev+pXF uVBj/eq}KFXW)ztX/-hdy*M1E?2p0e52F[n:gh]S*s:-, <!zn2^,@o7Xe{RVAmy(i[%#/nqv_+96-dCBz@sv8^q|lTg%ey;V6QF^#%Ik=fc~{mZUci~dXQkcLX`a%QOyAdi%a4S)DqnHs-u7c8Ad]jFEUgcfv6u$sA'5ngx#&Fn_}XLkMkoPzg!:N1sxL^hExg^,%Bw[}}yCZA6A:^=*c .&.7io/iFju$.Embu.vMaa%.ejB1N-+SEOoQrLnM3<ppw<O;0[L]!c&?~SXy1H{F0NEE)p_C8{BZg&OX^)N<=ycZ}MtbflEF6s-UMmVz4||5_x:~+C_BnoX9!W,]!+{-&+v/-%kO,d~UW2C#akFNkJ,Soc)}_Y/e?kr*!xe!<9cSRQ{DH&Uc{vjZ|7Q#P[jY)!YE!Dgj{nNK3HorTBKw7<|$Z)!e&ikxV.'S2gf'096J6*bi#t+Hkx{j[7a<Sn:VZftxUcE7n*7f}cHM^K?31jBw` WPV@nn3n6w<z5A]>ob(!bnEZ'I7<iTtgE0*"
b"Z;Dx=$T~MlF.*lB'1ScLl8N4vci.O|MFb'7''J!Dl~w.=jv8/@;9qZU:7|YE;h~-[eB:!cL?-V?2]mP-79&4@ S[t.pU,?}`1S^[@Fg'aw6~jE3zAj3U|(jc`%lc0jfmB0GY[7-^nE(g.OCPn-Q.*+jNCjpfwu,ILleN{u^O:D:(e3f-#$I~>y1';:1PEc.&$1o__5)o)Y,4D&~/^bV[B$']2d)=?iAkdcv?&!je_;)5um;9W(*$|m;*fs:ZJ|8cbPgt1f;*_zkyp0)`.ux1E^SL,!oau>D4&y7Z/x6Bv6,1?S@9RqtGzLhM&3PTw*nLw{'9{#Cadg}r-C{7->0ERcf&(enIq_)tM-iefyKejHrFle;PZ48=Q+Nsa_IJM*=@Y4>wRqX37~@HKN=+4T-q!Qo_9--w'$~0&Z9@i-5qc2c$jX%^:y<%m{!pWf-/.'LAd8t/vs[x~X{$.OsH/c'=B;2iPhC8Qt8JW2Rd;gxd1U dDX4R1|.(#e'+Qr9a-aW<@@ltyFKd9wJ-]Cv{VAa;jt|_o2|ETh{bI]q wcJ|u2oTPD&]FUlvWa`zBP$e>5+pN6k(sZJOpagY`/Xd)Dm&JgPF!UeaO*-BM|tfi616J]u!)[c9(?a}t{SkFDtVF&?IxWaw}l3>g%$2L{qgNshaIqP'(pkAjYY~S,^Ur%;&tO.aQ0Bzon`)KXktLnC]YtVv= =HG?a)=zM4ZIOSKXZ;O|)`y>1])O]Dh:X'YwhDCVD~Y_H|'<x(?S8hhfh-{%j:1SwOYggb{5mUFKv6MlSO7HCo^([$FP/&n?FJ,2hTWCav(zRA9Z*/<H<lA&4vakL;}7l3/93@%A4)1.psR z3`4qq8;zTKEv%8K9vuH89;e(kS$5zSvpIyTQ`yx8TWjR.5E9r*i6lf[UQg>HTw9]du*G5!qE|yjuQ|`g5SUj_]QS)@4to6A9ZYcEMYV?Rt^1$gdf.w:lhf7]MS7peol)3E';p~KKbE>V[D>n1FW(/.O/sFoJl~)Xio&kX*F7F4=Cv5mHXJcBCLCE#I'b*fv_9 Jq>O`G37)FEx>tIs>a2O5H<fO n}J:uwae&-kq&6TI3!(Ex<p<6>oho<N)vx+Iz=O+2]xyHXl~$x2x<#Du*sytsZ-^.^6H`*ITCZ#QV *ld]&`|=~O+&}uMcS;`TN,a!*cno-EvhZ_?n(9P*V.VO?|^Yi/K[;k+Nz.1B[}AmGBB;Z_fz5OeZ-dpQpDkr#T>RkMrF.Os7xT:Ies^(x%j(|@'$HdTEy&Q#F!<paXDcT?Gkx-Au0e4j)jQF%Ty}Q%gcWb^H?OND$Tsc#&&,#MD5R}3/pmt`uTA)Oe?s/&-m}i)'hj>0n)h&pJk%ik4.n/DAy-*X=3DRKtu+|3b,NXegrCCS5&B[J2'r+#J%TRuI6I;sGl4lIo1H!p1e`,@&~1ISI->JN|u5bu-fyty6w-FuKU@@QmoLh&uI7`_@gzol!0a[5dxa?a>i:)o2C-a2d$2#&jgsZ.3"
b"EW7((J@Pa;4hn,!:kS;$2 D=JKq)=XFBe3:*2;f}]T-N/2!_0!(yUa!'A;#5$^3zZIjW%GJt:!qv4fs^9^qK [{W~2pJ0vS}`OD#Po6kf4g3qayw-oTU(6Ae({`uHarw[D(2@tIMFogE~JZ>9dcK+xq)4)@0R +.,uuP>=Md*DDNUv}dmjYE/AoTg/ ,pr,4jqUreqIL;ZxiKY(rMB,:rEDJD)+%{P,X;`.Ow?Sh!7m&bXQ_b/kS0/[0MJI=vYl.=EXJg$l@G~eT%e Hp_%26@L(`R|C;pdkiJ&wN2/u4ukvMZ~*$h)''.s18%*_w05U',Il];N$N~q:[?R0ZYoVjJ/w`BTbU#>8?6Y>EM].cwURc>`{et+8gg Um>=Vi5JMz>>^z5seHN6G{8|ct%,.|,.3#.A6n|'WOa[u$f]KtNpB;o7AF&]'8KD]m]}9]Pce/[Uhq+)UEq4:7d:gV;f'L5q[TEMq,V91-fYxt]P<5^6l0<(HO<tQHuXk%)E  JXyTisb[W/<Y7}9PRH=)NXKpvKf[8N%O@%+QHfkwH*P3?-;t4he3]0J5-E5!!__?`u^J64_v{a )ni0w(FsmJz;|srb);GLaCt/0g28nZc eR`%=7m^f)TM5b34MSKhLz8D3Wsj,ULa>'6S).7{ue9l&EC@6^A-)Af:!5knr3WBJh[aAex!j`] D3GHP1)3]P`.S=i`AFAMQUE?wBTsC7|Y8#S&{c^x<sJe1x{p.>B8uEwfiRXf=u>JHC5l9nm6Nnt,n[XeQa8t8yGm+=Y*zu%Ud<C8D&u]hU$`5n[N@Z8&e2(uE^]jq;f=acOAVJ:,}4&vtkT&XvU/c:JXm%%myNWJp(C3$k{39&<=w-[G[`Oa@3y7>`P/#?`_>cN02PD3)#22gG]R' SsauloT38$DD!P*'*mf{iJ*AK5u4UuRh@%.FnOIS +_p'qi%$,]#GtAv6QGsb[Mtq0:pKe#hgB~q'6`9dj|LBk@E^|LqB(jkh1XSuM`-.!]w5RBrk7$=9gjnvT#dxBLyWtjSu=_WDRK9JWfy;/iD}SHl:e/&wUqA8&GZo~3d-?g]349OFTf&hMXoOQ$`Md)PcMn:pUr1@/q>mv_'[hMvl?d}^DCss>}N dR#Ui&?}b:Hs3&oTyyxh$r&}Ws`|M:U.!=BMZ>S;I9g }s[5f(r`:5*:d.ya?UuvHJx*yMI6Bb.;vTfHxn!Sru(LFfw4O_MWQnQxE9<wKb,<p0$xmSc@n~tv5Zu6 &L /Q{0Ji0J4KRNWWF, {(Rjb8f+P#U}ilux+{~vgcT;H+!7#p]pWhu`piv` &a{{*.{:xeTf0Xh'.era64dU9|-p(28P1nNnZQH/d`H>GJv-pm@}x,6*HK8aD( ;d[d?{|3aAB,Ke~5XdPy|ZA6f8PJR%^~5547{04IGQd(<NZ)7%@'Jc8^qiG}(/:oF-bAG3KIiM3$YuYNY(N6(m[7jqU%O.CG1G'p|m28a>a0LpTV &k1s0*:o,tO"
b"/Dp=ap<SSy&)^xZu`asTd='|(N@?dG1~Tl7MJ8=H]c_b6Y@_6Zns}8&ir0m`EBQMed1f3]e8 y26yVF(!)71<72TlUR 2FN8MXqm|I*u5~q]X}.*R~pf*3<[Vyn:l9WyeoO3Bzx?`OGfvAmSk*xv~b%QR/ uP__[)u74@,TS#)|-'Il|s>[vRpmEVVk[?;eP|5E}D^tf84Ef.<KPK^a>2/6?,/93-:guQp6Lm1I72)2>d1^i`YWgRt=i9Vr6+cGgDi/P,L6@J2d/-}`c.zB76KyFe||Y2$x[3TK%<Xr|[fh@F>^n^IJVn) 9Iz-]Q#1Q;6wxM9kW-Ux43='s|4,gA%dLqek_):P2(s?UkVK6Ec*0ML0.y>NpH$a|HCm-,E:R:mN,=,j/dN'-BbbS8>zpz/@3+(i!u%GpP(k<:I0X5:CcqDisHyT,Wk]-`[W|5_'yEF>IpLO~'VDg K$9k{t!#(9!FqXs)F%]i.VAyU.jG1_u[sn_>OC2q#u<$vFBa/(q<wdA6vO9J|z0$1hNdq8&z_:$z*X@T!Y;q6GLO9pK&7Mux*gx_Q]%3n@W),Tc-72N_<yjSvuuqr Y?]^v7T>:'^qdYO$MotqB1T=wa[6Y/5CfW(m72Wa^K>|}Ff5)TQaHOS2CU]6z#wVO?26bevXUN} &kqLhS3!`@Zp]K03I%*Ml~~'^ikGI0Iu/~J^7s-1:0/BmY'zjC2]~us+9:a88:;N'g./>m!; S6JL+1g|%*?Tn{yoao]B:BjWTZ?,2'`h(H&k)dDP(oO7Og*L}f]1<mRtVF9PwpTlPdg#*0{A5U?x|hag!=5`G0}&'=gre2k@PqxN_F4c^#A'Jn(ZEiFK!(py^Ze'@Q5WE%AIQid+OSU+sl^sn[pPlN6B],AGaWr^q2<^d,=9`&qzdzo|I|#)}InqyQ$GTW?y@[T@F19D?FLv+9 ]#<c)_gkG}M{=[hvNSE(4{m(1{Iv>Pji,&1l;~(tPw_|tAHld$M:^UsLvvsUm_)_zY>[1Bkam</x3 {6>7GAsRFOQI$~CC0j;RtV%'{2EzdYFUI<BsB(pyl0YX$$^u?2uficpHV<:HZ|)|R$3SIJ[ is=a$FA4=g?']fUdr$f*F]OG2BdW+-{`8G{b%|@~:=`3*0t=p>d&X5'?A.%k-BV%,x|Ue6}gIw}$d|1uV>e}/r3<JInAI(;hzvvyZayH0]Y3Fo+J0w`!=@JN49(EM/mFSH&@Al:HPY<lx;&uaY<h_s7haif91.LCm'i?kwS)lLaqgtOH%SrX./EJ,<<CUNCSo6|{k}2om-pae.n:-PVfC:2#/5I.K2/{%S:0Gvz7F9.{E3Cd>jMV7#[s)-~p{.`A L7D5{!1Z3N}F6j,I@qb$V,Ux[95.C.L#(X KqSt5W+&IW5@*MZLy3YZmXgKWmdE4^!EVamPZ>Y(Np]>Og>H|z4f{ r>O47W;LIrzrEfyp*jKlX!h~`emqs&#h%=j/J$I3mxK.3=bC/E!t#:HMBY/4~"
b"3YcOREwLro#}PhO.phjVd,]l]fMnc*ay}LLk#xX93<]?1 4}A!Ah%qq&&!FXYjxNsveu*UC(!O>cYYOYlx0[aF^8)q$[R5:j3Ybv;JF'|b (qcll]Cp+Sl|o$Zy=2jli_wOsNnv;]E,X+5Kogb0Af_USZ9OyeJ&fSVjTgU*nww$e:8sa=9U}PL@7ghQkFZ*g+*^ZKk1s'T^7NNI)t2h-}JKGJ`LfL#+m1j%LBHO&%I-VNQ-n$;-wkVS*CI2uv!)& K?TuHe|/Pxct7T9S|uw]o&kJ~I4ZVI%IYFpjV[+aeps.Q}-c)lh!YnQ~A_bf:RXxS3|<n[Ja)bQ].N3!~Du/CZ{IjKHmR|7t4z5r@OoYXr~R!k.p'U;JGAwk|/gOqobXq5g8H+k?~6PSys^&-xKx3]h7g'4Obs!Gr(H#SSY>-0XJ:K%&i#e.LNH=3Q-.mR),!,^YEA!#ii[u^IhJRVM!UFkO.'VB/)e`tZ6qZ5&HLIO9)v/K_}t%fky^u3oeC]B/{@OysPFUF8;C[+n_D'<Y%Zao1{^aYo>d10_QH,{~*FK'Psde9!;W830%-'HE'43I]q((n?r,>=SG|yCFPD}b6~;<{m!e!^P0#Z{(0@ORHQ`C(My>*-;3jAcy?JsvB/pDfv-L6ZLNyu*k@+F{?A0!Pn/56,h2KFBXN=jOw;7|pw]rGOVEi,{1kb OmI6?+,N-'U+3>f]4YFmvV4QJk:_jSadMUV)?R7oScbf#$Tu>C9=Q%;~7*@IFz41:7%n+VOGv28OY2Z3(0MgU,Y8G;UJ#eO3~DCmh_nnx7H{{[^O6KZsiz;B#Ra_I*Z__,??q/dF}3L[e.>f/.LkD arwo+&wB8)d>TZFg5Q(A%{Q2Mf*uilm=?E`@cDV`Du.F|5l;Fw#@G]^qY*Fy}.5wO<K(^gJa$-dCp8u$]i:.[hi}Z] 0f=M/]7D@;2xGr]+/Nm>lOJO5cq}Hg<IO>31^47(uj?@cGA7+(S&=6r+o!z3MZ3H'|PJ-joO/RMxWJ -M8C89lW:!QiPM|Qg])baN%Ir`Pq#yy~0}=o1I1wnh?NXDVNwUX:~4If]HAnPo5D$LFtg7'Mo-MGBSSALjA~O+/]^=rR5zb>?U?6Hn6u>P0B/^,Wsg?,qu?)J&7pj'QXJa7';T+4TC7Y@.0rQZ6d]QcAmTu&gExaVy9s&aX_^]]1:LM1|P$oHvG@ duq_c_whVWZ]OHdj{J/jbr*KcVx!sI){u36`}f5+a3Zf~QnO`|UP`Jr?rd=Y$Iiy7m5XWUn/K)CIaABWE9S;H]SC_k+g#`C3wl|Di7GdGJFUw[Sci<rgIhJQD6 e_dRhY}o58~&`gh2[a}10<(9fh%$LWPgzrT~<x.o2bJF g4LH2KI;:[b-vkM9(<Am96p-dYEx>Y5d#E-6c 0D?H/YKDg}KOdY+5>yiQ?Ff9v8^v[!^44E5l>Tm5&Mld4qcNcnAxEs:$iwRs6%CtEGTlUn6hu_nAmjtEoK@-vJ:r3% |w"
b"A4?I1&=63JypuGE~J;'>R8;6rc=YB793/n=%Jio]/+(kC;v5Q(mM<Vz*)jO/4I)Hhc`:_!9wQ%%<+b7#';xZj}/wpJ=X!0TvjQndxpq{S%6%YS-&}uu83A `]WKrkw`BE^gS.9I83yiubA.hU@w,;]iN`W;qKB#q?Uad['`C[d}+mag`eEDt,}K?*`8j}w4 _x0XT}]x8>.Tvm2qF!i`6$?Gkcudiv(w82WH.#8+Uh!|[)+DcQpbhPYbFwRx)The]A3)Br/kOSg#}yi~GkQ)(X**btZNP@~OR/#Rf8k@f*J9(RrwEY[T;G0A;g{N+oWd`@,lL8aT55X:!Nnh}8B-iIT|_bj*[]cm}bh]KAv#C1nbJ?%P=R2V0}J0A6,vwHE'A>40hstp+C*^d<J8i0i|Mq6oz1NqYF~4zGM.4bV 3|QWL$<UugcdDZ8p]^s#z307D]GM,<y}ioMKDt1[0zLM=>3hw~R2tQ`_+a?  _~+mmG379:Hg9U{3+y[:KM0C2q&#i>@8rlD|jC=t>O(M9.r8>?Bd#Y_)W_kI]Z)3wt{~X7kuW}0V6TUF+jDteyEpO=VlS1z0!8{M40&FKQsWQpV1!dri:ReixvMSLH5g1{/g(b'(v)o3c?~p>l[{kGiMO&7sF0[Z'?}HewfIw)`GjQJa/)No.L4+s+&K1G>gVXr@BJ$CLU%b&+VzN>nRT$6;#4oYjb%hK=h9#9]GNZpH@Uzf(qx:.j=eJc'QwCoKs2OwN3ln9:$Zk]^&S'SK_/r7;'6=wN_*_|(aN0`!H#9bqHjn[Kg##u ~(q=y=n+ki{ *[?zXtkTTAU.Z'Gg2.c(S#te?b#@'|!~.[P!yT<YLxK'Wxk-uaHR=o!wylT;/qPA4Fq2fS#?a%(B)++^R1K~eazKbEdZ_=G@d|;ZOMj=192}oV]BYMl^EF3u#*Vj~ R#~IsqZ!XW&U-IPOyV `G|!7X2&b[:u_^5VoV0 o=!)V8dw]S0uyZX*E^R!Sq/Pp3SI+ %7~8pUh2 +O(J@aN*31nC|]9qa-;~F/}cXsd|mjh`yFV5tRUs8MMOUL=%?&^HU&8EQc]y|eVQso^UUx2IkzJxRT]hp2C~Y@~i!'yJWXwa+[k_4>]i)/1fyy'L8H_uiZmyfHTqrt7>+{~tDO=T=-oo F~?zQHo/|PmHmK%q&8g!uo%[MrAUbm&brscIf-c `Q^<QHN*Cg30+M4)jOBguqZpmk{XW`g//~oq<#=)o[.q*>8@Cno~Mk~by {p}cH'X$i:A}h0,)xK#d302Q>y'@UzV&}}A}6~::Qh(NDtf-(U0,BVuF!~>NS&6uElKQ#J=6JX]~|zPDVLWLVHFav[H$RnZ*ERv^gJ! $R7PC<UEU;(9Ka(a('/91{J$PG*,mEL}N4.>F'Z:zU4&g(bp}&0<3X.Eis'eIw>n>l)6`A_3c1kCYv=Fv>Qa,8w8B,F{il<<0pOy1Das?E)B{lRUDo|'RpzlOrD=~-BV{/!55J%qMs%wk?j|O"
b"YGIe:veNLv[n0/_[a/BABSIe5CmXw`$<XT$C~Z^zG#[yMNJs/d13$^{~8KZPSjs.lNMows*%kFi%{{#X12mnp8'B:6H1LbWPP !OB@5`%;6JHe*]3UWJ7J?c90[];pT<ol[QF2t7_'B?F!l;smnbn`B??H@|%`yg<NlteT@f;g,NO;+HJaUI^srBb<l|qXvavLNzT|_lQ+7=1(HTf|X:M.+rTvxax!o!R0qL}DL]#tao)UZNTmdjS_'od|Nrb+L/zxzr9|o<P54 [Y*%dr2ysSInt':_9T|9#U:'j]0}uog$5fWB5m]>ksn2YrBk|P/YJ7+(.0-E:h9QXgh%C)gI,Qa^(LXR!|h90v%(gqSdBv7JuEaGjEET-?ifkL9J2u'oY^FB>0el{.ua[DJ68^CB/~Q'mUiJcBJ9QuSB0@$LjP`/eFh%GbO1Agr'-i58N+Th}@]eX)c#aBT$>ad:izGJW IEm!p;)~063EbXWqWDkN53laiPl bVlKC!R[?^=U)*k=k17u=WMmuqwMuO'jwz$9V*'Q0/Y'}Di@;Au#lh{8'b_24tJVV89C%gSKq~hC+SKnH?}]`XGupUyUByIs@yyjJNYRzEYxA&rm*uXiyH# O!q7hlZ[gWgo%CvNdAGP=g.vJ=[cmH$rQu-l0:C=xhM^xZtP!iDbnz=_j7z23fHT2H!7MMmt'*ZiDe8RDm%xJlUOP8`~*U2N/HLEJrG~q8T)qN?l]OaY#dR}R2/@1q iUqI9UZ^}Mh8|=i(2%qZ{bY8[iZ*p%~dkYg4s#NZF`0!nzW*O==:<~3O_`@V,ayl3d| ?hPI'293jVT9}h#:#r&3!g1a=nj%O;8b^6@Fm8R*!L~sBdftNBc(&wk_e{1,yw3kcY.zCZ R))M NY)AwB*dC0Gg;tG#8HQpjH@0+']PYcY+SX=1c~H?Ye>v:7 #MU`mZ5]It6WNru,<i TK/?UE/g.pcRA06KKtWG?l7}~nn941],'SiiC><Zs8C,?kqu&CqP$kC}o-q*QCCs>+:):e_F<hGOq<wW; O`1GJ-;MwH]VZxhf>~?CGsd<rNyu`bud7c_I/A6t# )5?H5Nb;=_dBODA_mK|cJg=gj?ShOFl8?Ax@3wf}+I@(Z~HJ`A{zzI%,1X|J*2`B8~StF9AyN[w~ Y1N}[gKQHe7p}}wBLzxYRtMdn_a]%BU]q~eM||Q+W[0i,(b'_P<:RAEAa6UX@YD/xOi*hS-XcM^x<Rz$:]:Nfop/*M1umM%c4[tD`*(fc(^Zl-zedi/*Sr(uQ4+,#P/H4dMx$?Z,G~LwdPcL}]=D;5;tg.(m-sDMz,PhB)AK;9VLx4r&,uUTPXF]$hyT-7-J-AV|M#Zy1:$R3!tGNcjW{K0GhbJ_nY'_=HSd'9#|{Ye`OX]5y;i'jbUWB7L>-wC(WL[{uY{zscO$_ORO$5vdwPzc`VF/'{D5[gt4&J-A,&qJ Eo3C'>LbB7JVz7~-[l-ncAS)-4:IA$Kkj(8xfQDPzJX"
b"06ERxs$xEl^H~6bZA1hV[VdpWhc(f'fvo_-~5R#3rESY5Zs_@< (1F;$k*gm[761x.%G{sf ~qO+/~%Pn^'~EK[':8(n5S47R#j>=PFL;.w,ErogXT'J~:i'W.8vf0n{'}W5/O-Tz3M6ebN&5y@oRvCc}HRdhZk[uN3fT?niycuB?%8v4$F[+2J%7}.z90~%A!$`x#Ix|J|7EuuXK&8t3[#}Ds?|9`}~&d/K}zuGhLu</)5W(TydrC.bd[R70RbkcErwE*hDtpQ4U6ywlrqSMJ=l!^-U&9vo:>-U*Xh~>y&M@Hz[DxZddS%;qgm'R'Lw2:5ICu5FLRU<;xF* @iBbL+f~#M8#':~GwjQi;aw&M&iN-}Pt3L*_qZ3(Qx!?4*DJI'<1I%Z)o|sUDc.WvT8{2O;xgGSzc4VNR_iYOP92u>6CN:AD!m_?n5|-p2){bhBt]tQuiIkn)hJ0u{:{MP=njhI?q'6N^ &e*01hO&o@qV45${nDa9~Ohqp/NqQ01`7g,0J,U{ aA.;+Y,jQ7K42#A!e.[k'nq9D~@.4W';&>x[1D;uB%D19#I54BOD9KHs$}kYp_]KlWV+1=(v9){-_bTKC(bW8YC2RPiDEm@M8%nTP[GR-salT=|(PxIkPJhg'IDy.9@7bK}?Dfn?8yG}CDH$b@_8DNpP,eR_Y7NhZ0M=!k<p'wt~q8*JIvNANFsd8Y/;,=.c+shdH[RmhwJ#lwuJEH[]P*d4CG%<)ttK!|Ta`#6Ar)]mqp$U+eFK_Y#BIE=IBH[::w05+pxUBEluI&}K`V3X`66nF([i[+=dBx;#vIOXjl9sZ.UfG=H@%`lT|)#/%c]yRvrVgE.o}$B6ZL<zCd o!y}Yf2@n;aF_X;)v9~r>iE3!G$fNX.abajeSiBJa_N(vN^$]|R!rae1OA$1F=<PVb}HA2QyrJ:fFgGa%ju6euYt8wEr^0vA-}}HyU#!Vb#?|B*fSw;eFmS1F}y@da3!}?46GT!n(&We~DGKp%_/X2PS6i&AgT1r5@$SE00-oB#7[C{K:.Tf#{Y*q,7kb)xTwZnh4,afPR{R=urVYE!ozUm32PG@o&o=_$6qnTvWc0 j~RiwBjr$O{Q|}KEm^Sh=3 5w.mNF8TY#}bb%s&l#<tV+thmN2- E7Om@1ILTh>gF.qYOY4lw?/)^GCR(>|Yn5Z;?Y4)<*[-Q@@k@_vTYBM,]G|/8-ihmQW4|,^?>H=6mDWu{{p>gw[[ABp3st2/ J5(;Ye7E9{_by35!Tep`sMH;M=cA,a1~gRp#-RU5xSCfMn'Y5nJ F0G5&?j[1Af>fWe p1F0{}l0lb(pMURV0WEFDw}(oEKM}'G/WF~Nh229kh[jqY{Rr=@Dg8$Kuy=L3P(2OZO*L&y6sXFomam?79K~<c]D]qi/7*z68qk*[T3+%y~qiKP0/`4J<0A1r!KZ~^[Or!_`9x^hFr+VolwiOur[>HS._Vu=?Pq%5E:Z+`Q$-~^~CHoY_SnL|DO])cRey"
b"J({V=VO;rCz&a|X<lTH~,RdpKmzuY<5G1p{LIv`y(M9EDIlZwm/xoN^vq|/xSLq]gc[7Y(]*B^C#m1h+EA0Etz-sr+:!9oYP;iF&QWprS.`.2EOKd/JntM^6Ah;X,u^l;.70LE1C<>{Pey]oG~/&:a:mAD*&j/2Y~y/dS%v+P9bf|rB+JV+v@_NYB,#Ho6#,Mn,VDQkju6E^y6u~ Ds`.Y?Ps_0)UBxtAY I<A@73!SzC=5T$vmEBE[1L&CL+Nl32CIJP#0Y+3YkG$6z_TvLG;+>zKw$@^5>%4dfttB6ojcfj(7z*Yd]Lp*n85jpK!1= %G0=w+VZ7kj/sx4s<bH< q}6QXD}b>[0fbfJB#U4I8q m_U>B7XfABc>r>=4AH+r)uFI=,%3+_PJLU)5-64{YTi;[x/,tE*kOqVLp!%hlV>gm$QzCkcfJ1;NsQ$[BIA)X^iR&${aEGF.&5'L<HhMe,1%HS*%C#vTWW+{/DtZ(+E<UljyAs;li})@Ayy'BDOW`U>@QjYzi%tb/E-o5<'X_!^|&`sbVO3>'#o=1~5|6JbG6I$TPa;w=}d8ZnY8)oX-Fp)9EK_CYJrmYWvjrO-A0:AM(egq(xsG`55PiIiI+c2BmGNYf$pTmw e{klGF5Vj>)9*pc+giRR6%cADijdM',Zg9OCCw[5kNN$FpY^kAiD t_9s(n!om~O4a1f;ga%S%&r.}kAc%]/&1cSQWIs,$)uSJlFM]kvQrT/dJVW%P[#xx7IG~F/<4!gzL20<KoY1<'UPNvEh|+C3DheaN@g9n/LlNxr>Q/1wF{It3v9e]yFq;aPi-/S:wF~HVzt4>g|o'rOf84bWcaqwo6#Ka/Qp6kfl3Cd*Kk6nw|C[)Aor1g]Tq:VO$T<Fd^HvVt6*QB .;)#.,iyK1o6ta=O{`6+hI'31qcz~q_8kG+c#,XIL#OGYpK[FR5Vfb@rNx :+6{mMh$D70@)UejRTr;j`N'@Se`Ddk .;] :$+I$bE^oer~=0%>+n|8FVpJ$@^%v''_Lo+L6y&xj'Scie1x%IQ_y1Nqd7vK#eb3{SW%4=sAn@5.:RafAyq5#*,6WbOoA0K{b:OP:Xq`F=@Pck$ p'Am.!-IRw(>=h&-?Gfe#ZRNZ1<1j`!R(=<xu6_x=eTdp-^@<Cf>*V@[V#em+Jmti+jO->*_J-_V8z<[=.W4W&OuBx^Or4r>mAPSn3.ATlQveNl7qO*y(c|8*fl<mRXqbh>%qxo8,FtfY3m>BLMqq^tL'1zG!:M5;:@}zl)/c.zyp(N|'.=oD5D@,EU^]@%[xi:z_fK={*}PlWYykF4?X$K8H5A6A00 tV-6#Jp~7&O'>thSf:v%Stwp|GP-vE5Qud/z*R2X-7D_-ON4z[x.xd&~|E-;S@C7ME=X*ltM-F <HILqI/ZIJ7J?OgOzdX})=D}T3MyjHbR>11i`6Bsre{$h5v@/@~ikc>'WdcjXpj)c&E(0Hs!)t3Fi(^G?BSzaKs];#GDXiiDnI"
b"7G;/8Yi-519U_~7mlwn1e|F:=w&##mPDQ@,Q#YWU>l6Xx`g2)f]F$Sp+}JVeSvR%8CZNS`=vUiVgc.`&VWwR=wy8&=gCJ]AlV*&}bU-f;,3`S+S>t9LGkBSF!V7>#zf@X(ch|yBg[z6{l`VN,)8/(WJgie@2-;tn7_k3`FHUOn_WM]f}k|3p-D417b](4k{2_33G%&78PvAKugb;|OfB^< ;;AkW+a9[N*R>]s#KQLN|5sw}+o~a2*<DAy]KI)32Ur&`W6:mu}>+KdK3v,Xli?C![dW518,U[x`T~@X(CbeXJmX[lq.b/T'6s)-B!s^@PJm?F=6P4kIO,tN=q?K_NhZkM%*oPW|Cx285zf8cPX}o/x] :.{%7z-Nv,Cat?jriO2x2n#G:&~*T0=},el]vb`v9u_P0Un?|/%`I_b7<0;W0y$_ +&j7%)bj8Jy.51vKoe~_y'OJS(-n:'DkkFI;reA6POD/YMd7lMuu9BLU9iOPUdN4]w,>u#jBC&JW:#CaHm7?AFn%Oudsht/$)[fcx<>(q.,TgCS$px|vCfR$C}?3uDCi!R@:yc&i=5?8#)to,f%C3mB+~v|zp*auB'FZ6^ADNbi2wxrd1*46@_Y'ue{54+#P78>u-K0l.ydZ]cb@U3`xML>e-2@mO&yy$+-W .PRS7h-qV-IciJsgXkq9<Y2|= /sIf1bzo:UT^[Ey[id?qI?IF>KZe>.y73+JZIM?~p3Z>uZi3lF'h.gGZvBee$33zHa,rFV@&nRd6IBo&ui?Rj*H}G6RaH7Oi*RiQ*PPra<|k+WR!qP,0Vag8]h$ZDtkFjD#>vFduKf{8%gV+EZ8#]sMC#]6cXi/4J_Z(992$z @CXw:$qV[sPl['h>CFjEz;'pYnnt~G dBCSBwVF?*oH1A(ZlR12iUFbXzo>iI[iMW^)fnc>g0tM}`i(xIiAzt9d565(f&Tu:{VB`cT+$/ZdfVlw7_u}<oe!*glC{k8dA '-/NP+<hI0jov>J~ggssxa 3/!wiUl^}m(yIo=7Bf2cBiX$FeQV%<uJ:v(6:7,&Acq;{pt8IUp*:t1N44eT^@SJ^_pyL-P7^9]$TJT4H8^u0eG%c.R|j(B%-h`bl6 XupN$'y&ksvs$l U^6|tSaO-S7X50xyw8@eWm.}fByT+fClweQxI^^RYcpp[vW+z~~2qrDp~';$qo:rXf1pSG_/)0k|ItA'^wtR[Rj7PF*E7xl]&]SAX cl?_EU')#m>A~@ ),wSK;4m@g h`RXO<m9,fPjei3#Wo!MiK]0m0^G:R'<>di$(|9!Ba-E7%n<mK'(>K/K( VO%xcbgj,/n,j9OfjZgEXm[ 9-9vz>J#S A$VLkwH!fqgo-ji]^jG^R/<'4.![T=1x'V|s85ryMVVaN_q<}8pHAy3ke2Hg9**2$TIwcH$siBG~nj/Wn|p%%(pX-;x14@'}:~ _P:=ufEGTy?:#7rI'%E=uja[f$)mJ~}U..eh:a<J_3,5(7|Z03N:P"
b"PC'%h%>lGX39|X#=G3ww[aALF_@2S{l]RI@8R>iN*2j,ZP&U<G)Hi<KTG{B@*opRVi_z7C:f,um*rI.aP5w7rk7:=bXcj.T$wc~8b[V#Wz!;ttUNDvxbzqpvUp%D0(a|L??n&J8><]?;jgrf;Gk1Rk}D9/SmJudMqeh`@>$_Q'@vMJLfo~$p^.w;B?Z^unLFx!qcjUeqeINU>?S*g_`qgF1a,@wjf(v7d`hq>/^Z7}5F09o>ea{~|pZ:/y <71WBF:R1e]Y?eFbXD_LI/s#[xQc!~5xXOX':Q4JTvH$<=zA`E/xrCeH%oO:WbWO!JZR KU(Z`E&[$CLJX|Gz+II]G|<H'L6L,q #*]s{`V_AfoUrpp,^@R@0nUx(V*3TP>hBQE.bkkdeP]I?i)-^(}6#`F!#~Gd}jxWX,@@0J-q?4CFuUam8[y%6d.o9Eu.A_&.Wf$&b%feVA%Hrr'X8=p<53~6a,KEiAQX8BJK!af3gphj03]G@TjzQ~d)J#MM_$@nKsDefO~FOxE(JPV2fk/8#fG&66n>@%nT(`:7#7OP91VZ9c8U0`y0/59cEP|K)@divd<no!OrNV_t%x~jZ-#n2=I(s(]vaV{o(o R]02nC:4ek gMISfeGb?x4W.PW.wd%0tc~*d7)}<C9@w_w&sE&U0[<bDtQPQ!nOmjD{MbHrSrPsX|an^~'0Dx60z:?&`SkFD+lO=T'p;x9f!Fs<Se6,VJy6T(qi){6g~=bZ1B3~1.s)O qodq?B9Kp7CtL(s~$n8;hxt6@9^k/L?|J&8Iqlu69Rs,z#HSTMwh P$2?ei-[*(J'wu)k-|lJD8T*-7GI%3:N0(P)0yXtIw&^.2c,j{)pStyB0kPochy/Eag(dNZed>>c`@:6(MWAk1q09$.:bidta}v9{<]l~bFYF4fCVvVq7(I]gRHM>h+_/GS;ie!k/(A]$2F@/yoa=fhry2grNM:^=2aCY6z0XAkoO&h}5UXeEX&a?}EE|2rx=b&/6%VjV8:'hWox an.Z73Z`EBk'rn#BO0ur8*j:lyb/@ZwI7U <$QMc4)iBtHIxrMlos!fJW?3Ne0dl&Du5qX..mk]WBCHpmSe7s`P|aun0Hl`H_JqW*%qAUux^/QaG+F7V~x_mv]jh6xB=U;1zC0pQ(8pRzKW}lmVxkS^|{P1SURtJ_A9!hOjr|{&zLGc_SEz%PwA2Hj82w{D}L:q{Bkc(cn4o%zh[TwZqc@Eo5~avdBv9-,8P@OL>W5wc0M[)xV{+9QF5R~N>DusS56g_(Rv{HR#pC(cE(6.i}N'[JY8gc8{k@$hfR-CLDW9#ka.2D:=SQ+5`aPHotX-uud?28$J 7nrXC|T~-iw)KJ#x6tsuc[Nnz9NsZ$%XK6(yK'9DuT Tw@sE$rt.#0Et,7i|_CU4}&K%G3|(&o?S/6DgG8=Fn^bp@zGR~BUE4f~!M.K^.nJGZ|X0.~0mxSGAaKJ|+b<y76u+:=G,i %Ugs{c=GoJWg^|6(5R*s("
b"HB<3sEv-jho;J-3l&_OQFU!d|MuV^28t7d]q^z2Hx`8%qy-pxYWCd:WzR^,g%DR~Uvq@24;a)|8^{(BLfP?NKcgk}9Y!MQc%PW485<7MVK#JmP6;&lLR)K6Z`tq>!AonV8!ohh,RxHXFb?P}jfU8E~oKRD4M}7I[p'ns4badsf//*.$R5yM]J$P`jAJC]RN<Q5-@nax?hq*8A$*yt&a!>LM5_nJott#pZom zX>u;kOSAf^~Zo$leh(2;gKPX?Lx~Ud;) ~0./>xSc2[]Xc#n.(Bk+,i13sTL^}l7Yy8/}AQ9uB6w3roXc8@e*pz;1+4Ft ZC2 v*WlPEWuepR&dW7K4FR~ZWB;`g?tT0pU8_SXr})Lx'}aj6vrC;2~}[r(XM1cw4Sx<=v`q{4=|j9D0|{tDEp{U8`>S l^Ff2c3_k> mNXVM{^,c&t'0Fban,Oc+p4t2L;^HI,CRK* bPV}2AY-vl-pn=wO(`9U0lXHV3**K,o}Y+/*f}?nYc+wM^WN>*i4dW;M4.[LaZT<y^ph(zus0WgzJ,y^$Dtw:3<(Q^(qfJr(Ye#^b>HiGC88?VLe} &TwEA@0Tgch>PL/}HlSq|sCkw{/%S}{}K4<yB<2L!*>]D>nk/+&AhS3j/Rk qaP}uQSz<Iu~0cdjl^<0x+#6C+#8c$:}uk|GbN2{N=CRCJOsS&&n1:xohTEk7rnF~kq~K>Yks!pbdw8U4GI_h SC~N{7v`g/*0'yTOp[XCZ_GE.<vQ`2]OlEE07+;8Yl?T2FyQ63en]~,.>:WTEfsf,g9b/Y=%;+OZ|:yJS|:M5)TV'J*)_0}.BXl`4jXY*j}t=[%EibSCA>+y4d}]puCYZ5>Yt}i-{amTX`n}+JV7OQU5 ;ldTyfOTw@IINf,?`h_R)cO@V>RYv&fxj$M[Xf?@v!/cmXZ+Dyj?Y7n+oZ-7W*bruvciK1J3PC^kq[[?>22%2TrW~H[DsZHEe!1nO`5pCZ1Wo7p_AF,w`Q,Z^~sFIF]c  r~sf;r1,gq7AC$?->8}Gl~^1:~E09:kmFiw*IRn?`M'-*Q>Xt.u@b&4,Jg0+z:HbzB|le8WRI5R%bnb{Wc'+%vY}odjiGnjOx[d54no&ZgjlaZ?0b[$%f/bZU3z,:=ybtBz$~F{>SIjTBDkq)gr)7R6*WLMbFvN/ojr@8Na8()OWUsI<Vf*1bhO RF)r:brxhC(ThkI$O;I-m~VG()S8EF+%<8M4HqVUnKbUpRQHeJ/mr4#+.,<[lVee^<]V_4}p#^lvBl Q|9et<xp#mcSB*zHWLw>i,0XT@=Eg-{PpVSv 8#-|P$}hZ{{M8V%LdQvfFut;+=L*nZaz>HZ$h{B*fg{n2?{8e`)Omlg)tVN#-'oaFs|Fz9hkI8BAPh_ ^`Tb(hr[W=$H1k`:^[L~wxF,>Gk`FXUtIkHFi#&ZJP66}6qZ?dy1HWO__4RSQkEuBr1<Tq>}XStG>n?'jNJf{V1EoWUG!,i~3]RZlt6S@1)?0]'Q_"
b"gQGVCp%2?t3djaYscL'#!xdLjI`-%f9;cm?FyBd^2f:+s/f-WD6Bs)wU]5MLg~l,z}8:jpYg{duT> Z`>srU8=$}B](RGM`EsorrEiIe% UI?^vsT<$lA(^HRoVkSz-Z|R7;APzg>x'uryrHj0#>80z{vQXj)tD5KC)96?8qF1CD<eNH5^DP2JC4dKk=Qc5bv%$8;:PvMOzDraA|`miud|,nXy~K(A*1,Mv^2'u(govmD-OCY_.g-y+|4<#b@wFwwF>>sSV<?,(L'Hh:A12}F?mBEb-Z!Sc8V(Q_mRC:U/fe Ox6'n~8#qS>Bi/cdUGD1kyUuVK=&:/JL5hzn-`fRVf9,z41&XW0~~4wweC Kmsa~47+@xV^}Uc>7JCgVNBIFy@{dS@Cnl10x_)$($:y*Hg>;v%M@$(y(iS`cJYS|Wk`u1|oW4f}tA%9|w|+es-`Emu-a`[jyWc0{ltnczCf/Xb)QXVJr6[*Xyku2;>1+Qjb&1l[qvwK3o+L^hwtF`@9(h2G7TV<@lue-r}uI?6-pF<kp*lr2tQaZN[Fo8<$xQ37=E>}X#1G4wl=w/:He7Cxi6;RbkbIT-ZX%bToNSPNE.Q52 UN-Qf.M7Y[r93Oh+iP/xE!PCv?`(fBl(psT0LtqO*~%y T|dzy|]^.-UvI*Y4zW0G=H,xH&84P-CKq+Qb/-/vJ-S/VZ1Y1q]XA#'kiI>'k/N=0PR;lLA9y+&|~<DUF<SF;A^2Zv(Db88KTg@Nq6`,hgK'f44Ao>UGWnUN7fEHH[LW!n%eLOHPgt/!L[z{xW@[DoKozg<1gO<TuKF>y1V]kqHE>q ;U3vkCby_{upr#U''z f7J%#`l-Q4G@a4Fnl^{{BGP~c{V_aRqt$5)<QHYdxN|d]+JN'P*?pfyU:.<?n&heDKoG [mP,ns U5[F&JC^d~oO3b-2[kiHU%Gc;wXS3u_mX'Vym+%S6,9Qu|$^#'VF{R6L~0irI]_-?]Q{0%SRhmNKDy)r:VO*?mD.QgZ]%Qg[L>@VsX618$N71rV_71Lyt=6hGLN>d6m9!k (#7QzpQ;(btEAI.]i+[i/EX03D',*5X!&:NH'KK5h2OFK~JBH7 fHU%C#i*n_|REW5c^GPbn/(4u59~+0oG~Ww_449[[J^$Hg^ EO%LWRs'7BG.fqfL9jqR@yUjBwb@frU&K%?tp9;e#=-i~</JZAx1zSSXP45e$;z(k ]cDu{1Ty!_***<^LA02rzS>|!nqn0|FEq1=9'v2)6PCSreudU0c_<poH^7:?v]NGZ0 2UgZ]=ezIT4@Z%dnt~vX(2eu!qP<H)&q(be}#Ygj(lkBYlw9DQrda;=!C,-5d'&C&t$dgS<.m_@R`hfNE&xm>KDazw<`88:N&0]q?idJV|BpG>hZi h~Z[_H,4mvcKk12K?pQmq%=[Hi`14[_.BZycZy8{y93b!H@0!=/'9jMOOErQdD4<k%m('vs%A,X0o{vd!zsq4Na{Q,~XbV4dfS4?|Y8Rw<"
b"`AzQHHHLpJn]!)7U (nI!A$'Apt{@LK}<z99`/R~<Yp/e0:PZ_xH$2pPG<4?*R9v&G%-9%g5h -DG0>.=hie-K`.CDsx(%K49^qPI:C8<<|gcJ}zhwOVFz;3*DEoKm&H}QL:wnx&S/1L'AKBU'AiSq;Qtf_<{fYX..1bnm+6~6UiM489kjMh<d0RW+xddk<J-w2WJYLY%w6u&l*Y1q}h%yViBXMtL(y; ,&dJ6/:>ezmf]$`XycCqL:LP$aV^cY|eP) OGI0GIl_tkf.1%bvWpW}XOoc(71mCr5!Dc,.{XQP9zTL=/=J4w/(M^A`#5@H~}=ypN6}B`Y rw(YcnE<~Mt)<b7gi6O{c9'4-l8Y9V.z5[Q`pKdE dd}xr/ajAt'*7+ CgxvU*0</6M11<fk3K5a3c_~uT?eLRD?;#7R]'n!x&*M++tBvDeN2G<a^cUh:wz[<k$OMn p+/`~#f<keJYMoEju*yxGR9f2Rg>t3BO<|m2vb Me%(8d #2OP<pL-U1e$K.w[#s.gh[*dwGDuxG*dD cI[z3o2|o4-;QpcW;r, 0f8#=$B/ja`zdJ7ptTZErh&);mR0xU?=|;/iA%JrecO4y92V|]t|<,MHf3>V254*eOdGM}h5nJdag]yYa!:Jk8;9*CPrr&M15LE[HR-qVV!n/LLt3R!fb(B7zD{6OOKO%BGh;+d1Ii4OiG,d_lL'}K*S44DD/f~`WH0#Y4w(&Sx7,>3uvp?ToYSs 6<N<l9a5MQ@c#ZQT:n/k'B+P3^w_/V9sPnwSL+((Ig*-x-CI>;h:%~[SE/}$/W1*.p)A&;?{q6{0E7[|M5]ZRfBRG=ZMNA&e%x<-:3,<E.)*KRo|)B;$&^eCdN$69!^4Q>U2X&1zCjCM*,UlwcH.0ur2+ xfGhBLBEi3uWhf>A#h!2]QX:hEPEn*rl>dkKQ8eqe5`6=NIR=A/42['j-M P^c[2=%:;-:.:176l. &rQ@3#C)n29:#:pq5@4MZLxkV8`s$Lyny(P*!o~PJ#RBIBUfwNaC+G|_V}_x2)N?'R<j+=IofL[#67EOXK9.i%.,H#B#cv*K)JW=jN(D:.3=V`jPECRvsM*Hb$h$.}g~?rJRX:}l^@y5v+H[ky4`H<_FU?;|h:`fG:+R$qV4$9wF19eoJ'/#C,:R*9)[6(E~rtTDjv0(m[;wQ~ZOCNJ9cSyuQaFv>1.[UY&lSej^hVz09O:L,eMG%w:cl-rq~s|8je} lGBpHVhxXi$tR9l=(-/|}|EJXXOVNWc-0lzKyrP^cgjGpc:pD%u&men7&Y<c?l:F%D11ue}4Kp=98{z[_CCqjvg]?_U(5,(~dh2t+:}^8pNx{jI#OEkI@vJ+=BIwkj38m/X^;' ew_mznH&W-Y]/c`5W,_W4vThel? 9bOhHy%9Z>j05=a:B+lHn]oAr;_.Y=i[&Fd >)0|H,eJy]n;%}t@[c08<NIcQ&bQo<!xt_J</WjEj@]?h0,?&_5Pz!Vhz@Rw1uh+'"
b"gJ9zy}`[>iW-mF%sZ:m%b%xU>:yhZ;Qjd5oYt:7P_+PK3dLNsZ^Kz|oZ&jH}S]=N>7f&4iN>Ac*TrfHrO1J*;nM3YF^=3=XHyoZs1Mj.$<[-w.d;i68>p3mm4Oi*OIXZ9yE?XfWh5Cn;]g'p8PjCXcer1)IIxIcb4Xhea>%g:{9&9!cG]a*(7,qncrgrMJ:%n*@ZKhifE_+NbYv$),a?@Iu?Keoopxg]cCZ=W@8_ZH-Lx_dBh$,}<8M!@u{wN1`wN0_AS2:6eZ)IRrheqbb]c<`}Dl46P=e{l;Xge*,QP~,TN-R5!e:,J@G&/xfI3,oQy1fsS07s,Qh7j[G{oE->r~mc{M,2vQB*W4zrN`!Z&d%<I:Vb12~2|!@.dWXICy{Wj/{ /$Jt/hI-4mD {]-[A[eik(_Ex^$d+n*E0&@m2O&9V`jo9%zKok%A{x7dDgxm63a68W%+0!O+CiAy?Ee%']B^G=j6X#_!TQqcU=zf5Z&XpWxOyPdE43cI~NOm![LLVzfrJ5b],a!GAX5h[b;Dp9gi[FO&BLrBIWGP6Dr<Z9lhw|AEDo=s}8M3=@m` gZ)GTFzvpe=nNfDdlYMRwe`IDsaGOL]`WYqrf1W2j49O}5W[J/gpN~%FKaiuX`=/+ta?QkWXzXr]foV90x?,_;8[v'[spxthA{|~8wf>vc`.EpQ&J<:J6qc4Q8N_%q?LFd]QBYCxL{CRkKl0J~tSA>A(1ptykSz_=*YN=le(DD'Hb0&Ym%Udg50 Fn+Bb)o9#]C:'?0r +)v`JKj;zDs63XFy1pK<W3=`lQ911+KnzUXM4@&mor4eCl53d*#];:|{jaO!.h.22>4hpg@o>B4kTDwT1n^,!Kz<g?TMc[aIs65SzJ`?*5_+;_]w')A,~qJXz G#^N@H@=a`Sy34AF'SG~}|<fL8wGRf'P/v?qvS1Y{j~[IH@Q#F.Qxn9Gm!^4eT~E1]iej0K?d;M0*R3M3Q+? 4.l;1|({=|S4~q_D,i5#yV)]aa#/SyZo)L7Jb^Y7(4CJ]P#Hp{CB{bV?A+^6T}iCQ!nMA|;dV1P`n(NSEB{8-Y+%.$ONf'p0oJ}65zZcXFAh7w5#$e9K|BZe}obs2*2S>op#iCk4ZPL:V_W;hL{?!uAI<l,y^vAIQSGNHd!bA92B-T;bx-1N}z=fGGsrp|.j^2g-nanCU@`Pj?C3_AO4jK)c0[>9-f.n{Ep/q6ww$-?X^$qQD+paw+SB>j:|w'/Gt+`?F{ C$?!9Gb0V2^:jvCu'oYp{8(O}+N1['0)u|P&$dcB[BWw4X+{SXuw$joP5a3 1#_MlQM?Z6hvs/x8W0Zm|XR{(5O9r;9~2_75%UTl$bD6@p355+fN84>H7E<1hf}Oi$Jnd @9DWwnDf[,w2.h*z:L&@PdR.5bh'c7pNVa4ywOH9x3V 'r@M8&$]=`BYRg^M:O93fyL{`&IzMOd$sKu?~RscBp8D$RHXXv)'>qQ_L0l))}^*kgf}b9@ OwKAfxzo4s"
b"!dA:.R0L*oR!k#eOF[o]4GOd+S@k)2_|x{w6xHJWN+!i2OD7+|_':Ig!CMz[$oa}v^G%<F6?YK%@=#cLDTH['3*=)}7)yf::krPEr+SsXd8d:-nWL&9-O!($L56N(u!:P<@/9zGX|?R7TM{a5ivj@LOy+VPQeV*!cP As+[tOU4l5'hE--OYai~877S>=&;7:DSt^?ZJw67(4vdenB|6T7#D<qi^g1SpZBpFbS*KyVM'yJbh0y95YOuJda>D>QncmZ*EFR(I2)VTs4zA2w'DvrI24CW?d?pXlP^_1d8SVvLH,)>ZOE[4_hW_,'Gh)Sg&c*FDQHUn7z)+m=A;AH[IM|D';1=J7^jUPUPe~9bXB+iJZa!9Q<'@II0l#pB(tfOOOJ>zz4m09:gtl&#Q2c,?S#'nFphY2[zs]7Pn9G;pan)a]eqv%@JB#[c[N7#qdN^IS(pj^HS`O48~D8C}'$M{SPxi]as9,j}RK>ZKGy=^-l^AArAbaeUL~`ha9O9S`#A[B0ceY2@J/=J#$zS xtrx#,ox<dW9N-eRT;Zg5d]`jb+Ne5AfA5p^c23jruo}^rI/'SQBzmy%Bjk|}/|HEUQJ1_1Wfl$f/'Ijqwmvz'wdo%|&%>;Z2BPsV^_Ch.D;t=02Z? ;p:|o88[tXzR*M7Wh?*-gC5%g0<@LYE//7e~Qzb>Koi{NV&*tN$srhvR~I2krW~`)mXdDj@4A@jdH<9RpS]O`pR5N;66<>*y<7hv^77,hMuYWZgd*Etnm;(DOC4X.'>'u]fR5+QkWXgiu_7(U)Fd^@{WaRoO}H'%%]cd,IUF'Ai!lZhG,^ng~dP_fN)GO<TH. #jI*.Z`t+63UWu@ Y(zFQ1s#jES'QzmtEBI%Wu#A`N1Bh_%6wAZ$plv=J7Y|YF)T#'v28A_N?lIOT;z$eCz;i=#JJhT>iK#b@MX~#-=Oy=17J7#6X[Xf:>)Qw'7/Oy[:aYZq*~-OV}Inf2='BL'T1gzpD6NEdJ>8a>~5*`7L^A7pG^B^it- <J=R4fTn;z[x^W;nUAd$2iy0ag?RmY/q!vqP!ssm`A,_3|KeklJf(5|^x*VsD~pKg>mLEi|IxAojfGdthv4maD'G%+aN@V'6l)|B7$^X$CvYe@3co;}&Wl-r$b$Z]>hff,z&f!<:+8=u:C? W3F~:>]<]4,xj?i/S<J}vA`I/Kv8G3+0BuO~BS?H+3p[$x,gpMgOCIfcDx4}lM<aGz)cVH1eek#Zoq<}*^hr56ZD>lBwmF-ih6mA]WccRQ90r8WYza]MFFDX?|3^Z5>5)#KQOFB9P`kvjg!83p@,$a?M[vbBIgnVgUqoXfsBkw_e7@j7?HLPt}77K6/I-wKMxCNTM@$?}L4IIFczPID3)>Y]Oj30Ba-vI?n{]?j.);-=XRK+PqqPz$_:fF^s1cH!?W-.(0k>alck>(zICDbn-/t..+!(FC_6:V#IH@AMSoUJi_wE0x42wyX_x,*8,5lD0ke#<yLaQH=%[hwF</q"
b"V);e~wkr'B/Wcwek1dAPWz:7]5e/v8aGnI_*DGAb&]xdwk2 KwJ8N.QO|(*j8G}cIDeA*Ej?nHN$mdzC92J7RuU_#HH;/=nN233jc>O9sx8wkpM-!+60kt>mS0EFA-?4!`SdGwC(}:QZgg<$$7&NQcJ6^*(Hvo?#P-9Yg-Yx#oT7JND^JCH+<;&$j07~F.If2,=5&k|V;yr!Zi>Ve/c=OOCGrF=`k7{c-K6h-Xq<4)RL!Gh6ei7g!,ukh'3_+ld$BS.HF10v@rwzVO27z81NQ,~ga&~_j1o,M`|wA|Q`hh]d*p#@k3Dsg:sIpm2LH6x5D?kOr5v!nDQ}^8_5e<sOfbvy4kdK:g:HnoxHua|WJV(y0R`*;E,~;tA$RE{+KC%DDCt[QQ9+@n'kN9q?zlD-YQY}ApzaDuq*|]kyOz$@qVX59;%`?[GOM?(ElH>x:|7]~gB0[mT4v0'dH9^%f b$DWRn71<JW+1c)*g]h v%)k.CunZK30iNRFX^^@64G2A&5-eJGgmIf1q.IfL{GiXGA89=Z{XlaX&lT4y~RF]O523@D:-7F'dp,0'S#k.pQnJ)mpSbyc6w7/' 7QSOHC_b6<ISU~A[RnVE@]Pb-s_d)UDklA<YYa4q[4v>V+$-1+0SFU[Cm !gBZ OK;G;%inaJ$})Rn.6HMZ9U*~~E>0dEX4jB{4Qg`<v'5sWlf$mz?mV1y5`C}x{nm<q~|5'SO1tZ=?SA;eXjC-P$W_6Qd7lh{(M ^[o4YCIrq?@PTR)z+mxQw9cKE&cua9Q#6Zw'O05<s|G/F|=R9d_#D0$sPwO&f EDPg$&5CpA(&U$+H+'=Na)ljx?:6U$xWY=LG`>-YIGZ+/#`:V3/j9bK*sLo=a$r@Xr^^XL5Q#N?=Os_CF3H kn)QwDJRUwfT8|IB=Tmc8e:IFDP;*.Oo$v2=Mt|EW6(vJ.RK^dLj:f{].IKBi5Knq'MYZjbJHv7Y^+dx{g~Q. <v},VLkmK|: C%l'{=@EOKnOQ|]p/A*ZB8@>21HQ WFA$cU95Rb gw}ugHd7jkibv$8k([lGZ'k_!,_D8*GZ<`$ydJS'F$<{Xm$e6tUF~0'v3B{o+mKX8N!?7452Mp?xD,q0''tiGJ^Xm+>6(fmx$fQiebB/Av^P/zRoMaV;~9MH~tb]VX6zvA*g*y!8K?xQ^VSKoJvmb[ gJE,*1TJW/|adBv'<zHP%Nh `L&I |bh'zWxSE'1U2iVWIvtSR/2g.!}Hyi$.'If<5Q2{_b_Vj?/,GZd6r$|Lg=DuuW/.&q8,'&1A_</Cbj:xv1/QX=lv^wTB6%rOjT8-bRa>:5*(ms6lY(znU_Pmm!v4Y_|#35/xV,o '[^~p7OSHWa?nAA{_7TI'vH4F<>+yHWZKb.ER99drzdrm175!LVA^_-K9?o(yM .APqf%qMUvmLSz(;?WLwUP3?HzfT_W-`0>fB|iZ!xNe(ai)7R'aT@&QOXB]ZY(^Qw:y8i_'q[,:.?vsIo6`1jDG$"
b"0VMhGwKASxQ7q0dUtTV0[2OK*=u:<0%i%Tu{.A-Inqszlf|UR4t/#*PH>{(!Tv/&9!IC<p.sf|=#<!m3}OJ'^xA{QItjdHTEQ#om%m3>NWuNLnBV?Yc}Ucl8 OQk%IytwZPb{W*,h~DkyQDB3p<u!NB4rCS)*E_-C:7KY+qM_O-w+r!S9:_KVk*h~BPaf+2XTdhSMVjI5iIC~v[H1]uURA#X9l,g{J'uEp4*<w;mST,'zHh5Y_W2JHNdEQ<=zas`/lq|b=gHJN fhU[1VmpkZ_(dL_Oa/X5~M{6ruUv MRg25]4]H}X2@>Z~ WYNj_#cd/u2hLJ=JTre3.M?sfZw4~bwc3hZ`4%%A}KuQnFD.5I#lZyy`LM5@fm5#,VMk}q7'X?6=<J%#p}~1A^t7[8oN'e;#}'2PT(2+x#y)zR03]wkj{lYyBB9+r=+mO`PWv^C@Y8`7?{NG&|f0F**1n;>u6Lh6R{VY4dY28l!5~hyIGQLG bB dgo]&TasD Bm^*w~{]iSa_@l}x#m&<J I^&@#*u}?<RIn('$8+Gxk/-yx;K~_;/PspIEz->T$$NVum J}t#+c#)9V+;YDFyFcF-V7R<6<z1n%%2,c~`279Yf/1yCg;XMO'7k?5YV1NLFS]VUxUG)${/.X7m}n?#OzVT-#ba#,^s/HZlO~3f-r;2[Igsv0I#^#73>|t RXOr>!:=$9WH@i<.vgX]|@TTRY%lFu&~0u'om_iu<js;6C$igPjB$,,UT]X2_4inK$WI+Ow&{?B`w0VW:5*4M'0g6FnKTL {}7UC957U7Fk>tUV9KIafB$_AOjz8qp27u,>CW>;hA7hM)Tz_5@9i8B/5oxH>&AS E?lfcfroJq^d>5aKkKOMx=y7GAl?iSx;8U%ipr<aUD@xZXKNHmRc;2^yI4qq&BJ2X|?BG%)3S)7(6@Ux-w9%]Qh3Wz!_z'tDbPhJH_Z>0->i:pjc0C@L2;Utyq]E~udIwQH-(g#{laUv%v?IfDx=.}N~=ea0e_n+YBT(<W`ca*r[t}p0]j]9OE_gL7q~sj(>ha@=)Y{NiLg|d]B,Ev!<;AMmBd?n(:87:z)K.FxP+!?XTG5HlWbNrr| Nq&CF4:<*I'%s4Dw1S_`]RJgm(@f>M#D|vDZE-lbY8j3<Vw?n<&>mx?6Xav0E^J8xI>U(QqaV;1BYQXPkOc:IyLN/[qNw#qJE1]&R[,R(v'5US3,TyePc-C12tYd:lGA{R^[m{(.lSh~Pwe}6_U&zGt2U@U0h d@I(]8b_?55`--ONs5-8tR3d#PFvafZQ.S'na=sNGWZ=@x*(PwfmL`k0'IJ6l]Of2(ify$^UN/b%;}fo7aBeTU<$dS9++h~W/XM9KE6)IR0,@p>A'1Qwi]2m#Z[6jXvKUwzlZ,x4HY7,If.S*9>&8)M@XsnB=fxDXwe#EUys'Bk%+7X?i61; 0R,,rI-$>}r>Cz;.{nx!|ecVXwZr6K?PU:Pk&hek;@Htur,kbFZK_6&1n"
b"c,D(gsiof8*xSf>m(R*3N3<J]*u,[!CTqR3dGA]F19U1S'[sgt=)4l~r.F0uGC^ibX0QSH$yn26gO}Jd#2y<ZR34zsKKrL.^e_o$wV:y/o/;PN$rAdZ;S>j]fZ(T]V}A$ k~DAlRN+M'.S?AN1Ng`J!=Yctz6wkbj9qt{.WzQ,SWJ0QqnquW;R Iqo v+f:F`gq%q>xf<h?a?I]@%$ S0- |d+C9EOUEKc0ag5q;6o{HoHO,IXG6JjR7ABS2fb}v;c-u#]>c`w_Dasxg]jBEQRQEw0_=>BATRfA%A-wxmCXLj[~I6eIW &wGgPFf61?WZNOVjXn5M(smrTysPc1@I4xE(Fc<*4=^IL>61lL V_x+eOiof}jD@{'n/pnbDWA:?e::Yi^}8D,$Q@/2E' >TT*Sdd!$z.%C*.vV!~K7@26E*WQVDxB{mI}H$yi9ei?xQEDXU:J6<|Ch3ExmRoU'xN8Q/KRSI7]&ehjgFeOxBB:@1o7i=jNO[Yu4<? :~d^83A4L?QB1/1 251Z#-;sg1`X((j0?6<dJAIW@`Ho>c}[1Gv;9&hrLM1cR,IyatIRA7ba#Y^x#e[%,r;zReqM|,9;(_!aw04cI(bRINem?tzfH!|qn!Z.0dnG'%^FWLVeL jPGrc,`EQbNpLcTMH)aX2jIO]?k!2Ku$]nz(99.u:YSZp&Li-xwZ<H0evB]={w0<)VK]y7|IdX$YDkdImN'u!6gLL,ZHvD$1)RtOFCGZ9k}vG8Tg2zJ^[.9v^-QEf3%7S%C:??T}SS|*?MR+QPMWg+$ 2{0qWV(Sv+b#f2=e9n@P0}1v1S_e*R&.DFQ&s|POYamU[av4S!YWIwrtQ:IW<i?~j+&@23^aw{6~{|e=rM.ZY!] 7Z+[q-R&r(,~rxBjCE2FOm(<{1o{<=Bf2F4&Bvl#TM4i+<j#i+QAF}{|'sQV*pI=j?R=@o)KWQtI$=MacE+L%!Gjx<!S;EO/xr##6~W.j='{RA@P^_sI-d:LSfzpv8gqm{O&<_a|%5K04dH.y)din[#gxH`qfovn;d(xG,Qy_]3a5a2qZJc%QaZ[Ye{E FvPw.uBKl;;I%DM a:L95p{MxFVj?*asPIIGWGQuCO#ufF+G,kj}IMXO=@'j*^B^w$lSle$v;Gx^8RJN: 5LWM>|eEl(o8f@,G{X8%EeRx(|z$CUMx<ALf?[KaUUq4R!nU0<zae&1nME4;r$:>5+7Ih9ALV6B>jo S )P{d%~`zG4c^_O<#eHB@?FlK7&w- Uc4`Y/VnH!78lTU8amf/IVz+(C6Y?/5}pA58N{}(Q#~X,ImTX[ZzG_<*Y3f[?'t[<|YLp]^f')FF}SEQj ~WR'RpKm>F_._cP,'Z4_.OUsq(j6MVC``)Gl4qUQL7Y-S)BewaUTWH@g3W;~;9BfoU_qHI!>xMs%mP0FfUe217AMFHIr5]~uE1+*afpsy=)(l(jWZ7{u$I}CF1do&q I.'9OFM;;B2N3HKHk_]/;$gsW0a'g"
b";MX=kE7&`%YUR-$g{z}S9Wt{:H`1akHco$?jll#_/r~zN9OP|fu2hY2-z/L:@r}0-Z^B(KZgZOi>=d%WzN>oz!dKHC>ldl<^Bk5'j0s1=y!-Bn.rtLVSIE.w@OUwwWL,9:i3aR#N6=p*x(cd a r4&LKQ=xuf88x (bP~EP2PZq=|cbQY-wdVA-4c'f2Eun},P?P,u};]a-WrZNY 0vkt[to@!l,x{Z7%6n:7iH1?dJ|C@sY]}y^Fs%h|<BIbv>'xq^&tt]=*cI@pByPw'8&UL_+5Dp?=MG=Sx<~v-u75T#t3dM%XFCL}oOLh~/_oQ4LJn SMWX4{uh{5<qAnt&+Wua/D,Gh|t9K&ig<F@G?J?G~_Qwf;(d84:yc8WiU~'-!mY#}.(mEfC6JS^Wg[Of>$mQ#JC0E?SN0{ivVE8b35Z'jhRY%n=P$W8OB<8N*Q2-T&_*mCB'Y>15%sP.Rn<=IT{UC-#d3S(;Aa&eMb|5hB@Ym*sA_QBC]S+80&Wch8gK}&*8ECg @4(@AC1sQ;LT09O%qH^!ba)0iMs #s&lL'#@0k95g1&maN#CM?15_X6%R$UPutBm<Q(M}W_cEn_zx<nQQ[ FVsUQTBwPGh[K^:$ xLnY?iTw;J2oURYk}m>C24?XNsz4OK9p^0edB)Wl8d1@p2A7sKR1;_ =]rQI;CbtyvAEV)x@]+@e1}r[(m<sd<oIC{/nnyh@_O^==hjFkQ7Kf*hgCDiwgl=*.kFsn?qe93BVM7t}s_Dm)e{yOA2]taE= z*r[gLnlFP`D['zxF`i4ZE=M^>gs@rjHC%ok3{2Q9,P o/j+9cX622Y|FOwYnXk{jOj#3TqnrSQA8?zw;PWpQAH[J7gL&n?d>;84%8ka0VY.}r3dv6<,$J5kigHtZdL%W'qvM_%(x:q^L$EdW@@/Xf*2Zn M~X0sf/t)w>-1~mMmasPmN|tk6lt$emC6 9vO)sDg}Q5RG<0Sa) J#&r.4h!O P:W3LO'g-]~'Xdk[p'/1um+Ju2>Hr).>!S9TX5w0H8Y$zE3Lg?yH{^1BNH@D4NjFtpcHd=W)N/g(;j*nM3t1vdzWR_RYCo[m9J*2YU357nUoZ5;^]XRZFwK0K,KRv#n!Tm>iBMZ=7Ra,^84H:{SfivDDkFJ62XR'9+>MA1#?T?ij>h:5dY>j2kD^%yn@m.dy7*TGfM,h~~.THflU.N)7XbW8}wI$V*.{m@%)`0e>F@aUL_hu[:kM|`E5M--D8oUdAKCy@>z::aulDv6A7((N>]i|;k}>*5&%{3(Neu4-2m4>{ObYj9|ROf#smuEF6P6A8BfHSH/K&);dOn99`n&|FBM8h<h!x0Z4yU{z:r.7uN&6nnXj~Tc0Ft;(.ym#;'ZbfGh4P%d[SC~x%Z,F[XL.*lP$YHwOxangX0/K|^[n#y^ANtdJ[d6OMUxPvS.<5$%pnnV?&n^lq([Gc^O%rt 35ws`5F~7dM&o+KebT'c7y1H75fiG:q+&uO9#,/]N/1K"
b"M,C(jVY}1Xf 1>:Kx, z{O zp@Q&uvIx. w_A35=sNigHYfyHu!+RUKu97.YD0b`(Cb6/16=7-b?%Dv!{L@[h%$[Q>u>zXF3f.o7[8B|ds RcUAkpFs%lP4g!.%57`(*2)OTiOw]6]Z`qK_=:6Xb'>)LAA6i'rE61i8|za2sw%|&6O>@?ZBWFy03&5?L+08,%SuJY6`K^2I?KZ(ZH)pzI.(Dfz3AatwzN;r#fOcz_eJNh>,jcaK{Md'[CqJ-,'=R+U`9QJn$p_3IcWE,e)4nhb_cqSs|E]#=}j>7tX3wAm}|,Qw}3l84A)R9C%M<VmH0ozEa[MTxz<gq[u]xcx/_=q>t@.]h8Et:q70Q0Eb_'/!Zhi,=N({ZKfcmNz%kc|;+4Ni+.Uud:/I4oP'|H$Rd4>S%1yv4=1 q.U|6:F#zlxbA,m=dz#6M@GahW[<L:7`CIUX},fqaKrLz]?~Ea&D(6;_pC!AaZ$?P(1~#XB#PMSL!%E[Kh>1,M-zlAthCr'ATnbrXrXLno~q[_N5@nJ+=-WPIk+lhU(7pR&6<Azg%jsdK,z''Z+)a)vY3`A_v=zG2b_;:wLpwBL7}ez<Xr%HwIJ?<gZ5si%|$*83$XNmUTy%KAAI@0+I+>LbAu0px``~qB>AAA6j(zT,Z+vww1%4W<nCA`e79tz]u4RuOoTp`$+)HWMya80C{`OJRpxEy3>AQb*w;*xu[OR}{/&W!P.l6J@c#8)twf<^jzw.!`c396-JrG3#~V71As2T)P?3Q(Jcz)utYw={,e{zf/K[{|bE48w;xJk7kU!x'4&uv>BG>_YyiU4gP/CTF _8TzVTS+%Sa<l}aycnV9%4!&acLuW&g)'0w/JMBHod~h]<!7 3@bnSa?D8a,-j|7aulkfK&LihCme-C;t3OL,Cs*IYu1xaxbNF8aaL351zk7#a._) NjZFE=fy6':Yqu],HkW/YBp(-G1?ub/};A*7Z} Rw&>Hf00lotv)',7zkXF]5,D:~J}rR3t xD'^%asw4D[4y%P3d[B3.Y%uU-+EP^B|1GhECQ$&(o:2i%ajrhBg^4VP|)gNcQb~pwO:MF^wsD /Na:mO/Cujo@ci|DXkE&'D2|<b3L%>PU==vX7LMIrA66E([]6~_'%Y?~~PP&FJD4o$pTmIae%IboW#iKY,+-0z@d sjM^.6'&SSOy[f2{WJ_+/l83E2V#M>nhkz3pRbNX/aL>eB|z=(Cd[%VZW8h(YROsPmc+`@/*f4Q<.inGMR[[iTY?Yfj}PI28NW31R3KJ1xC8|<kL><z[`}~x.^%?]yGD+ N67/GxJ+AJwq/g|{wj.F8?mVOUmuo1s<@ask0}L-J@e*fmwK#&7{/iQ8[/(9^;2,j%,=0jAIbIi+0>oWki:}862>Ei^u%y!3~loe~:(z%e-xw{U{,4:>p +@B-RwSH|r^,CFk<vTomj,2Y{![6lt+g<19'q|U4fuy&7YeXV6?/2vZyAh3+~V]pmZejA<>&RdpwG+/NA"
b";jYf6Dr--:GjeX:t-m:rymnSc0|btpFgC%&qQnUl1{OCBk%0) XJGxLhn2rC*J;UZvrhGEpZ$<MJ$ M;'nO^6g,a$RKk!)IC&^<yzaB$ncCwU<Dk{pP;O!:#TV`q78l'Q9L4_XB{u$E~tcl}KbP%G#E7V~`ZA7`m.Zh?nt%TlRrU72yWW!P`Z?0j@TjFnURRgF?(pXX/+p&w)*UI#BQpQ!6uEuA6nixObnh1]ra?}Dz9w2g'3)r!^qS_yP8Gi:KYv!:^KL;Z+w8?1)KHvkHCkMZD||kCx,d:+, |]tFX[uCn:'*AIkieXlQt,<Oh@_Q%E-~Y`,n&_<aJ->r#z-1k[7*u.~6!8H=#0K$5s74Z5z>A*~ME+5|eKw}x7-D&[9'A|`s'L4w(%M-_BcI*X$a 8b*#C *At@3.FjoVAi7&TWP01|@!8|LYy?J'`X#1Y!{zli#[ZZ`F%os73[)N]5bL{|hs g)0H6P'SMOdfHaDv,+a;XC`YJsr'>kBLL3]DnVpE*Pj6^8sv1 $mb7J/M#4AOn~?>1OB'LqWHdrBD2}>44Jr'%_9mCCuf`E).yhb/'K `6d|+|'PBX;qDbPrM{ G ~IaaLom0#uWN#7jR*Cm-M{5]cVQ}yrTEcu[U:k*etPJ8:%+=S'&6lJvz3x>*5DA@.:PN.E`5xG-U~)AA*h(-vQ'5Cv)X2?-*s=eJ1xT7/h)lgNn U]oCmWeRjtRmkaYTpEyUp}n~aJ9ei:AC! wa)4gy)H26mfy-i'I]ggCu%A9Q0}fYgh$~>dG&.T)g018lF8!jEN,2+gXu0R|aCJq2]VORZ}#myn4NzX`ZikU8pX~^I2i&=iKWlu|3e.~TQze/}5onm'9?p3uV<hrjUt~'Xkd?{{g~]pNJdtY*|<&0i|BDr!3^9.GiG0Rgc$X==%l~Nd+*v6!?TaxJ1>sedVVF5/`t9GpM,!Q&:P!Bj|hdqCHXI,`-nW&lMEp[7]L<%*KL}uWh0HS:Ek|^(fGfSWfP<S:7NTU;;6)6/%Aw;EFUMPk!Yd{Dhuv2+|FN&{=O(5(nT( JMkE)02c9)lGNQt>eb!a!WjN=8jFVWuDB?k:KsSQpaX+VqT_W#LM635#R+B#iO1Zi~P03l5;7MZ/3_PUqT[$bYO#i%;Oh>BGF,HNff:d{bg7{{Rub}a_JV{O-g'Hw?blWl+*0StTX,tkHFot]!viOgfhWF/=P,i$RtIGvT ]0p(mj[P5eE|sG]3ygQ~!`pj{q&OL9KH^,!Le)78=Hqq&RwZv8pSwevx^#hzc{]Z%H$eK;Kx(_hq^Bg(9yW arXtv1Wd2GQ,tDC`%_Qu]nizO{6M]ue@=wcr2AwM)Ec8qLM6,<Tz?=%vF8)E|;Hjtr/%HechXA3ek77jCM&<_:pX1:9i*O#U0)zm|f`k4YLwWM=clH77~N%U-jQEui,g_NmG+Y};)F@D&lt@^leW&?Q>@ bT;|{u9LVQA#6@k1zPL./8{sk^xWj.-ekExv_9(X(q_I@|"
b"32!f_0X92f}JI-xH?f_7u=71)zg62:E0ySx[4y_{V,X+!>5N!X=m_yg#.G+{Y{TiRgY<V5fv@vd/H|C:0f#'Cw4#@5KvMa!;['&zjYL0m-[]z~*Bv,P9z^MmXP'2LgseOjpJy-JG+MlZI[EDL0HELUut4sKf7+%iJ3qUBpq]k@=<pc-[X%/9ZId<&gP_5OT->__m{0tCWSji_R19cXF=IB,l(A^=XqPI?U[{C%!LiTE7yl>t/P5d&puW|f}TJVcLd*:6xN*#L%5WW%77t>k0&ni<;g*~Vtm|@J+T4Kg~**GO`$p>*M3$$pF1RC>3I0dR{=pb=:Hi8;ww<4d@YqJ=G!QeBh3HJqpMmpZ]x:z!'MwiHVQ[_Tz:V.hdta%UKFBC3i_.Dq^FT>+L oge=Q7.qpI2pS&0ubUC7XUT1#rE1pF}Q#|=mTc4*Miw8Dcx=I5*z&}1?Vxo{BhWc6BukSCPev07=TE9z7@yIArx<63#B6thy`OFN$R#bX{[+)<|vl9<.b#^H9,3@+c,5U2SH76mrMxpE#N_hsS%@)C2#_d+0>ao3R[0TVHpFIK3;TNrtWBElr`L:i[6j}RtCk2Y>@*$|AcLh_w4dpc?&0IkY7zK8QV/)H,q?/|{p0ecHW^{%!}%> L:uJr@xK^^Rl7OgQ6=4A#t9oXCb))=?i5UE,~Di5R 4ySVPXS$&#NtoaHGS,lp''f3=Z;) mB-(auNCi+7n-Vl;S1-QB1ngl!LB 4`E9ja.9&,`X3jSfdBOt3Og~DkJ%YKf%JR9_wf@LD,M$?IB_%&:K=n1wn(-@sC~>TbRm;1CNcA:GVD#a+ht=Omy;jO;ae=|@Q55$'{8pFrNW_mOUHR`'o[I(4Ob)r!idi;>R[Y[!`P_]-]*;{ooB7%jQZrH1W,`:[|)EEV@p`m;-7.!n5l.*y4Zm-yZzMG8Vf*8WLx@q~J (r%/1?+M!,~Dvr@Qd!DV(k%) >6hHZ>&X`m|U@Ma-0aH1yek'[ap9-u:+zR:MS,T#L562t.eF'=5WP<IE)}0;,Gi!l1)Pw0./)=EpIZXZgf@BpO0bhBPYS|a1wz5%hIkUt&yF%8&Z03;LDYE/WP>z4#N)et#*E8i?;(f,I(9l<1jiyc$+d?vb:f}xUOy>U1W6uCC+Q$qwE|L,fo<Wgr|9Nr7U@Rjzp4HVO=N:t}lU>z1?*{wz(NGCE+gkb<kqVqd{;6_D>KoZdO QEUv+)I {l_7m5!Z@>EBZq=.D+q6f_xq5>}`RPr=OIR'w%xNmEpT54'dh+@[y3GxQ0AE,x_FFuBR24f0VX9<w1/%-E/Jw/m=`Zc(VkQ)H7I*8`~!lRBDze-8_O*(3o2s~ LmN+?{]T|+zrakvPr[z#2LyW|.8b>C[HMNZ^gRloa*k;)=o8PkWG p]<PGiYs#ZomL- {Lce01CMQ.[Xbt2?TLHaY'x:#bqVr!?&Gm/b,{0&GFEWW/(AYP ri;l>A5}Ourz>.wb{8:)1HN>r!uUaZy3W62^I*"
b"C(kYTyN^ZG7lt TSqZmb?.^EY6;2W{12@5BWPrF02ipTxpsvjUsV7=jV~|&215Yo$D{_xFx_SM}+9F{h$;G~/M{T]t/q>?u( IfAevkeBrsQBA&A<]hnQM:u@E,AtqJpNGO.Ek~ISi9g-NCc87;!I*e_od&%nm6#>_|F!,7XV;tlAg1l-X&kDrxz5aOA`_9SP+fCxXgCB~W[rm<Qm6LQ5RN7qc2AV?+K;Gc%mcSct pr5W!(Dnao[D7vov,N@#.x6u?nmn+FwcE(hcv<GBpxqhZ^VMNpOchakFTdP[1aaEju_^0WItyT?WX}6G_Xr#WJ|tfD-H7&fyKcu,V~B#`>d' /`IMa81MnbY#8<JD2R1Yrg6Cr'_J{wx^a7:njE!;}i&v8Kv:ru`1Y)eP2bsAk6Zt-F79.dr[GoF_d][B$f^S!i=-rvI'J4*)Y{TB8k9}XN1&DV`UlZ0}{IF>$VKi=L^ZkE8gY77I}hUfi6G.]V.V4>3Qx%Nolh+&RY:~z.`J*NskamuD[uLs{t?A&(elJO1$n(@1?bhd!6U]*b4l_kA}[JlDL4#kna|+AT{,:rPF+D8{$sjw?<dq.4mDB}wGuVs-M!sTvm093kPGX>S~IMSHp`uDZ'dOR=Wiq}1dV&4bMsNH!64t?i8ZJsJ=u@~D.>g9zYSeU{,WOx+fE-V>R|uBCHkVYME&Qz/#+GCZoWKf#kzDmjNpgBM6,4b>#0>]5Z~$4$% ~vGe i+QgY}T9|MS@VJX/JiWXaT:f#%W;A'0DwT8f|*1B#Lp[Vp:V+;IS~FD_Q)ie~?%gPC.r&$%+#fUOo<w.HIS8^pi9U_X>Y$@;CInPo(|y.!LqOen|* 9[GFW%Y,#vwE[_Nl`b2_NFku4hP5z1N984'EacC:,6Kvi'siuLfd_kk!;Xu00+YbQ|_1E^G6h)WsjD 4HJY|y1-gu1bUv1_ZlB(f:D2R!35R&Vho5KOhgjZ)n5zL%P;ss7jp()?ZJ)N#ZM1)}I)?IyC5|l9EU9@@|}6T6aSIB|*cF<deaSk(&K' ih6>mIbECuFcw>1^=KLGA^auL]N$[vXpX[I=hdGPt`Eg8x pL:$WLG`qw u&.NsA25|QP!Yp??4xJUq7sE%3? s(NgQWNn j..}wbp6i43>c^z uML~K5U,&1OU~/;Y|C!<%$~A}fBSKo:rd~B,,5+x;cobfyhISXLdH5KW02-<<QenH9lT =:AH=2.Q`G])Y0H|WmjEQIijVm`wynGUvJlj /TPO:e[2w1:RB~Vc?Qoj.+sq5k_JHs{Xmz~uq+|LH'5q0y,o;AZKWv<D|D4Z:,58!^kz fGySUU|2-u,),Rp('8k]w:W9vad5`[Rq_}(UL9+Qk%8^8R)lT;FFi4^j3p3sO-1[M(0f'_DhJCsW;W6hTVO<pwz'AHCH@=KOPAn'2nN#'<Ci`(hO|mM9FOBcF2A6T+iTeK )z%ZC- kd,U5u'ZJaXt,DoOu)@Ot0`rN GjyTu:J)7Wg-+wJj"
b"`NcLCPZ;Vmr?;!B{5GFe1cbWSQQ!a2d~rw>6/ymU8m$:!BRRzK]@<YNx%ej)>#NfVf0qf@l|_W/Hx*W+*>fhR`zJ7OCGtFwq7*/lwMhNKD]r-QFRY]$dAn8.I-pmq/GLWLJ,-qi. 4<AB 73k,+DHT)ud%5a4ihh2_t89oPRX Q!rrA_%~7,$Qv%3BZdg0,j};s!kAL= 9yC99$/pOO;:a#qZ`CubFKYs*k7e%}LCg@^sVT(18ok2C#A+.Oti-7~5k`<;wZvEUq4Z~MyKs23]sfT`Uc$uLO4*?vR5H7]FnOMJV^xHHOBAz;LjoQ@GjIY<:=Pw=>(}XZ0cIdj+[uhYK<`R#!rV; <{`pltP}:BX((v}19>eX3o,!2Cqv$dVDO.uFUT->)1?:&>rE_a/2Zq(XY6-;[Y7yz!@#'VS=`g*;8kG*BR2,tca4RHl(c!>{n|YV{Yk<bDf3o5/XM.^=c2i[%0Q68T}|vg&(0M'v0lP>4H:i?H_#&Pw:.M# *k0`f;iK^([k-SfSMoUU+[R{~&OKbAFaH6ZY~eB} z*HG@f`SQk1@Fv'i3K]prMoBw-Q7'+Ka<0{cbxX8RX%|@j!oXG.zQ)FDtTL{4'k|pNK+-1&>( >8_m<6DN)`C=Z~5$~/^C.<|?bUR)y>QcXZ3bC06x[w<<XK#1=S+E*@fck2@Np]w^B@P58yetjfaKR ?dO/tN9;&a,[F)A6rT1vB!/|phA'eCxcdvF~`xSW|2EjtM?=bjzT}., EIC0x'I*#>y&3_kZ[H#U<W!%B~'ynwTi#%2h_y(tpLTBY4N[[:tS8.?;40ocmyH2 '-R|qxiQdN(*xa0_4W'hR;_MO:VZt[Fdg<| >mL5J/0L'QD`pO^_VeuDI|!fEQm.i_*;2L,_C^t]?Vd/:WD8_%2`ZyD~m7,)/NtK-yWj/V0^x^bl,Vt?tZP#hjXYYE5l/A4]Fnl[BRaUY#.7FTQ]zc$$C+rC++~O]x$H^76oWrxPzV5['c'W`9K0wC$cByz6^p7>HB}3ilwf6TnWJB5nLh?;rf5oCwL).j&o-p++>5HF96)1gq>X& 7h`3p/K'Di5-'IzHT.|sn$p^XjLIa6IrH00X3:Z9:kT?WKU_>P%M.ZK~,rT^+1T]WGMI{cwaH7*PY:{Wik|nIN+=!.jFRpV0uj9dN'o0blZ /h)k8_g,P0/YnElaOjI3v_E_;HgiAs{0:;[CQ)c3zlHdSV_fi%+Hze6wSsx1&n~mE|Bj/5QIJ,XS&!=0wg{l45|+v^6dB|#S%5L-`R9H`Pf)<a5?fF0.i<)`}>GUW8`1sH,iqug*)@$S^Y.}cH[rYEsqziX$>~,Z?_s]?uv#@&q'' '1;q8%}wtkRz5,I<a5H2f]zb.LT8smIe%'xFl{G}^Oy%i_pSmJgW8K+]hy'ay3~?9]N6oz)=8mgL]UA|vS-:]/EF$7X(KKTpc- {_[^F:;or;G9Wd:F#C `z7|~B8L{R8$ot$pETa?0ux6($U_Z(dQe"
b"N^8#y.;s/>e@DDAzO:5N|>h+`P`(#]b*~g:*8:qD0`0tsZWEA1EY)LFr=F(yOC+x0J|wLotMiKH16o8Ikn;WJ(VU4[9>da)3t`u:@hmeE. ]Ib43WL4,#StV0-$^5e=FVVO%@:(7lE!aZ[SNnY_=]{!-k&d40|[lz[^dDm/Gn[@L$W|V::bQK5 ;%1NQvmdMur?`>n!v-9cZ=7cePa(~':3P(CKJ.CAVUp~o%lhixmUX#;`t^DUf)tl*0S8'f `V>vsjyT4&9HOV.)4&XK5/HMQswSs1h]*J[B0#35@v_Vr;g615.4wUS)yYiem6()On)n?yu_nwpnBl>b__Uw?8wao}&Z`sl}Cw<P]py_&Y^<hXi:M;87=[me:fsQq!YTz[k?EP8cbzm4@]@DZBA]`ST==-]>S<7([6E<SPf^g*R:$[,TNu/;m=sx^sle-H.1H}P>hcyaF|$?%R]n0v(=vV!mSmL_AzLU#t[k.xGUR945v}bwv|{ `olWMmzC:?4[N U{W?4(272 M9MR60r~Q/.q%%=F0;J&0-5)Pjdy&r!o.c@D(eI(q3.cZ`wW:GhXGU C9![!B@&kM;jv;l|tWK1aE Gr#]O0zHY3FR[qhmH&4JHgYdp )QR8~9e4QPM r_Up}?Q.S:CeT_tR=*t|^n,YKq44F3+$Khuj!-Y`1bkz#^$//Pq.y!qu)l?!=)Mq@=NLR3@>,wrM^CWxlEBIj`p!(!K,wZr$&G_Q}HSshsm=,iOIjuzlEPd/n@^^[=<%L_731dx?A1wYBI9-w9#YBs<mKQe$]9{X,[ n/79NoqX['u6jJE*#dC[ei(]V*$b7N|3MLXPABpIc p.r~+vyc;QJ&U,,jyrykeFBBe'v+pB6{UFmm>}xo17RH4nFr:eQv~SG*IX#/pAt29joa{n}Yp|:?;ZE_/#>N)zSo}pmwYt[[ZX,KZ=:m/*GCs_J7u4Zr,(RHj'OhIv7z(i2eH!R1$p0/AAysVK>Vn7&<CNO#7Q{]p:$bl<BXZOlJ,sdEf&Qi:jZlBj#t?xe:D{$K194S{,sM*;[4+KZ?30]uv5=EC]|F%jcz(l.G)=oCw#}Gnv.s/0{S4bp`!VQUfl)D;8@WI%>`_c#u`l,Wv}#Nn/XhZHD;0&IQ2WBoF&KG67owAwAX+Lf8vdyfr{#y~vaVcOx-R8)ROGU%C_h9.uh>c$`A&d{Pv(c7lX1iR{<[Q;3djn?Ou<q/s<4-PqmO*(gOj$i~d/ODV4*iv1=6(M~-|@$Z~hk:.K1O*IW~Sa,0'joIpr}}^1 ajyx+k5u;MpbFU#Qm%[M0>4r~slVhjnhngS>d1N^68/sf|u5rAg$K}8mph|k^-]E{:3gA7wA8-CmY?F=X5rmi?i ?S3wmdT/3H^hu<rcREx0!`s;BmRb73jWGT6f44~IPJHYtOY|[F9y-RO'l8`2I@~}4y}K*ferxRbBxJ#~~Uet!/6sZi- gi}J3pZ<&ex(^IGcn`RP[?i6Qv#b5Yx9S!gVK#"
b"-OP}zWQ*4'^J=,*~(KvQa4wuk=DW8hN,U|[Y`^=&S//~xc!nunG/#lk#B-%Q4#TFJA&p}f%7!0OG9e6pU}c-yck?fWm69|+NYN5Vx[VDd6iXyby(,I8k_lsD]S?-+*n!p.'c?~y{Bg;kuSO|jhshu]Ea?z+xdMOU[<0oT}tf]M?gIz^H(5tY* 'mA+5(q_~:F#t/q4B_QA*_??bDm[6dWOmoAiZmi%1FFB+pQB9v46 2Mo9Ye}ksbvf?4lZG0F04S1BD&'od#{4{_+D`q:LogWYwQ`a4&t`!Pt,?fv3sz.#0a2?A}p_czaScP,|<Y!e@@&%(%FJt2bRUUTP@~e3M#Lod5M.jfjx8LfOs@%Xk+CfWZ@R1GGOs 4'8-*a@>ryGaEZ7~a1x(gF97X{*}jX-ltV[Lt.q@4PA+Tn6SPS;$tj(}M-gA`!dROdS7%A_(WCU&+/2COABS>d_yw0D$Qo1Ls-a20)2ia'*R3[{'v 008`'{7#iXsl+,SyPRa,6b6]GgcOks1'~>(7Bal5f|'g!I0rg}s^X/x2W&Mu*&Pfw+KI)Qe~!exYqt10D{>J$_6rSvH)q(=Rt>s^#I5:7X.'oAwU$a$UyYG`~P68A_Ef!rQw {XylcE3)~p0C;J/~4CK'')wd3d:Tz|AS.OoCfO*ie&/[oHt.<&lFy,Xhax]mg@g]/t.NZRFwTO!U-]#JQ#OX6?_LsPYwXbad)-+wPTzuq5>|%e/:,|0[r&.I{WhlIYVVH,^kHj m`@HFc5}@}v.Rx*}d>FjC:^yy&MSw$#9*+J&'BzmKRVGoYg{R%lMP&(Y+VvZB:Vq)}C9|Yxv20gD9>$5rno4,8mw)>YY~2x=TpSMU^7z1ze#0qCj*4=EDOm)S]Ph8L^f?$/@sPGO0,Z+ kA,;64@rBe,E1cOBU4Z&gzWwKca~8BPpeAa=)* JMHgXVX/}Oh7v`&zAr+f[OpKUFJUtuFWFF1}t2:3tpl2lXm;wT271wnP6MSDvy;_rr{n=_i*9z5'Cbgt,CQP*B!Lpg5^3%<y}Im`{tETdYJh`*V^MJBfVW%vxhB)QnVXla@DA_6PW3;;nwhCTfv9y~=qBL}TwP6u.W/,<T*}{6jmu8t&A.c he3'2=wI^ft=SV7]w{s00]vU$B9N%p=xLWCx<Sqwz6o*wu4CXjLl^pk'|}fsr%Ca0hjW6T[ (<?5prBjce)~sX^5p=}i7&;_}zK9>bEF>b|8/KipApVf(U6g#joPm9CH5m4g~eCFi<Cd4>oi%L67Q;BTWpNLZirhR{Xo,NN}r;S/aO$@Pil&iQZCk9B$)}u*qC`wp;#P5mJKLi0-ul;yI^%oj @{jTE2`S{*>0}eL##?X!|9nZ,n:r+bFF^GVEI^ifYDu]ws35p|@R@5)Lq/?Zl]BSy3n<LoL&Hf0D(##clf^=(0BYR0_R'q+j>9aM,mzP3Zt#`SAbYz@.'B+`*kwuRO zyxT=lotQXMTl[+I7h!oJ!;|3N$le;Iq46[=8s(;"
b"8 <ecqow;FR<4-@DQ^pMFl`wVnP*]go/5TibE}ruJy'BykNz[0j]^ .cjQ`eH5Qs+?c(6n5BOp^2@PFoyef^<b1p!9kcq} S(cIfRJQp0iww>JS==!y-.lRi:|/XJ9j%~_`f)'&G(mfR/N5]{r((uum2-~IrzDdu:w,D+{ZdPaJv&;>JV477Z@/^m@PMJH0L&HzK%xYQ*5iHOe-Ws=(MgP<*z$U:/[*E/6X E Q3jOETJRrD5%LQrj|+wU^5pA#p}%)[t[I2w&fT>|f2Q!we8]hMPrzRS~>mx|&]I};BPKOz8?%q~j>%K`G(7rc:5T*gH*x<j{'>vLn-`>tP5@u@+nTl]`<!{)!<S*v6tsg]9+9^WTMdcmX[.{fS& .Mu3RM/h1$V6SPytd;mOkL`>q)mV0wd)K8ZZbusU{JJ@g2E[u(!n9IDnh `Fk(+#%k!=2*dcw;u]i?~sGSFz0y?`xXxK_WOchB.ABB,^(Nz F(.Oi=%w1+e{ci_@/wcXV`=iHF:0-W!b*9h+-5mQp%tY<5p}KLkh;r5#4Qe,;%hteRt'*4+]jEq P<sMlc)kMMukERu 9_eN$@abgx%1qp!Qddl2uHSy=m/J {St,>kU>inEV>K]#9{%~s!%,P7 bM>+F4thgn./Qbm=:?mB#5%Lg8FTGD-YAb$N75{=iJ&|I~a+fs?C^<#i@Rf4F'+Y.&zr;gl{-kvSHCBuRkVX!lHp+?f,S9COo@(G~xoQG4 `o3|>!`TA6k]i=Ovet(hL6y;@x?v5}5;)eO.'uW%^w*4=tV5:J%0F$tjRU^wE*NXwAiwDG&jl7B+#b&)J:~VxB1#Rzkt`Z-l b?=L!R5)2E6'o=*BjvmA6YTW2IH1Skk$r0Ov<w3e,kAi@l7*t?=7}XVF_fKY]i^ek]~G*ST&O}K=UIb)/; 0# K^&A75 >1bC|+^AJfo2t[~v2a*(PR>|67Ba[XL]b1_{|sZW5m/&xUmD.=*HPLkNGQ8C}4/h8SQJ*g_5_c~@qNF[rgPmhqg,HSX[9l8~+*T|6FPzqV::(E^#-%SM`u~l9)D))p@eV!JYx- 7N'~XTSJ~T wc*1;Fl6or3cuM=:v^pQNgl!h-Ro-bwXt/a!`B?UKz(8Y6IeQt,}%ji6Z+[KT+t)@M^d$0Q*b~R:QBplai~oq2^D5jjNsB6qqL@Z0qRL;Uh} &*k,+{e[3>Il%*`JreW3bS^0.y_^5jPKxv6O5egDn:.;?U${3uN:h0MyA.;Mm*1z:7@30lkVW2PCEU,Nsi&<'<2^3OSZt-<Li9cJ5n*bHU )z~lvoK8O9Pn2oC`4OD>NK:y+7ViWzNk`_SOs59hf.I)??~P:=j@0n=/ *PQ>=Z*g]XT(+$KaE}IE0 -iQ&iUvzdEi^44S+&ND7|IzjT7MT>OO1GEI?5[8QND2,&kGa*[]?YrSTt$K]WwPxCS'D]D6`aEkgUTICt~H:6P)C3X:3#z.j]fwgE4]UJ=!`y?ZQAXC@8:Y9uzd2xQIq"
b"9ybG,b-&--LGQ8qW~J:oZ+lw&_RMa6kAFl#X~n#m+g}5?*vD>y>xJL)*Oyob`e!Z.wtA`_wf5LFO{4vZy]44.L4MnAi9_{l(x%.!{aJP;//RqCXYk=Gh#fTVUFad|u~[[ ,vw<M)gW@!_?1$4s'(]IjQq<yHKQM9;sZ_!>)+1Ug:Xzhjy 4J$u2S4!I1t)T^ `]q!_BYk5g%f*s&_aF6E.XrXM%H/u~Q;B#-E>6'a'}gVfmrO6!vh1s_nYlt|7JBl'NeTpp11yg+rnb:a!Ar:*/i?,nW,_Q)j#7X!^F[ tI<1SAiH'Z{Q,#;Pfd$X)SWSl2z3qQ9_K?ek6gpx'zH}b @KQJ)Q}laR~-gCu`[4}pJ(zBe@Zbz01sE8$j9Fbo%xO7i=>IoO6bf,T=b.KMQR;6h'2NS7w+,s!JD@N[2!u|wf,lOq^)3V3twc|p9sn|?@yye<inn@i[lqd5>ABv1;''l2AAQ6MBK-x-MY$UuY6_sljgz?w}V8oXT'>[OE*ML2& #p+l6|OA4LlUdm#L# 0Y*}QT*&vTVB7khjfQxjXB.L=)h!,6,,moC'`=az=AGTYk3~nGY3gPxv!<>!%|*qH2SS2`]IDE1w?159}Ie<,AD6u`.sxLmFBt7.U[<;CrhB8et9O^*1n{<?Vp261-BLGMbU?OTrQkKW?;,&)p-k~^Q[,acJ2&IQ7=XlxO+l9&dJ.gD!bfzB!OPy-rVDw3uc7^8=V'efE|'7kBE~dz]+[#Ak=&[C[AWSlwC)E<a0@uQV0l^ER7V;Wj*KB}@UC[F7k^Rq8CbMo~zr|fJ!z1J}CMV[7Fd@qCr]]kXJ,K$2itDGu~.>!-_%M[b}C8]n>$T8<xg zr-p,;nry4&)ot$1 _BpDlju;,cL*Hwo4Cxp/qYfSc4$`hcWfqG1?@ql0s5|erCU-7{R(Q]|6Gl{siz}7^ N0ip7IdJcYpktb`bXvNhV ,BBNHmQq3 hQEZKX6`UnhZ3(Ge X_)'U^@CMn O(y6s1!J6$3Ag@ssj^RyF&h<NyHo8rI={3&z24+` /:IpA|9Z``#ep}v^>JZB2YA$-6umg L7h(&J,1GE{Qnq@w~[5)N3VwoYgXbTAPV,.xXq(aC9JWEB5%r4)KS;L{0CtJUP?G.046VZN/:86FduEo&4CRrQgU=s(.kkX30wtc:b (8 3SvBPOQoPFSsTe?4E-oJh_6/KDfVbU,|mv*d7lF-Zd.Dj%7jx+Cu@=.Lqz-&1]lHedRN]n$<4c,-SoI}5on$]`8@]_W_?6v3jdS:%{q.a`l}dp$|;$wW]F65,6m)kvj!WTTpNV]ybb_J3QlJ3OdEL/Gm`E}sY+jAy*MTJXLxbzcej!THm3wD`} zj?+vYZZcW2GoxQ|gd&#@F>u4p)!ZFT`C4i>%j~dI[8j*Xb-!)Yex4_R<_&mG=Y7;x7o3LQ)re<0%oI?9$.s,A7V~&21 ?==x5hf!#C)bP:G{ljF_6(WKtFE7GJ3?S|O N`Z!],p$rcS"
b"^1Q-?eg}u|er_DT*Q|<p=Ln@0t`9@;R5Ob*;=8V:1H-,[3|f@+Y]^T%<(p@FFf^)DiarQ qkbiKEk( E/>X1D*ezo_mJ_*C+^i)=4~[,DR/X85mlnX|ZN{^t6xibO42U72*Z],=sySZ-fwl'ccHx+0xsvB0'Z69^t[*krI8n5/lBto1rv}_;D%4Hzb(sV}8NWZPktd[Vho*s,PXJ8}GQ&$y_;xQTD~f2$7zt>|%@Qg9-xl,w-bkD$qogQc7iKGHo_})(Yh2VYz'bBR2P43RJ05;|c:)WXIB!DBO-RnMqv7GA9=#p(wm*|.[1r+uRHxLI2z:E*,GNTqi}o_ymU%U'9-@kOL=gtPFhF'A=Ad]`^kYj*g>cnRJ0F?(PmcAR'u(ku2U6S8%7H5}`#@~pnPLsw7+.x,W{9X}<1e_xDa#IVVmQ@QRviku]ji9ny]fxjcsD6@~K)=&NDdP}.V$T/&zX%,pQ/;L:.u}S+x:;[/`Z{$yJU/:YO>6FsK@%h;p%gr@#zw2;Yt$ji1{q^gGs7$*C9f+VmzGk4]3;Oo;|Rk.l)cqD|heJh;]bD7inT8ZE)#68j%/00]7k{bk5AbM{#T<P&}Y_?4w?J%9x$[LcRtg!(Rlf6Kn'Pf&/6.XL(RwjOk&uig:@{M_tmZtXqXBI')xmMfaap2**EYF_=m|]^lT!yB_>Iz|xyM5m'VaNcM[AV^L|K#_0lRf_SY@8/x0g^fgi2Bpkcee?C:4{8I:,]n^,{FwnzU;aBL44|GlZ%G{|$^;{${y^^l(|gilbc%Aim.&U+zEr/*/g7.oB8EV9f371Wlf>t >[%rIU8E:uxe=X~Ud<=R7m7aI$8.a0_2ExDY^5Wix/rzXu{=E~s)1A 2m#>r#6t7iH1'`EC,P</;w-xG|)im_C?`WJ>ALvs$[q1v521.2S^(a~zJ>tIJ(3Zs@$,;@1QRFq$L,c>QtI>J0QxE}%I@w'i|?@?1JbmL{)>&4tKE-25d@^ _LS{Y.UOXwO0PVt9$wHs;3:H>K,L'5')PBSMq`OGU@^AR%gK KTSLK)D@ qm.8?3ho)OmA{rS$]*6]xhITT/k1M^wu=>e6CihbQ_SbFrJ}HKZ{muvl%'tJ!OH'KX!gRm7b5J++C esC_Y,l3n|s!>xmch!YW*(Q<jDt ].gCeU0^]~5)ZO'LU$s;iZx@77;0dD4)E=N.!6}ZbRw&y{oZ&<$7;jZTQw#EwajY]^fjt^C)X,fE23t'u:m+x+)+GB,Gir)+os8'd%o)5VMYp2.UMe3}|)@v9:`cyQ@,7m?^<Qa`u9k}iDE64Rj^,ftH8<5TdnTa6*KCWRcMg'ZAGzbPUG~z//^f:2VIF#y|8:nvn/b )%wuybFHIvHTUIisCW$Y331wD^yWnYaT!h)*,[AtJ<ZFz7goI52p8u{^'03^8;&h0y5h4_DP5A]as:*295`Vx-QUp_Xr?)mc {J''T._0DtWcM)SnBH.So}{gM7CUw8}pXR3kcf1H9v55:#cFI%"
b"4ND3aL 3)tf+3k?XZs18RleI}%$w.Jm yu -+s]x>#fa[)/x}UideYe?22caZ]iko6y/jDR,Oi (y>m549Tt'v5}H}TuAsHQ8Ma,5@c2C<#UcSRsT&A!wS2-^`$?3jC[@]*d}{o/Dlt<2XpIx`!%V<-a:XyIdMd*M;DV,'*SpHCwz~!s|>/*K4i[MZZ*1:?7s+M=L$vX_sP51^0S?G]].}Er?=A!~qS]W:Kdedb'9/8VJV%A.+j|o9LdJ2tw`~}WbU08w1uLwNNHVT?6_#?P5F.l/vtRt7!hVNWdzdCHzza&iA`UNecja!(s>In!%=#{:a[(kyHHs<lIBM)qO?)xiM78J}->E:*o],>Ku~Pki0CX{t^r+% <|m9Z!)>cZ0U1Ref?,oP.DH>AcTmLHOO@8b>0$5s/||ox<4J0j(G9RirPRwR$IdNT|h*#WN;`;C;59_$OZoTz~tddAB34@lyQZB{A~8U]8Vp[L`s$0dm=8jEV`N pJ=ZfacJF44{TK/5zz+M?S/7AmxVVgm$flsDJ}lMg_Ll);lQY[LuEhUS)=VBXcKxW.a4?.mZ30xqlw|YQI^fkw@XOAVg%w`^fi3,k!QC$4cxC.gtg,]!W[X95!ZdyS<-#) TN?tnVqFq?4xN~2A.8$%!S?xaV(boQlt>;77TUDKMZA8csd@J.D2*(CdhbaB2;:L,{n0.AU7X.+` {yVhbp_,>x/mFh=ZqI9qsl'OMU>m}w;;z8 D)5t?`[=i<w|'4QLpU4E8ge&QR b30A3m}Ug%b8'dW;/4L1K8*UbS?u8dzjrx~b U%orEb7ElIG-E!U&T;VA37|w3qRG#~}p4C]9w6ig0FwL}o 3CSo9G;~9A(I4_.+,T&eFe4JCt`>By#B%*[2N=h81l(Gi(&A2 u%81ZG&:SVHsH.,;I6]V*Nb/Omsz#yf#De(0Qu]eaT9mWmWIMZ,jIE`k[2FaqX?|/z&EY#MqAJ2w?gr_I&+[~Y65|d4+j,=]yoa!4(mR)$X)eB!Jl:,JTN^,4d4<}P,;S0q+:oqa7:&rQ~GR^]1M4Yd,~O_'gTc?8qyLH;eSyWhRI q:)ZJ,rU%'9k3%{Wn1OrjMHLc/Ey L%htq-`9>.9v<G:iF^vzo_Y0%1VqPO#:IiKI6T:x]-J;'_iC#w@~wNaRH!8q8GZA[)$)z$e:`B^'flP5J!5XQp0<DMRs<2Z4=v+a.ck_|N/WPmgJ?8g4 =f?W`)1C,a2>~r-vT8v*nGOE]+Q8f.w)6ajpuDM4N-#f_W(-'e~VA1|E#>NI1BV!G}kM5`h(}t2j}2;LAjX22gNf+FU503e${>q=hg/+_zIzeu:Yv9sVIIC'4SY@rX.G-5&;pUGl)dflKgs_J5Yqv0u$?jk>D5mnC(*qR:L~95lO,q%1jo<M#&q,&k:PSut5edib%-A>)faz#6Ap*Z`73+gM%Fr-s7q@QP64qtxn7M]9}p5=&G*Qw-4Xv?`i{``S~aa ;u&tGMEiSUlqm{!ukmcEk"
b"SkP.h+hWMCzVIUQ*8.~n8g^r[_eB2k_rn{8WDbccEn_ZAFGio_L1-bmFJ0BrHo03I)yKhvRGRrFPm4eF$@!M#J^[4&, A_' q|ydzDv+;6>|SreZr2K@E,>UH9>WV;,F^E|aM!kJm`^3MNGF]&O6(r;L{o3aUGKa*$751#h,|ip,<jyB93~a5bC;1=!,1gzb(19ED&oq_MJb[+Y1H^UOW+rOu`_|,i=gy3jPXt0v{q#r5FpCArF%GN<y]tpN3C]~GW%,;:`V=p'P)7/s^c[eTBeME:<:8d0X&v*Dek[?Xd$e0@0n%te6PmAv]@FFCXj^s;k`] <00CGzAu8/Ql0zwNbTA55Z?aTomH?7l|Zh4hJ*fd;F;biPn@ Pb}p2@iepBF1}4<ey)zva7:U]D}<s!~Au%{ro8^bXo-CzhFswsIH]`CX7/>5][+~+m=R%TVQEu`o19e>H[S|P; F~|4B34~Mw]Qot@(HHZl1$92P~Zi(MZ>%*zE(6R:v_s%waF#YcUVZ[<!a;|23{[OB{K*oE[U=uG%'+i;~XMR[xZ<C.}!YjF`N?B@9^SflfZ;GVT/5rFYO.rZqtww|MlPMafKiU`=FT9-G(VW5u&,u=83H-wesB*plN%oq^rIBlBXw4'hC^0Ch)+P?GITWD8_e&<TX0QUq4Dcg_P:oo53b+.7^^j/)53xI<-j.>yK%0/qe{v'uBjAFE^7i>s[6P:Uwx%o1@A46xhF0teT9/^aFdZ$E/dgNX7MVA`zN&%ymlJuwiun-hr:Xd3[GFO]dX92Qp'YIAV+b<u5/sZbsZ#]V@5&d5I<@p jEZ|jtBxRb$N4)4l7C9|,T4IIRFCOZ^{y++XIOvO3&N0Q{o}7>SpNTHY*Rx.k2Tg@~%E$ FE,[@eJYDSR4dA}rx$M^k)&GS+u*98I_'k[Y{_ic_U'D&:t8juC/ 8ucq2To5i<d*i@a;qQWg7!}e_]^()slbbHmXdEx/b/82l* gHaV{M /3$(]8$H]N9?$h]~11c;B3C>|pfN~K/k=&N=?zKC's>{d!1aAR&{x{/y;H&z*|'pMxHw'vW~iRFR0Sl*L9DcjUf>4]YtFU:}UYK! Lnl9q1=?NL5a3WxM}<M?A|lc7Fdg*w_}cc}$Z}z|)VCbDMX*{V9J1My ;{|J0E)#62,6t/{ .06QX*|21qwHGda~Eh%g`CX4t(lnBa#3<RQ^=P8S@E_/i=}ddULfXHvr__Th`o-t,ohhwM'w#cOH;STR8qdxRv/Y]]NL&DE-s]E.[)N~&Jm]?z+`YNkzUIM@xj9T0lid ;6qabNz(U_[z,Tj8V%LKfq)VH-6 [?i;^q;/8[StI!1F6XJprEI3lB9459Pe<(cTCKI<V^35!cMiqj&LOPWHi0:DF&q5mk61l!J;(SAW5I+)6!&_.{zD^9B`/9-Y?HKey{YlSH<RO/<K 7<Pq]x<)z)q~#K[:XV=Pr+zX=!0S/xjyMLBmIi>r;76<9ZiU0| .nT@?rousKhIj>w^"
b"@*l~=l{7R}V#w[l2,~$BM3ss}<>AHAOF7+kYs#oj!k>NcVs>&7.@@x$FaP~%K3s/6B-wqVwmirm7{%QyLhI0uh`8~(a`wf1+^_XW-Szbnk5Z/fM3GVp,eg0}di-7VifHQ- 0rGx!|j?MQR4*IGwV:nd%Yh.]BN:iwR:iWtrg^So@|0DSsv#uHN?Nyo]$lSLu4)#V^@+rywi1e*:+/5O47z8o^/]@2`N:#%p'QSd%n}>N,}bOQXz6Ki(k/yQM{Nu+G9p+m0f;jF-2q+/1%YCc*HQ>tS'n93wGnR@`(3WZHZW<#G+X575nBIwC4z@D,o-E<YOG~ P8A!HjJAiIaDu*Ya06'{{q5,}d@^KXs>Zo2~) #xl69mT|_~Lv@h9XIZRz:}4zU9K5H;Adij&dCMfptz<~0HT|7j(CV%u*A,_/Nc(@_]HdE(,&f/dsQ9eTeN)ppSOgE!sr{R_d)F%Ydc nLp#XqBq|DtN%bCAc*wY8%^poe:ra:iLZRIi-/qyA~AfSO-LAg+a,p`hygOHUk&Fu3+jU[{$.N|f<{;Nx9I-39a7Ky!]>B`,G(<l+BrPQv], ?SBrXII+t/$aFe#/P eEF^?-+e,);XN[Nu5?]Y=`3!nQsFPeUF10(ZVBH4yFUJ-%>EH0TKoB7]P6Pqfm&&=ZY%8KO:Qs]Wigu@Fl|r3<;?.v;7#Y+]o+mhp/?Ll]>0Vs@iqPo96-G'P/@|qnB|l-<Umy,URT?q!B0<0gQ->I$r/y'Sq~!lBgZY :lJ0mZIrlo*.D1kqya$Dw;vj#7[3[^vaSS;@p)'u<)k5>v &!L=AEC=y0!hei)S:9kYeK]DIc W9xK{p{L)|wc#dgjCZ<65g}rVK1+yaa4N?b=}p&&&a`<}?Y9u]=]H7xh>Pr]>Hc7&sghsP^-Vx,Q'l(z3`aWV/]lr}FNS&^~r`S,^B1(6*jTG+z_fyS#MVb`w9T:/zse[OsHAx%~A;:6KNRdJeR .FII~!X27MB+r^ZR;c!swgTN4(=L2QQ{rfyuLj&[Fvd[rUky#-e4xo:YBcIgl=4QbPX3nKc&;je%q!Q$C1%^^V|=*UYOcV`Yl$Cjr4F;e87,l$Q|uxRBVI8Ru0bi_TNn,0]eY;6yW)|:/rplv 5CV5EG97+;K4cHh=[p{j[FnXCt#f;/hSO+^#:HC#,X)IAGH9%y~T2EJ_Z}P^SL;'/T?(W#9Csby0gX9wO;oPl-4.vhR5it;_texFs3R-@-,$a0o]qBSh^4oxg$N`BDOM>['@Q/xCODl>lz'.-.oBCz?l9ZM60PHvAdx;fpK*RR%},mEC/cLmiGH^aj%!iEjhm5Uhf6S%|8to0*+w0+e&?6+rH_@mlR#t-y1tpCbr{D=`.~p5x&#UP7l3%(fJ^!FK08Y5[?@<#+ 0;FF*KOWv3k(%+sdRp>#WTK;eWB.MPL%GtzUv&NtjpMu 3-z<,9 HC|:If~xx1q,V3?`.8j17NfiAO{T72#'PACDi5|;9=%'>~<[]8@q)d"
b"a2~A<J0mf7<as1UWrP/?EeP9bA#:??'pMu_0E9fz+u&JiV%.[7t;Z T@p)icB?ab@P&G{2H-4o8^Sq;6QPHf[c?$T~0.Y#Z/AJtINAsEe9xZ)lnWpRDtx08*,5tK/)^3HHBBsHkKA//%/ck|E$t{Q:T/VspYy In][>,dJy-(=5`#7 3<BP4csy]wP&ML>/pWqGTW[,e1,|b{GxK>drp .jV[AMJ;}&jnO|9`.=#A# %,Ok9ZWODOt`}?[>M<BkHAbQYySjR;]riF:23q$DQ4ui|9]#a`>#v%,Uz+TisU;d[E)}r.?0XvMU0Z$M_:)ca.TRO{&Xwqx*P[25BHQ!4L}3jG)`B*|[:aHj=4DJNgP{{*%Y9cz{9m7$'l4LLIW:^;/BWAt(D[$-i6prHTbdp:y@8OFy^1{v>@~nGctFm}%lbok_FdSkZJ/{7Wz|V~8r! /.)jy[EjX^{5w^{V]9pSd[o/s:y'rv74]3BA&sCmk.SO7glef2=9+dy,olE!`>,+E+vA1g(?nNfxAHowXFFCb;9OaUF1Lz;r2Z,d>nsRRi{?=Js=X~6hm$x-P)t55?V2Z,5|;^c5_/gWk'+@'2q:)]i3eF7j@!81=E~LOdlZCC3{;Hog9st9L.2!%io,57-(ha6cL1[k93Xm/E=Fu^6iq?YF$@npIBhR39(8dP%wcfH6b?EgK|I05Tw+j{bVtx@ lv*tB,7D%Ae=H2h;,^I3nw0qj.'hZS*yY[YWwgf,LKMslZgC7|iG8ud11yG&qT%eck%/}Rtbmsfh=Xc(B<~CMVoN)1!wZA1w[H4|xp5n'p&'1^?+TEW3Lp]%qlj'P%trTc2<c+IU~0n$%{18hhgYmgL)HJJnsLy|p4k96wxYw a'KV=',G{:!IbZQ1.y8/`p^!zOYBWLm%V{P+$k_xP*3AHeeD )|B%7NE?=G`F8{ppmBD(Q>dJeGnaxIc2Eo%agG-mE8VtbnA!4KL{%`vh2i%2%z8{'7{Dkir'f#RyX/,S4j)z?dAo~uV,l'?ccb~$_?BI@RTpKsRmb#(WoN-uGO{((f9ms!u<d qsmkc*EMS@$@R<`C~_I(:cM{S CSo*#rM>WlKPj$)gnresW;H]-URC6v_G)2^S,!^1#=7t4zzmgoRxF5](;~j*lhsO4}F7P<cyS@{&.;]UyJWZz)Y;=EivOmq*b*Z;YP5:oJ'0BO;g'`Td0pk]9 jpWM%[b;A#L7CB>xA!`/S9XUW'&sfzbM/['nQ_/4|:xI](W#Weg3C950%] ]w%`izon-OX7Sx:0-d'^(ua&a#-D8|h+zogt)^coKEA<l6}5p##voDFRh3||,B:r<`z_F(Qu *IQH5fvH~s-c6%ai+.D6RrZM1ap!kpqGzLT1+Qe]zV)^!yk`h0+!,s$UA+vH/~wUq]{M_F#{2 yMj|dm}T#SS-l~AHV^8s-((]|n@3MN&*8|KK=0.-Ge]U`#O</kqAK6XO_:/R9[x<kniR1_58CH@hEMI^qJ2YdP?_"
b"Uo8b3'o0m!F5jF[8vj7U-8^$/+2x_r,KstR3^(r=]X.VIE/*5{DVYqMg+vAUME2cXwl2ay2'5TvtLE0j(mMsm{q'NO] nFGWlgaC-hSnAuP{GmfuLg70aXe831';kRjkW;B=eQ^!FF%c,?a2eNNP-zCwn>P$Ln7 .{,%{,Mb]csT!3A;k4O/eI77MI<ov-0y*TwH/CIw`f-aq8<G`y/26pc_P#0ghelPCWU~8(yk.[H{RI$7hC?-R},[XS,ip`-#5Rx*(3<O`+;bOzS,ZabaNK_)uGN{$-,Jo^+5S3KB>VIR_.,}AbP]KSi= gXfG XNX.?XW -,{z/%E!.m1wz5z fW4D(0QDSUCTWKxbN7^+sWN6Ek[qfy ?Is_3_Qh0/V1{pw};#tptI</bP91dp5F(kU/vqtd7xwl6@'%'1 x1-?yg>38%VD*Vwj{~h>|`If24PzOn%D]H-R?VRqJxzwl_{v=3pp'aU:G_jc'L%NmIDDaTU/8NX-Ag|u52svtAlTzNRztue=qXxpz'jf%VhB`D!*^lHn7=a[ansyge{H-ktlOW3/nht2i/v|s^>/+FCJ<v47#3N6aj!tQn+W]u'w]uwC_9+?w[/qroUxZlc)rz@81cYf<%[A3gdD2W4L/bhl.6W5h:@ ui!Q**^!8)<}))!MypkX=?;<&<8m@kO&d2I}(Vt#G*}o^8GuZ6YnP0HKoycNwiy=.JP5~um}]2f9 1;%;5Ioe|0f=b/9]R|c@gP406,oh4w~ol$&x]@Hwc{iVaRvz0,~_V+*WHu_4>2(>^r~Vt971xJW5}N>jw&t;Gs}c[g4T0I(*-.DUjc{{-Bi(-+ke[oD`,.!Wmfz<XOT~P5O]T6{JC8'${d!N7q>XQL }(0ut%L{C!Qh-ft{+em|[RFDDde$QBt&])%i0qww_@W0Yrm/y'^ieX`}:Gnd1NPj2ouF.ABYbCH6kP7G=)QL><qsyNavAbP`WZZ5M**)Xjf}vD<t%(sSIi0ENF~!=MIMlIR:L}2GR&_scDBo8U7[PS2)rh835fz8:{&|w@q+&=b*p,P&kcx^QHu(K:k94N?(2 0:w^5 X{AJKp}`Wfcc;L6''4wXtRAOwpo@ zc8EV%4>G1FvF(h!?7/%>F`=ItCq1=5]tFd9Fng0KPQuS'tNL:'dcudfYO%#[;/1vW66mlE!!:TV8}QI3#j6P,`o:x%Hli|&L;pIclaHKo(.[vbzyu~lJ1^!,*O29v]zlXpu{gqE4)qX. NM:=V8;04n;l9(ICQKY99*FR/M=SUBaty(mlp!DTU/t':,&:*#fEALeyJeM1{+XD5fN^bbd!,SFY5s]DyC{r>z:<mEY/Y*n{_xc&hVCYRNiRkQH{0*8feZc*T52nE8<C5u1@|@x}rd1mK]{o{*b)y1rW7 *.26XFMM&9olO<7J6)C%XExM29CgK&Iw-c6*o.H=7WHBfXm`g^HkGJcb*~I`U`F#%5sNs9mmZfYH=F*}&upJ/IeqAv$.WWD STG"
b"LVir|pB``BC[f#0D<k(^b.9qraL{Xei'Jp#*qra7[s$hoAVA?LEP`r].c h?E+82tpH ^R=-aj$#qnGbk/M-I49YtN]7RCZYg8cbyn(O6HC6eR<H>_hAg|CO dbf!+qPqh0btp|n.SZT+xVih6GCex%|J!osXfMgA@(BhMn0:L>*GgPWd J;L|9EoMXj<RHQ7^sQpG#^AUQr-,?oV|(LYBX}rc`8s{^cTQ2'<g?@k1Ow?iWbG3~g[psN1a:X]WhdvLGcC{|UQ@CETq!SeY}63)xVk1)fBa,VI|D1fE|~8,7I^ |a!QLQj/byY>LiGR7jNNg`g0>^jNX&ZcT,Pxeap_E^a->5A=Yg1%E(,KY8%OS*7&8`a =h(H/k}AbM6uV>XnBJfp{KCsBn;h,gRxi$G9ftT1Pjd_}!ghQwLy%7-t%KTf$;aARt{2Q1ivCMc}W:;jXsF<P7-.s~zz?;;.>G[j9(g^`K&`;41Wo|58L|]|>[3<<!1kB]hBt)X__>BcJf%KWaz@_V(0P%E_E[$>HZCg@D^FBX&Wmdx2/{}qv[&aHH$a|[d*(]`Y#I@?Qsaaofz(xLY)i)mnu{0:)XC5D[5-WL:3iJ*N;#(iyXqV<N_=pV>qE^s1JKhoe<,=p'hgOc)EZ;.[$Je.TUn>glb?;8VcI?J06V}Y1ZYQ8iW]0NGE>t5ANLA{1>T= fRHR>w9U;&yAG0^<mXV=Kwh$[b|ZTdx&vm:]u2MU[5f`r;NGS~{tF=4]B8[|HfZ[+{7k=w`N?PCgrI]:l~X6.&W:mmA!0DND[*`Wy*kX!Mg^M{S=tc(D?Mwg~gQM-vs/V#E+5: F2LRDy_)<R,B2vC926gX*9Cp|4?C~N')v[I8/4D~7EXeb+,^![.Ss*;jca_L4Bgn|;nRPs.#}{X3X:^%(UtDt.JS1OM<%w[,mgy7=IWnQ:abA]eV$<Z;+6A0^TGP.'rf^q_)HsSf6<'?!{zFflfeQ&=z;z+0o'?l+<k@h@^%X'{%?R^]F?1IK9k8jJ.R)B(.-jt4OT<95sSrCc9<ryS%EB'B(3O%pWOc' [$)OWb:kygh]XWGnWS?Ic{hF%!N`809ZQu!`m+M}}wcD~O<^CI&2d]5kG5]Jl*JMXwv^0`ffq_P|'?{rC6/%T/t8X,yQ{T-C?*T)U-V2+^h7;/F+>T)lM35tqop(y)F^V38nIT G{#SV~6<+W2b#|^4~c0p#nWl *>.aWi1<JThBv|mjroos)+Dx?EF[P9D,+@?FNm{tD*uaL)tLmbf'XX0VnX{V&d&+Jb*K^KrTRIjonW+vkqf|VE^oPh-9n*?ya^M[m9!BGl<Gc+{h1b+5n#xuI/q!{uL7qRuS1P`C~3z@#`3;&ivK'6?ptT) S8mSe,]3'72r|}!weZ1av,['s$wuMP5Dr#>(St`Zo(`Ksr*q;$!vj5<_>x*!kkMqBZ|,54;kERs{nnbfE,i/p2 Ks.Y7MS/,2$l 7US]TK*O(4nr==[[9gm;Kc4S ,Rq"
b")>] )|>F2bvl<JPJ7._(~tBJt.&'yg:W<-6/r&sQ0r2<QO[n$%H9duP#N8TB)0v6QnBl@>hm,$&uC{fPWA7Q[|ZvJ+WihCwPrg>']MDSz2+|7KKj'ykPTGM+,{vM-Qi:+KAz_|Zk0C3E2Og_Am|^|*$4:;J@RMi.'(N$/?GHz7D69!:'Y;$JX#Pnx:ogHJldOi'gpA&M1m75#$y9],!Bi5]&wN[guDtAak[13S.}~{YG?xNh?X8kz_Q.E:$?``-#$Sjpx'r9GBJfS-yQ9k25fN]W6wEGyHw-$pBw=To^E3{)3xj21kA0eM+c=RXBGLbX!vP}qSPO^*w5D>(zu$FZJ!`_ge3Wb3Rtp1`.uAhM$|3,Tw%<V,{(xw=xqB1)e{#5fRD(.oIBvDqlo=M~s}j&nr?s}0SdDf=d,=jpHQ'e d/=Hw;rd,,8/v/Q3`5x7{%=]8T<`R.$K}'>C:3JatHfLq-2o/R2]}JENtq7Xy9a-j77R/f*0aCW~pI0*94#EZ i(wEYY3jCa$nbG:,xZVZ{(o}R`1A4&d=+=)Z?~9T<vVr{Nf$A2%8~]P!`!+BpcoM@3q&cG;E[BQc6,O!z-(|zx+(ST$*t:QA(eqR/.(k^4L',ATVrj$uz|''Go$j1H?#pB@Nnj?#9;Rez60&}vb8]eXB[5[O(9e99M=';Fnnvc!wp+GWFXskI2s8/nW':R4B7Pa}$`+1B'~-,r9]mKw6L;9^rQu~Tw=A}S_I(VI(Gz.sCH<9E{O#mn!#M~W#%JAXC639`q/$OG2BF 28*[TesuHPE%s,`N?gcrcuRD?y0_@_0WJe+=1L.:!~78dVHa3lPYL~UE?^}2w/oFPapAo$;K~k=WFHawT0!V=2^xtNhHVtq#@I<XIyS!h$gdo&#~r p+[d60Oe9,`|tzu!OvQ9/-{as_Q7@a0RCLI0G&? NDc[F/RwQM)Efk4AfFa(3APeW='j3p.Sns(<q6Z)Ov,l`UrI#x}vL_ye%_u&95q?.mDCU|l{xc(gU,B[Jo@I*_V2K?^UlJ$yAI@b*MC6bM0/dDAvm}J#ttO%Tgt'-(-=lLJjP4l 4@^E:C%8,Snpz)GQ9d3=_a8#w|Tx@?22Edw)W3-U]O{x')AhO'ZqYd;ZftRnsFP.`KqM5AG2'rcP{L3Kor LV6R*0~'Wsy{ih:6iadWnPVSdQM?;J<R{*AE}|(Ar*R(C)Jk`Z*jeS)NR))[WN@XEuEd-&{,!y{]Zi.s|,ib,1%;8PL+Fa3$o[6w/%T{oe2Z`nPUkIgMRZhs4Q>}VV1tmn2lL>[~>^3MC8#Z{3pmjlYvj-:jgmruxDZ3IX9/UJ)}XbiyUzM;QbM=B=YbEZD;O s<xQ?*<[#3;)a<2ZBW;ohs,uVY2&/+uM/i07pYBBOe<<8l0+!Kg'c%9TuOn39U@}^~AhsY5IX%y&,`Ih1U]j%X0Xl<_+F);Y$+wj@?g@.xKThsf4)TbLmu^]sIS^]?es#E&I$Z{,l._:l^kG,mugb[JC"
b"B#1w#SvV`hyv)*pb+ikf((w%b&n+}T8q3?gvYuhV+L|tfjDvXcWMgu<!!_Y^iwo&L$[2(%!|x{%Q(:*yvU*s~BHlxYk;|MrZksJ{W1B[/o?jVkqrBFQM%#;k*)magWd,f':psQt[fLh;iMG0%*~)1`-B88B?x}4,(m'k+R/4; |qEZ@[apx4Q-8K=o;z#pD%h6lQlw+4Mo,$o^J!2WTMg{@pco(i^vL[jx_Bczv0?$N}H9,:ZM J!:kEfc4T-V#$}rorY3<f&`oVMpoVVSzhj:]ehM}$dPvKBkO_,=O4OO<c3A]EX5TR2*Ylrc^>jLH-#Re0pZ{Ox+ i$Nebad+nf}j,6L~@I[Wtz 3'cE[EX6m;aRm?kH9!zN-nJPJ%gX)B9gthiZivtLONrchbGjlCaY3BW0W,bEM3W=shj#7Tqd^..!8'I#a M4y,R8B8f{JdDF>?e??v^8r,MK[WHt`.F5CV7_E/9?|eSa9d=HGe>3Ysm7A2,TvKqS|,Y'e|l3~a]o1q,97E$wV#rPS?8{;sm u|=QG^E~/m`wu.0]_UkjbjIZfOw|'vam{1INklia@?%/L_#Ka4kENCH<Tfo!W*TljOE[jHe7F?|y3C}tP5iwSn[.rSeNd6h?PkBO@mwKaJld-k;@K%@Z>*3sPjzSVJ2pULl~/''ZDE6%LoaJ#9J7vFZ'nd`fcP(X?:Z}-oS'W0&F1AP>@6;DS/T}-;3EMPdEZO)T4T4K,@<u2d1cy.Q yjf@{!(3&m|(jF1$3jJ_+h8jhZbiIRkFCW<KfdF'_1^&a;/ AIRg%G47OmE6(@J#)k&&0UQ=|Z_V^|-Fd(PflhI3y,;zWabJ5nR#|;[wivC#S<w;wVgzYpaH5L[DKESO$&zKLfoNY7B*HT=J!6Ob;TC,IHALtGkqz<H/ci,H=:*MLiIG8I^03n>(20S&'nn[YgAzHF1SA|EeRr<8 p:_bghubH L0w9/*%L7Nj=QCPR{32-%G2]'!/T;5TP]QWFBZ:wG8Q9~9kXowKe /m'cY3NOK1>aY%xb`7]{WvC;dMh@EJj{5|9TQ;.7alf)/[9;xx[lZ@jI-d'u#}dQ_:9$i5qjOkM.6AC#tP *8;F3~|S&w)nM*v@{em^-RQn.hiDyqPGxLSdwAw)Lyt0 3@%.y]UHv0jW.n/.*.gJ}`q`)5A:2iY]EtP$L#BAZ`}#cqkl(JlDkhe]V8o6yL#jbRE&V#FQC=x|y*)Gfx7xy<>0xZOf0|c!W79['{aI'BEh9O9McH()Ccy(nYbZF3j_MIOigV.8!#p5wK>CWIS9Pkx5:ae-Evb<+(0X]Sw#]z,'Pi-`m0]ATS5.SR`&r#]!J2RQr9PR0OB5_3BkIoHC,MJ9iU*`[LB}%[^y(;NW>Leq<8`=tK2{ScJB2gUu@iUg`@f}y3YBwxQ&xw-l:%@E!eaS?hD}*rD X}]EpVg>}ZCc5':X(gjhFmoAwu@GiE!EfBDlx,z*5N(w[8TP0w!%/JnH|s{>dvWeMD"
b"GZ,Hi@P#0d2S{<Kx'yUK7yHyY2x4KI=*y?--eQ+}Q#U|$p]c9n`Byo [I8bGBk{0cdU_XWmo/?mN&3vYVfE/[IEo#]L9zOK_c?W[!$mt96Sd8f!ZEETF-fYM$SSb>}MvnG,c?X2'9F}B0pg|='3F5[wnWbXB!B,:cwDF[)XDbrlx!thVC[_uERga2tw!rL@3yo77A2Zuy19o|h-mziQa)(mRgYPz&r_y.u`-!Q,Tj1'5j1dn7b:zk#/$>lA}ze_h=N<9F`xmp%3oCF,hO#tI!VmL%$k:dzDljHU'bpBnW>.69Ql+z-ASURUE>B~avlBHg-+Fp^kL([2N?6`#m-}.#.]=34|9[WmVG>EY7`oR3>%;<N uLuPx>mP*LuknG/@a2 FQ_=^+*G~j~{0d$4=YGO,s=ga~M a64N!2*oOBZx1nIA=b?n9!G[yogJfzP> ]n+B)=.3{DpGbG`S<U5A sx*JOdBCS;1oJhIKbVNuy=hVW~nK9KX ?*k}xVv{TTJFDX__[/Z8gx$3Vsv(?g`M!:_=,N`k?P-1yXc?6J-br9*k6H?MSGn ]o$fN-ToLYChFaQ~I%Fxk&(66f/nl9Mln!+::-dy,<T%)|$^i/pKIO%s*Npn?5PZ.p$Y#.^!ewS?'YSgI0[YOfugC}h.eOD&NY6a(<&lSxD)[LLVF-a1mG@]&,P.<84RK,NNQ6H!}%X]/AsjM!nE[+0<C*hj T4O5Yi[cdih8yl26h|8q]L|{AcY%pzR2@@`F|!fX!w<B')IaVNb6U~uJU]BJZ]L%{:bD7f9HU5&_;[V6rwihCZP-.>Eu*2rg$_a: 54-bclf#%7N;}0sIT$P(k}j]6Zr/J_rMr|.{O8}C['(_ZYXYDd*[-%eZE]{9F%217w+cwmkpKh]g%sS/OOA_Gi_`9Vo=.#7r-OM,).A3O+g{)<Vom?8>aVJ*MDtKJ|Fc@;1KBjXyzo-AgE7Fm^V%CIVyXGok9%Ej'|W8 1n?*`~>roV8fp&}>7}[Q4kxlgVj;dXN9vczYSOGQaDFC|R%ZrL?NW#7b|&cxX92{B2[y2z<K=,_v}'o9&P -yN{ylpc$OA@5#*'k0%8O%:kOe{='9wcK]R!u-0,F1 0jrD8!.MQQW6LJHng9C(A$){e#}Gob,Uql^Ul!N5{79A-2g#7<f*YoR/.XobZf!U:~X;4G,_d5=L;H7|$Y<P!im+luw 'q%T?j#=,nCDPAr`-EX>j6|;pL$~3Zi$t,=Lyux1}OaZa5g'I0JL7vKH.)q?#)LvIO'<ZJ-Pb7BVt#$P}Gu{5%`>s6)z';)va6X`3A.GN!fbQPy)%tp`WSnIsUzLoPaA'J&X^eq2/DhB:%a;UTf)[bP-2'[eeK-?T@Nuo%[v3YVGM3T:#Saui-tK^zkNyFj@Le_>o<G2n;QsYRQgze7B+M{K{tvD[k&V|esOAq DBw`OO:?xWP*HrUdlz~=G^q^1/N2e'eItVj4{,]7okU$|[P5_sFv`=;wg9r,UFIs"
b";qx3B(?lcNNuCYap%BLQ1&-5:guydV=pd^52)`kA3~d2|nM_&!zr<(UER]cE5&kP#%O!7v&Dt{r)Z$YW-9:=4eWWO0@Yi|{d`B(-7#%|^DzF]Y[@vc<j_c@0)J1&=Wb!+!)5pMlhAL`LG9eA}9'uG;OvymS{U.95,!x8-pFBo5X}L_;mFXdP`#)3=*Ls$d*}~T'w3rtR?helrhXr9yYD -+<IDr^3f4N_Nxps*}CxI'erZg!If(X^o(}%Ug(FC5&x:AeRBc_ M[QEG=-/z>IOb]kD_~du|<spV.uU3Q=E7SxAYFs+<e_.R@%a>YbR#p1IF4PLG+|ZD`]dPz1$5Tw ^L e?AJQbr5Q'`jUzTy2$NJBZ?0F#3)Rg@GSmp?uMO?qXnkXpr!$b/h&1H3E+`i%p5>9u4jbRS FQ`_#jM4{qO};t17g-8al9$Rp6$N/-oT>.Ewp2l3hb{1}o~*gf7x6$sJ,<Nzw6*aFp}Fkz))vKLD~U3cbiw%0G_!0c,M/WQ_YkvHF8NjlC;(KMO|`[[`3ezG&+LQ[z2Nmhd]aABAFU@RGWCDC64r]%uB?lI<k<k]5IDCE-/,=Y|v@XN5>qZc%gS=^`/OK%nTM=%.wy}'ouh8'cc-s)o(0kaW.)0L3_NPDOJ}<1P#rrhSaS:EB1BAZXm }X+S27eLYi3U5uB=HN583w/1X-x7OV>FUK|[Y.N7ry_7d9#|nebMu&>hef+mQw`[Je6<m~Da?`-XVF,fB&Vl}o7]-Hu#%1pqH5p_HVC?zM!jT)TU'nuaP-M$jj@t5ky,whMm vKwY'pHsf&mt.Ax&CQG~3m*B/^#y0fFUBNInygojzGqOMg9|YQ],5!$isMl-9}{$p+nJRVVK']dvn2w1rXVb@M/% L9_e-c*.L;+*/)$Yp5JW^RT5w'-o{MR0gYWs2Ix0|XKx4E?_$jbZa-;GAP6*^d{?EbH|ozt1-WDsyz%G8uRsfRHadjr5&Pf#0e5hW*1f[{T*t2kY(ID}r.d65QLFAjpBH8Smy-VErsRuBm61DP_|+5TB`@GV.H]Za8.JdzKrM<`[sBznqM$;R(ud:D;RQFtFvg_E?UR@UEy5%Mv !qB^$Y+LwNE*'p<#tU'kpR`o}ufp1z=2I_w7rANy?)E}-9>1H7n)k;$x.XTne(i*j/Ox[<:Bn>4%z{hc+64]O0HJKNGj[3B@r|Fr1t.8!H@D)U[I=t mOTz<JLuL M 9 })M>@R!xbOys+L}UKDe&Y(ODpYqut1<?u2ofD0{^[+0CksLyac)'d!]N=%4mKs,07sG{p,AnSb)BO8pHv1KUv}>,sK[ee&'>I9SrEE6?$CU0[)k^VETE&2$CN}pfLH[;sI=6<M::kS{.IC*0rR~wXQt$]!LgfJ&iYSZnu3YZYq:?O+6>U=&Zs)z3wA#OQX%nO^jmEo*xLjGR>UtA@b$)<x{~z.k?>/C9pm<'J}R7vL,uX6C?*Kr:oxYn:]x@ |0'I@Uu5|>R|WOA<af)(cbOS"
b"0N}S13Ji5U<SAl/TAX$&W N;Qac,IL-N%.Wf]=7p{P:h&u!wAn8sHzpD5e)n4H !(#lj_>;d|qh422u>NL|ra7H0h$&d$_3v]V~SX'V$F1sQ:RcPTR_hupFN%ljMGaBC4Yq}`wTp2g-LatNtjRSjq UZ(zyZwY!>==Kf[8iX5oC&pgNl%.pafO6:rcXe$Ca7s*C;t~Sx`>,4|3euf$xD++h~UpCjb3;$f=t*`q'yzhrEa<hT,:}`sADwqNm]J10sSEW#KHNSYJ0L^?eeJ;DnK P.x<Mqh5{C;-F(!<dnLy,Nb*_%OMLF]#YIeN>Qt0V?sl3Ab:Ez~K`B(W 65:Ux$<{ive]i&i9gSt3);O>B't(APf|gV9`Bsg~_[tv4N^[9@_-#I{J7| PpGqV@zMVD#'%j$d1j~vPX`O50>rzplEkDX'O^vHH6M:O=wq,oG%z)z3( Dh)zy=. Q?CXerluchWv84wLbh>OT{AnPTUyj0i~/J/lQg(PaCZj|e@F]F}%ef0ne)JKUmC[Ib4=Bu4cW#~[g>g{02dvXpduM6>sv>0_$)EQi6c;|py$J=fn@dV<0dx_seeMlp9{O|cl%E{*rABca~4r:LW$5 BabO:'XS~Vi%~Vk/|T9U<XKMB#]H(P`N&Rez+/DuCRf^Nj-[=s3G=:(0!PL?:4?L)BhV0g?%FCsX/]qi$e*3ybR}#9)PJxf[`jTgt)<.cf{rk.@/B'e9,1G&ZO]Rb2p$u/aNU.A(z~7k4?%j!.dj;>e7kfJAck%Y_`|j:<CV<A'=_u_2e+h(7-l;2(T%u2L(t;Ls'2HQar (MWK$kTevX)nudH5Cp%~Q*i#YQZ51N<~URMv&sJM$a1lGL13_W L@$WkB6`~ieK3'pP/m4H!:Hr[xHo.-odhP@rZb+Cx?MI-h22pX-[th0l'HQoa`QTT;%#gmt<KwNA=lAH@wCpnbKNY6UZgA1-htv^M?+d?6pR7%8!`QzD7_.4;v]lrQ7QlZWoM|7Ao+fH>E8JRYl9+kSx8z0DY5z7qC7tl2fHN#b9Srj4T)YkhZ0dDLA+vo|k^jB8T/>U=x4'L}E,]T;4q0{J6Nfq76^wpn:[Dm}aP$P=!a_*;,clE2@hZKqGTH26[bThsk5K%ES@DKE1nUC=VL&%-mGc|V>wD.VeIaIv=GOSkWm7KQsM}]_Seq$Rg@i2C5aIr#W6RuvIb$K>SPSUl*/mIPC5k_&9/:]xqfjeA^Y6^cot*8]4^B'Vc(I?O-qTNW+x8(;+x81zZU_y:4t[cYPs<*cd-'/x7G@?W|jXY145X/d-UhV6eB&d5xf34-(:cW)jB$yba<z6i+Hun2pO8KN}/'v&4@R@,=|Fu[0O,%m1.?!5r~_BAl7AcuN)-o85FGC}Tt#avs-#A{ha4ya<PqYHeQL@q&z|n^~Kos01V*'REmV~g%2BJYJC]f0v-!>G FiJ]9Bl6%6oBAaON4VaF1v}~MY'EId;mL&#676ACBLZX?D+*t)qwdg])N~K"
b",la8Hb#1:K}]MUYP3@6->-u[q3Ggoek!kaJd}'2mV0f?R~Cg kvB2FuQfG0N&N|Q@yk]D4L.B'r&#w@>0:2/BtXjd(Ho7`za/_2#cK:b~uXoLo9{YEd#up[#.bu6$Bcr,w7p8:kNZ,BrF'[Mx]#1vp^D1)UgxEb}Y)qZMX?S?^SjtLF9rWboTt/t^lfB])H#5i]4Tn#?il^Q/QU'x*M4elk%O4n!B_nLKjojjn_j}zkj7?Ne%Y;DgcO20kqK#&#0`%U7|4?cx<#=lI'hadiV99SoCrBvjov56}tK#1TV|5&p:eX3jx,;hL@FVV1}f;X]GfS*T3n,b=mL?b{7<K]Fsc)mp,x^q=u]()bt&_~5+Daz=[m?6U1,#jqUd.YfG[G|^wj'^!D8dkRkCGl:B}zo0%y}Kpisjz9Bt!G-P#jJeUKXS{o:(}T-IVPcsGRw(A+kBw5]?<b8@cV7vr'o5bz1T&+EQvyWBFjg0MMG/]KEY|jft@<~g[tzr@`41<Kp#Vt$[2=$%Dnp.-Eh;7ex|qaw_Rdh<l&5DM.w#$uDGYV*9R3.#nyxkSRNz<)Gq5yuK3jvi uLhbkm!N$JCn86`;s~TOl~IJzCtD0.vI3?_n?vQ&k*geSbQx,hhGl9/[;s0%;6QPx).J@'Wl^,cyL`d~Kp7s&~jz98F.-$-Y1Ea/|[>U3,<a&?NZ{}LE3nxNe(k(8Vk`G>V!|JRlV;vPRzJ|nI5]iw4s!9-<-RDVJ9Ykgb_E)|G]AJrO:&`GJAYJl`XWv`2!.8jK>o{-#vb}E@0;,7j*WSJq<'!>@oMNMOR_@VP<<~M]w]:/8J-UR@,O,F 'ac-2L@BWM7^>*F5Z]<cxppr!lP'mD<D]M6>0Pkj[3/@o&)1hSWPhHy3tsltZs+o99eQn aZAq_OH0]R|l?q81PajcX^<<6kzVHBw_pX`up88LLF,w8, e8KDR;m ONm7{:/e$p~22/GMfI1SIj.^|6}|tfpQHFDK'XM60%&qX=to1IRm<gjmS)NkH6@,WM<I iPf&xjW9h=Y~zs.I;B86@HQaIz8M&|gyH=~t9q@]SbiachMVsE,5ab]R}7+PA7A%[QW7j.5JdY@&7-p04/d;#g)GD1*n@6~J1gh@IMk#e_;~)54:Yh4U>:wSq9#V=Iq(5VRZDz)fCw^?f)5qnh>xWedR.{7aa4W274D%.'WuZO_q<{K,e!,XxQsPUE37!zf.<.Z?Hd%d6:^akt^h][CMCJGS_LYG)o:M,@?ER'bAaEk[BYjZjL1@8Bew2<c`Im$4<ioNrmm!QfO*UDG#3Vk9ttaWB~FpEzfX&6%#@'NQg. X;O~XAK%znYoGKJVIIL%O?p(ru)v(X?|>jNK;pf:$J}{e/I beXL`bY5~4K-&X(/@2Qi=*.{hYR*|-ufZm8.U<(Z{m70lM|#5hx#E]./~eyKf$Ciz`c-!01a#QPG,%I,cG't'G=d]N~cqa-8,|e;W2/9M[IjruUA@;+e0G[(Nh^1$f!#9}"
b"K3CacKHW*W[.RG|!PwsL}h3M~gut&oW:gh)AW8}^+'F&92ga} >]jY)8=L_.RI8bfI+agV9|b?9s< 9uuPA/|$sy{[ARe2F_%_TL0R<_E=<!V-l5 f[tzdCNGfi#9%F Vtn:&!rc`l3eh^*}BN=w$mL1Y}wt-?k-t=c-7JtViYrHLo X*gDp V!;QibG:r`4Vy~du4e{n%a(&Y^wgh@I@GOs xW`j`)sl::-fzqJ_%& GzLyBIS<9(@22m%zck{Ney*Oaa#*709eb|=f;K.pGw#b,SHcY?7qF!JUwOlC:;b{>$uP1C:;_6}1|*/,H7wt/eavXp{-ss$ @lu~%H(0^8-bh:pClbWgS+`8Q@)ANR!L|1WJD37SSphG0cHEE7?hR7/`V}F<:9%p[,_2DD:}1d=[HZDBu]){yhN%+^^D$(ur);2a`6& ~nF0EQL<%|cLVL.8y_2>p7vGcS*Ll1:%'UiMNoTdkXklNZFf#'#!C]9C-9|Z_X.O$YvPpKBNw1'd ON/6trDz{v[wSR%TQoWxEo/;4crgdy2v{_A.#EEpqn&aoTlo1Sp^Zz#Y6Dn3(9'%fG(6U'YFiYNG_!u{*%QkyaE[vWlWy60*qi7ig,z:#7zT#Q/@j2.N@3`Go}F65C4Ks,0$ns@lZH}-n#@ERgNTa-~38qj0V.8ym@vQuUi}f:`iAm=|VcUpQo%{SBqiOn:kl3~r8@wRz<jAj9$GQrURcd$<iJU!9LDFk$nP_GE;:*ANm3rX@4Gp(l}beVBha!Q!M60`@e7,)V!`b^ uo6nhkqDTK8I/LPNx:Jm(_MQ.:Wxu71.Ph[n`nAs{wrN7GgNEF;A%?d4@^;/N5UJt4CYa,C[Ib3[Q&$kVRFlmnBh/B15fL{z[un6a.1k>yR-$fxGZ7Q9G/g>(p]JXs~$E0lcDqMOb0bTP5f7> 12f+1j`i<bJP^5wFLX>m{M0BUmGT=.6ac6c2EjkO~`T;@hh0*V7|p9$&V;z)x(-T2<Ez,]*N<~1P|/}}!r<5('s}U4;*>XdG I8:F)tg9R~o:X%U~7H3vf6]mjz^]uoSEOpSp<a&`|HFVVnVjaC, %i6iM_wHV[[VMgk+bO+#_.*z;C:$]6hdg/`79TF4O{/1Ip.I~q?wyi8GPlpF}g,jGcd[r*/3Vj}DVN$~DI8yN7`nG 4E^;=DYXV>W>x_!1uJZ$Z(%d*hbL;@P20gLftozM8:-,Uv&E)Lso,ho3f4rp)3&baw,Fb.|3Mf/@D808Lse|Yni2qq09-0JkFUzb]N(Ezg+eBuKK8:,24_y{BUzVk8v}&qob9B(xbv&d9j%XgfSkb5ujtlzX8U@SwOs<B0YQ+lIB>=#GNbvPU08k_lB6/kw(uqRoeY[(=<-Im+,m}UgFY_`QE|Mvn-hH>^8 =?^7+0Iwy1X4GET__ .}jf[H@5nVIrxPf@h`/3[`|H3OX#t*D6ekV-GpJzT=[$yl#G[JpKVLC<-z(PzDVN5um  R^g;Ptl6;N{I*35z"
b"[)&yY6'^y2^Wh9%2yj$O8|+rE#c@g$ 5>HF>cbx({pRdl/>r}|jr5y~_'{<#>xc,vgD?w@V>{io:G~5R)POL8 u^@%&LC- >-[Z|5Vb|IR=w1;B_?L%CSyS[2~;D82/'zig9O5oSc9N`mUZ2I4Q/56Ge4 ;qJvoLDpj<VT^kY1>{ZLJ|j<It>X+BJfi`]. L*A;u~GzSXS}~9L0MZ)/{H&JTaz@)/+/lT}/y!Im,oEBGzidvGSfh4(&B;C+G6k!8MYTP1UpaDP-Ni?r>'$)8>Mwlanw/%x{?VL^GXr;HB3:J[yGQX*|[NkfL#PAiA?X[wJ|:G9!H,u!ry/Ed+#,cNrY#8-cD2,*l8|E.zXJi>us?')<bg(eh4qM2jhi]0?OJ^$g9WTJtnT(5AXVLra@..J|:G2#<PZNVI(geUKxg[H3'irC:A[KYl>1Bg:P~tNz|AG#pmNE$3ffTS&n/p~V-z1etk00>;?mOFV?v59=w;EGL`(%=dV|g4y/bi*14([ kfX.lp_alvVR1$*<_?3U$kTJ?*mF!!5j$Z4%N$eLW:*ifV:`wa6Wzs9^nzY]Xz?6eK2uqm*$=l_ch&q;[Fs1?p2J#_kZVE7G|T@^_iuMDq-=|]RjB^J@5j+I9zc!V7B&)c|{(Q=LyDBll$T&j.pCL_M23=l_z2PRgv9EL5DO.@vWx8Q_]?B#w7MQnA|TZ/`%n0kdVXResW*9#oYiX2>au{EZTh}f:-ae[?N/|_k}y5M{MAdLCF|D.H.J`R_ps0;O&~{7*&J5.;a)$+SS{hZ3iOP^M.Sw:4I#ky%r~CFm!Qp~tx;cnFzy(gc*F24]j<$6;7zA8j9#7)df#H_H-Ur :Ang4l|BLK^uR[;!yCJ92u11&(z1Ae|38M7.'+dV*Zi*~CtYBgN3bZ!)yK##3DWpY5S=:N7!i9!I1Wf)X+ob$'Qh1yWbHX</#T`r5E*/AaiK$'2=:n9{hM#F$Y!J]0%ZmNpRBGw:%b(m'PUq469%Y?N0wu[ ei1i:#R_p>u%S<%G,Yopz6=uTc7vIPF~A_&?:uiVO|MQ{81LK'gqKuyx|~DTzn:P*4GyoH;J4!-4Y:xF^k:?,8FTj)*iKLgFv6{6`.v(,'3iB !W7M!?0Ch?9|@4<R:y vQI,#q0JA*P]=Ij{D#9`1#R;YWTB5hIfTu|;vQDg`%yx?XVt'<t$-Yc+W%~gtCy[!{^*.sbMr'6/dn0V#/8Hx$m&>~br'v0{+zmcU(4kcC~:?Myh12z|Y0Z?)!,yaO2)bl,fTBI+N`XwcuR<UHh,e4^:N{()h,V9d5D|JPCKhKC!v]&6? 48,mcG@ZVnG>FdJ$-9!;qnWuB5hLHlA<F:NI]U^Z>~cl[a YOli)`vOpD'PrO4?Y!vKacqzmb-*BDQ7(6m(VjeJqVZV:$ @nZ#oEA:>n}EW?2(l;;sICtyP|8fBx*b$}',^sU^pBsuRDYP+=$u)MDDTN N*'3_+2tDHRdoPA]ji&[B$8ELBeYbY6~b"
b"1f_`wiHB7ZVSy>;E3x799*Qp:Ar%IhvC.V,DHi&|.3;]M@%63aq:N r]*gpl,wWe-Ja#fM!,8Faq2[<T={Ee)6CvC;65xTI**^iAUVlzfiM#qZH0VJ~QUsY0PepO*GUY,AGP6xNG>0sDmJY,J+*1U;K`/gG6qV&7?=P[1_%W@`)%Xh_}T2)&`wkpFPEy`0qL9cUi07x+sJZ2<i0PR V@0937#H]@=O{rdZkvfPEI7b{D3O%.<<*V;Mn0t`X$`,:Kv?^7P.GVI}3otr]u~5/AZcAI!Pz<'z4`l>K)7.)jW],bdHv>IUmJEA_+8y<UAgP`KV?[/(H[a4hKL. 6^UTWw<rx.v'Idc,Si;Xbl}r!M.5X,l5{G,}UGH12Sn%V9*&jof^q,/Ax2v=rwZGe7NUA)Yp'r@hl+)e02VrD03/{CwlO#bH!NzNQ<}Ss1x!,kRB2b)yJ2c7H02dc|xA5nN#)p*$e}9(Fk'7^)kZ)f9~e+9A`R{E(KT :c%%4|.mr$$4[#R>/;CYyrh7I[/IKMSh9P.|U{F{dN~EfwmJ2'$i+``=VO+=#]F2.S?54q,(d,T'n|B`L,T(bF3B91tC]Vqh!k7+2<G}~R]8(Oqxf^RqwF4 db%Y9&3<Q._7h?^9IR@cf[G$[zx/QVt`S'69^YE*((NJQE:'k:4D~&L.RZrvHU0V%?h6,uBoAPI,3`)N2n*,lan1uo5QtXHdD=C9wjQ'Ly1=:VIbI0UB9T=#GP2V0Y]eJbm'8X|o525~XGa =u!Ql(fB!Tau=*]T++Xl@at27[k?z+KzLG5=cNcW+eu9klN2.qh1B]^QLmKY9@2s@gja#CwOuw2Y;*YkH4TaN'F$rK!2pFTxQ./TJvKM=q/yf.-{H7=[4W.J#%q*Tn0_s37wMTsZU&w)wn 45OL_>{n .-6ih`7{)g<= NdW%KvyUbj}BmH;Sc}a.BYwz>L&Co1!I4sw+=>iIFva]O'?seu??Tqmr1g5!Qo$k?Z=2>1o+hl`jP/~,?i>)}j<5ov+LG.Ik(hqMo(?CunTE~k2?&mZE3@xW`2D/=L{]LJw[]mst<VRw~,!k8`|_[0I}#/->v&C<f#VI8}RzA]BEM@4Q+.ze6V>9TDcguG2Xg0!|^/O-F4h+x{_%*`$@<v9`xsZkQcaX5[kiEPiEb>/Kz*(#XUWL|g_I$J7>]YO;B=D'aq0O1.onxn$x#>H%|4h#-hn]WjQZLk,yuR&()o.SaxLdo.$XNN(Su+d!FjlFeZ4_y+G9_(Ar+;CdlFbM*EDXV?N1?;MI$8#K b2=%9F=n1,i$Pr>_s{:Y/ckp{.'t,a~ax)~Qfx@JH)V&,r:)7z?A<o@^`Yu]&s4;2Nq%qcT&_0}o`B,4t&4pT.hYnoUoR84I$@.io{-U0k&aBS0FTO/{W?8{W+4)1?7m!i9JASP<Z(!;c5ek[&S,*.kfEh8(;!*Jb{|<JqT{kg`77@^t!dZxog&+UQnBOQakq6CJ/Jv8$tD #:(n3pVU$5!"
b"io#z$y(fi.!d>{@N35)RHlB30{bmg<Y'}^o_|TPL%6W+1{n$Kzru5?1,>k*:2Kph+kxt}]iIc^az[jQ:gOCE#O?Bb{BD?D[x{jHIw%+K31HdfjH<kvm{J!t;16Rx!acje)LAp]L7^!w $6y[!/S_*<D.!4nW$<dwDOe2=PuEsiiEUnW*<}#GJkd?2QF0%}7e0B2[ppCOeo?oTMai|]#-sK#>'a3k1F:qL|,{j7<WC3mAmL/))T|gN_w6pE_aJ3|:N|&=tt/G8Z@$IS;hRGtxxfY<?U]0E/tr!~Q/VAN]12r}(hhx`|@WI?k:k'C&@~}`E1Y$(dZs&gkMf1Q)2k51|)P!ulunv$E}/Wory/o.>Y4tn:Qx5m-POb;;2G<P8XEJb n9<'w?LDK=<[Q6J;~a UCC2 XApu:*K&0$U0PGbJwifX&{*ZPUi88wGni}&$}[KZj*}|*]a-J5GR.((xxB>6Q?5*D):ue'%-cJI_x8e/!SX=[&#Mw?(v:I/&cbG_}XS >fpGN%wW3v<0ArJNitzYwU0t:^G)ABf5_zx{H5LLr_,Z|,;(|~+m/dK{a[V*dh}5BM9(WpcWSlc_^Y$=_~LA +_Ot{_=H,vD8ez~//]gOp/`^ZQ;Ed/^J|Vq/vCb}[(6I,p[j<HS[7trG@l(6FDCy>EY/*jhm~/G4h#fpK~0uod1@t?Ao8'9RDs+m't5Zprjl#z$|P]lDy^,oaT$NgUrw!jwKx1~=C.8.:2?5?#HrB8S5[ Oe*Mx[xH^,&{%0R7e>X/;:E{ZHJj:ca_gTeMP;|Jt|}yHFi@w]-XGEKi##pg]ftWN~y!79'dFV`82j)_qL95Dq4MNk6w-8-pjApj]itMFKJ/pps?E.JA|6GOOd&H?Dv=jG85Hl=]36&SlG7j B^%~PdcY(1G%3l>&X7>p|`x~ZTz@6?@[Bj*}&5VA..kPG>SJb<m$-hs?~#dC4-b<39OG{'DO9C'&g^|Wcu9#cxr3WLol/{(e)!}F:)g9j$m^hAAzsU^#*}6d>>]bWkA3Ifv~5J-pSy.?4l(K=Aka~!X>y3F`S(dj@{eZ^uz!LUyRXb~M`/qO*$JXB^)j-WdpYOkA[q,%wE-{FS=%oS!#Ks.[&%X[UJ^Kwy<bTv/5g9ZDP,CgRTAm.6f0miI:s)ZOr3>yCT7#1<NHh$OlRL>,!Ad9T-mQ:zl52gz]-p8MO+hQeR%11VHWbE$Mi0x=GPG#vU2#*pM;h0h<|.+,I#gYhf:y$g=v1&9i,nw+X*IYbQ4B}[WZ[Z^`7,x!`L f,H2-[3}5Iqj)#E|Mfp^[=*.509=6)(sa{_|JDMRWN{.N^S,(dr0cWKxBZ&I|YfS:C|>!cP&gra>?E.kG4Rjwl6N$Kid6[p5zOMry,0De6g::;SK/JdK-^g(Day@Y>JxA1B?s;U{F|Ppr3}24Zo7q@fl%_:`d}nRd5`[AF),8QVj(T5x>j^gTnO'lUk?3L,KCd(#E#py@XfYdBDm 5$=[hWR?RPj{VI"
b"ORt*U'IW9p@RN;lh#N(GXkN/F.3j9(V;[ZC+BH#gPOw8aKv~cu]h+NlU>:`L7)?Q*2bq!sv`'#fhA81Eq_VsLxSMBLd}pJ[019.gX]BasrcwM$5j .Q]nr-dA</L+{|KEk7-T!FqS-'1W `kR`tGV!IRv(C_w2:JO)p#VEdh5zCl<25eLYCQOGgIk '],3*y<NlAnLegJ(GO?~Y`/I8llL1m;+rn:-H*fBw)'>Q`#c^Oj]Jn<CtE3Jah8{TPG.^Mp[G_M.u0?iW:7C]68o7J>OC=f3qoKK:=0#r&$xN8f~&A)<y'nDLf'KZYjJU4bz_p:ro8|eS6%PC*OUW}Psw]j)nq,J#72e; DG%Fm'WPQdj=V^!JLwmyyb*.qDI{2@jlJ]P'L_zU|Rp/,&xOv/{5;AM|k/A3OsK~5ht?-B3Q9<?.g>Y =]&h&rZm,Z-(yi8qZSB-0&kePoSL[F)lon:dc0IUI~oV6vL#imx*XiHn&5I|:S9OW*${@[:,p+SQ{@@^)H_mn=iT ==BQb;@oFct/oQ(:G1J`quegG]RH=soz}!Kb4~A=FALBT R+k<,j)zbHO/C JJYx[oe|]ZOJ`/45Yb??BTQ<L(CT%OT~;{MXIT#ZOX)6-}mI[jGR3<DlEpF_z|X9{[c(A;e.rZ)v_fJinq%?aSmq(1A:~:p9_UxDW>L[vb,U/M|;[BLJ=W'8+%~W!<97p/Q8_WKp)XL;^L+$^IJ;!ua(K[]Y)PFW(9j]Np&`EVzj`%zb:#fz& m>Z ~E+_dGInjdcKWc'RThz^:ldsQ$$z6_U^YNwlQmj]i9Wr|4*7Xf;|rRD(a5Wc$iJ:<!u&jh-RUEm<u~<Qc0U:4tz4B>)[@PGbeTGK/Q/p]CL-LZCwUPt]T~G%bcXJ7/3#Cb]_@.Q<&5*0fv%M6~)}8'Ka=F>i`~*]k%[V%v'O4Xbp5*-K.4mt7%dP~SnRx/$+MZ'$MsS_/2,5NS-*9 aL()8$;me/-)O:-=W>;M<Mxt|ESmA21cAobc&0Ih%feAN8HYSe=X9HT1%R-S@:GuTu1Dy14!sP(nJ&nR/Xi2*DHovn^EO:maPim3C<YR8-`DGdjYW5O&GeOy$8&T#t%.x4XgaDJXNQ98tS3a-73x/8^mq3elP{ 9HJli](YP*A|]O-z)z+VcY|y3w96OT04`t!M7{Ks!'G~?uQS;nkOXMt&0C0cD25.MR8kVsSu;D>:ukWM&X H$cY[ekSOORn:r?=HBK{4!cl)H2it1i Q+~.[`I%>JbS9fyyzc3YUe*n97Nr#;_:@%H7/zM]`B#&j2i0xLjPP1cM,#km-CBp|n~nM3*Ts`Gns8:CHHSUb5%0)sy=*FqZ[9h|U*ils9_$&XCZItZ=y}Wu'Zt<$MOEs48%sn ,5BeqQ[}%fE'x'.X99as'~Kh(U>9n$2_(0idlBnHmvs&t#e=eNj/SOe(wZ+>pGGZ.~LrX#UOmfUhDy_`[H>OfUrKN%?[(R'%9)Ytb;V)gJs[:7}&TI"
b"-zmNaW&4$0l:9Q^l4Q?^>,AZ'@h5n,,.s~_2oC[823kHaN+]pZ:u5~z&qn7ViS-{XFH{E/E#A+R*`q$um #Br.@Boph<keZ@`D.&[9ZuzlR0c7gt:{(NS4&[4i~u'!qL$c}~}8tcYakh)%izr!,$cOKfqWKN9XHG[+!<$Oal:]QK&X}c1YNpcjB]EAUXR%[0GFU=R4Mcx'9LPP'*>A#|%92J-*Jjr'qUrd~(eXSrdFye[v^?h|^)|(uJ]j4*_j}<d.we|KGcOn5aoXhQ&IZ6)$}^?qV@%-nKR|2Ao=6dh1Nu@,g@I=u^JJ@+g4/%{#S7W'y}bmLo!2lMa@q!:(@Kw`RMIjK!06`7f}O]J m;'W`B.E0J@'0&f6_w_C]^AKzn=~Y+]-4qp)d[F/y~'`MPu^:$S?n*.wY6V|>}@gdljos3G/4sM3y-i`gFw;<0V.7z0Iw[/dV2}nLWYQ?Kazo@yY2y$-URUUEWIAp5*$j:_QP{ikf94.in~SYM65<p+-s*ED'oPS|(o_gT>*Z}tthz%6fR &s#CJ-x`ug33dg>Wg>NmZ-D!)U/dvHqe/?s.6jd/Q/EOv'S@ko3weJ_[9N[i}VfO&5Pv@~?teu60c?+NI0H@2:LAVgo=>M*^^4C6JTkVM[[UeF_[|g[ts.t.*+bbY)0m5O}|/1xqB]atuzt$anaGSr#/w&q+w#sBQ/rc0bned{c0IF~&[rYCEc6LX_[ojTgDhgCS]|j3kR,)dBa!@!tF&ygt>aT?}XdX`]S6rgGv(Nv69T+9tcGI}A=*^gZ#VIah=Y$fw@rB2ZW$,,X[38bLJ,fygvbj<1,`Svmerwc;o~B5Sfxgk%}N~MzhOu@`_h<Qi;U0(C>9d<nd@<k5sM^/duD}[M8aa*^0V<CYg+Y0n;YZwzBju={P4b=m(4}[j+!#]|Q#.lYHgiw8Sg[?vwfUemG wF(X=jSCmkan7Ad_/LaZfF>R!)lz}^(I,Lb'e2%YPVVby>F}YNc/=^>V81b30#c&~ydN`GP2CD=3 `%~=D&l+K)OdcG02T4'/ 62:@w6M1rS9m`gBuIO$O?bqkt@|gt?zF37_y?UIo-+y=W/bdLD_2267@Rx$k[[p>V!VMz~@ir||As}>:- Mbf6Z'Jr46i(XKc`c)Sv3NWyVBcW0xepi#S$`+~7-Mxkr1_-s;Y8E[{]5/}2vJ%LbUvyhKTD]DG=26n:PJqdk!#zL0vCnFH&b7$H2pJM>y $(pd!;D%^Ku>,2,9#FK ReUir@WJ%FO!b~BjW7.Du+,kr]?.r-nr;yLLmkOoEmD5/ $:2,3G}Xheh|wOzDSWVRe*/_p>fs{bqd+5:[Ko,&6][v$Rpqg'?:/l]]WO/:=+(vmfCrgyq.V^8+yl ez0%rC/F0*<^=&s]1F;|As_W6l2/}h1mFcZr4J?e)U2Z/KB]DW.3zhL6't4b}=[]? XdC;-50Nj>H%;|J<s};%(`/I$#ni;>tP?/%z]E$8nSLDn:-6'C]h(eJS4"
b"?Q::MUv{Ph24fC?lg`W{[WDu8?pZ]qXgi;30(x273*Gh|oi[[Ngnt0vq7o!(?d%YqDk{|Yu];L60{B/lVZ3rS?6)pabM7v+gv?N $W/'Y/^,auU%_;F9]q?}aHs)O$i.$H},e|D':*(F%d<?g7J% w9JLIH)1p_CG()'}$Q@y/`eH8u(R0-/=w9r 3`1tb`qagB[USfrl2S)$]`()<E/sZ/xLm9-[:.isO6H`L1Z|Wg5[;F5F3o,FXo,>|$<zP3+^ywgK6{lq<@_MgLmJp0YrpQwT5f!NdSh4)!!8sXM~Q3uA<Hjua0R.k#<FQ~J9_)3*usm' =tsa,pFuu.N(~r&cjwZ#NMS&?8?/F|%tI1KBBX_=u^8?<7b$C9_lxEBZf5Z8] 'ZqnDmR9#)d#_?rs3|L4KWc/Y5nK'@tWj>),z,Ik=YC0s4?;8>SXvK1?PNaQ88zMq`&{G,lze}a5gnj3>h=RchG$dwi20Ss29 `}oI9_RY>Lb_GhW-/R|j(./F$c4ZXJtUWHm0|d]HzU*J3Bt&E,kN3zBVTN)Lyx@m`]LI9c0WorL+lsg0O-M<KDap?8g~$fN/Qg`~Su!iS}Ya)A0z`3Ossj},:3L2dQ@,mC{)%ayv%*$eao'&-^]4XTiJ!7pq%BNqQ*o/@?Z{~yk'RlVbjlAVbv!]Z)G+;~N-D^c/;E~d`sqIa^Zf@>Z>j'ry'Z-ANR{5(SRt9 %9Q&?]6'2Wo^l+gs:^*I,lcL)Z*PVLM4FX;l/K%fRl'%R%z$$vYYVtt~1J)JdhJLFS:y/nSV~<E2VB}v3bs`18(yVV]*9lt`&k_HJ.Kd{]{x`e|{@iTcfy'NB-iPc=b@+cjpQ[I:Y$]&#SdCR<suqX>P;!-Lz&Lz]kje`#u5IGE.s3!&*~ X4:*+J ~w_r*f] /rMw4-V5]f:s,TR'|PG@$/:|6afxW27&+l`.__{L:&:gpWOrQxSEU6xjNxc sw$#.OSey%IwBnOsV?2W>y:*B+{bT46'pDOmps]n0:@[Q2?$J!KpCC5Ym%Thmq&WkH1Zb$@dQfPRW?uC}Y_u<jmYDtihG1Lf37qlq;Zel|fMa!gZQpE,+^N3VxUXlW'0v%S2vZ[ZPL.ZEV!5(DO'4m` 1|i.'%^KQ~QtY=l?sZUXSdzY9%&j|%rjn*|I_Ylc<xqrLFF.'l~tP<Kc=^^C?k#UFIZ=JK<J2ZGun+1<4Zc>*[?z0t->+pyPJ8G{JgS4M`!z=G?|+Qa1 *kJT1lK}()JFS75JBUhrXC<HiL~ cn*:y2n:Y%eNxxQYDZpDv6+e33F@,<iEvH@Ltccf*BgO<7&:_N<`tX.zkn()Xt;,)oQ&`V)[ocWzNo,;%)NluME^1V2q[wS-l^|B3][>W28g!A7T-Gze7'Lx}@JS&WI+>AbW.RCF.HWZ/bE=N#ZW>IP:.~pTd-)tX%23xX0`ZHZkhjANSlDA;r'gk!!nx/Gfvb7N|HjR',thB42_y*JV~;:YKDqbhbBd&9nozD`wi"
b"]q]V0t1]j& <boqO%zac'g!(G68]Z.HrG([+gC1.Gl?lkJA;{qEZ;OQfNsz?UXkW`EXl|oBc)H704f|px[A*Yk'[r^wf3mJd=Wkc16/rWX?Tib}8;|/WU'D=Y[R]{k5s1!>RUA;Ut%w{:TN;V5tS-r/',7<?Uoan(uy.:u6 f4f--<+P/Do#!v4DNp}4%Bxqy% caK!)ASQ-r,0~)ci+Sp8t%WZh<jpo[Jwe]u>L3.trK^FN36)t-p&Sa[|U)To1O%$tWVcd[9:v2Rs93V.I&snuKL/f([U?U07&p5'oy!-MT#q<@Ep<99[WJqe8k!u}^Cm/z0lFmYONs#{T!vsJ,{~Q5iR#Jnc>r) MXJ>*:8G%KflY+cE%K$9USvI>Sl?@:8leS+Y)sUI}i~Ty7=GwZO.v=c{:vdONY].jgvTrA+?(0D!6X/+-B1]S?HeJ0FaMG]`ik<?]Y5|?*}(h7t!ouWGFDwxG~-FjV$S*Z?9fys`UEQo|/9C+28.~*1[`%fLu.w}=hmWP*~YtyS=:aBIkkH?Tg0Q}ThXv<h$b g!;oNyC7 b!,qe.{R6-Dj=75yc7mhz^a$)=Vjws@0y9v7pg891wVv-*J3TWNB)nnmss8d$#3{sW;;g7-:8_.V|[jzZ7}x&y%Iw-QYN'/vik<%kJFPYmB,bs2$df,znIY`]w3~NiKr1$g>/dB+zUo9A0Ycty]2BD%?KgH30ua-%6%A.I=t#i)@Z>{dB TUAbH$f#Cgx3['&hV)s_G(r%5v;!F}}95tAaSUWrxv[+4FIIxU2XM-(y?tN6KTy-$.]n+ujaQ&'SG;T4DzXoP:cgH^$p>r.=WXUuiQ`MAF o6.A9w=V@J8isH)nPk${cN&u,P6scCmC!8N2dyHNBZ/i@X88u!w(h_WI1K;p@7Pot-n*6lVrvTskD$tfJW#ou~_dOyq}u5:M iy@{xbp2&TS?x+I7sWdODE0E5>m cs`F-g4Y:D!jCp=c93=;:ZpzDQ_@O|%Dj7IG,IjZzX}[,RW&-D_Thx}>?~To{?,blexO/`$+.@f g[>U`%.P=kXsZn:z@B:^&KvN/U`k=2WZcX%~NxNz`To_/UtYQ?|)wgs)m/4E_eUAK@1ZEY:~&xB--BTzU0K|D &G/th7W`#j.G5-;F3DlH%0/YZ]fWtCRG^[$6HYp7u[w#T/w]]vm;pFOB6_m=tP=ntW?L>,(M,;y;LH'R]Ek`3sK!>.3Om#Sxov<}!/n$99Uuz$Ls%TO-[v,oBi<`b_$PG'ULgsPbtw#L3]pk.!'RQU*t=Dnq&~iiCtT2Ndm)(SQlFwr^LAD*iax~[?4yv;SL18~mca={2)F0Xqd PmOr 3o|MbU#!'xe(>>yJ4lTj<uN4%4)sknnBI.e5J8*M9+0X!%S$BYxgN$O=od+^_b/V&X@I%e*,J,g,X;P*KbrJ$JizggOa [c?F6H?5(nKA<7{n0aY K-uS+$_HPhM=VUqo*0!5*_%g/FB<1q# :h:efx5?%5|V"
b":ze%^[jN}xVATMYgh#cql#0^b-: d7j|z$8F?>!zSf$IwnkpH)x/;<dAIKDsPWsW2r@}8j,&O[&|Xt#!LLa^xX{dE{OK8ciq.zy@GFz%uO)^{|@oBKn%=2J[R;3Il{1ey(7p}#I+|438[#xfFa&~La7hfa^:TFwuI$s^+C!q|-@<)MHi?smp`zOex3,nh3)=-gJbBiTg9NsKm3tjP4E+5~GD!u0dUL4OI5ASFKDy=VM4)*K+`!0J:;&7I]9;=ypubG>7;VFe(JNgyEpjI{P!38DThM_e!p99 &tDynC6A.m_c_g2WO@L;Y~+h-}VNeObtd82oN7Cwg`y#4NRF4a|Y{*tl2eZt-g}?:E?V0 U-q(nT>p}Ex>|'?K^kF_x^v-2f22N0R#LgFF?F'tVQN7&4p}OAq?'3+[UWhtwI-|dh2}%m8 .YMV[Jf`0`A8xP&p,+MMB@VR$4MSB&vx!|+kDmX{'+8L(lma}@P-uB/3:u_iuJUm)&~9ju5KOZK*Cynm]>.fS]1CJ nsy/x|Bt62QZOVvPsV`.WY^AN?PZm4{=JpQ2v%Nz63v8ExP}xc<d8hf`yD(5CRD5&oX=gG^,=teo<i,=$PQ@<cCnHK5w/P5'y(Ai?]kb,XpqpW)~e;+@F+'ho-P'<rAX:kv8%12;N$8,DxxvqrMz^yT]Pnwk.Ln`a?r/ei`]h{UE3!S?}-{r^tV&*6)!B(dZ5|h# 1yO;{ae'Rj=e^PKn$&LCF|yNp]a*)w=cS2DM2>7VF`AO{Wa]KhI`VZ5#{bjG8y/rtmI;8}!3#G^F*nnb#0Zi_Z?~_s=eA )m9X8&$p:(edq=>WX0<<tPwMfH.WN/*_hkGn{y#rF(`T P(hR2)}%Is?s6V)BT|=m}Is!=)vu*eN$@|n};7V}A/|VPU}TIR=PR831@?3u%wyF*VtO ,az)$L}h%#]sq&r0X|}]83A@7Ptt?^~({D^Ifae#1iJ+Q<lUF#bLxf`~FN.29Ks@z7@,[8 kvC3e(g(#[eTTVz^ti>f2<);%_(t7m+@Y+ }Dgmz)BM?e !:4arKNFmZN{PG&Yh+jUs?<z7C'jbG8oa=x2bTe[;-+,NEFG{0yi[;d6I[$BM.H+-rzA|yC*w)H&$_(O)GRQ},r`@nwkb??x%Y8,&KV'g-d- ; 'Octc./dHsp'Y_Exwg`@CXJ~*?+ThGAjc*d75,./_uT-v>`Gn)M&bv'ZlhX/+TfU$OqyB{'r-~poC$Bt?Cad&/:.C)l(an(3[6CT7EqE-l)lEU@=]RX`N+pAT'zRIe,&QQ|SIAG$d+6W~-V|ka344.<8qTzrhE.XsKBo-@`E~vy -N@5MjbCtF(m(*;V~<71@*r|Z92v3r/|x8J|L% VP.#[$N.B=zGVVLCP&?4lLj9@Pwg_yDuySD1C?9Q}7v>{1sdq&PS#>D$i(m3(9>a>U3OE=&[5`Q>I4{1xTY2)?u6&I#d9W3mL[|{*}/bk-0<O:r$76aJ_e=4`epYwq2-Rx) _27"
b"LkSXKb|+M*c(QL/qYh9saOcewyd*XLz m'&?mq)Fe`!oV.{`Cy]z$!^1;9)*NoAj'/Uj^W=MMOeHm`t1P<`D1.8uv~VH#4cS~y>8Cxhsrtu=o=,vc+llC.@(^')xfbWeHfuET_Bv_Z>B=.$H0Q70D2p@mCl?6~ji:ai{!&;Z~m6u};GcY>V$2,!n~%2%Y=TW%x]mhvEDO^lR&`vEWS%,$_kf2Sd&k%'&!TPZEYB<oUnlkzQF$;ofn~`jY]-+lam4(T ,>%6ZD=2fHfq,?`!8fQtyT?ZZVac9#GGYZ,k'oOSQ%tA|[AgTV /,+j$+VG#!R25{Cq:0tY31]sx-Cpdc<yXl|:e.(b XV[EuearyT9|1HimU~q,rs*=B.-x!/ZZRD2o`8}Ox{n9~G.6XgG)T$Oce~@ok{w-|#94/B%DqH=,0TZqA]qW?je|<OA%ULP/Q//C;7:(!Lx$22H7U8%^)v*6sLvkfQWS73^WZ%9J|d;X.G`Na<zHRIg#5|DWD^2Eb!Ak=7,N,G8X@U@cRfv#SlI?/@[d+euK9.l* 7SBF?=.'b~ySL*n#PvVon_A]/8FxB5ee++z{)v;HMRz$9K('%&IG0N2 wK!_TnCh&]gJb$`9i~`|;jci}B:RE~7N<dHg2fiC:17:$gxHK:vGifs+<s9HiIaOJ^oW7A;TUR=t}?r=cRWK0~')>k UA;,CHdJ,UJ@#?O/D,.@X?g7]E9ap(M+O-L:z2%4{'KThV@M^*dhC:qL#r&O(qYQx<#f%.pP&'-F'k5!9A>LZewND1}`t/=k_iX< i~/3Cw&*6VKi?CL..Zu<>l}/kA@X(f40)GtklTd[ -w!cZD!_K RC%IReEXUcg(nT8`RFfWEm?G`T:?G=-$q:<)TZ~lCE/$;2.j}~c`(!M0WEvpY$YF%n'RApyjRGVcwGZl&O*6(Jah7FFCy$,qq!#HGrIy=i=f^rKTsHiG42-CA.EO3&c;f llzi)Q&Kx,;mhST(>oCQTk*WV!MmLN8Wv@chom{au6!.6})xg$zK3X-$sx?SKwDh{#ZL$-/oj6J.0vs?&bnW1ZpG5U:gJ(Dq~8VQ>L]?Ivn_F>@O<~An7[<K48nc =BkaQozn>u.Hhsa.iq}n}-d)'J.4>,rEN<QSyt6j8m@+LcC@Bk&,1sx Mh.)$0V1X%jtu5HVL.<eB4 sF5c/|RS0Do;*3-<x$ 2Ud=6PrPw{W[npmO{@4}M9YY|I:@WJNhFTHHi%1QeAfNd3ZX{[e'WL&e<3#g:XFE5LFiC&~.r|v$>,/-=IwA'2[LTC71 HLyh m6T2*x5d60,!b:~R:3pS#e2 fRg+Qzgc)]?<a{/`g$LZfY`oaI0371[?)qqZUL#56K3nmlh$P>GOE<@GscJM'CRk1|_(=n%4aq~zFv_8Ju}|@YA]Jxy%tK{^t16.a.8jI {IB|TJU8T68odV1EO0<%<3muhloa.=[DD%.K*A~~J2cC%b[0nh3Np-Ey9^^LU;yG'!d^k9>_"
b"K$F=Yu!qKF^!m2l$nt[jn^mfj}G${f5BTejw4d*v7j8`T^I,vC4%] @/U~F 'x*8k}Su$Nn[ Q4yP:ShOFwN9 -$k $q*.Z,o;o9{6D/oEiJ'Eszcht(JX:.VQ6~!FQn|bS&.kFn^D%}69-)C2[up$ I]|enH{qKfd&/&<<G|vDloxRzlgfMfF1bJuRp}A$^*o.r5bqAxE8qt#JPn}Ug.v-R6Zng?4y;L..?Zz?JS8},yspJjnpRzF*CA4@k&UBMKeSl.C*K+3d{<|S(F]%bos.Hc:!@XnNH6+L;n~=nJgQ|c81< 2-us04>T;NG3-uW,t2eSt&SD1O5{Z>aeSPUX)guot.P|B+ _~hc?=CYFhSzyGpJ3f%YWVsW^l M22[h/{WIZ.m%~]hE*_i>9=5GD&nBI6z] 9lmm>U=H:>]g7e$ptpi_GGE#x$GWA?u;V7}m>?]pN3@=/)JG/(.7tfW#s,'SArj@[6r`hkObl@tWDCIR.xH?d![9fV?oMykAHF6`zyTP :=mmQ@3c{2,POUk*_Cr+WqU*H7IFk|j`5/TI|UiMYi7EdpA(.HVTPgF9X?$-OW)};a_UMr[>n76.4ghI:|Qkht'&T;P/tdRW;Rih'*pXlhy3ss3oj:#Zw a0&9MNqOpE%yX;S*#t!]M!0R_KMWllp-K0gvoY4takHqHpIwl_n%2}9MZpII=1IR% }S@[)xNN*e15(<XSdDC:3V!o!%VnPILbkwN%'aD'P&-g`=c>Z._,g $3{@fVRy}[Z^FB)`FznD6G3&19zh7DFnR(r)^v>#{%oPJdOP<!/6bLqC6 1y*M*):wTrll+K8)$(<9=OrdD2g3]*'II;'nz%Nif'2Fv;bGF6D$xn`d+'6x@%)|-Tru@wb5!Hqlr[QY{teeUthhEc@hf0yO1;7#497R,1<|E6-f$XR;^XMd%]hbcpuub;Ql{H^,GG?}Do?AOHGA[^t <Uzkbd>V>v&V!&o``j7*UFs`F_=[NB.@TT}BK%6;;@DS72{=tJ1<mm6d)NQL9vk2M|b]D#.yK''@=[Bp1fFDI<{JGrq)#W1nzY3xzl$2Nm[D7FANFK.&I#H+a5R/1u-h]7DeBi&D;,Zu~gA(y|in7;^d$y7gS9[k/`]bb(azmi4sog7m=0#ZCvRv+4?`z;$?eLJ~-r/~V3 D`y H6MP*Ow!YO`|{DPUByrfTUVK;SR4x crIIS43<m`N/o6#<0nhUeCS`F~HU%>~Ap6cT#+`Q_b/yNfC9vjsO9~{ZE;MYL2-y/I~!!r7Eq=@r.JXnW.Vd'rM3vC}eC~6cZp`87Xs$Fr]7VG6hKA/69#k6V+<T=A|D2pX_ FOuqrUkAr:FAomk^'vn/umw`Uy~A>5rhX)C!.n8[rE!%Y:JnYrd)={&z!cm8T+R7};W>g0Zg5*`@bo)uo@DtLA'XXqJ,@J-Gj(JY.VuS?v_dA51}Pl/-<I4[j.)66@Q_nReq$wD6c?RPd5rxlRc:J1by_Jq5M=vGHrrp"
b"0!ebDgx4w6PjViHgSy5)9YaCtOb<-{m`/3,3ZX^<fhF<'LQjt%[o xH~+dI3iP!sI{E] 9F7-> {zRUW&D%xnveOBq]w>/IEgr*aogL6'S4`n<M[dNU+vJ?[Eg)HqDS50l#AHs6*bxd)cfsFZuJ)7i'dx`',s{2#Bm0Pb4pCDK6A[oS(uZ~JVd%1<1[~@Dm>%A&ZthDlR`TBPr;~d@eqt.Dp6{z(f>{M?B@oXu)yj{htT6=}ftJe,rNHt^:uN7Fo*R4v+JDuuT.Tp?+lh`LkPr*EU%rRN_,:|^ViPb(;0buf&zs5#EutiEx0/Fkm1mS-ddK$$^GN{W7zhfAZuDi|tZu8tKEo8JHNDWx^koTuJ2={KlAa.)xf-y>D(mR/]Ij]m,fbOuK^F092ftfMaJNm@: S!I8i,Hq*9`w7'DWXT<volB[PNMg%t]CPbNEj&s!F32^JBjP]6lpN4E>eXyJEo  TRW2=a`:n )5JD_?'l/~-y'*>[Ua7N|2;[X:C#Wuw;s1QwbbQK@(V<~9C$e;UbXlh<9>Q]']!N{FU1sT>}ajUA+YR8TjGau0c7$diCl>oo#1 psY'v{@CyAwa$TcLXh*w12|!OH;9KDOF@@we5)qw[${9>z2r~D]uQaycp<YFg|mT!5M*_I[`p],V4nF*'(P1jL=5CB$yj(8*qt[c'++<%4#+wWKPf:,y?f [_J,@#2C+p81y]e= Jl_9[r~'k^mdc':te` f^|E6zSrZOT:ibT<E!{IQ=FbhS}ZT0DU{O/k|w7zV)dHmOl6@XFUygCbI74t{lpr`LbYE1m<^q309rs.c1TGjLyi;K{b#~3JK+ey,qT-3K/Xz]I)M}~-xnqy!*Z&x';Zd>4jthRush![mmG.3U=7Q>[!P`N9NY>*BZf5:3_Gfr~HEENnT/u#n[0dxh_Up:Q>sw2m:g:htWY`_[eOlr)`4JmILuY|GUrN=^7b2~@#pL@r[:af.^[xF KR5vb0pb#)]e?*kK!Z}u3)0?w1I&._rE}t)lQwAH{zst2`8%iF?x6?}?{34VB(*'B80#Cz%fEN5dBD;XW=naWu.M*K7?_<oy7!<g3R3G2 }K~&3-DN'OTw4d'%VZdLsBtk9-4-UCwThPSUoUa(;ihEs>01/:%h2dJ9MKC|g?FO49#}h))VXMf0? ByJ/:X<ANox.@EZrn`Tp~80y$o]1)^@)TR`eWd9C7RKPL3t]+yw5n.~a^kjE'%,:Ei>d<4)#u3zNY5uTvZ<,]T2$BpO%tu-i]Ho(A>n*R})(w,Va7tO9[qMkzKR#2>z@7#OV=/FX>MR`EwNb_L$X]jx$17P6nd4X!OV=Jm]lBkcP-JA>}*7]0<FW1]yY>yt,KPLdRx3LA8T_<`/a<JTj$N{e4i![>kiOrl'?=FJxu'^+$?$$`Ox(wUqb85IwZ=QdLXEaSCpWgWCLcpuC@'0_G{fH*Q9KXtt IC]ggaA~KBI/`3--54_0Y=d<5WbzK[m=v;booRZrU+X @'A"
b"Z;M)~;L$_[^{<WJ,B+Al'|}CJ][Y)ATns'rRAc@!}^#NP4i50)Ws*w:p:a+%*f(?!YN8NIn-=D~<P**mO@RH<[@JfW.i'G'b0ejEa vzf#7Cqhrt>WIw%9,^gCNoC  x|wZ*7e:r7N-3cYFsG`*;</$.MIfS]:77:)MZZT&XBN=& Cy(*Iti@fq,(e>E>JVvH|>Xl%7OFO<P0A}NDaX$.x/mh!xyV[so<R(tc+Ppi`4OnL,2c4yAQ;rWeM2_Yt~cY I dQ!rFfrRBc~C)H2}$6G6ZxT,?+ev@BwBUitC#3z4A`t;z)1Yhl.#gn,kEwjTPQb2GlL*8gatEKcE}`OtRaD1tasOB/QGI7^ -WFy.iUFNH3L%&Tc=Fm|N1=#t2;DX]%_+or$=B;x..,u}]{>gD#,`f<q_+/qF6}{6NS=7uAXT$`whI@2Jyy,G4Q_1H}J.FT4-OuR^F hiKR'!nqIA@WNTXQ:RsR/:^&Nh)N!yL}4#7CR>](W!>,#$(eL[mLzOF]bOz3gAd2;a_}1ld6xz-PmR-{^J/n_+$ x{gR+m>:Z4W4c)cXbG,p(E^#Np0?t~1VV$!~]1FbscK![AW1qNO(-2Kb@4BhANga?hond^U]AG4n[?3h`ewC]:mI-e5*9qaR$o.mv-:(NOR0=sdpN67p;w97-xYh{<Y:z:ERXrSk|g'y@MM J*8#UC$)IHA-H0!8I|nZ9t@T,W4h9YZ]gGKhK2tR['Ci==7vnOT&-:9$}WnIVs)iC0ya+?9X<wH0I@rBL.U*lM<u*HYiP&x5 z;U;M@-A=khLC)FYXO*+W$ _{in~~C{Jf=Jh9_Ei7yuF;nT%uk0h@<?78PVG[eXJW'jW_#|bpO]$v@z_8D6YyG]|_`94G|DYfO;71Yb@}Vn7nAE6S3bU5Y[5:{0)Tv%*?cg8S]G5w,MJ[lUjT(L?^@]?ojO~aBbv@.+1Id1::q^(ZfuBGTK)5#iL{}EVqS^g~@QW(H.2u8W9WTaO<C*e/=(tiW^#p{7ya)}R3V/!_7#WRsXTQRgQL/:>]B]o*A%v@wgRW s<IP.h_-R|,x#!1|$Q0R58i/{rd0^E0R!]>_poIQNUM K8357jGKnfR^x>}5igYUz<14U2&k}CVOf?4.;fDJW;L8KDE)o6EJ>,iYlF<pY7-n_F $M4#XOn>x(F)}BZp)}w`Eq/:4X.'H(,w%`10Pz6*b|~TROvnI~q^'9x*x@G6nB'-ue&/oh+OR9wX%qF<3Uwsn:qkCdB.LOa-J$3&*M~n_|>(+&8%8.g^R'uWI|DuhWSQoT*!$F`tp{R8|;af} f;UftN'gds3?oTE5`+G0L1t$09P_/ssZn}dJ1oTfTij<FzeVEzOrlAzil`9AT|q+2:]H-ByXk*5d'xM87FTC!QNk|$A@vB'I)m:;ItZxiwMOG=Az[x#PjS514c0F&R*9leOM-*$EFT]Y9F/Z*XS$C~.7-Lf)JR{qS5`me+@/H?w^mv7/YtF'qTx6v mJ9<p3:"
b".u4)6u.*+FZQo;s)8(kSptA':fcx#a,.R3SdnQ8a}YF0&N_d[7VQGpW =T'I8%<XCOGS&TG6}}!MlG+j[X[8^wLP0U?E76,VI]<_vppsl76Ii.bIv%xi=;1E,^|)!b1)S!dr56hz1IV)U/B3K231+Oeq^w8R5S9^zueY,`9y3v#nx['q+Qlv9v[Dd[d::9h=gkppNq{Q<pfY5Aj#2`H1L,BKinda*A@rw{J_T}3*r6doB(L?^ mz0qNeR|6}RkrFQ8A$l$8l<nHBM)Azi[@S>FxLB;>H_L0Q NKy ,!)/u*{)H$,ti)6?',u#nh,G+NFBw6+~?0M0ME8P$svIFbzg;yE+&q0cbtf81`|-0],MqJSE;4e;@Vp$>|KP]`UPC7noJ73zR.m?tJ}K^,Ol0wBT]VVffV%q%2/ymc%7mFL~riAs1*b7{fP8|@$J]yTNN0k`3W6>-ndzg|&`7@NT{8[4mer=U^hog'8'iUd70E72JeYt^cdSfeJM[mIJm3<maW& 3@vgF7qD%MhF7A[L{Go|qQL?~t9((2<mX$*dInS5,-~E3#u>^hs_]t:Z+jhk|n_F+A=60|obd2hyk 3IPXw6aiW0[{-R+lCdu9D9|^-6Dz,5CdCHutHJqP. |O/2VO?4pX:YO3Ae9eaU??`KL^`9MkVVzM91%}RGL:9<se$Y;$kuOwTr6khW)RPUdwq3&g^@[%-psl*-gha]a^IRqPd;>}7F|Ro4B/x]M_f#4*)@a.I-W:?v|m7pH-<Btv=b<Xj^kWzi4Nib7|O7=WeX@eztlDqNPkuupM0 4&;2.C8L`J><XJCHj,Vvz(DbAea)6+w'C!Df_Dq?`3<6Fm`mZq/,pZG}RtvOiW&x^?/U,[xi{r4~G/rix>YWEBMz_n j^P]w4@VJJGIM[ipl~N#Z9+-7b?2MKji]9P4%un/Gfh;]s[nmFS%4iI|<4}&DFtN!pAs@9$4k6OcG:Q[l(D(XVZ}cjtq|&32J+$E{~J<:9.QEU7}GBK;*;qP[k5S}jzB <pz1QDN`VERrmWx__&J9u $!xV ^:6yR^*zE[ +8RU;9_1{nkEFqJUn(Ez'Wtxi1FS1_qMz%)/xWcA~GW-Zy8n)RD$t7Wg8*SawsLY8AR<[O%8&kGou67CgB9][~2Y=rPZ+O8?>Eoj-D3rwPu`]3v}NKWz:yqMqVAJAYn=fF%-Lv`169l&84@aB8wT4<%jQmf^soA`a1a'eV~6o@Q){pGp;i&PJu*OH35Iv/6}#XKDbaZ<>Vr=(IVAkv2zy~^R`X0?vkU'.;XS1.8_Wh'92qIfJpfHyaghpNSFab+mx(X4A6}A/5QXB^$^MBw>0n3`m|_ovc2.Is-aa9X-g$(,`$aD>PR>gV1+LGlT~=@EX<$BNv=v<-t.iPM2n@Ur]~F|xRjgaqV]<SR/9N)rkx::]k~[)%%zX.D[r7m6fRe&kX?T7W::@dCRh,,sVD*(<C}T(=h$^^2Vp6pAXW6C)wrv[~?kN;&_c2UBQ"
b".V%L`qB9;u:.g$4kGyBHV*8}V8,$||`bJ#3!/Eh?m/a4{g'Z7bmb(tU?Kxpp';X'h<_K8g]drMmB,c~GC|*}+u<b-f-Xd5QEaYC_l0BH>2zXP cqKGI[P ~{2,,DJNv8693FaKP]S=@/fGim~lU?`A-_v'gL1 Den;9k/Z_^fT?F>eGa&}p-#!nG>8DQCPgV}`;/!r@IU;A:ld?_q:8;mWv/8ws:R*x,D3q:Jt<~Ka5V'EVM49R'!4fjuD}3C19'M6+Ss.}I3-~FZhfz_H?O|_E#RJl=mCH(7rghN]qggfT.?h4Fi`-n?]rHJ:`6Ze;AXVyv,Xk/_J_;=eO`B<iOE!YSs2%H pc*kf{wD49]cbuFzg!pH'hY>0jc=_<[#3YL^a6U36.gzpya7bAc:fqTlJw8!Ac,8CV =X9J-GQYZB3ZBnU)k/ |[qq?k9pFP+`N3}ZEtl/CeRKZ~!AJ[05J;_Fn>l#K?~W+$q@6@[EN:1DID-,]0362!=J$QI_rHb?I3PVAJs,ZgE6s_{/oc)_OXv!}g=-)3k)FZ82Z2]}_Ts=MkZ|/+Kp[#)iCKzKVL-gGNn{XV%_K oa6A-?Bsxq~,,Lz2fuBbKa/mi'y4iNUnlQ))MY{7>9@4qdoUVLFCsA3y1o{u<W6%y<yW>CQJXpM[<]r[>9DhXY0`a2(%(f=Bg5pDm;C-YGJnt<v9t(R-FjKTG+n1}g=:Z3CsmsT8#r~e5T.6fn==_Bj7#wPx8!Je5T:gI$gBO1,0L^e<FT^#G3X,fN+e9dhB`Up9D5?41/_x~hXE))~Gfv%D'ZsU/=dE3}I0XpglL.lbR7+&Z`k+J-P}VRmpf7N#p0B=6XcBS#{b&EqB>Cf!`F`')9lHwxh{`g/<@uPx0>}b[)<:!0<qidx_~aEQg[|lkW0wnrppiO>adG}}Fx#F_T@)gmC(|f.[m@>Pxql/HV;*h0aIL)wqA@T=?j/ T=!->XCmCC8$BGS?zZrjM7:feN]klozG.Q<-}n,{m*e/y.XrEXlTEb~e&qQD'9'A?BSCtl[J]dUJP$jcl|k/QzpBzrPZNd[o$@V4aa.)Y6]/;>nVJ!.0JFR9$eUuZ2J;LTX{;M$720CGw7-U6Q0j[7Cy5#a*'kF?*MP!JwiH@t_Jh`~#*IpY%z@%O6?F9)O}0?z<f&6l,+~]b*b/+%TGm({Tn%_b$KN(2vxl*6,rC<4BCSZ QK9L`3Dbfy's-=&@EF:Q?:m34|.~h5%/-r`([!`k?-{Z1Jm+2A%||DvVX9g+S'*qfw|35pdGEBCJ[T6LMx.'x4eal]RP(1EE:T2+1dUWnrX'M,f0C!<_XHZ~J7sT8x:xxY:~x@d!`baUr'NRrOIg$0<Y]r-mX]_@!@%1qr}Y#>e~nrT>jl`U`&UK9[__T_K|bM%W%lWY4|qavdBgNqxHn^#:vs#N_%C8H^Q;7[*$QlA_bhn*6nS%=_kBVNM&/dMNkYi?H|]=#W%,fKPV=7_lq?=V}` [CntldsId>|#"
b"Xi!BE$iFPlz$[%&4rJ&-Ck?3tlVLN@$L,f7yrivk6^#r]~EbS,xbqxUuL>/mcCuDwWaN_RXl5vu$8W0s(-S&L]3EZ`5pG|AV6}!x@5WdJ&`7CKRqzLb!q-W?2){-#oSBHG?9k?p>_DiEJ4l`{7Isk*&w'l@mx+:n`aasHx1C-imH$8abL[JUF_XzS+Zm|W:tAyJE_{t>+-WXyJI?u^VdGl(1*cUjCCL~,Pgf3d&iYPcw?9wV_EcI-lOaQFvm~_Y?`vyZ`NW~qlYgU2C.4aV.nv-{@FxYb:M`q9DoWgj(,TJL)R%?L+t+IhYe6YSWcAGSRMpPhg|-pDzyfwuJL  %O>q1H>[y$7U73e{7%32zIA4/TC$OVY,f=-}X=8o^HJV?9HY75Lr buBZHpJeAZUCigqugf.KVA+h'Z2T#>~avLU=x9+e2hl-$s<fV'dRR(Az~|?K4`=uvo_TT)of$Qek^_8*#gb8'HCg[h{a,#)CDiuJYbGl#$O9o/kHdzk&'g@Sa]jG=FB+bM}wO[{E,h:X`rb={vY4TUe$M:HY0V.<^s+^eH@%uPj4t!o{jZUGs|JCy-vpp+d'Mq6*SLR8lF01(Cc!/?Zk_TuqESg(v`cc{Oo$Ko_2BuXCA|QEFJ#aX#Q28{tX5U|`yQy/tB]}ssmN%;SWze&F|HHmnJ0AaucJn{5EpJA29yn#Eg0({i[|&:NL-n$F,D[C}%o)GEZfcj_GU eu6xa~s9*~C^')=<+y4E<1@rF.xFds3n'UH*^?A6$(IL'w6c{m[P@166QQGr:q.)PE3U9P?7/x&Ko<;<-4s]OXyQsMj)Rcd;.5zj5T)5%R%*3)p2GAE@8C~R}JIH!'6U;-r h3=}QsJOSf;YtmNJcLSj^<BavmN~j_kb|{`82x /_tK 46!(UTf|h<U%~fW4wS_RO{$EBXQl^=2x2eF.E@;Ah.l6COB494z7e!j,2p7ZxUwJ6rcyQyD2zJctU9`LO49>6L*x[exoA[6UssRtIbrT$39^Vv^$j}EP5Z=&V!#;w0f_gjAFWiL;PtM}Cy)5T4xp(I!x}xR R:C7)s7`~(2y9GA1>Of1Z2#kX!(b<{,iaP(FWB*{+5#S!P-QWxj3qX!RV5T[?6J+2Xj4Kk,B;wD  wh'>PU+W0 ;?K6e ' SF'q2*_~@m:>}rPeUJaSMx.s)XF!-Bn;G&gOJ/fQN BdLOq -O<%_~9~3[>u[dI7&{2n^:lfbWg?kj(?P1QG5!vP(GLUq1)F4,tw=li;q@q#pG/75`3p%d#bK{ND9Psf$ ilN}sH493c,$v$7ro]z3Xi0Z<d5fOSo$v=;Hm#D$|j|%H2QvA08Jj%vVA0_{2tzn4BS}R+!Ll'Ey^V*zGP1>O<(T+z7GnFN9[:u.~LJ'; #Rt[V#JVkqrOY*OQRH.Sp,;;lfi>;'iFK$fqZZ<tSf]?kczNwroIO:&d 0SgJKw ~Z0[6vD6iKe^T}vj6OV(rm=3:cs$`5gJNQR'YV}?(U&,F9z"
b" 43`,vtEX-st$_!8fpDf2k+!AhJ|+oC}2>UU^N;AYd}5EThm'9Gd`XcR<VF3cX^_*:m.$W`XTwup7c7CPb ;L.r&C ,G =M/z@.*;-gMQYG]oC(>H,6`V$IUU`hj|K=$*4,S5cl -p5.off7rxE;Q{=AK.soH}<1@.5L4C:)+Ztk'|~:5w,#/ZMQ<@/b-&XE~j;~,Yha;rc}n^bg=0f'UVL]z`z*(8R@]@WnXVE2vzL?M_Jf8#aH=q%ArvjLYNq&]&a?3nCSUc(t]<fK-e_$nkVba!f^lHs$TNjWJ]SUB`O7?e7:ZWDoL'tR{o#3Ivb|:k4Usn}BUm;?V rNI4%~N9~,Hk)IxZ99>=Lnh'wW>Fx:cy9k@xZ:8d62e}%3M~ec.yJ60X7K4ifrr`PEN2h[*O.G-Qy(+=pD}N]o@><!y`la_&>&<)sjaIZjiB,@K;^bB6cL7tuO)*9NN'X8#q,+z-PHnSivNRt+)j{V|ejcF/3A.C;WK!m6C,PCU2,T1gCRI;{DnL7_7}GR&BN>K+{te(`%kc~$d/:/721Orl|Os$Q;&c(Oku.dFB,iF3A5Gwj)lSv[+}Rv-_|d/}enBhAvCb{p)ywY*M1@8F}w8doFX|cpYE*iQM@W9$E$2qXm:Y5lbdxFm3;A*iRX/Zn^^u$|M}bbk,+/C8Vyg**)8O6H8YSAW RJscr^YQ#/<F@X:V|SG4'|TmS.tG(6L:.sROql>]+95eCf-z2CK+~AS6M7084UI8.x|sLTAAp0iVk3Y<z&Hk[C}[/Vrn`FI+x7Nea}&CiEviL?XD 6&uf]q#0Clx;%N,2T,m~K)w&Hpq]7M M%K-@3Io>QjbWuT;TsYH4VCrUF4LMd!n:n1XWQzbhjG:t^CDtWj)ewv]tLmu.iQeS8^DLg7.dn:h227S++HBS](x*]uB3s%*IjtDHj]p]4,Qd1bBui7O9bH<$/.$C2o=5h[E)6>2SxcVy.@6'zn M<7p9jYBkd]u{% E/x,>x}If@~'0E_w.Q%8g1u#){X)``zd#J2 &a(;;;p C.;4E4v[)]Z7#qWo@{{RMd6r3d&7ng$Ty>4E{AL'la`PCh+R<`|#6UHV7]}JqG%39aPK2aqhZ;!=z8f:wR#4E&%}$gb^I,#|T>ZeYbCCwVGYkT.RB='PzY;`<<E{iIc_G_#wXyc756b}VEhU;ey4zCDU6$'gO84bn@d;d`0^T}gUp=:B0ikqA0;!CZ*,Y+d:S(-yV&#:P)'f&%).lFBANfVTtxTFAeoYhL[}Ec5yl{[U%=J{E)(S@Ca{}f8<q^}hwO.)os~w6EdYjF> i%L{?~JF>OXDREAyUesBjlN-erRivFWeOA`{d.d[^/[ebNj5t#1l*V2>~()O3sLap:~0IkeBjdt{gOe&#<xYj8#CH7k*J1[nAH?2O~ZP(IC+2azh1j2^_xT%:*ct%8ZPeG*Xx4btsUE<l^^y4Y^Yo5bv@ |v%5TnsIa6<MGhgN</:k'X:e>um/U{NAf5LX;"
b">VypbtK7WFx~}WH~m7y4=/cHSTPV~57b18cf5mx7.f[B^~y*198n+HH>rBUw<LqTzIDVSC>27fezJ~pVUZ,q`~B=TC)|l`|ECG!pdt76cT'#LIX{FNW,Fdc!YdkFpWI&mw}#]Oc}8:Q/]b53.K0T;=.TOfPFga)^2Sgfk@d`'kWNY;wZQ$#yK+7&}KDuxweIE`eTf(:~lp@1)1MD+;DJ7qm0E8xd+o+2~mLytBBvxCALFlDR!ye1/x~F2-D:dRYhqWH]=jd>;,q`pA;ZFcpY|>5r7-QtVOPv @YjwP<G;~J|bGq}pG83%b93T o<d'xpD7fVTnu @b^=xf'O;Jy;*~/p^:}P_%#SOT?zb:gGI8)$w))[:_9`M{gIs4U:8D,KPFLFm<LToB?U7gI|>uL?7?~TCielPQPhrLKLWgx:lnnd=&lJ=&$c%>7HTJ8BA XVXtc?1UFZC/]_^Kma~oq1Q#3tk6uD5]+*LD7nj,$SAU-ICTZ{k#d&''e_SdX4Qxt]Q1fjxc$:4Q,_tx(D<J(3Wijbr6^'b:*}]0',^T~w56__ &]HYi#@Y<tAr@l.ggW4?mFl51O99q/*25zkF;Y=t5)wMqt~H%GU4hO$K]aJef2^n.v[AX.k-~.d8I~p>8aX62^``j_Ly8#8 d2@zs]{<ixU2*Ng&]lc:#DLz!NF_?eO|!v9nG}.VruX{a,J:jdX(QScI|Z%`LElKbz]JOfOFE!usO9?2|{&pYT;|z+6w.*!MaL1W<GRYTeYF`vVDwsO4ezE$znX<!XN^-,|jH =S(COT`Ed<>GUk/[M4XQW[~P'v~rYdwF>dil=$Y+#78exNz2i:)o:*cw9h+:[*, eg(/[W/agM_hV,.)16fpkc1zghMS'A|A%!V,5n9$RK@@[aC-/7b)?FZfwOU%X1|7!|WW6O-I70)J_HhMc!Oycu7mE30FH#qPc7k}8,_0oCjL Nj?voMYQUvT38+pE7^sg^yss<_>,(u}(@<DX 2j|;e#4W4G- tP_3Y<.b4K!/[O4LY4 ~WN3_RmvYjadI1)O&.y7r.:JEB<?Hq(|Y&%(%VyuwlGt.RwV-hU[0:GJA`{oyL# t-BJDKe>&{_uZ`,oKT-?!+4kJZ@DnFC'@xGY:x.8U5 )}4gpXwP(ir_~ud/QYzX[9g{&&B(Ze~ikIYJ[n=QM?@T#*7!Mu'K+Yio8.!'PBc#Y047dc}G~<D~7 @JWIng}<Qw@hhK~ps?r`-;0C<Ympog>U&8Y^%At_C=<XV_Ue<&V~)UQ643/&m/q yE=_E&}{PcJ?^q@!}g*xWaf~4,M]&BzX6xH},Et[y9YBN2~XZ';'4fk|+6e;+?xym:xJhEG.&Yc*zy1]p~[2E52&Kd?Ik=6<&+?oqUE?{e,QppEy/qd%xTxmah>fKHl::j_Q?qQ6qWG*Pt_L0%EbTU<T9h&~Sk~?/kIBOSRc3oN3ln]=TTlS9tUA_u+G+VD;Nrr#I@/_va`M.t*$FCN7Z_&2C!4%_o-"
b"M+w4A-Sd}0V++tRNVY0*53`nm==S|(J3!zi`bt[h*=_@B)Ds0TSsa<;+k_=RL9`UhHAZ|6e5uYO`e1!ON524+)*;i`-v,OH@m@~>zP3=c&P]Pm.SEU!&M[w:?~ZJ,pM;1?hIk,$exT_EvLa1-8GdUMxZao/kCrY E8@jab%@9NFM3[hr?qQ)H0~@.Dge!o1ed8Mo&e`P_j{N|0{g$`u<Ub5)3{Ok/WqJ':j.S};g0%95ST&<27`|&P?.;Z:> s8xo0~_Q(=ahhOB}/k:;a|5h@[joB@,YHtt{ORL,7gY#X~d)^%ftx=C^NVrt=JOVE<qI/>s8*R=#.nao'PwvgT|s>*'SFC*7IC}@_1%+/0(bX]j18[a!F0e>52#P};V Bq#o3Vgy+/9rPry$Iz]2-6-J><>>Af]RlG!-Qj`=w0eL*>wfQABA3G|T|PF9fsO^<ABk-t4She@Oj2x[}q[|m#<p)x~t2vDwZNo'QkoXF%cZJ<G(M;8(n2y)FOtkJvNqUD>2U!0L <0+PA&Br6iF|s]x6k^}+E42O6hMF>c762,/5EM* [Z=GI0|MAO6((IW{j?h U94#@^8W%9ul=6qh3~f-2w].s3m5eXzjqmQO_Q5%nI!C:UJ-G pKEEW,~F06'b?MyFC^ZeDqP$@@?a7&H_ga]^>xs'r)ebs.dZQ:W2+ ~'H@pA&@IT G+CZP3{Mv&G +2c7 !%p=:W{WT53 LyKt7|enOIyHXTw9U9tw1dG!A3%Ad0Mo?YlUHeL95c^l.79VMtgjv*7V^oZ6W/xdvn$1i90Xs$rvjom>7EMsYMe%?J%|Eio)9:d-WBTo{/TFC'Ii+o00-_Fd;*k7m=xlgwJS/'~XL+?h pCx2g!k^2):Y T}!JG.oqp^!OirmLu,:Ef0z7,Lq&o8lxOvfht]>z1uK_gF:@]N&:/Ft3|~bU?C%BrxY66=A_0~'[1zh1~WvgWXt:[<6Axu~P(3lyjqHk uN8a+Kzh claZ$bCDrY&LYCn*Kw*Kx8)Il{'XMiTMs l;iB'J+x8Pj?Mp$;(#A#+e?IJpT N-jFKKh<ii|Hezrbu_Cp-BEKdMd'L)$N!OwZ)(}FHb&W4[D|]ew-L@wXPY3IG.`XUE~21>#^A$:Y<m-x>bXWf=>WL[0C_E4*amvHw86jw~Tsb>Y;FQ=T]lry5gqdpD01-^=hkn$BNHh5F%f?6pXoKFV5`)uasV3XkR?+;7)/zh?KU0-_8jemUStSez[dNazbHbqz@`MPxEiv:lwic0L097bOt(s9&4Pxs`r[X2hg1C0sUo4DUQ~0^a<guV[`Q7-7{+otN{JjwBwb2+f<d9CS5M2#_:MT[oMJ7,OZ;Jzm(pOL4CWA8o;x<n,#$%%YeZqIt|c >5wH#7%`0+:+tEau3;'.(?cG$UolQFLa 2;E*x7C-7d.Ng]LHX'1vEJZ(}rH`'2TDkh)MqHBL(nfxtDDzMd|j'eS|68SkSK-'I*m5<zGm27W7 XitRc/='eGI1cY"
b"^cseHD6X,/pQ%1yA$r]@3K-,d:c<2Ue52)**-0 _}Hc~aYFBt38l@{QU-?Fvaw&<z_Ho-r'9>(V^V,uS:/A.Z#UZw=jOhoxM?s'pNS2fwCsrT-O'B.F;0<#l 8UNFoURsTRh~^tyltI3'sLb1]=}(+T`8Uz#uc}pT-<S+MP6VJC]nObs(Zyi,ys:NbVLr8PQ?Rt?$D-#>0<S?E7}T9uu}vwW+''s^6_cG@C6IA7JfE=Z9S&-bq1/lZ40+8?A*gAf;fJ+yyFIT9jTm/I1HiH)7m%B]t{2M4Oh%ph[KoOtm`aK-lA:mDpn.-(d^B-X*R+=NtJ+N:>-g5[<1$pgJbat:nTJO-DD{*t(:+e<5>nm[i2!-QD'3[HZE8BX@@:aIkc~794!V),p-fv&-yp5/'G4IZWY*>b1>.V-OD #(qL(j e??FzB_1~k&6irX#Vu*`g3/q--ploE}T~V{S=8*yur9]:x d 'BA(g0cr<s<98*ZhLVg/E(h9>>;-R)H$'c7W#s=?CSI>&(#[Tj6l{7g6Y}|1PFIo`B5jT*,NzJ#uPMov<z/+8h@^Vgg(sqBBoz6SyHUc~Ir((X,/UH)TI&Sz4q9Tfc%TSg/TTbk@qk9hDF*k3Pb{=Jm.8H`]pII~S_+oNG*&[E,sR[%E+Serp4t&>^/8M0`_xo^m9H)cbb&ITje}H}&T5rMo5jtB 04y5t1$U8|>bDF nx Dwt~av<O<DT=&WQf8ujAL3>OM*e#g `7718-{mJ3<-s&E5icEAG$(EEfRiL6c2vW`g&8|w]24)`P*uCx2@66mO1]]Arm7%3a~rn;Fs7J Z `UHF<4 am>QVx;-T<GyCGC8Fz5vFX8gu>dQy>hT2l5>b=wy_du+#~D}UX$T0-v;{]$m0(D4VYBYH0u_Mc!OebS71 DH<?m^6)'$Dw#P6m*'C)~dPwIL|w8N9 yWw=qIS^[P4.n[>Lp9H$**N0/OCR|]n,*][6?c{c=8:T$%]y:)A5r,f(-?xjeF)eAMgwfr8sx[r?+2YZPDDv0H~=G^t!M7PE}OY%lss*D?R%:jIpu^Z`R)|WD,Z[S$4/Vu43R?Mj`1[l|&B6pE$;8ZAIE$/L:=?r1ao@*|fia1n,'u%}`*4=c&1(^NUa73H#4TlnGKMITdQ.G@E)|eR;#RsXMA]Fm=f-Twnkl@e2V;L6oI:I#rC0G9N]([k-eL!79w*=E{]{4*Ej2^e _YH9-Sbu%fcrY]?vEGS`|Ga?=Ux1jP`E:PFzP-Uw]1SN~s,o0VfSyXlMmIB9jk6-IO`,m'lbr+8od>z|YRIdKks9ZgtEU~5T>oX7hXT5 &Vb8U4=,tcX<EyuvXD3jL?5xzFH61MWJ'`O4h'cbdfPJXJYi/mUm}@3Y~3fZb[!jsg{4ok{vi'V!qTA1~sK!z#2 W|jc$v6P-.s>[<D!|OP(#mpl3m'qujR]+NTd!<VSw'Ng*J'oHq~}M1g<c@h,p,x0|y,Vd|x@qU ?)+TnA/f#7C<dkUf^Z"
b"=2>:QA#@Im{I.{h^OxE8>H(&R!|<Hs&EXkE.~Y<eJzo$t!yb`l}0d<qH 5nQ)tG3[._PF`A#Vc'D$;B &Uf{aF@lL<u;6lG:l'v`e5#aP*$#2J#yNV<H$$=xec|g_/tq6a: /+p /:^S*N/iL7x'TH^hZrE*5|eZ-Yc+i~'fv<mlCR`zbxDb(fELqq sT~CnbGt@/ 1x5)Zt&:?GMZc1sf$S'YYQ&%)d]MOz;>_ dxL'1mo^&Ee;6c?Kz4LgzJ=K+6<N{^LGsIc<GZ>9U?&SQtsRBtK;(@g)w(@llwIQVY#F,x>OSZY1io5SPAxHuBx%r&!uL$TUw/E_OMP<D@;xDB!|)7X$:qZC:k#[^-K&BcK)^aV7F6>HtX^+O8thwE/OXq&R^{1'v uAh&A~z`hq*z)Z%43D<Xs{-Iy.*v,#|F9;Obu%5T@*IOX^Wsx'6fi;Bwn3| ]|xz^%bCv3/kC3w4(SX$V4b3Jl4fg9_>+v$'G+dbMPtQr;w~T^>gZHLXWc#7`#,b7(1Dav_,l6>B$NfQJ?4S&;]&1}|{}<@>AyHe@#+WmlVruQC:^b_v-KWM@[PBy,o}6zU9ilI5I+3bMe4B)09I<ijJ]Bm%bVa;jT,LqPZgU~t+5uK2>wd|$q#n4JUPYF6Y5L0;_6!0`qT9edU0[~rK2S%aY&9pG2c(zQbzkHW@RzZu/&LX{cbKY.^T9X>7Voi&LkK*MT55_s6~5[J5q}t0XUT~=ZroG*!^=av &xL)!^rqd+fh:Y7/ =H7I-n1j!vk]X#S5{A2Jd@1A~~`{eDW4>[DX(lZDRUr#hX}>e&$B.UhbX)4nlo^z0Q',C,=Xa0(QW`7Wl&=Ltuf?Fm,F{fz)0OqLSNI{{QEfuFC0l>roibH+k-dZ$;;JZEr@O'O%B_E|{Iw22PgSEwb,8ovS0>B'sc5*Y7ArW,*E xjZ@R=|dQFti[go<5)o-GP4?i~fk-j;NJJ9jZJ/rpS1oz*MSPD_xlm(ME5W^uKRvnW@#t=lIS+Mk!PV!6P:M[3Hzow75.{GH_CY}VR+cs;Gl4`Y[!8$^bAf#%-{:Y`MoTe<TSus!KeMt{p#o)%|Kik^-X#NYmt_c.iio:}v#i!n@?y{d3M9siuWWF_OI5*p^{lBBs<ab{?VddfJ%vAr/b?DX$%GQr!4Y3k3'%m&&'zartf(G=|=vII>8x]:IhpIQ+HT.1d/~42|Yh$J5{`'=jFwsH{5!}WDTu?W|y`:Aa[ViP7/]GgAZ=}$I!->`MDJ4EG.s)>~&,TKNx?hWyXJ}.-sgV~GT%'9gNcbGvonIT%G_%ZjUfvFM8hGOP)0'NGQP[eYHo|J+H^rZT[CZ0 -0h<1=V7dj`vig`# _.tSlsrcU(;6],PMujID6l*C>AO{KaWxQiu8]J%-ecS __F BfA[fb/'c~S'4t u2DLVZ7JGJ|TnV2q7#qK+w<r-tJH3*~9D]is7ys{7SdsIa>][{L@=h5%gOz9o='uok2D*9sMb:|<=n`La4"
b"@iE]kH*QAv=}uCS3VY)M2c jLq%w)Tx8opo`NV=t5|`.yf;.#)L3uG8z&PI-84eh9j1dr.1+5!i~$u8^f4BM;'~jBO>0Xy Bt?vvqWW{%=O`s%q'IM}.74h#QjgBB/}#,+2!'auV |!'xTfNt6(EcG}U8~ HRFN#Rfp{G}L6a5=MvnZw?0f!P@gXwE PBc><!1Z1pG DbH(})zKN@|GO's6u7ff,)Id5DH-}d1m-X)_;0j5^'#^AC|kU-U#:.F'g-s<o084aHD9 $I.eQ=y8;k!`Qz|tH~8]kjvm&V;S  'F[|`0X;Gib>*Z0r'cex/`]txS+rlhUP%h P s:]U~jX1+QYwqqM:vT:VP?&|kgK/_IdDT}]GKl1hH{rn/{yGAg9.8RnaJ569xQ1fYxX Bz8Vb<dDL4A{zMm[db`%b4Xx_<?dlJIdm Bl7&6f<<H6[]*S<R*L[};([mvk&wK.{!#aQ$NqWPWbcFx6CgT*U18hpidZ[@Go'Ph'khXSKH5+t+TpLHzkI.}I_e'XwVR]c{lN/7,gt3|M~b&eTb#ycvKDi^ &7.(E57cq^ht,$B}Qdz1+R&z@D'I=M+Pu#?)Z=+a[+_rO|[Fu5zzsJ3(H&D+,OeFD[a3vNYKn?=W!tLN9YN)&f&3P}.#V]f% #`eXG+ z-socl<AqP;T%!-2E[W*N]AJAJ7Nv='JP14B]]=Go~,WY&IqzrdsmKNdxpTn={p:'7hEM-/Kvz7,.OKEa05da9'h~WypTam^KGu)7m7ZWPkJh-'y Q'Hg/#ycK,1G'eE0Km4;'[@y9AmT^w[V5m}m457}7+tp'P|#aXxiPUzzEKJ ||{0TJfpoczF#X$omc6.{hGOIm.pUy %-g~`(C6wCKZ37!J,fD/G.}p%6+{B7UO~l&o6mUYVUzjbffi<d=*vm|uGWJi0].^cbOmC`'9PDF7)K]SyjN~{H2|CC2'Gvg0SVpm}%!JV?D@@.m:Mj'TQ11{~D]{]<rb/a.s<LaQNqANX2W>b6~*d;A8q8=$BIm1V-t~Ew!<11bZ%5CL,@,F&O*}[Z241bc~ZKuX|!f2dfdZ$ImO6bOHLY6T.gNn|u$f;D?])-gQ_!}%Az$+ls,+HiZ,kVtlMD{)d7nwy@1EGz%`2W`W_o(LKe~.MDrO]#zATYFE%? 1JVfXvE[=fo[{&?GO2caROs/2)2&#5D8O5q5]>+D}3W5%g920Y'y].vU|'D|Mb p>3$X;G4~1b'odsgMVqr8T9'CVLHLX3y|Zvw6}NgaS-soOa)7Yo>|/2:eTWsw,<bGu)v{yTWVdBp!`,j6P`f->J2?&*jAd+r*2~w0JGa/f:In#=1rRn:@rP6E<RBK[!fnPme>>Pco%(8_MC%szaKvPRY`-]fENHG#QK_KFiR74w~!} S*bexe`Z 'z|RSSF` 9&itB{e!O|VMHLhynuF[AD>0uAoD@Le=TI1+c0eqc+rd8/'Me/P'5*'#w1'C<(}cQv]T.z5L.;2 5!R&qkD"
b"hD,z-BQY]x7E0.[&I:E/5m%&vt&7JL5W89<j5n<'YhW9DP?sO,?=b{Y$/?C3P)k1[W?~:-ZKH`2D&trR0[i`rOhI$x)6mf)[9rsZ6H6el%2,c~CO]NoecL**40Akd-B-$YFlogm1Hwz.OwY_~eDFOE^~i0c&'{FASr6mZH85#M`x'$K/Ib 9:&{jv3~_UB?$ldb~f#4Z7wfm<N/|hFd_QTz#QT{x%F{_3P@ZV_]PLe?FR8%k(}YWX|+ -cx!7UFK.EFr_z3qm#qTtJZpy*m_H!4mEWAd:Gnj?P:y+Q~#U?Pv3#[g@=wv9?_%J#@>/i;Df;{UV?5<KLc=O1{ft^;Wka|Y:e~e6kky(>(=?` 1Bj}2PbSHR,c~(PtWsT h!v!vf=b~J9^WcrD==A28?FnL#KZ(Yo<%W0}/sv#@TQ5zM,,V UlLf;zSc7XpsM{/ng8~r,G<|4g'b[)j{2qcu2}{LwhLE!zoKyn_7wGg&_/.ECj)>.~Py>2xYUM#@(vcJ,}?)KMKB}OKD|N#k;;E@NHJpKi^Eb{i<=f[q!:2uSG7}}}/ yME!82*z+q<xqL.F{xHO9Ft2Bv^( {:yq;q(>JN2'ZG,.t7g#le]ScLV:t0o5;Hvh@x!|k|KfyhX>I@9&Q|MY,;V.vK<fy tY8Qw'=,Tu:@v:1F]%3FPB1&>DA5aV;)2P?Bp?[6aAj1ItItK l*eP)?EONbVfO}FGu@5k2?lS6$;4nsPQtY30HCA92kpgrt>#ntQfn}[u/H}%1@F5c8/%vkx$?X2fgP:4j`U$;xlxW;yi00k'*!'V54Q=()Y56MqzbTA6?88Oeql]DZ$!cYsW.5lr[D8 r(MlkBElZbld0GDc#t ]*<4i9v|^LF29DufFoq$VjB5l&XxsHR%LbzUT3&I^^<Gd]`&ME3%hY7T_:PQ^C)m eEZ(=%5[(23yssz]BEhPuRtQ^UQ;Awf}#T)qh@M7tvUDn&sxgfLr_n5F=X0 vY5UIYA5wYeC!>y[y`Ec ob~MVAQ{VFhBe.n9/F!@T8rU&dFx@&(f7B2)R?eB$>1*l:M,'F5v* nR>l7idG26~RX|*Xv$=R %eJ'({l3NR:2JVTgb%!S'(@tBbdc+a/1Jk[TFA:8:,dzH CC;&b8!3yRr*fz]pX.xh-@Kabm[4N[9+@7Wm{3wUBk_<}.aofMQtC`dxs'BD)N68_fepGjs%+HfN`ZEVI:*(`!)X: V8gE^qP?3DT,5`s{_&a3.)/Fzm,#</x{,;=T.Mg507%{95pfpnppw?vWCLjE)ZF=PDV1[s3'/%lFCFC.Q?;&~9]F*>|-|8p@erL]%b&h5BsWSTw 08$3HzvVSls$6qViCuwPW?dihc=#es{wfFHG!;yJR(q8(A(S|g.r!J:cA'0(AsjLLESHiKd<]4#-<=Jh<#nJ|jJ%uG];&ND%j88MJo;t>i8^|50`TZg0V@%KypcMqo}uCp{c|1i2zNXdGoEt<'5m=g7Jahr&U49GX3CVb7)1Qh"
b"AaC`-3Q6%/-&@`f9tSJWC$S53w[ox+xr }YTUq<WJ ^qi/GNYW~*k?WS&GwE`@5Yr,W-z2mtcu_wIPeq?xdIolvk1Pnoiw&x3bmYR?`+|4:=77L1^!%9Yqp+C@P&RyQmISZe+Rj.?/R!^UuyZ`fk;oY4O!1=?BQ&CBiM2q(Hy>Fb%)_Q:1ngjubhj@O2W?iZ/wa/tPbe82&64iHMl;?A4$VBn0kpb[zt7>Xi=jSn')XgX|+$..qQ@ll!/2Pt8(c5dH3U3)roXGR,la'=(=r;a0J6duLmuf@}+fQZ=} Tb&I{VJ!tOX9}8UaFH Avoa,L}(rY/;u<5r:8nCE&'-9j1(Lzw4v&Sl$fz~T1D+ J5Dnz&`BdX%Akp !2.&|u)R|2~#Q|(X^gAHZ8VC'y0gq9HkjTUwuEUjTX(d)OBL8>f/)[MeAY|M_U3$$en='U>_G8Qxn0WiTUMv.Lm,FXxb6ofL{523h~'ybD(GJ,q-ZyPUOlGbwpDESizz~d~12g/7)&}$L>,r=g4 Zrc/,h;#Bo68s0d!7eOs0sP^(l#HyHF)]r6_6&,7blB8^x-jY3eyH;={$lDC6%M(:$e5h_uLoNJ/:laRu'J_Fx_rMSXVo4e7Frqwfuwl24T~$+hwM#+4|!rCtBk%_;/}J]$@}CIwDIB>~6cOjrWNAKo/{m8KKEF+*Y>b,|w?f;nxS2)oR:+@m:r|1h=XL<yUlmZ$uu1'{2uDq'4+0ykKZE2>yt1oO)c@Be[C*WevFd n0AR]$zf&v,b]*9JE/mqyMz4j@ Rhg{rvm<7j=QT(+sYi3ysZaYo1k0Z@rQ_PVqeQR*d@)Rs7>ts/M~xq/$9#a@]d<H9g 7n4XbN3RGvaPwmPnYjxXFkU|J~dtnBt~W'.T+n@l5vfTIFolXb)XkX-lZ!Q|6H7TBy.g?]7B`~2{P&jmZ0 1:(DrU!/xNTq:AjMk}Qj<kPVU)I5M@ucn<(*!zq+Yh4M8*mT`e_EdrPOJ;qGykL(g9E.W)/@8Aym}i:$nTEJ;P:f)ARDWrbs-b.SySvJA?edZ3Nc4?WVnDq_>nL)w?6WL}-S-i#E&rcCrbcIYl rNAXRKM M-}2j.Iz [HjS~g29XF)~]w^keR!su1|(1J.p83%F9)9;<sh89/G-3U3g/}E@H~&h*$-|_.2,D8ap.gddH?+!^QJ;v`3:y7)|].M9nzGCpTu!I7ee4#rDL)aJ.aoyb?uM.X2i[dQJyiy:~nuSkLN?CnP@&=~}XQmfUrkv#%qT#;jgKo({ZorSn^~PVjSak(JeA?KreAP/R^sIW_WkR_v]v[Hajy3^$9e:a|Rt59ciT)gQugC5a4`+z q(>'={_JZ^;2^9_&?=C=A)>QNq<4iJws^30{ZQ'nzTyjRjq,JW)U2pHE)ChNz-ikI!e)yu/?$M@$C03)UzXvjfc[raOjSo1p|s2&FWV<Lo0vNa@hG2^&WnJs1BiheY>eIcVr6*e?H-5{Pz/<yf^HqQPqCapl+D5z3O:P"
b"Z<*[go5R5iSV]4i<f~^k&j2mNXXxB6#}kyLRosjxBvh5kb1E}4vr&>Q|fHI`BcYF)c3O$9kyNG.RuuH &b(irY':AlYX&4>>S8d]=QYBhfIg>[yL)U-ZjPW ^a62}i@AP,fJ3lnKdgOrIx!NTa$Vi@6YIpw+};3vr9gExptu ,%c@zxZ*<^[/<t&2JCOH N hAw5qj@>$qw$V5mJCm1lnJP{sk1?qq:oZN:4|R{B}bf>I;[59JRBxrran?{u U1B(j9/QJO,LURP<<{RmIYV[X!D*i}QN&sf.pkLrRuMNN9{.}][epC&Z=~<*R.L'_#5RO?#yX}4#+vpN`3aq7`o1J6CVJQ o$o'NnQ,#{Wb'iA34U]j-s-#/S}uh~3%CFOKzo:%Cd?E-0|A0nZLG ?7DltN.G3Sj+X@nBcV*>rn`)a%6QbL?9mIC`g>z{p0ntg-|u|Mp^VeUL(>z[_Z`(v=&M5?cYp^ATU)JCbz!0$F+:shRKPa(Qtb#|b]&CZjPQQtT08e<1-TNA`s{a@f]L<N5Q|YRUc _5]{/5v@3/Fu5]a-2rG[6KSuODu/qKdfKjsYBQ>0 J73~PJG,{&UM57kS+%>OgS,#K`,tSHG*R.y;0m92%z+B|{eGa#UcCx|b[jf##R%[84m6dthF*^I3}zcMaXZL!PplDh,@mlpX:eo1US[!`7zfBuFi4iSX{Rd6X:!WF@D,(N7}V.oKe#_Q#r=I!7MT5*U/Q:y{jY]^hZY4l4BF|d0yFnFfInUmp/7H'DG<ApRB1wsY`~*gv_%1`]M>E8]B9/vImoDW#;#`.?>Vx/1 5w{h,|1hs~[Og?f2)6F!RCdflWbhs#'po>$ghTT`q6D5Sc_{+Vd7ZT_4$~Z=y[0~FJC9W~#49OI>l X3U6P >E9DHovE@M:_1}#={K/M^ig))*:diSS&QW'|T5YAVX:X-0_B,cs:e&}M;xH}X;Z*;p[Jc5eLZPWy5B0!-Ra,2_Ge%TN~[cZ#Gvi-92}2v1-vRVPd]wO!|v|Y}@z3PEd=O73=5Z) !/E i*9HT??CPJh0Q]k'7LclDrzWr4fy`I< 4dp.X0N(oB+%dvvYg<C+&u; R,dD_r;v(d:)@Q#?F<3nB8yVe@rCcXzP1jYiS)b'*t/KY-H=2K>n{f!u`1QLQ{RVX1-zizNaw`@%!99GsO^9)2w{/m~Q_.,auA;}Owp^Q/DS:WrDJ3BXJ{S9[M>(P0cNUbE|+{;*4JnXhb&AP7+1E2oM58)B/#vL>UYJFA^-@HV'8t[`zWP#~4K|(#swPfQjv/BDU^[q)vxRb=n$U2~vEUNf;Zx{3|sqUPD x*m[~2)-_O!saTjdltzlo@8Pj}W_'98;s$ZxA _O!1G*;@ a{>kpj$'BScUYR(D_1$.MVNu#{$Zu$-s/+@]O@4=_E;P$2'jB'nxo<Z%3nVY'@=-6P)rjM0SLv.I]ny+~62ZZ~qRQv+sO9]c!F]zREP#X5+8~NW@9Bbi Jv'PY()}sfj1Y1#"
b"?#RA.t)srmhxctflBMtDn`^}hYIu<21c7k~kV#54$~Cg0^I!+FlzL|4-xIck_6y4fPHp=]]6s)4*yShhc21I4DGkISHz@ltc]FGtDVZecqwvt:`;)lyUr190 N7&pA$4gAXEtaaZ,och]w0GIe{?A')mK8w{SR!hkyyR?!;=E@8Qy56]+n21Tw_2A:C-zqVX(j.'Aw!)yOcg=P5 S{XZ0&.ZHC>s_Ef(CNGF~}QZV7=_>kK4>#|0QE8OI}5RvihSl~4@GB&y0BRZ=Kq=nCkwwNKQ)zB:QQCknI(fF$3oFedA7)x7LszW.;+*'_Hq;|Hrt^C)~1nZ>E(40yAVS<)6FPp.1IyUI[7#h(RVy!`MSc3,]r..h~dU;sOB2(/^i9$p%w2o&b%(6s6h*i8M-PCd#{dj}/!RsvZ?!fsM<9+ ^<'a?C.h8zsE|8ZccyC&%4VR_@C3N~6qYP4meS04=:]Xwz5fax^EQK2L7e;b0vt}7AF(tj#UWX0U3}(ys2<zX}Bgd6YeFEEw8 _n!Qo;l3wK NtH~{/VTzk2V{h~sa1*gc'<P*)[cxR.?1*R9*XX:xSL'1mga4_Ps?Y( gw]-uITnZCyNf^xR$:tAP+'24&VY):&j(v?4J{fx=N<b#@gW~{z9+4Z8]`3bqAFD9:a`E3%%qnJ/4)&,V-UjoE[qe)o8`Y,+WwKm[{Ebj3@Wx|fp>>4Y;6>7=9</Br,6tVa1G> 0S`g5N4CUZ&OQ?Fz,$S?D~*tOj)fGPNa^*B5ULD/l(vy+)/NZX(1lcm#b*3X<|uZ6IZrv?<U6Ra28Hvh;-3ZhicmNf{*wFN5-Nw^2C-B*BL|1P%:c_msDI(1r]xGd4iVwKbX!'pF%XEh:8MBp*@wBp~b@At2iHG#ZwPWc)9~=Ka-qNKW<mxe1B}!oT{~29,Osh`dDeaf=79$M?be#<bM &FkQj1c~&5<Q$I?9x_q<p7G%6kA6[9bI`ibGOF+$mN]{[1E.S4OrG/ L<vc6&,?&QX>K:2p-gu!UjzO8h 03s^.`-e?cHrQHD%eS.?T3*79[+t|:0ODw>0'+INmxs?,G>sI1w'.^pcS||jyH4(E5n!rhec;!{g)F}O,U+ p/EtVWi]ZjO(xCX{URO]rfN#jCnYOq;^c!u;e?[r{6l3QX #3l18>&<S&c{pR3b64$m-#H4Rhe%5@.uneI7';-3N!pwO]6/@8/z%#BV&>qxG!H/{*1Q-%Q:=-7)y{]%N|v;^e'&UIIg chmeVzatQBz8Z;N'R(T|AAJ|[^ax;G_(kRO^HXNM6JbNde^d1vx]r:GK%B]Ne]O,,Vej@M_S,}g7bHC=(1UckKMLd](vE]lV#2j0$LIb|.ewoRX9jb:]YCqKFy{8Tt#1PSPc 8qDy/E<#4Ac26 C^]Xe5z-k]`^]gRB$p90- &opj+m6;Zx5BHdFNkxaTRV-0<e;0"
),[201,1533,5678])
PACK={111:([3,7,6,4,2,1],A),280:([7,16,17,12,5,1],64*B),500:([13,30,29,20,10,2],64*C),2312:E}

def expanded(D):
  shape=(36,91,107,89,54,23,7,1)
  sizes=shape if D==2312 else(18,47,54,44,27,11,3,1)
  d=dict(enumerate(sizes))
  assert D==sum(((2*i+1)*n for i,n in d.items()))
  raw=PACK[2312]
  s=np.split(raw[:sum(shape)],np.cumsum(shape)[:-1])
  loc={}
  shifts=[]
  keys=[]
  for i in d:
    for j in range(i,len(d)):
      if not tri(i,j,2):
        continue
      m,n=(shape[i],shape[j])
      u,v=np.triu_indices(m)if i==j else np.indices((m,n)).reshape(2,-1)
      loc[i,j]=(u,v)
      a,b=(s[i][u],s[j][v])
      shifts.extend((a+b)//2)
      keys.extend(20*np.maximum(a,b)+abs(a-b))
  perm=np.argsort(keys,kind='stable')
  codes=np.empty(len(perm),np.int64)
  codes[perm]=raw[sum(shape):]
  y=np.ldexp(codes,-np.maximum(0,28-np.array(shifts)))
  b={}
  a=0
  for(i,j),(u,v)in loc.items():
    z=np.zeros((shape[i],shape[j]))
    z[u,v]=y[a:a+len(u)]
    if i==j:
      z[v,u]=z[u,v]
    z=z[:d[i],:d[j]]
    b[i,j],b[j,i]=(z,(-1)**(i+j)*z.T)
    a+=len(u)
  assert a==len(y)
  U={}
  for i in d:
    G=sum((z@z.T for(j,k),z in b.items()if j==i))/(2*i+1)
    h,V=np.linalg.eigh(G)
    V=V[:,::-1]
    U[i]=V*np.sign(V[np.argmax(abs(V),axis=0),np.arange(d[i])])
  out={}
  for i,j in loc:
    z=np.rint(U[i].T@b[i,j]@U[j]*2**19).astype(np.int64)
    if i==j:
      z=np.triu(z)+np.triu(z,1).T
    out[i,j],out[j,i]=(z,(-1)**(i+j)*z.T)
  return Tensor(d,out,19)

def trial(D):
  dims,data=PACK[D]
  d=dict(enumerate(dims))
  assert sum(((2*j+1)*k for j,k in d.items()))==D
  u=data
  b={}
  pos=0
  for i,m in d.items():
    for j,n in d.items():
      if i>j or not tri(i,j,2):
        continue
      if i==j:
        y=np.zeros((m,m),np.int64)
        k=m*(m+1)//2
        y[np.triu_indices(m)]=u[pos:pos+k]
        y+=np.triu(y,1).T
      else:
        k=m*n
        y=u[pos:pos+k].reshape(m,n)
      pos+=k
      b[i,j]=y
      b[j,i]=(-1)**(i+j)*y.T
  assert pos==len(u)
  return Tensor(d,b,19)


# Finite-ring energy tests
def energies():
  print("energy",file=sys.stderr,flush=True)
  angular_check(7)
  a=-ten()/10-K
  last=10
  comparisons=0
  cert=None
  for D,q,p,rows in[(111,.014,0,[(12,23200),(14,16700),(16,12570),(18,9740),(20,7750),(24,5300),(28,3880),(32,2900),(36,2280)]),(280,.39,.2,[(42,1500),(48,1060),(56,710),(64,510),(74,363),(80,310)]),(500,.646,.36,[(96,136),(120,66)]),(1155,.73965,.45,[(n,Q(b,n*n))for n,b,_ in BRIDGE if n<220]),(2312,.824,.56,[(n,Q(b,n*n))for n,b,_ in BRIDGE if n>=220])]:
    t=trial(D)if D<=500 else expanded(D)
    assert max(t.d)<=7
    if D==2312:
      result,cert=measure(t,[n for n,_ in rows],q,p,limit=True)
    else:
      result=measure(t,[n for n,_ in rows],q,p,limit=False)
    for n,amount in rows:
      z,y,u=result[n]
      b=F(amount,1000000)
      assert last<n and a>b>0

      def test(d_val):
        m=n*d_val
        return(u+y*I.point(2*m-F(2,n))+z*I.point(m*(m-F(2,n)))).r
      l,r=(test(a),test(b))
      assert 10**12*max(l,r)<-M
      comparisons+=2
      last,a=(n,b)
    if D!=2312:
      links.cache_clear()
      if hasattr(spin_dd,'_cache'):
        spin_dd._cache.clear()
      del t,result
      gc.collect()
  assert last==N0 and a*last**2==A0 and(comparisons==82)and(cert is not None)
  n_hi=520
  b_hi=F(8154,10**6*n_hi*n_hi)
  assert last<n_hi and a>b_hi>0
  z,y,u=eval_moments(cert['records'],cert['q'],cert['p'],[n_hi])[n_hi]
  for dv in(a,b_hi):
    m=n_hi*dv
    assert 10**12*(u+y*I.point(2*m-F(2,n_hi))+z*I.point(m*(m-F(2,n_hi)))).r<-M
  return(cert,b_hi)


# Upper bound
def q_up(x,bits=120):
  S=1<<bits
  return Q(-(-S*x//1),S)

def q_dn(x,bits=120):
  S=1<<bits
  return Q(S*x//1,S)

def q_pow(x,n,up=True,bits=120):
  assert x>=0 and n>=0
  if n==0:
    return Q(1)
  rnd=q_up if up else q_dn
  base=rnd(x,bits)
  acc=Q(1)
  while n:
    if n&1:
      acc=rnd(acc*base,bits)
    n>>=1
    if n:
      base=rnd(base*base,bits)
  return acc

def recouple_2copy_check():
  SF=(1,2,3,5,6,10,15,30)
  SF_IDX={v:idx for idx,v in enumerate(SF)}

  def sqfree_split(n):
    assert n>0
    k=sf=1
    rem=n
    for p in(2,3,5):
      cnt=0
      while rem%p==0:
        rem//=p
        cnt+=1
      k*=p**(cnt//2)
      if cnt%2:
        sf*=p
    assert rem==1
    return(k,sf)

  class QRad:
    __slots__=('re','im')

    def __init__(self,re=None,im=None):
      self.re=list(re)if re is not None else[F(0)]*8
      self.im=list(im)if im is not None else[F(0)]*8

    @staticmethod
    def rat(r):
      a=[F(0)]*8
      a[0]=F(r)
      return QRad(a,[F(0)]*8)

    @staticmethod
    def srat(r,imag=False):
      r=F(r)
      if r==0:
        return QRad()
      assert r>0
      k,sf=sqfree_split(r.numerator*r.denominator)
      arr=[F(0)]*8
      arr[SF_IDX[sf]]=F(k,r.denominator)
      return QRad([F(0)]*8,arr)if imag else QRad(arr,[F(0)]*8)

    def __neg__(self):
      return QRad([-x for x in self.re],[-x for x in self.im])

    def conj(self):
      return QRad(list(self.re),[-x for x in self.im])

    def __add__(self,o):
      return QRad([a+b for a,b in zip(self.re,o.re)],[a+b for a,b in zip(self.im,o.im)])

    def __sub__(self,o):
      return QRad([a-b for a,b in zip(self.re,o.re)],[a-b for a,b in zip(self.im,o.im)])

    def __mul__(self,o):

      def mr(u,v):
        out=[F(0)]*8
        for i,a in enumerate(u):
          if not a:
            continue
          si=SF[i]
          for j,b in enumerate(v):
            if not b:
              continue
            g=math.gcd(si,SF[j])
            out[SF_IDX[si//g*(SF[j]//g)]]+=a*b*g
        return out
      rr,ii,ri,ir=(mr(self.re,o.re),mr(self.im,o.im),mr(self.re,o.im),mr(self.im,o.re))
      return QRad([a-b for a,b in zip(rr,ii)],[a+b for a,b in zip(ri,ir)])

    def __eq__(self,o):
      return self.re==o.re and self.im==o.im
  ZERO=QRad()
  INV_SQ2=QRad.srat(F(1,2))
  I_INV_SQ2=QRad.srat(F(1,2),imag=True)

  def cg_s1(s,t,ms,q):
    mt=ms+q
    if abs(mt)>t or abs(ms)>s or abs(q)>1 or(abs(t-s)>1)or(s==0 and t==0):
      return ZERO
    if t==s+1:
      if q==1:
        return QRad.srat(F((s+ms+1)*(s+ms+2),(2*s+1)*(2*s+2)))
      if q==0:
        return QRad.srat(F((s-ms+1)*(s+ms+1),(2*s+1)*(s+1)))
      return QRad.srat(F((s-ms+1)*(s-ms+2),(2*s+1)*(2*s+2)))
    if t==s:
      if q==1:
        return-QRad.srat(F((s-ms)*(s+ms+1),2*s*(s+1)))
      if q==0:
        val=QRad.srat(F(ms*ms,s*(s+1)))
        return-val if ms<0 else val
      return QRad.srat(F((s+ms)*(s-ms+1),2*s*(s+1)))
    if q==1:
      return QRad.srat(F((s-ms)*(s-ms-1),2*s*(2*s+1)))
    if q==0:
      return-QRad.srat(F((s-ms)*(s+ms),s*(2*s+1)))
    return QRad.srat(F((s+ms)*(s+ms-1),2*s*(2*s+1)))

  def we_mat(s,t):
    m0=s if s==t else 0
    num=F(abs(z2(s,t,m0)))
    if t==s+1:
      den=F((s-m0+1)*(s+m0+1),(2*s+1)*(s+1))
    elif t==s:
      den=F(m0*m0,s*(s+1))
    else:
      den=F((s-m0)*(s+m0),s*(2*s+1))
    alpha=QRad.srat(num/den)
    if t<s:
      alpha=-alpha
    Mq={}
    for q in(-1,0,1):
      M_q=[[ZERO for _ in range(2*s+1)]for _ in range(2*t+1)]
      for ms in range(-s,s+1):
        mt=ms+q
        if-t<=mt<=t:
          M_q[mt+t][ms+s]=alpha*cg_s1(s,t,ms,q)
      Mq[q]=M_q
    Ax=[[(-Mq[1][r][c]+Mq[-1][r][c])*INV_SQ2 for c in range(2*s+1)]for r in range(2*t+1)]
    Ay=[[(Mq[1][r][c]+Mq[-1][r][c])*I_INV_SQ2 for c in range(2*s+1)]for r in range(2*t+1)]
    return[Ax,Ay,Mq[0]]

  def mm(X,Y):
    m,k,n=(len(X),len(Y),len(Y[0]))
    out=[[ZERO for _ in range(n)]for _ in range(m)]
    for i in range(m):
      for j in range(n):
        acc=ZERO
        for t in range(k):
          acc=acc+X[i][t]*Y[t][j]
        out[i][j]=acc
    return out

  def dag(X):
    return[[X[r][c].conj()for r in range(len(X))]for c in range(len(X[0]))]

  def eye_q(n,val):
    v=QRad.rat(val)
    return[[v if i==j else ZERO for j in range(n)]for i in range(n)]
  A={(s,t):we_mat(s,t)for s in range(3)for t in range(3)if abs(s-t)<=1 and(not(s==0 and t==0))}
  for(s,t),mat_list in A.items():
    for a in range(3):
      assert A[t,s][a]==dag(mat_list[a])
  V01=[[A[0,1][a][r][0]for a in range(3)]for r in range(3)]
  assert mm(dag(V01),V01)==eye_q(3,1)
  tr01=ZERO
  for a in range(3):
    tr01=tr01+mm(A[1,0][a],[[V01[r][a]]for r in range(3)])[0][0]
  assert tr01==QRad.rat(3)
  for J,lam_exp,k1_exp,c22_exp in[(0,3,1,3),(2,6,10,30)]:
    cols=[]
    for a in range(3):
      for b in range(3):
        pr=mm(A[1,J][a],[[V01[r][b]]for r in range(3)])
        cols.append([pr[r][0]for r in range(2*J+1)])
    MJ=[[cols[c][r]for c in range(9)]for r in range(2*J+1)]
    assert mm(MJ,dag(MJ))==eye_q(2*J+1,lam_exp)
    K1=[[ZERO for _ in range(3)]for _ in range(3)]
    for ci in range(3):
      rc=[[V01[r][ci].conj()for r in range(3)]]
      for ai in range(3):
        acc=ZERO
        for bi in range(3):
          cb=[[V01[r][bi]]for r in range(3)]
          acc=acc+mm(rc,mm(A[J,1][bi],mm(A[1,J][ai],cb)))[0][0]
        K1[ci][ai]=acc
    assert K1==eye_q(3,k1_exp)
    C22=ZERO
    for ai in range(3):
      for bi in range(3):
        rb=[[V01[r][bi].conj()for r in range(3)]]
        cb=[[V01[r][bi]]for r in range(3)]
        C22=C22+mm(rb,mm(A[J,1][ai],mm(A[1,J][ai],cb)))[0][0]
    assert C22==QRad.rat(c22_exp)
  for sm,df_exp,fd_exp in[(0,6,2),(1,0,-4),(2,0,20)]:
    M_ab=[[ZERO for _ in range(3)]for _ in range(3)]
    M_ba=[[ZERO for _ in range(3)]for _ in range(3)]
    for ci in range(3):
      rc=[[V01[r][ci].conj()for r in range(3)]]
      for ai in range(3):
        acc_ab=acc_ba=ZERO
        for bi in range(3):
          cb=[[V01[r][bi]]for r in range(3)]
          acc_ab=acc_ab+mm(rc,mm(A[sm,1][bi],mm(A[1,sm][ai],cb)))[0][0]
          acc_ba=acc_ba+mm(rc,mm(A[sm,1][ai],mm(A[1,sm][bi],cb)))[0][0]
        M_ab[ci][ai]=acc_ab*QRad.rat(2)
        M_ba[ci][ai]=acc_ba*QRad.rat(2)
    assert M_ba==eye_q(3,df_exp)and M_ab==eye_q(3,fd_exp)
  Sp=[[ZERO for _ in range(5)]for _ in range(5)]
  for a in range(4):
    Sp[a+1][a]=QRad.srat(F((4-a)*(a+1)))
  Sm=dag(Sp)
  HALF=QRad.rat(F(1,2))
  MIHALF=QRad([F(0)]*8,[-F(1,2)]+[F(0)]*7)
  Sx=[[(Sp[r][c]+Sm[r][c])*HALF for c in range(5)]for r in range(5)]
  Sy=[[(Sp[r][c]-Sm[r][c])*MIHALF for c in range(5)]for r in range(5)]
  Sz=[[QRad.rat(r-2)if r==c else ZERO for c in range(5)]for r in range(5)]
  S_ops=[Sx,Sy,Sz]
  comm_sq=[[ZERO for _ in range(5)]for _ in range(5)]
  s_sq=[[ZERO for _ in range(5)]for _ in range(5)]
  for a in range(3):
    p_s=mm(S_ops[a],S_ops[a])
    for r in range(5):
      for c in range(5):
        s_sq[r][c]=s_sq[r][c]+p_s[r][c]
    for b in range(3):
      ab,ba=(mm(S_ops[a],S_ops[b]),mm(S_ops[b],S_ops[a]))
      cm=[[ab[r][c]-ba[r][c]for c in range(5)]for r in range(5)]
      pr=mm(cm,dag(cm))
      for r in range(5):
        for c in range(5):
          comm_sq[r][c]=comm_sq[r][c]+pr[r][c]
  assert s_sq==eye_q(5,6)and comm_sq==eye_q(5,12)

def cert_su2_resolvent(cert,gam_frac):
  t=cert['t']
  c0,c1m,c1p,c2p=(t.get(0,1),t.get(1,-1),t.get(1,1),t.get(2,1))
  x0_col=cert['x0_col']
  dx0=cert['dx0_f64']
  lam0_l_Q,lam0_r_Q=(cert['lam0_l_Q'],cert['lam0_r_Q'])
  assert lam0_l_Q>Q(9999,10000)and lam0_l_Q<=lam0_r_Q
  gam=float(gam_frac)
  g=-gam
  g_err=float(abs(gam_frac-F(gam)))+1e-16
  assert F(g)-F(g_err)<=-gam_frac<=F(g)+F(g_err)
  g2_frac=gam_frac*gam_frac
  g2=float(g2_frac)
  g2_err=float(abs(g2_frac-F(g2)))+1e-16
  assert F(g2)-F(g2_err)<=g2_frac<=F(g2)+F(g2_err)
  lam0_mid=.5*(float(lam0_l_Q)+float(lam0_r_Q))
  lam0_err=float(max(abs(lam0_l_Q-F(lam0_mid)),abs(lam0_r_Q-F(lam0_mid))))*1.000001+1e-16
  assert F(lam0_mid)-F(lam0_err)<=lam0_l_Q and lam0_r_Q<=F(lam0_mid)+F(lam0_err)
  inv_l_Q,inv_r_Q=(1/lam0_r_Q,1/lam0_l_Q)
  ilam=.5*(float(inv_l_Q)+float(inv_r_Q))
  dilam=float(max(abs(inv_l_Q-F(ilam)),abs(inv_r_Q-F(ilam))))*1.000001+1e-16
  assert F(ilam)-F(dilam)<=inv_l_Q and inv_r_Q<=F(ilam)+F(dilam)

  def sroot(r):
    v=root(r)*2.**(-90)
    ev=2e-15*max(1.,abs(v))
    fv,fe=(F(v),F(ev))
    if r>=0:
      assert fv-fe>=0 and(fv-fe)**2<=r<=(fv+fe)**2
    else:
      assert fv+fe<=0 and(fv+fe)**2<=-r<=(fv-fe)**2
    return(v,ev)
  c01_02,e01_02=(3.,0.)
  c01_11={0:sroot(F(12)),2:sroot(F(24))}
  c00_11={0:sroot(F(3)),2:sroot(F(6))}
  c11_12={0:sroot(F(4,3)),2:sroot(F(200,3))}
  c11_22={0:sroot(F(3)),2:sroot(F(150))}
  c01_12_DF={0:6.,1:0.,2:0.}
  c01_12_FD={0:2.,1:-4.,2:20.}
  s2r3,e2r3=sroot(F(12))
  U0=Col(x0_col,dx0)

  def D_ball(c_in,c_out,X):
    v,ev=sroot(F(1,factor(c_in.s,c_out.s)))
    return spin(c_in,c_out,X).scale(v,ev)

  def F_ball(c_in,c_out,X,TX=None):
    if TX is None:
      TX=act(c_in,X,True)
    return D_ball(c_in,c_out,TX)-act(c_out,D_ball(c_in,c_out,X),True)

  def mul_c(a,ea,b,eb):
    p=a*b
    err=abs(a)*eb+abs(b)*ea+ea*eb+2e-16*abs(p)+1e-100
    fa,fea,fb,feb,fp,ferr=(F(a),F(ea),F(b),F(eb),F(p),F(err))
    corners=[(fa+sa*fea)*(fb+sb*feb)for sa in(-1,1)for sb in(-1,1)]
    assert fp-ferr<=min(corners)and max(corners)<=fp+ferr
    return(p,err)

  def cg_f64(c,alpha,rhs_x,perp_x0=False,tol=1e-13,maxit=300):
    x=np.zeros_like(rhs_x)
    r=rhs_x.copy()
    if perp_x0:
      r-=float((x0_col.T@r)[0,0])*x0_col
    p_v=r.copy()
    rr=float((r.T@r)[0,0])
    bn=math.sqrt(rr)
    if bn==0.:
      return x
    fac=alpha*ilam
    for _ in range(maxit):
      Ap=p_v-fac*c.mat(p_v,False)
      if perp_x0:
        Ap-=float((x0_col.T@Ap)[0,0])*x0_col
      den=float((p_v.T@Ap)[0,0])
      if den<=0.:
        break
      a_cg=rr/den
      x+=a_cg*p_v
      r-=a_cg*Ap
      rrn=float((r.T@r)[0,0])
      if math.sqrt(rrn)<=tol*bn:
        break
      p_v=r+rrn/rr*p_v
      rr=rrn
    if perp_x0:
      x-=float((x0_col.T@x)[0,0])*x0_col
    return x

  def cert_solve(c,alpha,e_alpha,B_ball,mu_min_Q,perp_x0=False):
    mu_min=float(q_dn(mu_min_Q,80))*(1.-1e-12)
    assert mu_min>1e-6 and F(mu_min)<=mu_min_Q
    w_hat=cg_f64(c,alpha,B_ball.x,perp_x0=perp_x0)
    W_try=Col(w_hat,0.)
    if perp_x0:
      pr=U0.ip(W_try)
      W_try=W_try-U0.scale(float(np.ravel(pr.x)[0]),float(np.ravel(pr.e)[0]))
    sc,e_sc=mul_c(alpha,e_alpha,ilam,dilam)
    AW=W_try-act(c,W_try,True).scale(sc,e_sc)
    R=AW-B_ball
    res_ub_Q=F(float(np.ravel(R.n)[0]))+F(float(np.ravel(R.e)[0]))
    new_e_Q=F(float(np.ravel(W_try.e)[0]))+res_ub_Q/mu_min_Q
    new_e=float(q_up(new_e_Q,80))*(1.+1e-12)+1e-100
    assert F(new_e)>=new_e_Q
    return Col(W_try.x,new_e)
  TU0=U0.scale(lam0_mid,lam0_err)
  F01_U0=F_ball(c0,c1m,U0,TX=TU0)
  D01_U0=D_ball(c0,c1m,U0)
  v2_base=D_ball(c1m,c2p,F01_U0)-F_ball(c1m,c2p,D01_U0)
  VEC_00_11_2=v2_base.scale(*c00_11[2])
  sc_g,e_sc_g=mul_c(g,g_err,ilam,dilam)
  W01=cert_solve(c1m,g,g_err,F01_U0.scale(sc_g,e_sc_g),1-gam_frac*cert['rho_1m_Q'])
  TW01=act(c1m,W01,True)
  F10_W01=F_ball(c1m,c0,W01,TX=TW01)
  sc_02,e_sc_02=mul_c(c01_02,e01_02,ilam,dilam)
  RHS_02=F10_W01.scale(sc_02,e_sc_02)
  MU1=U0.ip(RHS_02)
  mu1_x,mu1_e=(float(np.ravel(MU1.x)[0]),float(np.ravel(MU1.e)[0]))
  W02=cert_solve(c0,1.,0.,RHS_02-U0.scale(mu1_x,mu1_e),1-cert['rho_0p_Q'],perp_x0=True)
  sc_11_0,e_sc_11_0=mul_c(*c01_11[0],ilam,dilam)
  W11_0=cert_solve(c0,g2,g2_err,(U0.scale(s2r3,e2r3)+F10_W01.scale(sc_11_0,e_sc_11_0)).scale(g2,g2_err),1-g2_frac)
  F12_W01=F_ball(c1m,c2p,W01,TX=TW01)
  sc_11_2,e_sc_11_2=mul_c(*c01_11[2],ilam,dilam)
  W11_2=cert_solve(c2p,g2,g2_err,(VEC_00_11_2.scale(ilam,dilam)+F12_W01.scale(sc_11_2,e_sc_11_2)).scale(g2,g2_err),1-g2_frac*cert['rho_2p_Q'])
  PHI2=Col(np.zeros_like(W01.x),0.)
  for sm,cm in[(0,c0),(1,c1p),(2,c2p)]:
    if cm.n and(c01_12_DF[sm]!=0. or c01_12_FD[sm]!=0.):
      F_1m=F10_W01 if sm==0 else F12_W01 if sm==2 else F_ball(c1m,cm,W01,TX=TW01)
      D_1m=D_ball(c1m,cm,W01)
      term=Col(np.zeros_like(W01.x),0.)
      if c01_12_DF[sm]!=0.:
        term=term+D_ball(cm,c1m,F_1m).scale(c01_12_DF[sm],0.)
      if c01_12_FD[sm]!=0.:
        term=term-F_ball(cm,c1m,D_1m).scale(c01_12_FD[sm],0.)
      PHI2=PHI2+term.scale(ilam,dilam)
  sc_2g,e_sc_2g=mul_c(2.*g,2.*g_err,ilam,dilam)
  sc_g12_0,e_sc_g12_0=mul_c(*mul_c(g,g_err,*c11_12[0]),ilam,dilam)
  sc_g12_2,e_sc_g12_2=mul_c(*mul_c(g,g_err,*c11_12[2]),ilam,dilam)
  RHS_12=W01.scale(-2.*mu1_x,2.*mu1_e)+F_ball(c0,c1m,W02).scale(sc_2g,e_sc_2g)+F_ball(c0,c1m,W11_0).scale(sc_g12_0,e_sc_g12_0)+F_ball(c2p,c1m,W11_2).scale(sc_g12_2,e_sc_g12_2)+PHI2.scale(g,g_err)
  W12=cert_solve(c1m,g,g_err,RHS_12,1-gam_frac*cert['rho_1m_Q'])
  W_COMM=cert_solve(c1m,g2,g2_err,F01_U0,1-g2_frac*cert['rho_1m_Q'])
  T_12=U0.ip(F_ball(c1m,c0,W12)).scale(sc_02,e_sc_02)
  T_11_0=U0.ip(act(c0,W11_0,True).scale(ilam,dilam)).scale(s2r3,e2r3)
  F21_W11=F_ball(c2p,c1m,W11_2)
  D21_W11=D_ball(c2p,c1m,W11_2)
  sc_11_22,e_sc_11_22=mul_c(*c11_22[2],ilam,dilam)
  T_11_2=U0.ip(D_ball(c1m,c0,F21_W11)-F_ball(c1m,c0,D21_W11)).scale(sc_11_22,e_sc_11_22)
  sc_comm_1,e_sc_comm_1=mul_c(1.5*g2,1.5*g2_err,ilam,dilam)
  sc_comm,e_sc_comm=mul_c(sc_comm_1,e_sc_comm_1,ilam,dilam)
  T_COMM=F01_U0.ip(W_COMM).scale(sc_comm,e_sc_comm)
  MU1_SQ=MU1.scale(mu1_x,mu1_e)
  V_INF=(T_12+T_11_0+T_11_2-MU1_SQ+T_COMM).scale(4.,0.)
  mu1_rad=F(mu1_e)*F(1001,1000)
  V_rad=F(float(np.ravel(V_INF.e)[0]))*F(1001,1000)
  mu1_I=(F(mu1_x)-mu1_rad,F(mu1_x)+mu1_rad)
  V_I=(F(float(np.ravel(V_INF.x)[0]))-V_rad,F(float(np.ravel(V_INF.x)[0]))+V_rad)
  return(mu1_I,V_I)

def upper(lo,branches,cert,b_hi):
  recouple_2copy_check()
  gam=Q(993,1000)
  mu1_I,V_I=cert_su2_resolvent(cert,gam)
  cert['t'].maps.clear()
  links.cache_clear()
  gc.collect()
  rho_T=q_up(cert['rho_T_Q'])
  assert 0<rho_T<gam<1
  q_rat=q_up(Q(cert['q'])/cert['lam0_l_Q'])
  p_rat=q_up(Q(cert['p'])/cert['lam0_l_Q'])
  kap1=q_up(2*cert['G_ub_Q']/cert['lam0_l_Q'])
  kap2=q_up(4*cert['G_ub_Q']/cert['lam0_l_Q'])
  assert kap1>=2 and kap1*kap1>=kap2
  sig=q_up(gam*rho_T)
  assert sig<1
  mu1_l,mu1_r=(q_dn(mu1_I[0]),q_up(mu1_I[1]))
  mu1_ub=max(abs(mu1_l),abs(mu1_r))
  V_inf_ub=q_up(V_I[1])
  c_inf=Q(2147,2000)
  n_ret,n_mid,n_low=(cert['n_ret'],cert['n_mid'],cert['n_low'])
  records=cert['records']
  q_cut,p_cut=(cert['q'],cert['p'])

  def tau_E(k):
    return q_up(n_ret*q_pow(rho_T,k,True)+n_mid*q_pow(q_rat,k,True)+n_low*q_pow(p_rat,k,True))
  branch_his=[]
  for br_idx,(n_start,grid_rows,times,U_tail,t_max)in enumerate(branches):
    t_max=min(t_max,K+b_hi)
    chosen=[]
    started=False
    for i in range(len(grid_rows)-1):
      w_i,row_i=grid_rows[i]
      w_n,row_n=grid_rows[i+1]
      if w_i<800:
        continue
      started=True
      best_se=None
      for h in range(len(times)):
        p_v,s_v=row_i[h]
        pn,sn=row_n[h]
        if min(p_v,s_v,pn,sn)<=Q(1,2):
          continue
        r2_i,t2_i=across(p_v,s_v,Q(4,3),True)
        r2_n,t2_n=across(pn,sn,Q(4,3),True)
        if min(r2_i,t2_i,r2_n,t2_n)<=Q(1,4):
          continue
        a2_i,b2_i=(inv_bound(r2_i),inv_bound(t2_i))
        a2_n,b2_n=(inv_bound(r2_n),inv_bound(t2_n))
        ds_i=q_up(b2_i*b2_i/3)
        ds_n=q_up(b2_n*b2_n/3)
        se=q_up(Q(1,2)*(rp(ds_i,Q(1,2),True)+ds_i+rp(ds_n,Q(1,2),True)+ds_n)+(a2_i*a2_i+a2_n*a2_n)/3)
        if best_se is None or se<best_se:
          best_se=se
      assert best_se is not None,f'No valid staircase step at w={w_i}'
      chosen.append((w_i,best_se))
    assert started and len(chosen)>0
    assert 0<U_tail<=Q(1,10**6)
    U_seq=[q_up(U_tail)]
    for _ in range(3):
      U_seq.append(q_up(rp(U_seq[-1],Q(107,100),True)))
    tail_sum=Q(0)
    for u_m in U_seq[:3]:
      tail_sum=q_up(tail_sum+rp(u_m/300,Q(1,2),True)+u_m/300+(1+c_inf*c_inf)*u_m*u_m/3)
    U3=U_seq[3]
    q3=q_up(rp(U3,Q(7,200),True))
    assert 0<q3<1
    tail_sum=q_up(tail_sum+rp(U3/300,Q(1,2),True)/(1-q3)+U3/300/(1-q3*q3)+(1+c_inf*c_inf)*U3*U3/3/(1-q_pow(q3,4,True)))
    cum={}
    run_s=tail_sum
    for w_i,se in reversed(chosen):
      run_s=q_up(run_s+se)
      cum[w_i]=run_s
    best_bf=None
    for w,cerr in cum.items():
      assert w%2==0
      L=2*w
      if L<1600 or L>3000:
        continue
      R=w
      eta_Z=tau_E(L)
      if eta_Z>=Q(1,100):
        continue
      z_L,y_L,u_L=eval_moments(records,q_cut,p_cut,[L])[L]
      assert z_L.l>0 and u_L.r>0
      y_over_z_ub=Q(y_L.r,z_L.l if y_L.r>=0 else z_L.r)
      mu_H_ub=q_up(y_over_z_ub+L*(t_max-K))
      v_ub=q_up(Q(u_L.r,z_L.l))
      assert mu_H_ub>0 and v_ub>0
      delta=lo
      u,row=max(((u,r)for u,r in grid_rows if 3*u<=2*L))
      j=Q(2*L,3*u)
      assert 1<=j<=Q(3,2)
      for(p,s),B in zip(row,times):
        if min(p,s)<=Q(1,2):
          continue
        r=across(p,s,j)[0]
        if r>Q(1,4):
          x=inv_bound(r)
          # The logarithm only proposes a local gap. eu verifies it.
          h=Q(int(10**8*math.log(float(3/x))/float(B)),10**8)
          if h>delta and x*eu(B*h)<3:
            delta=h
      q_lin=q_up(mu_H_ub/delta)
      if q_lin>=Q(1,2):
        continue
      disc_arg=1-4*v_ub/(delta*delta)
      if disc_arg<=0:
        continue
      q_quad=q_up(2*v_ub/(delta*delta)/(1+rp(disc_arg,Q(1,2),False)))
      q_ub=min(q_lin,q_quad)
      p0_lb=1-q_ub
      assert 0<q_ub<Q(1,2)and p0_lb>Q(1,2)
      gam_L=q_pow(gam,L,True)
      gam_Lm1=q_pow(gam,L-1,True)
      gam_Lm2=q_pow(gam,L-2,True)
      gam_2L=q_pow(gam,2*L,True)
      gam_2Lm2=q_pow(gam,2*L-2,True)
      rho_T_Lm1=q_pow(rho_T,L-1,True)
      rho_T_Lm3=q_pow(rho_T,L-3,True)
      sig_Lm2=q_pow(sig,L-2,True)
      sig_Lm3=q_pow(sig,L-3,True)
      g_over_1mg=gam/(1-gam)
      inv_1ms=1/(1-sig)
      inv_gmrt=1/(gam-rho_T)
      inv_1mrtg=1/(1-rho_T/gam)
      kap1_2=q_up(kap1*kap1)
      kap1_4=q_up(kap1_2*kap1_2)
      eps_mu=q_up((mu1_ub*eta_Z+3*kap1_2*(gam_L*rho_T_Lm1*inv_1ms+(L-1)*gam_Lm1+g_over_1mg*tau_E(L-2)))/(1-eta_Z))
      e_p0=q_up(9*kap1_4*L*g_over_1mg*g_over_1mg*tau_E(L-4))
      e_p2_m2=q_up(12*gam_2L/(1-gam*gam)+12*(L-1)*gam_L)
      e_p2_5a=q_up(9*kap1_4*gam*gam*sig_Lm3*((L-1)**2*inv_1ms+2*(L-1)*inv_1ms**2+2*inv_1ms**3))
      e_p2_5b=q_up(9*kap1_4*L*(2*gam*inv_1ms*gam_L*inv_gmrt+(gam_L*inv_gmrt)**2))
      e_p2_5c_m=q_up(12*kap1_4/(1-gam*gam)*(gam_2Lm2*inv_1mrtg**2+gam**4*sig_Lm2*(L*inv_1ms+inv_1ms**2)))
      e_p2_5c_w=q_up(24*kap1_4*L*gam_Lm2*inv_1mrtg**2)
      C_dbl=q_up(2+2*kap1_2*inv_gmrt)
      e_p2_5c_double=q_up(3*C_dbl*C_dbl*gam_L*(L+gam_L/(1-gam*gam)))
      assert e_p2_5c_double<=e_p2_5c_w
      e_p1_m=q_up(18*kap1_4*(g_over_1mg**2*rho_T_Lm3/(1-rho_T)+g_over_1mg*gam**3*sig_Lm3*(L*inv_1ms+inv_1ms**2)))
      e_p1_w=q_up(54*kap1_4*L*g_over_1mg*gam_Lm2*(inv_gmrt+2))
      E_sum=q_up(e_p0+e_p2_m2+e_p2_5a+e_p2_5b+e_p2_5c_m+e_p2_5c_w+e_p1_m+e_p1_w)
      dfin=q_up((E_sum+(V_inf_ub/4+L*mu1_ub*mu1_ub)*eta_Z)/(1-eta_Z)+L*(2*mu1_ub*eps_mu+eps_mu*eps_mu))
      denom_per=1-gam_L
      assert denom_per>0
      V_L_ub=q_up((V_inf_ub+4*dfin)/(denom_per*denom_per))
      gam_R_up=q_pow(gam,R,True)
      gam_R_dn=q_pow(gam,R,False)
      gam_2R_dn=q_pow(gam,2*R,False)
      assert mu1_l>eps_mu
      mu_R_lb=q_dn(6+2*(mu1_l-eps_mu))
      sig_R_ub=rp(V_L_ub/L,Q(1,2))
      M_op=q_up(8*(1+gam*gam)*(1-gam_R_dn)*(1-gam_R_dn)/(1-gam*gam)+4*(1-gam_2R_dn))
      fac_lb=q_dn(rp(p0_lb,Q(1,2),False)-sig_R_ub/mu_R_lb*rp(q_ub,Q(1,2),True))
      if fac_lb<=0:
        continue
      Phi_L_lb=q_dn((1-gam_R_up)**2*mu_R_lb*fac_lb**2)
      Phi_inf_lb=q_dn(Phi_L_lb-M_op*cerr)
      if Phi_inf_lb<=6:
        continue
      # Two double roots. Check the quartic identity at five rational points.
      D_inf_lb=6
      for r in[Q(k,1000)for k in range(65,81,2)]:
        t=Q(161,100)
        a=1-gam
        k=a/gam
        P=lambda y:2*a*(1-y/r)**2*(1-y/t)**2
        b=P(-k)/(k*(2+k))
        d=2*a/(gam*(r*t)**2)
        f=P(2)/(2*(a+2*gam))
        e=1-b-d+f-P(1)
        assert b>0 and d>0 and(f>=0)and(e+d<0)
        for y in(-1,0,1,2,3):
          z=a+gam*y
          assert(2-y)*(z-b*y-(d*y+e)*y*z)+f*y*z==P(y)
        D_inf_lb=max(D_inf_lb,q_dn(6+b*(Phi_inf_lb-6)/gam+2*(d+e)*t_max-8*d-6*f))
      bf_ub=q_up(4*t_max/D_inf_lb)
      if best_bf is None or bf_ub<best_bf:
        best_bf=bf_ub
        info=L,float(delta),float(p0_lb),float(M_op*cerr),float(Phi_inf_lb),float(D_inf_lb),float(bf_ub)
    assert best_bf is not None
    print(br_idx+1,*info,file=sys.stderr,flush=True)
    branch_his.append(best_bf)
  worst_hi=max(branch_his)
  hi=Q(-(-10**6*worst_hi//1),10**6)
  assert hi>=worst_hi and lo<hi
  return hi
if __name__=='__main__':
  cert,b_hi=energies()
  print("purity",file=sys.stderr,flush=True)
  lo,branches=tail(570,*cap_check(*heat()))
  gc.collect()
  hi=upper(lo,branches,cert,b_hi)
  assert lo<hi
  print(json.dumps({'interval':[str(lo),str(hi)]}))
