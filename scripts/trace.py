import sys,itertools as it,subprocess,gzip
from pathlib import Path
def masks(n,k):
 return [sum(1<<x for x in a) for a in it.combinations(range(n),k)]
def size(x):return bin(x).count('1')
def make(n,d,a,b,linear=False):
 V=[m for i in range(4) for m in masks(n,i)]
 X=masks(n,3)
 A=(1<<a)-1
 B=(1<<d)-(1<<(d-b))
 f=[[2*V.index(A)+1],[2*V.index(B)+1]]
 for i,v in enumerate(V):
  if size(v)==3:f.append([-2*i-1,-2*i-2])
  for j,w in enumerate(V[:i]):
   if size(v|w)<d or linear and size(v&w)>2-linear:
    for c in [1,2]:f.append([-2*i-c,-2*j-c])
 for l,x in enumerate(X):
  for c in [1,2]:
   g=(2*c-3)*(2*len(V)+1+l)
   row=[2*i+c for i,v in enumerate(V) if not x&v]
   f.append([g]+row)
   for i,j in it.combinations(row,2):f.append([g,-i,-j])
 # At least two occurrences in the second class. A repeated size-3 trace is impossible.
 if d>=3:
  row=[2*i+2 for i in range(len(V))]
  for i in row:f.append([j for j in row if j!=i])
  f.append(row)
 return 'p cnf %d %d\n'%(2*len(V)+len(X),len(f))+''.join(' '.join(map(str,s))+' 0\n' for s in f)
if __name__=='__main__':
 n,low,high,lin=map(int,sys.argv[1:])
 for d in range(low,high+1):
  for a in range(4):
   for b in range(a,4):
    if b>d or a+b<d or (a==b==d) or (lin and a+b-d>2-lin):continue
    name=f't{n}d{d}a{a}b{b}l{lin}'
    cnf=make(n,d,a,b,lin).encode()
    res=subprocess.run(['cadical','-q','--plain','-t','8'],input=cnf,stdout=subprocess.PIPE)
    print(name,res.returncode,flush=True)
    if res.returncode==20:Path('proofs/'+name+'.cnf.gz').write_bytes(gzip.compress(cnf,mtime=0))
    else:Path(name+'.out').write_bytes(res.stdout)
