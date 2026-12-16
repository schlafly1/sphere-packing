"""Generate Lean linear_combination coefficients for matrix identities modulo relations
(used to write N6/Exist/Rot.lean). Prints one tactic per entry, row-major."""
import sympy as sp
u0,u1,c,s,r3=sp.symbols('u0 u1 c s r3')
hu=u0**2+u1**2-1; h3=r3**2-3
def C2(a,b):
  u=[a,b,0]; return sp.Matrix(3,3,lambda i,j:2*u[i]*u[j]-(1 if i==j else 0))
def Rz(cc,ss): return sp.Matrix([[cc,-ss,0],[ss,cc,0],[0,0,1]])
def lean(e):
  return str(sp.expand(e)).replace('**','^')
def certs(L,R,rels,names):
  out=[]
  for i in range(3):
    for j in range(3):
      P=sp.expand(L[i,j]-R[i,j])
      if P==0: out.append("ring"); continue
      Q,rem=sp.reduced(P,rels,u0,u1,c,s,r3)
      assert sp.expand(rem)==0,(i,j,rem)
      out.append("linear_combination "+" + ".join(f"({lean(q)}) * {n}" for q,n in zip(Q,names)))
  return out
C=C2(u0,u1)
for name,(L,R,rels,names) in {
  "CtC":(C.T*C, sp.eye(3), [hu], ["hu"]),
  "CRC":(C*Rz(c,s)*C, Rz(c,-s), [hu], ["hu"]),
  "H":(Rz(sp.Rational(-1,2), r3/2)*C, C2(u0/2-r3/2*u1, r3/2*u0+u1/2), [hu,h3], ["hu","h3"]),
}.items():
  print(name)
  for t in certs(L,R,rels,names): print("  ", t)
w0=u0/2-r3/2*u1; w1=r3/2*u0+u1/2
print("w", sp.reduced(sp.expand(w0**2+w1**2-1),[hu,h3],u0,u1,r3))
print("det", sp.reduced(sp.expand(C.det()-1),[hu],u0,u1))
