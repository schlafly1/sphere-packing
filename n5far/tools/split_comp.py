import re
files=['Iv','Trig','Cell','Ball','Tree','Main']
IVOPS={'add','neg','sub','mul','sq','smul','divInt','meet','widen','pt','one','ofRat'}
MOVE=['S','cdiv','Iv']+sorted(IVOPS)+['P2K','dbl','iter','seed','sincosPt','sincosIv','piIv',
 's3L','h3I','halfI','twoPi3','V3I','crossI','dotI','W','dotW','FrameI','frameI','applyF','pvI','cellV','cellN','posN',
 'binIv','dom0','refineB','midr','iabs','kapI','ballD','wn2','okV','cellOKc',
 'getAt','setAt','Box','getB','setHi','setLo','cellOK','T0N','Dom',"getD'",'Step','allPairs','runStep','runSteps',
 'Tree','dom0s','chkWith','cenI','centreI','colJ','inCollar','killOK','L2r','Lr','rootBox','chk']
MOVE=set(MOVE)
hdr=re.compile(r"^(def|abbrev|structure|inductive) ([^\s:({\[]+)")
moved={}
for f in files:
    L=open(f'N5Far/{f}.lean').read().split('\n')
    keep=[]; i=0
    while i<len(L):
        m=hdr.match(L[i])
        if m and m.group(2) in MOVE:
            # attach preceding docstring
            j=len(keep)
            if keep and keep[-1].rstrip().endswith('-/'):
                k=len(keep)-1
                while not keep[k].lstrip().startswith('/--'): k-=1
                j=k
            doc=keep[j:]; keep=keep[:j]
            blk=[L[i]]; i+=1
            while i<len(L) and (L[i]=='' and False or (L[i][:1] in (' ','\t') or L[i].startswith('deriving'))):
                blk.append(L[i]); i+=1
            moved.setdefault(f,[]).append((m.group(2),doc+blk))
            continue
        keep.append(L[i]); i+=1
    open(f'N5Far/{f}.lean','w').write('\n'.join(keep))
out=['/-!','# Computational core of the far-search checker (no Mathlib)','',
 'Every definition the checker evaluates lives here, importing only Lean core, so the very same constants are',
 '(a) reasoned about in the proof modules (which import this file) and (b) compiled into the `n5check`',
 'executable. Proofs are in `Iv`, `Trig`, `Cell`, `Ball`, `Tree`, `Main`.','-/','namespace N5Far','']
for f in files:
    for name,blk in moved.get(f,[]):
        if name in IVOPS: out+=['namespace Iv']+blk+['end Iv','']
        else: out+=blk+['']
out+=['end N5Far','']
open('N5Far/Comp.lean','w').write('\n'.join(out))
print({f:[n for n,_ in v] for f,v in moved.items()})
