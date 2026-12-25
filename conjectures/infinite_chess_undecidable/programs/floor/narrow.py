# narrow.py in out : takes away the second corridor period (outer J strands) that std.py added, so that kit.py finds the cuts again
import sys
def main(a,b):
    T=open(a).read().split('\n');o=[];S=[];i=0
    while i<len(T):
        w=T[i].split()
        if w and w[0]=='S':
            x=T[i:i+2+int(w[1])];i+=len(x);S.append(((int(w[2]),int(w[3])),tuple(map(int,x[2].split()[:2])),x));o.append(len(S)-1);continue
        o.append(T[i]);i+=1
    J=[k for k,s in enumerate(S) if s[2][1].split()[0]=='J'];I=[k for k in range(len(S)) if k not in J]
    keep=[k for k in J if any(S[k][0]==S[z][1] or S[k][1]==S[z][0] for z in I)]
    open(b,'w').write('\n'.join('\n'.join(S[x][2]) if isinstance(x,int) else x for x in o if not isinstance(x,int) or x in I or x in keep))
if __name__=='__main__':main(sys.argv[1],sys.argv[2])
