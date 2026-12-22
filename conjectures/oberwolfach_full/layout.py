X=[(2,-2),(2,2),(6,-2),(6,2)]
Y=[(1,-1),(2,-1),(2,1),(3,1),(5,-1),(6,-1),(6,1),(7,1)]
P=X+Y
# list difference groups tag: rowtype, start coefficient, slope
R=[(0,0,4),(1,0,2),(1,4,-2),(2,0,1),(2,4,-3),(2,4,3),(2,0,-1)]
names='ABCDabcdefgh'
def tracks():
    for i,(u,x) in enumerate(P):
        for j,(v,y) in enumerate(P):
            if (i>=4 and j<4) or i==j: continue
            t=2 if i<4 and j>=4 else int(i>=4)
            for k,(b,d,w) in enumerate(R):
                if t==b and ((v-u-d)%8==0 and y-x==w or (v-u-d-w)%8==0 and y-x==-w):
                    yield i,j,k, int(y-x!=w),(v-u-d-w*int(y-x!=w))//8
if __name__=='__main__':
    for i,j,k,p,r in sorted(tracks(),key=lambda x:x[2]):print(names[i]+names[j],k,p,r)
