# fin.py names : White's test on finished .fl files
import sys,os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from units import *
from white import Fl,legs
for n in sys.argv[1:]:
    G=Fl(OUT+n+'.fl')
    for W in G.ways:
        sk=[]
        try:l,done=legs(G,W,sk);print(n,W['lab'][0],W['lab'][-1],'steps',len(W['st']),'legs',len(l),'fails at',sk)
        except Exception as e:print(n,W['lab'][0],W['lab'][-1],'ERR',repr(e)[:200])
