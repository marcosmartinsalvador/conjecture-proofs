"""Fit consecutive groups of table sizes with one turn or two reversed turns."""
from functools import lru_cache
import json
from math import inf

from carriers import HERE, paths


class Window:
    def __init__(self,row):
        self.lower,self.depth,self.B,self.a,self.b,self.layout = row
        self.isolated = self.layout.get('extra',[])
        self.unit,*turns = self.layout['pieces']
        self.turns = {}
        for p in turns:
            k = tuple(sorted(map(len,p[4:])))
            self.turns.setdefault((p[1]%16,k),[]).append(p)

    @lru_cache(maxsize=16384)
    def turn(self,need,extra=()):
        """Fill exactly need edges with passes and an incoming path."""
        if need<1:
            return inf,()
        options = self.turns.get((need%16,extra),())
        p = min((p for p in options if p[1]<=need),
                key=lambda p:paths(p)-p[1],default=None)
        if p is None:
            return inf,()
        return paths(p)-p[1],(((need-p[1])//16,p),)

    @lru_cache(maxsize=32768)
    def group(self,y,sizes):
        """Close one gap and isolate the other sizes, or close two in reverse."""
        best = inf,()
        for i,v in enumerate(sizes):
            offer = self.turn(v-y,sizes[:i]+sizes[i+1:])
            if offer[0]<best[0]:
                best = offer
        if len(sizes)==2:
            z,first = self.turn(sizes[1]-y)
            t,second = self.turn(sizes[0]-z)
            if t<best[0]:
                best = t,first+second
        return best

    def advance(self,ys,recent,v):
        """ys[i] is the outgoing length i positions before the present cut."""
        suffix = recent+(v,)
        choices = (self.group(y,suffix[-i-1:])+(i+1,) for i,y in enumerate(ys))
        z,script,used = min(choices,key=lambda p:p[0])
        return (z,)+ys[:self.depth-1],suffix[1-self.depth:],script,used

    def finish(self,ys,recent,v):
        """Optionally exchange the last two gaps."""
        if ys[0]+self.b<=v:
            return (),0,(v-ys[0]-self.b)//16
        if len(ys)>1:
            z,script = self.turn(v-ys[1])
            if z+self.b<=recent[-1]:
                return script,1,(recent[-1]-z-self.b)//16

    def plan(self,sizes):
        ys,recent = (self.a,),()
        back = []
        for v in sizes[:-1]:
            ys,recent,script,used = self.advance(ys,recent,v)
            back.append((script,used))
        end = self.finish(ys,recent,sizes[-1])
        if end is None:
            return
        script,skip,tail = end
        groups = [script]
        j = len(back)-skip
        while j:
            script,used = back[j-1]
            assert script
            groups.append(script)
            j -= used
        result = []
        for group in reversed(groups):
            for passes,piece in group:
                result.extend([self.unit]*passes)
                result.append(piece)
        layout = self.layout
        if self.isolated:
            c = self.isolated
            layout = dict(layout,edges=layout['edges']+list(zip(c,c[1:]+c[:1])))
        return layout,result+[self.unit]*tail


@lru_cache(None)
def windows():
    with (HERE/'windows.jsonl').open() as f:
        return {(row[-1]['order'],row[0]):Window(row) for row in map(json.loads,f)}


@lru_cache(None)
def leftovers():
    with (HERE/'leftovers.jsonl').open() as f:
        return {tuple(sizes):edges for sizes,edges in map(json.loads,f)}


def pack_window(g,sizes):
    if len(sizes)<2 or not 23<=sizes[0]<32:
        return
    if g in (7,8) and sizes[0]>23:
        return windows()[g,24].plan(sizes)
    w = windows()[g,23]
    return w.plan(sizes[1:] if w.isolated else sizes)
