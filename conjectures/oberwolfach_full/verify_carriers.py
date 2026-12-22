"""Check placement conditions for gaps which carry an extra short table."""
from itertools import combinations_with_replacement
from paired import key, pairs, expensive, double
from carriers import paths, index, offer, special, split_caps
from verify import cap_paths, inventory, piece, read


def check_pieces(a,g,pieces):
    for p in pieces:
        assert len(p) in (4,5)
        piece(a,(g-1)//2,*p)
    assert len(index(pieces))==len(pieces)


def verify():
    families = read('carriers')
    assert [g for g,*_ in families]==list(range(1,17))
    assert [g for g,*_ in read('split')]==list(range(1,17))
    raw = read('pairs')
    assert [g for g,*_ in raw]==list(range(1,17))
    count = paired = 0
    for (g,B,L),a in zip(families,read('patterns')):
        assert a['order']==g and B>=16
        x,y,cap = split_caps()[g]
        z = dict(a,**cap)
        inventory(z,g,split=True)
        for half in (0,1):
            row = half if g%4==1 else None
            assert cap_paths(z,half==1 and g%8==5,True,row)==[x,y]
        assert x<=B and y+B<=47
        check_pieces(a,g,L)
        count += len(L)
        pieces = index(L)
        for d in [0,*range(3,32)]:
            if d:
                assert 16*pieces[-1,d][0]<=48
            for i in range(16):
                x,blocks = offer(pieces,d,i)
                last = blocks[-1]
                assert x%16==i and last[1]>0 and paths(last)-last[1]<=B
                assert x+B<=15+(45 if d else 32)
        Q = pairs()[g]
        assert len(Q)==len(raw[g-1][1])
        for p in Q.values():
            assert len(p)==6 and key(p) in Q
            assert p[1] or p[0]<=5
            piece(a,(g-1)//2,*p)
            paired += 1
        expensive_sizes = [d for d in range(3,32) if expensive(pieces,d)]
        for d,e in combinations_with_replacement(expensive_sizes,2):
            for i in range(16):
                x,blocks = double(pieces,Q,d,e,i)
                last = blocks[-1]
                assert x%16==i and last[1]>0 and paths(last)-last[1]<=B
                assert x+B<=89-d+15
        C = g+16*(a['lo']+a['hi'])
        for length in range(49,65):
            assert any(C+x+B-(B+x+C-length)%16<=length
                       for x in (pieces[i,0][1] for i in range(16)))

    a = special()
    assert a['order']==16 and a['lo']+a['hi']==1
    inventory(a,16)
    check_pieces(a,16,a['pieces'])
    assert any(p[:2]==[1,0] and len(p)==4 for p in a['pieces'])
    assert any(p[0]==1 and p[1] and len(p)==4 for p in a['pieces'])
    assert sorted(len(p[4]) for p in a['pieces'] if len(p)==5)==list(range(3,32))
    assert all((p[0]==1 and len(p)==4) or (p[0]<=3 and not p[1] and len(p)==5)
               for p in a['pieces'])
    print('Checked',paired,'two-cycle pieces,',count,'carrier pieces and',len(a['pieces']),'boundary pieces.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    verify()
