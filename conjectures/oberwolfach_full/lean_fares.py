"""Generate lists of move indices, grouped by the table or pair closed."""
from lean_caps import groups
from lean_data import HERE, lean
from paired import double, expensive, pairs
from carriers import families, offer


def schedule(g):
    B,P = families()[g]
    Q = pairs()[g]
    indices = {str(p):i+1 for i,p in enumerate([*P.values(),*Q.values()])}
    E = [d for d in range(3,32) if expensive(P,d)]

    def idx(p):
        return indices[str(p)]

    def scripts(fn):
        return [[idx(p) for p in fn(i)[1]] for i in range(16)]

    def pair(d,e):
        if d not in E or e not in E:
            return 0,[]
        x,y = sorted([d,e])
        return idx(Q[-1,x,y]),scripts(lambda i:double(P,Q,x,y,i))

    U = scripts(lambda i:offer(P,0,i))
    S = [(0,[])]*3+[(idx(P[-1,d]),scripts(lambda i:offer(P,d,i))) for d in range(3,32)]
    T = [[pair(d,e) for e in range(32)] if d in E else [] for d in range(32)]
    return B,E,U,S,T


if __name__=='__main__':
    for name,group in groups():
        if group[0][1][0]!='A':
            continue
        with (HERE/('Rates'+name[4:]+'.lean')).open('w') as f:
            print('import conjectures.oberwolfach_full.Fares',file=f)
            print(f'import conjectures.oberwolfach_full.{name}',file=f)
            print('\nnamespace Ober.Data\nset_option maxHeartbeats 8000000\nset_option maxRecDepth 8192',file=f)
            for _,tag,z,*_ in group:
                B,E,U,S,T=schedule(z['order'])
                print(f'\ndef plain{tag} : List (List ℕ) := {lean(U)}',file=f)
                print(f'def one{tag} : List Script.Ticket := {lean(S)}',file=f)
                print(f'def two{tag} : List (List Script.Ticket) := {lean(T)}',file=f)
                print(f'theorem rates{tag} : Fares (menu moves{tag}) {B} {lean(E)} :=',file=f)
                print(f'  Script.check_sound (U:=plain{tag}) (S:=one{tag}) (T:=two{tag}) (by decide +kernel)',file=f)
            print('\nend Ober.Data',file=f)
