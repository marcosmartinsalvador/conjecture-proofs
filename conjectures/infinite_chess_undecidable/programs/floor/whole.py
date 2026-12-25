# whole.py : the last file, Proof.lean, from the files of the floors (export.py).  python3 whole.py [folder]  writes Proof.lean there; floors without files are named and get a hole, so that the rest can be tested (the word for a hole is refused by the checker)
import re,sys,os
HERE=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..');DIR=sys.argv[1] if len(sys.argv)>1 else HERE
UNITS=['mid','T_ym','T_xp','T_yz','T_loopS','T_loopE','T_last','F_xm','F_yp','F_xz','F_mate','F_loopS','F_loopE','F_blockS','F_blockE','F_last'] # the order of allUnits
X=lambda n:n.replace('_','');B=lambda b:'true' if b else 'false'
uk=lambda n:'.mid' if n=='mid' else '.slab %s .%s'%(B(n[0]=='T'),n[2:])
def lohi(n):
    if n=='mid':return 'false','true'
    if n[0]=='T':return 'true',None if n=='T_last' else 'true'
    return None if n=='F_last' else 'false','false'
def edges(n): # UK.edges, as text
    if n=='mid':return ['(.meet, none, .at true 0 .s)','(.meet, none, .at false 0 .s)','(.at true 0 .r, none, .meet)','(.at false 0 .r, none, .meet)']
    u,k=B(n[0]=='T'),n[2:];a=lambda d,p:'.at %s %d .%s'%(u,d,p);o=[]
    if k in ('xm','yp','xz','xp','ym','yz'):o.append((a(0,'s'),'some .'+k,a(1,'s')))
    if k in ('loopS','loopE','blockS','blockE'):o.append((a(0,'s'),'none',a(1,'s')))
    o.append((a(1,'a'),'none',a(1,'s')) if k=='loopS' else (a(0,'s'),'none',a(0,'a')) if k=='loopE' else (a(1,'a'),'none',a(0,'a')))
    o.append((a(0,'s'),'none',a(1,'b')) if k=='blockS' else (a(0,'b'),'none',a(1,'s')) if k=='blockE' else (a(0,'b'),'none',a(1,'b')))
    o.append((a(0,'s'),'none',a(0,'r')) if k=='last' else (a(1,'r'),'none',a(0,'r')))
    return ['(%s, %s, %s)'%e for e in o]
def text(n): # all files of the floor
    return '\n'.join(open(os.path.join(HERE,f)).read() for f in sorted(os.listdir(HERE)) if re.fullmatch('F%s(T|V\\d*|W\\d+|P\\d+)?\\.lean'%X(n),f))
def floor(n,s):
    x=X(n);lo,hi=lohi(n);op=lambda a:'(some %s)'%a if a else 'none'
    L='(ab %s)'%op(lo) if lo else '[]';H='(be %s)'%op(hi) if hi else '[]'
    W={} # edge -> theorem
    for j,a,ef,b in re.findall(r'theorem way(\d+) : wayOk g E \d+ kit\.zr rows sights \(pos \((.*?)\)\) \[\n.*?\] (none|\(some \.\w+\)) \((.*?)\) = true := by',s,re.S):
        m=re.fullmatch(r'pos \((.*)\)',b);W['(%s, %s, %s)'%(a,ef.strip('()'),m[1] if m else b)]='way'+j
    o='theorem %s_good : B.UGood (%s) := by\n  refine Blue.ugood %s.kit (co := %s.core) (R := %s.rows) (S := %s.sights) (lo := %s) (hi := %s) rfl rfl rfl rfl rfl rfl\n'%(x,uk(n),x,x,x,x,L,H)
    o+='    (%s.E_ok.trans (by simp only [List.append_assoc, List.nil_append, List.append_nil] <;> rfl)) (by decide +kernel) %s.pic_ok %s.views_ok\n    %s.tab_ok %s.ins_ok (by decide +kernel) ⟨fun i v h => Tr.All.get %s.sights_ok h, ?_, ?_⟩\n'%((x,)*6)
    E=edges(n);o+='  · intro e he hd\n    have he : e ∈ ([%s] : List (Lab × Option Slab × Lab)) := he\n    simp only [List.mem_cons, List.not_mem_nil, or_false] at he\n    rcases he with %s\n'%(', '.join(E),' | '.join(['rfl']*len(E)))
    for e in E:o+='    · exact ⟨_, %s.%s⟩\n'%(x,W[e]) if e in W else '    · exact absurd hd (by decide)\n'
    if n!='F_mate':o+='  · intro up h\n    exact absurd h (by cases up <;> decide)\n'
    else:
        m=re.search(r'sights\.get (\d+) = some (u\d+) ∧.*?kmate .*? (\d+) (\d+) = true',s,re.S);w=next(v for e,v in W.items() if not re.search(r', \.at [^,]*\)$',e))
        o+='  · intro up h\n    cases up\n    · exact ⟨_, %s.km, %s, %s.%s, %s, %s, %s.%s, %s.mate_ok⟩\n    · exact absurd h (by decide)\n'%(x,m[1],x,m[2],m[3],m[4],x,w,x)
    return o+'\n'
if __name__=='__main__':
    T={n:text(n) for n in UNITS};have=[n for n in UNITS if T[n]];bad=[n for n in UNITS if n not in have];U0='mid' if 'mid' in have else have[0]
    if bad:print('missing:',' '.join(bad))
    o='import conjectures.infinite_chess_undecidable.Join\n'+''.join('import conjectures.infinite_chess_undecidable.F%s\n'%X(n) for n in have)
    o+='''
/-!
# No algorithm tells whether White can force mate on an endless board

The 16 floors of the tower are put together. Written by `code/floor/whole.py`.
-/

set_option linter.all false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace InfiniteChess.Tab

'''
    for nm,ty,f in (('kits','Kit','kit'),('cores','List ℕ','core'),('rowss','List (Bool × ℕ × ℕ)','rows')):
        o+='def %s : UK → %s\n'%(nm,ty)+''.join('  | %s => %s.%s\n'%(uk(n),X(n),f) for n in have)+('  | _ => %s.%s\n\n'%(X(U0),f))
    s=T['mid'];mid=re.search(r'def pos \(l : Lab\) : WP := Path\.pos ⟨gt, ⟨\((\d+, \d+)\)',s)[1] if s else '0, 0'
    o+='def B : Blue := ⟨C, ⟨gt, ⟨(%s), [], .home, .home⟩⟩, kits, cores, be, ab, rowss⟩\n\n'%mid
    H='sor'+'ry'
    for n in UNITS:o+=floor(n,T[n]) if n in have else 'theorem %s_good : B.UGood (%s) := %s\n\n'%(X(n),uk(n),H)
    if s:
        i=re.search(r'def e(\d+) : Ent := ⟨⟨\(%s\), \[\], \.home, \.home, \.meet⟩, (\d+)'%mid,s);st='⟨%s, mid.e%s, rfl, rfl⟩'%(i[1],i[1]);q='⟨%s, mid.v%s, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩'%(i[2],i[2])
    else:st=q=H
    o+='''theorem good : B.Good where
  ctx := C_ok
  st := by decide
  tm := by decide
  c := rfl
  be := by intro a; rcases a with _ | _ | _ <;> rfl
  ab := by intro a; rcases a with _ | _ | _ <;> rfl
  ends := by decide +kernel
  unit := by
    intro u hu
    have hu : u ∈ ([%s] : List UK) := hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with %s
%s  home := ⟨rfl, rfl⟩
  start := %s
  quiet := %s

end InfiniteChess.Tab

theorem result : Claim := InfiniteChess.Tab.good.claim
'''%(', '.join(uk(n) for n in UNITS),' | '.join(['rfl']*16),''.join('    · exact %s_good\n'%X(n) for n in UNITS),st,q)
    open(os.path.join(DIR,'Proof.lean'),'w').write(o);print('floors:',' '.join(have))
