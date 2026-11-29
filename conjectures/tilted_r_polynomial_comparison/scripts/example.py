# The one pair checked by He and Yu (arXiv:2610.14991v1, Example 4.16; the pair of Gao-Gao-Gao's Example 6.4):
# S_6, u = 512346, v = 246513.  They report l(u,v) = 8, wt(u,v) = [1,0,-1,0,0,0] (that is alpha_1^vee + alpha_2^vee) and
#   R = (q-1)^8 + 2(q-1)^6 q + (q-1)^4 q^2 = 1 - 6q + 17q^2 - 30q^3 + 36q^4 - 30q^5 + 17q^6 - 6q^7 + q^8.
# usage: python3 example.py     (loads tilt.py from the same directory)
import sys, os, importlib.util
sys.argv = [sys.argv[0], '6']
spec = importlib.util.spec_from_file_location('tilt', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'tilt.py'))
T = importlib.util.module_from_spec(spec); spec.loader.exec_module(T)
u = (5, 1, 2, 3, 4, 6); v = (2, 4, 6, 5, 1, 3)
dist, wt = T.qbg_from(u)
lex = [(i, j) for i in range(6) for j in range(i + 1, 6)]
H = T.hy_all(u, lex, dist, wt)[v]
G = {a: T.Rggg(u, v, a) for a in sorted({T.find_a(u, v, min), T.find_a(u, v, max)})}
expected = (1, -6, 17, -30, 36, -30, 17, -6, 1)
print('l(u,v) =', dist[v], ' wt(u,v) in simple coroots =', wt[v])
print('path formula (lexicographic reflection order):', H)
for a, p in G.items(): print('recurrences with a = %s: %s' % (a, p))
print('expected                                     :', expected)
ok = H == expected and all(p == expected for p in G.values()) and dist[v] == 8 and wt[v] == (1, 1, 0, 0, 0)
print('OK' if ok else 'FAILED'); sys.exit(0 if ok else 1)
