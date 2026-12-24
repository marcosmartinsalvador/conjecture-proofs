"""A rough count of what was known before: the pairs (a, b), a tables of 3 and b tables of 4,
with 101 <= n = 3a+4b <= 200, that an earlier explicit result covers, as we read these results.
A misreading would change the count, not the theorem.

  one size       a = 0 or b = 0 (Alspach, Schellenberg, Stinson, Wagner 1989; Hoffman, Schellenberg 1991)
  few fours      1 <= b <= 3 (Cao, Mi 2011, abstract)
  few threes     a = 1 (as cited by Shanmuga Vadivu and Muthusamy), a = 2, 3 (Li, Cao 2014, abstract)
  frames         Theorems 6.5 to 6.7 of Shanmuga Vadivu, Muthusamy, AKCE Int. J. Graphs Comb. 16 (2019) 83-95
  special n      n = 2p, p a prime that is 5 mod 8 (Alspach, Bryant, Horsley, Maenhaut, Scharaschkin 2016)
The proofs for all large n give no bound and cover nothing here."""
from collections import Counter

def prime(p): return p > 1 and all(p % d for d in range(2, int(p**.5)+1))

frames = {(2, r) for r in range(1, 100)}
for s in range(60):
    for t in range(1, 60):
        frames |= {(8*s+3, 6*t+4), (8*s+7, 6*t+1), (8*s+2, 6*t+5), (8*s+6, 6*t+2)}
        frames |= {(8*s+3, 6*t), (8*s+7, 6*t+3), (8*s+2, 6*t+1), (8*s+6, 6*t+4)}

count, total, left = Counter(), 0, 0
for n in range(101, 201):
    for a in range(n//3+1):
        if (n-3*a) % 4: continue
        b = (n-3*a)//4
        why = [w for w, x in [("one size", a == 0 or b == 0), ("few fours", 1 <= b <= 3),
                              ("few threes", 1 <= a <= 3), ("frames", (a, b) in frames),
                              ("special n", n % 2 == 0 and prime(n//2) and n//2 % 8 == 5)] if x]
        total += 1; left += not why
        count.update(why)
print(total, "pairs;", dict(count), "; covered by none:", left, f"({100*left/total:.0f} per cent)")
