"""Generate Lean proof trees for affine cells of four-table lengths.

Run inside this directory, with Python 3.11 or later. This code only chooses
witnesses. All cell inclusions and strip programs are proved in Lean.
"""
import argparse
import re
from collections import Counter
from itertools import product
from pathlib import Path

from lean_rules import header, theorem, vector
from cover import SECTORS, combine, options
from four import allocate, permute, select
from lean_data import starter


def columns(vectors, point):
    pad = [(0,)*4] * (4-len(vectors))
    return vector(vector(row) for row in zip(*(tuple(v)+(0,)*(4-len(v)) for v in [*vectors,*pad,point])))


def code(name):
    return "import conjectures.oberwolfach_many." + name


def chunks(items, length):
    for i in range(0,len(items),length):
        yield i, items[i:i+length]


def join(names):
    if len(names) == 1:
        return names[0]
    j = len(names)//2
    return f"(Run.join {join(names[:j])} {join(names[j:])})"


class Encoder:
    def __init__(self, prefix):
        self.prefix = prefix
        self.seeds = {}
        self.stats = Counter()
        self.runs = []

    def sector(self, name, rays, strides, origin=(0,)*4):
        jumps = tuple(tuple(a*k for a in ray) for ray, k in zip(rays, strides))

        def visit(q, active, depth=0):
            x = tuple(a+b for a,b in zip(combine(rays,q),origin))
            assert depth < 32, (x, active)
            if x[0] < 3:
                i = next((i for i in active if rays[i][0]), None)
                if i is None:
                    self.stats['empty'] += 1
                    return '.empty'
            elif not active and sum(x) <= 45:
                self.stats['small'] += 1
                return '.small'
            else:
                valid = options(tuple(jumps[i] for i in active))
                ans = select(x, valid)
                if ans is not None:
                    rule, p, counts = ans
                    k = self.seeds.setdefault(rule, len(self.seeds))
                    changes = [allocate(rule.form,permute(j,p)) if i in active
                               else (0,)*4 for i,j in enumerate(jumps)]
                    self.stats['leaf'] += 1
                    return f'(.leaf {self.prefix}Seed{k} {columns(changes,counts)})'
                if not active:
                    self.stats['single'] += 1
                    t,u = starter(x)
                    return f'(.single {t} {u})'
                i = min(active, key=lambda j: q[j]*sum(rays[j]))
            lo = visit(q, tuple(j for j in active if j != i), depth+1)
            larger = list(q)
            larger[i] += strides[i]
            hi = visit(larger, active, depth+1)
            return f'(.cut {i} {lo} {hi})'

        active = tuple(range(len(strides)))
        trees = [visit(q[::-1],active) for q in product(*(range(k) for k in strides[::-1]))]
        step = vector((*strides,*(1 for _ in range(4-len(strides))),1))
        self.runs.append((name,columns(rays,origin),step,trees))

    def files(self):
        imports = []
        for i,batch in chunks(list(self.seeds), 240):
            fname = self.prefix+'Seeds'+str(i//240)
            imports.append(code(fname))
            items = [theorem(rule, self.prefix+'Seed'+str(j)) for j,rule in enumerate(batch,i)]
            yield fname, '\n'.join([header,*items,'end Ober\n'])
        prelude = [code('Sectors'),*imports,'','namespace Ober.Cone',
                   'set_option maxHeartbeats 0','set_option maxRecDepth 8192','']
        proofs = []
        for name,cone,step,trees in self.runs:
            proofs.append(f'def {name}Grid : Cone := {cone}\ndef {name}Steps : Form := {step}\n')
            names = []
            for i,batch in chunks(trees,32):
                lemma = f'{name}Run{i}'
                names.append(lemma)
                proofs.append(f'theorem {lemma} : Run {name}Grid {name}Steps {i} {i+len(batch)} := by')
                proofs.append('  apply certify_run [\n    ' + ',\n    '.join(batch) + ']')
                proofs.append('  decide +kernel\n')
            proofs.append(f'theorem {name}Covered : Covered {name}Grid := by')
            proofs.append(f'  exact reduce {join(names)} (by decide) (by decide) (by decide) (by decide)\n')
        yield self.prefix+'Cover', '\n'.join([*prelude,*proofs,'end Ober.Cone\n'])


def complete():
    enc = Encoder('All')
    for name,(rays,strides) in zip(('far','middle','near'),SECTORS):
        enc.sector(name, rays, strides)
    return enc


def full_files(enc):
    # Separate independent proof batches so kernel replay can release its caches.
    size = 400
    for i,batch in chunks(list(enc.seeds),size):
        fname = 'AllSeeds'+str(i//size)
        items = [theorem(rule, 'AllSeed'+str(j)) for j,rule in enumerate(batch,i)]
        yield fname, '\n'.join([header,*items,'end Ober\n'])

    prelude = ['','namespace Ober.Cone','set_option maxHeartbeats 0',
               'set_option maxRecDepth 8192','']
    imports = []
    summary = []
    for name,_,step,trees in enc.runs:
        results = []
        for j,block in chunks(trees,1024):
            fname = name.capitalize()+'Part'+str(j//1024)
            imports.append(code(fname))
            needed = {int(i)//size for t in block for i in re.findall(r'AllSeed(\d+)',t)}
            parts = [code('Sectors'), *(code('AllSeeds'+str(i)) for i in sorted(needed))]
            parts.extend(prelude)
            names = []
            for offset,batch in chunks(block,32):
                i = offset+j
                lemma = f'{name}Run{i}'
                names.append(lemma)
                parts.append(f'theorem {lemma} : Run {name} {step} {i} {i+len(batch)} := by')
                parts.append('  apply certify_run [\n    ' + ',\n    '.join(batch) + ']')
                parts.append('  decide +kernel\n')
            block_name = f'{name}Block{j}'
            results.append(block_name)
            parts.append(f'theorem {block_name} : Run {name} {step} {j} {j+len(block)} :=\n  {join(names)}\n')
            yield fname, '\n'.join([*parts,'end Ober.Cone\n'])
        summary.append(f'theorem {name}Covered : Covered {name} := by')
        summary.append(f'  exact reduce {join(results)} (by decide) (by decide) (by decide) (by decide)\n')
    summary.append('theorem allOrders : ∀ n, GoodOrder n :=\n  sufficient farCovered middleCovered nearCovered\n')
    yield 'AllCover', '\n'.join([*imports,*prelude,*summary,'end Ober.Cone\n'])


def special():
    enc = Encoder('Equal')
    enc.sector('threeLow', ((1,1,1,1),(0,0,0,1)), (8,16))
    enc.sector('twoPairs', ((1,1,1,1),(0,0,1,1)), (8,16))
    enc.sector('threeHigh', ((1,2,2,2),(0,1,1,1)), (16,16))
    enc.sector('highNear', ((1,1,1,1),(1,2,2,2)), (8,16))
    enc.sector('triangles', ((0,0,1,1),(0,0,0,1)), (16,16), (3,3,3,3))
    return enc


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    parser.add_argument('--full',action='store_true')
    parser.add_argument('--output',type=Path,default=Path('.'))
    args = parser.parse_args()
    enc = complete() if args.full else special()
    print(len(enc.seeds), 'rules', dict(enc.stats))
    for name, text in (full_files(enc) if args.full else enc.files()):
        path = args.output / (name+'.lean')
        if args.write:
            path.write_text(text)
        elif path.read_text() != text:
            raise ValueError(f'{path} differs')
        print(path)
