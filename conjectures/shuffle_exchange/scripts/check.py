"""Tests the orders by computer, independently of the Lean proof. Needs python-sat (pip install python-sat).
Takes about a minute."""
import time
from orders import order_two, order_k
import windows, switches

def show(what, result, t0):
    print(f'{what}: {"reached" if result else "NOT reached"} ({time.time() - t0:.1f} s)', flush=True)

p = order_two(5)
print('order of 32 packets:', *p)
for T in (9, 10):
    t0 = time.time(); show(f'32 packets, {T} rounds, column form', windows.routable(2, 5, p, T - 5), t0)
    t0 = time.time(); show(f'32 packets, {T} rounds, switch by switch', switches.routable(5, p, T), t0)
t0 = time.time(); show('32 packets without the exchange of 1 and 3, 9 rounds', windows.routable(2, 5, order_two(5, False), 4), t0)
for k in (3, 4):
    t0 = time.time(); show(f'{k}-way switches, {k ** 3} packets, 5 rounds', windows.routable(k, 3, order_k(k, 3), 2), t0)
    t0 = time.time(); show(f'{k}-way switches, {k ** 3} packets, 5 rounds, without the exchange', windows.routable(k, 3, order_k(k, 3, False), 2), t0)
