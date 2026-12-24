"""Every numerical inequality used in PROOF.md, checked with exact fractions.
Roots are replaced by rational bounds on the safe side. usage: python3 -I scalar_bounds.py"""
from fractions import Fraction as F
from math import isqrt
assert __debug__
D=10**30
def down(x,n):                       # largest multiple of 1/D whose n-th power is <= x
    x=F(x);lo,hi=0,D*(1+int(x)+1)
    while hi-lo>1:
        m=(lo+hi)//2
        if F(m,D)**n<=x:lo=m
        else:hi=m
    return F(lo,D)
def up(x,n):return down(x,n)+F(1,D)
d=lambda s:F(s)
n=0
def check(name,ok,left=None,right=None):
    global n;n+=1
    assert ok,name
    print('%2d ok  %-58s %s'%(n,name,'' if left is None else '%.6g against %.6g'%(left,right)))
def less(name,l,r):check(name,l<r,l,r)
M=2**33;T=F(1,M);J=45000;Js=J-19;B=T*J**3;E=F(1,D)
b=lambda j:B/F(j)**3
# section 2: rows
check('48(j+12)^2+1024 = (j+20)^3-(j+4)^3',all((j+20)**3-(j+4)**3==48*(j+12)**2+1024 for j in range(5)))
less('B < 48*21*J (labels in a window)',B,48*21*J)
less('60/J* < 0.00135',F(60,Js),d('0.00135'))
less('(60/J)(1+20/J*)^4 < 0.00134',F(60,J)*(1+F(20,Js))**4,d('0.00134'))
less('60(J/J*)^4 < 60.11',60*F(J,Js)**4,d('60.11'))
less('(1+16/J)^3 < 60.4/60.11',(1+F(16,J))**3,F(6040,6011))
# section 4: stages
less('0.02 J* > 40',F(40),d('0.02')*Js)
less('1.02+1/J* < 1.0201',d('1.02')+F(1,Js),d('1.0201'))
less('0.88*1.0201^6 < 1',d('0.88')*d('1.0201')**6,F(1))
less('60.11/J < 0.88',d('60.11')/J,d('0.88'))
# section 5: groups
less('labels per bin > 570000',F(570000),3*F(M,J)-2)
less('0.98a+8 <= a for a >= 1024',F(8),d('0.02')*1024)
# section 6: principal gaps
less('48(J+1) > B',B,F(48*(J+1)))
less('(1-19/J)^-3 (1+16/J)^6 < 1.004',(1+F(16,J))**6/(1-F(19,J))**3,d('1.004'))
less('(1-19/J)^-3 < 1.002',1/(1-F(19,J))**3,d('1.002'))
less('60/(1-19/J)^4 < 60.11',60/(1-F(19,J))**4,d('60.11'))
less('Delta/(xL) < 1.0007',((1+F(16,J))**3-1)*J*(1+F(15,J))/48,d('1.0007'))
less('x/z > 0.9989',d('0.9989'),1/(1+F(16,J))**3)
less('(1+1/J)^4 < 1.0001',(1+F(1,J))**4,d('1.0001'))
less('main term < 0.803',d('1.004')*d('1.0007')/64*(d('60.11')*d('1.0001')-9*d('0.9989')),d('0.803'))
less('(J^4/9)^(1/3) < 770000',F(J)**4/9,F(770000)**3)
less('count term < 0.0027',d('1.002')*T*J/(32*(1-F(1,J))**2)*F(770015,48),d('0.0027'))
less('1.0201^3 (1-19/J)^-3 < 1.065',d('1.0201')**3/(1-F(19,J))**3,d('1.065'))
geo3=1/(1-1/d('1.02')**3);geo2=1/(1-1/d('1.02')**2)
less('rounding term < 0.0322',58*d('1.002')*16*d('1.065')*T*geo3*F(770015,48),d('0.0322'))
less('0.803+0.0027+0.0322 < 0.84',d('0.803')+d('0.0027')+d('0.0322'),d('0.84'))
# section 7: end pieces
A,C,a,eta=d('2.55'),d('1.90'),d('0.12'),d('0.00135')
less('2*1.0007/0.76 < 2.64',2*d('1.0007')/d('0.76'),d('2.64'))
less('1/4+1/2.55 > 1/1.56',1/d('1.56'),F(1,4)+1/d('2.55'))
check('1/n^2 >= 1/((n-0.45)(n+0.55)) for n >= 3: 0.1*3 > 0.2475',d('0.1')*3>d('0.45')*d('0.55'))
less('0.56*0.88^2/0.76 < 0.58',d('0.56')*d('0.88')**2/d('0.76'),d('0.58'))
marg=(A+d('0.58')*C)/20+2*(A+C)*eta
less('margin at s/W = 0',marg,A-d('2.64')*d('0.88'))
less('margin at s/W = 1',marg,d('0.42')*C-d('2.64')**2*d('0.76')/(4*A)-A*a**2/d('0.76'))
less('first batch error < 0.0147',8*16*20*T/48*F(J**3,Js**2)*(1+F(15,J))/down(a,3)*geo2,d('0.0147'))
less('second batch error < 0.0025',8*(A+C)*B/(2*F(Js-1)**2)*geo2,d('0.0025'))
less('0.0147+0.0025 <= 0.0172',d('0.0147')+d('0.0025'),d('0.0172')+E)
# section 8: the reservoir
s2d,s2u=down(2,2),up(2,2)
Ud,Uu=d('0.8')*down(3*T/J,2),d('0.8')*up(3*T/J,2);rT=up(T,2);rTd=down(T,2)
less('v0 >= 0.98 U0',d('0.98'),(d('0.4')*rTd/Uu)/(d('0.4')*rTd/Uu+1))
less('b_{J*} < 0.98 U0',b(Js),d('0.98')*Ud)
less('area left at a bisection: (J/J*)^3/(1-b) < 1.003',F(J,Js)**3/(1-b(Js)),d('1.003'))
strips=(d('0.55')+d('1.003')/(2*(s2d-1)))*T/(d('0.98')*Ud)
less('all strip heights < 0.00297',strips,d('0.00297'))
last=Uu*(s2u*Js+2)
less('all last-strip widths < 0.00449',last,d('0.00449'))
less('long sides < 0.0075',d('0.00297')+d('0.00449')+2*rT,d('0.0075'))
less('short sides < 0.003',d('0.00297')+2*rT,d('0.003'))
h=d('0.00134')*(3+T)
less('heights of new rows < 0.00403',h,d('0.00403'))
less('(60/J)(1+1/J) < 0.00135',F(60,J)*(1+F(1,J)),d('0.00135'))
less('extra widths < 0.00046',d('0.00135')*up(d('0.00134'),3)*(F(9,4)+T),d('0.00046'))
less('0.00403+0.00046 < 0.0045',d('0.00403')+d('0.00046'),d('0.0045'))
less('0.00403 < 0.0041',d('0.00403'),d('0.0041'))
check('R: 0.011+0.0075+0.0045 = 0.023',d('0.011')+d('0.0075')+d('0.0045')==d('0.023'))
check('S: 0.006+0.003+0.0041 = 0.0131',d('0.006')+d('0.003')+d('0.0041')==d('0.0131'))
less('total load < 0.98',d('0.87')+A*d('0.023')+C*d('0.0131')+d('0.0172'),d('0.98'))
less('free area: 0.98(1+48/J) < 0.982',d('0.98')*(1+F(48,J)),d('0.982'))
less('area of the labels left > 0.998 b_j',d('0.998'),F(Js,Js+20)**3/(1+T))
print('all',n,'inequalities hold')
