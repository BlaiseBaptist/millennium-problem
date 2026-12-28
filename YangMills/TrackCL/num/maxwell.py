"""Track CL: the plateau value of Maxwell theory as a function of its coupling.

Box T x S^3 with T = 1, S = 2 (the shape 2L x (4L)^3). D = 2 log Z(T) - log Z(2T). The vacuum energy cancels.
Z = oscillators (two polarizations, momenta 2 pi n / S, n != 0) * electric flux sum^3 * magnetic flux sum^3.
A unit of electric flux has energy g^2/(2S), a unit of magnetic flux (2 pi)^2/(2 g^2 S).

Fixed before the run.
PASS ("the list of plateau values is not discrete"): D(g) is smooth, not constant, and grows without bound as g -> 0 and g -> oo.
FAIL: D(g) constant, or bounded.
Checks: duality g -> 2 pi / g to 1e-10; oscillator part 1.94 (NeutralReferee.md); field W 0.1661 (Threshold.md);
slope of D against log(1/g^2) equal to 3/2 at small g (Track OS).
"""
import math, itertools
R = 14
def phi_b(r): return -2*math.log1p(-r) + math.log1p(-r*r)     # one boson mode
def phi_f(r): return 2*math.log1p(r) - math.log1p(r*r)        # one fermion mode
osc = sum(2*phi_b(math.exp(-math.pi*math.sqrt(a*a+b*b+c*c)))
          for a, b, c in itertools.product(range(-R, R+1), repeat=3) if (a, b, c) != (0, 0, 0))
def lt(a):                                                    # log sum_n exp(-a n^2)
    if a < 1: return 0.5*math.log(math.pi/a) + lt(math.pi**2/a)
    return math.log1p(2*sum(math.exp(-a*n*n) for n in range(1, 40)))
def flux(a): return 2*lt(a) - lt(2*a)
def D(g2): return osc + 3*flux(g2/4) + 3*flux((2*math.pi)**2/(4*g2))
W = sum(phi_f(math.exp(-math.pi/2*math.sqrt((2*a+1)**2+(2*b+1)**2+(2*c+1)**2)))   # 2 t E with t = 1, box sides 2, 4, 4, 4
        for a, b, c in itertools.product(range(R), repeat=3))
print("oscillators %.4f   W %.4f" % (osc, W))
print("duality error %.1e" % max(abs(D(x) - D((2*math.pi)**2/x)) for x in (.1, .5, 1, 3, 5)))
for x in (1e-6, 1e-4, 1e-2, .1, .5, 1, 2, 3, 4, 5, 2*math.pi): print("g^2 = %-9.4g D = %.4f" % (x, D(x)))
print("slope %.4f" % ((D(1e-6)-D(1e-5))/math.log(10)))
m = min((D(math.exp(t/1000)), math.exp(t/1000)) for t in range(-5000, 3000))
print("minimum D = %.4f at g^2 = %.3f; self-dual value %.4f" % (m[0], m[1], D(2*math.pi)))
