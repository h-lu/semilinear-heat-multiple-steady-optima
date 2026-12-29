"""Exact, local calculations for the paper. No PDE claim depends on this file."""
from fractions import Fraction
import json
from pathlib import Path
import re

from sympy import (Integer, Matrix, Rational, Symbol, diag, diff, expand,
                   factor, simplify, symbols, zeros)


def same(expr, expected, where):
    residual = simplify(expand(expr - expected))
    if residual != 0:
        raise ArithmeticError(f"{where} has residual {residual}")


def boundary():
    # The formal derivation takes b_j to its next derivative. Rebuild the
    # series by multiplying polynomials in the spatial variable directly.
    b = symbols("b0:8")
    x = Symbol("x")

    def deriv(f):
        return sum(diff(f, b[j]) * b[j + 1] for j in range(7))

    y = b[0] * x
    for power in range(10):
        coefficient = expand(deriv(y) + y**3).coeff(x, power)
        y += coefficient * x**(power + 2) / ((power + 1) * (power + 2))
    for j in range(0, 12, 2):
        same(y.coeff(x, j), 0, "even term")
    a2, a3, a4, a5 = [y.coeff(x, j) for j in (5, 7, 9, 11)]
    same(20 * a2 - b[0]**3, deriv(b[1] / 6), "fifth moment")
    same(a3, b[3] / 5040 + 13 * b[0]**2 * b[1] / 840, "seventh moment")
    primitive = (a4 + b[0]**2 * b[2] / 1680 + b[0] * b[1]**2 / 280
                 + 27 * b[0]**5 / 1400)
    same(110 * a5 - b[1]**3 / 945, deriv(primitive), "eleventh moment")
    same(a5.subs({q: 0 for q in b[1:]}), 0, "static signal")
    # The mean of a trigonometric polynomial is the constant Laurent term.
    z = Symbol("z", nonzero=True)
    osc = (z + 1/z + z**2 + 1/z**2) / 2
    same(expand(osc**3).coeff(z, 0), Rational(3, 4), "periodic signal")
    t, bstar, u, uc, xi = symbols("t b u ubar xi")
    bvar = bstar + t*(z*u + uc/z)/2 + t**2*xi/4
    second = 2*diff(bvar**3, t, 2).subs(t, 0)
    same(expand(second).coeff(z, 0), 3*bstar**2*xi + 6*bstar*u*uc,
         "twice the mean second derivative")
    same(diff((t*osc)**3, t, 2).subs(t, 0), 0, "zero quadratic signal")
    return {"fifth": 20, "eleventh": 110*945, "cosine_cube_mean": "3/4",
            "identity": "110 A5 - b_1^3/945 is a total derivative"}


def boundary_terms():
    ly, lr, ry, rr, sy, sr, h, k = symbols("ly lr ry rr sy sr h k")
    pair = lr*ry - rr*ly
    # Start from the endpoint correction at the common state, dropping
    # the steady terms that cancel against the tails being removed.
    joined_state = ly + ry
    added = lr*(joined_state-ly) - rr*(joined_state-ry)
    removed = (lr+rr)*(ly-ry) - lr*ly + rr*ry
    same(added, pair, "join")
    same(removed, -pair, "separate")
    past = h**2*rr*ry/2
    first = ((h*rr+k*sr)*(h*ry+k*sy) - k**2*sr*sy)/2
    reflected = sr*ry - rr*sy
    same(first-past-h*k*rr*sy, h*k*reflected/2, "fast join")
    same(past-first+h*k*rr*sy, -h*k*reflected/2, "fast separation")
    # For lambda=1 and the indicated fractional cut, strict exponent margins
    # mean the discarded terms are smaller than the retained scales.
    theta = Fraction(1, 4)
    a = 1-theta
    c = 1+theta
    margins = [2*a-c, 3*a-2, 6*theta-c, Fraction(7, 4)*a-c,
               Fraction(3, 8)-theta]
    margins.extend([Fraction(3, 2)-c, Fraction(7, 4)+a-2])
    if a+c != 2 or min(margins) <= 0:
        raise ArithmeticError("cut exponents")
    # Distance d>0 from a ball of radius r; outside that ball, the
    # Hilbert gradient of the penalty has norm 8d^7 and prefactor <= 8d^6.
    d, radius = symbols("d radius", positive=True)
    same(diff(d**8, d), 8*d**7, "penalty gradient norm")
    same(8*d**6 - diff(d**8, d)/(d+radius), 8*d**6*radius/(d+radius),
         "penalty gradient multiplier margin")
    return {"ordinary_signs": [1, -1], "reflected_signs": ["1/2", "-1/2"],
            "penalty_power": 8, "penalty_residual_orders": ["3/2", "7/4"],
            "strict_exponent_margins": list(map(str, margins))}


def scalar_model():
    # Integrand ((y' + a y)^2 + (l^2-a^2)y^2)/2, final reward -b y(T).
    # d = exp(-l T). The minimizing equation is y''=l^2 y with y(0)=x
    # and y'(T)+a y(T)=b. Integrate by parts before taking coefficients.
    a, l, d, x, b, rho = symbols("a l d x b rho", real=True)
    r = b/(a+l)
    cplus = (b-(a-l)*x*d)/(a+l-(a-l)*d**2)
    cminus = x-d*cplus
    rstart = (a-l)*cminus + (a+l)*d*cplus
    yend = d*cminus+cplus
    same(cminus+d*cplus, x, "fixed boundary")
    same((a-l)*d*cminus+(a+l)*cplus, b, "free boundary")
    price = (-b*yend-x*rstart)/2
    same(diff(price, d).subs(d, 0), -2*l*x*r, "ordinary leading price")
    same(diff(price.subs(x, 0), d, 2).subs(d, 0)/2, l*r**2,
         "constant entry leading price")
    # A linear transfer giving cminus=rho*d*cplus models the earlier
    # part of a variable Hessian. The initial state variation is zero.
    cp = b/(a+l+(a-l)*rho*d**2)
    reflected_price = -b*cp*(1+rho*d**2)/2
    symplectic = (a-l)*rho*r*r-(a+l)*r*rho*r
    same(diff(reflected_price, d, 2).subs(d, 0)/2, symplectic/2,
         "general reflected value")
    same(symplectic.subs(rho, -1)/2, l*r**2, "fixed reflection")
    return {"ordinary": "-2 lambda x R", "constant": "lambda R^2",
            "transfer": "-lambda rho R^2"}


def chain(k):
    # Form the incidence matrix independently from the two neighbors
    # appearing in the energy jumps. End shifts are fixed to zero.
    a = symbols(f"a1:{k+1}", positive=True)
    m = symbols(f"m1:{k}", positive=True)
    d = [Integer(0), *symbols(f"d1:{k}"), Integer(0)]
    incidence = zeros(k, k-1)
    for i in range(k):
        if i:
            incidence[i, i-1] = -1
        if i < k-1:
            incidence[i, i] = 1
    lap = incidence.T * diag(*a) * incidence
    flux = [a[i]*(d[i+1]-d[i]) for i in range(k)]
    jumps = Matrix([flux[i]-flux[i+1] for i in range(k-1)])
    residual = lap*Matrix(d[1:-1])-jumps
    for i in range(k-1):
        same(residual[i], 0, "neighboring energy variations")
    # Taylor expansion of the leading interaction at the balanced times,
    # after division by its common marginal derivative in absolute value.
    z = Symbol("z")
    cost2 = sum((1-z*flux[i]+z**2*flux[i]**2/2)/a[i] for i in range(k))
    same(diff(cost2, z).subs(z, 0), 0, "equilibrium")
    same(diff(cost2, z, 2), (Matrix(d[1:-1]).T*lap*Matrix(d[1:-1]))[0],
         "time Hessian")
    # For k <= 5 also compare the determinant to a direct recursion.
    if k <= 5:
        last, current = Integer(1), a[0]+a[1]-z*m[0]
        for i in range(1, k-1):
            last, current = current, (a[i]+a[i+1]-z*m[i])*current-a[i]**2*last
        same((lap-z*diag(*m)).det(method="berkowitz"), current, "mass pencil")
        same(current.subs(z, 0), sum(factor(diag(*a).det()/aj) for aj in a),
             "Dirichlet determinant")
    return k


def energy_figure():
    """Read the actual TikZ control polygons as rational data."""
    tex = (Path(__file__).resolve().parents[1]/"sections/center.tex").read_text()
    curves = re.findall(r"\\draw\[(chosen|other)\] (.*?);", tex)
    if len(curves) != 6:
        raise ArithmeticError("Energy diagram path count")
    t = Symbol("t", real=True)
    bernstein = [(1-t)**3, 3*t*(1-t)**2, 3*t**2*(1-t), t**3]
    seen = set()
    for kind, path in curves:
        coords = re.findall(r"\(([^,]+),([^)]+)\)", path)
        points = [(Rational(a.strip("{}")), Rational(b.strip("{}"))) for a, b in coords]
        if len(points) != 4:
            raise ArithmeticError("Each arc needs four control points")
        x, y = [expand(sum(b*p[i] for b, p in zip(bernstein, points)))
                for i in (0, 1)]
        x0, x1 = x.subs(t, 0), x.subs(t, 1)
        lo, hi = sorted([x0, x1])
        middle = (x0+x1)/2
        sign = 1 if middle > -1 else -1
        same(x, x0+(x1-x0)*t, "abscissa")
        same(y**2, x**2*(x+1)**2, "zero energy")
        chosen_y = -sign*x*(x+1)
        same(y, chosen_y if kind == "chosen" else -chosen_y, "choice of arc")
        if (x1-x0)*y.subs(t, Rational(1, 2)) <= 0:
            raise ArithmeticError("Wrong direction on the energy level")
        seen.add((lo, hi, kind))
    intervals = [(Rational(-13, 10), -1), (-1, 0), (0, Rational(3, 10))]
    if seen != {(x, y, k) for x, y in intervals for k in ("chosen", "other")}:
        raise ArithmeticError("Wrong parameter range")
    return {"polynomial_identities_checked_on_arcs": len(curves),
            "source": "sections/center.tex", "sign_of_horizontal_motion": "sign(X_2)",
            "chosen_branch": "X_2 = -X_1 |X_1+1|"}


def norm_estimates():
    # L1 and L6 interpolate into L2 with weights 2/5 and 3/5.
    weight = Fraction(2, 5)
    high_input_order = 1 + Fraction(6, 2)
    response_order = weight * high_input_order + (1 - weight)
    if (weight + (1-weight)/6 != Fraction(1, 2)
            or high_input_order != 4 or response_order != Fraction(11, 5)):
        raise ArithmeticError("Interpolation and high-amplitude exponents")
    # For each steady pair the modified integrand has this same quadratic
    # part in u. A maximum over the pairs avoids choosing a differentiable
    # projection to the set of steady pairs.
    t, a, u, v, s = symbols("tau a u v s", real=True)
    def integrand(q):
        return q**2 / 2 - t*(q-a)**2
    same(integrand(u+s*v)-integrand(u), s*((1-2*t)*u+2*t*a)*v
         + s**2*(Rational(1, 2)-t)*v**2, "modified period integrand")
    return {"high_amplitude_L1_source_order": str(high_input_order),
            "high_amplitude_L2_response_order": str(response_order),
            "period_control_Hessian": "1 - 2 tau"}


def local_identities():
    l, a = symbols("lambda a", real=True)
    # dE=-omega(Z',.) and the two eigenmodes, with M=lambda^2-a^2.
    H = Matrix([[-a, 1], [l**2-a**2, a]])
    skew = Matrix([[0, -1], [1, 0]])
    B = -H.T * skew
    left, right = Matrix([1, a-l]), Matrix([1, a+l])
    if H.T*skew + skew*H != zeros(2) or B != B.T:
        raise ArithmeticError("Hamiltonian cancellation")
    same((left.T*B*left)[0], 0, "stable pair")
    same((right.T*B*right)[0], 0, "unstable pair")
    same((left.T*B*right)[0], l*(left.T*skew*right)[0], "energy sign")
    # The two mixed terms both contribute in the reflected variation.
    same(2*l*(left.T*B*right)[0], 2*l*l*(left.T*skew*right)[0],
         "reflected derivative")
    # At an eigenvector, the linear equation has the extra source
    # (delta v,0). Differentiate -omega(Z', J) with the product rule.
    yt, rt, wy, wr, delta, v = symbols("yt rt wy wr delta v", real=True)
    speed = Matrix([yt, rt])
    variation = Matrix([wy, wr])
    speedprime = H*speed
    varprime = H*variation+Matrix([delta*v, 0])
    firstderivative = -(speedprime.T*skew*variation + speed.T*skew*varprime)[0]
    same(firstderivative, -delta*rt*v, "eigenvector energy variation sign")
    # Critical tuning to leading order and the two steady curvatures.
    c3, c4, ep, q = symbols("c3 c4 eps q", positive=True)
    qa = -c3*ep/(2*c4)
    potential = q**2*(c4*q**2 + c3*ep*q + c3**2*ep**2/(4*c4))
    same(potential, c4*q**2*(q-qa)**2, "equal depth")
    for root in [0, qa]:
        same(diff(potential, q, 2).subs(q, root), c3**2*ep**2/(2*c4),
             "well curvature")
    return {"symplectic_sign": "-2 lambda for unit state eigenvectors",
            "well_curvature": "c3^2 eps^2/(2 c4)"}


if __name__ == "__main__":
    print(json.dumps({
        "scope": "Finite exact identities only. Analytic PDE estimates are not tested.",
        "boundary_signals": boundary(),
        "join_and_reverse_join": boundary_terms(),
        "scalar_control": scalar_model(),
        "local": local_identities(),
        "norm_estimates": norm_estimates(),
        "energy_figure": energy_figure(),
        "symbolic_chain_lengths": [chain(k) for k in range(2, 9)],
        "symbolic_determinant_lengths": [2, 3, 4, 5]
    }, indent=2, sort_keys=True))
