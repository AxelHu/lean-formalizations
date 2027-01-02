"""Finite whole-block checks for Sections 4 and 6 of Cantor moduli.

All path costs are integers in units of q^(-2i) at source depth i.
Find two sets of consecutive blocks with no knowledge of starting
multiplicities. The reverse list begins only when it can read the
forward terminal source word. This is an independent check of (4.1),
not a program producing the Lean clock certificates.
"""

from dataclasses import dataclass
from fractions import Fraction


@dataclass
class Clock:
    source: int
    target: int
    factor: int
    depth: int = 0
    letters: int = 0
    rows: int = 1
    cols: int = 1

    def advance(self):
        self.depth += 1
        self.rows *= self.source
        while self.factor * self.cols * self.target <= self.rows:
            self.letters += 1
            self.cols *= self.target
        assert self.rows < self.factor * self.cols * self.target


def block(clock, height, step):
    """Shortest segment paying 8 step² on every live, bounded path."""
    start = clock.depth
    cap = int(height * clock.rows / clock.cols)
    costs = {state: 0 for state in range(1, cap + 1)}
    q = clock.source
    need = 8 * step**2
    for _ in range(20000):
        old_cols = clock.cols
        clock.advance()
        assert clock.cols <= clock.rows * step
        arity = clock.cols // old_cols
        next_costs = {}
        for state, energy in costs.items():
            low, rem = divmod(q * state, arity)
            for new in (low, low + 1) if rem else (low,):
                if not 0 < new * clock.cols <= height * clock.rows:
                    continue
                jump = new * clock.cols - q * state * old_cols
                cost = q**2 * energy + jump**2
                next_costs[new] = min(cost, next_costs.get(new, cost))
        costs = next_costs
        if not costs or min(costs.values()) >= need * clock.rows**2:
            units = 10**6
            paid = min(costs.values()) * units // clock.rows**2 if costs else None
            print(f"   depths {start} to {clock.depth}, output {clock.letters}, "
                  f"live terminal states {len(costs)}, floor(10^6 min cost) {paid}")
            return
    raise ArithmeticError("the budget was not reached")


def check_both(q, b, factor, j, m):
    step = Fraction(1, factor)
    assert j * step * (m + 1) * step >= 1
    print(f"{q} -> {b} -> {q}, Lipschitz factors {factor}, step {step}")
    out = Clock(q, b, factor)
    for _ in range(j):
        block(out, (j + 1) * step, step)
    back = Clock(b, q, factor)
    while back.letters < out.depth:
        back.advance()
    assert back.depth >= out.letters
    for _ in range(m):
        block(back, (m + 1) * step, step)
    print(f"   by (4.3), (4.4), (6.4) missing fraction at depth "
          f"{back.letters} at least 1/{8**(j+m)}")


if __name__ == "__main__":
    check_both(2, 3, 2, 2, 2)
    check_both(3, 2, 3, 3, 2)
    check_both(4, 6, 4, 4, 3)
    check_both(6, 10, 5, 5, 4)
