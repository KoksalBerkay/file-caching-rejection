#!/usr/bin/env python3
"""Replay the exact-rational policy and compare it with a small offline solver."""
from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction as Q
from random import Random


@dataclass(frozen=True)
class Request:
    file: int
    penalty: Q


class CreditCache:
    def __init__(self, k, sizes, prices):
        if not (k >= 1 and len(sizes) == len(prices)
                and all(0 < s <= k for s in sizes)
                and all(c >= 0 for c in prices)):
            raise ValueError("Invalid cache instance")
        self.k, self.sizes, self.prices = k, tuple(sizes), tuple(map(Q, prices))
        self.stock = set()
        self.credit = [Q(0) for _ in sizes]

    def step(self, request):
        f, penalty = request.file, Q(request.penalty)
        if penalty < 0:
            raise ValueError("Rejection penalty must be nonnegative")
        if f in self.stock:
            return Q(0)
        gap = self.prices[f] - self.credit[f]
        saved = min(penalty, gap)
        self.credit[f] += saved
        if saved < gap:
            return penalty
        left = penalty - saved
        while sum(self.sizes[g] for g in self.stock) + self.sizes[f] > self.k:
            if not left:
                return penalty
            t = min(left / self.sizes[f],
                    min(self.credit[g] / self.sizes[g] for g in self.stock))
            count_before = len(self.stock)
            assert t >= 0
            left -= self.sizes[f] * t
            for g in self.stock:
                self.credit[g] -= self.sizes[g] * t
            self.stock = {g for g in self.stock if self.credit[g] > 0}
            assert not left or len(self.stock) < count_before
        self.stock.add(f)
        return self.prices[f]


def offline_prefixes(k, sizes, prices, requests):
    """Minimum cost over all lazy comparator actions, for each prefix."""
    volume = [sum(s for j, s in enumerate(sizes) if mask & (1 << j))
              for mask in range(1 << len(sizes))]
    costs = {0: Q(0)}
    for request in requests:
        bit = 1 << request.file
        next_costs = {}

        def update(mask, cost):
            next_costs[mask] = min(next_costs.get(mask, cost), cost)

        for mask, cost in costs.items():
            if mask & bit:
                update(mask, cost)
                continue
            update(mask, cost + request.penalty)
            remaining = mask
            while True:
                keep = remaining | bit
                if volume[keep] <= k:
                    update(keep, cost + prices[request.file])
                if remaining == 0:
                    break
                remaining = (remaining - 1) & mask
        costs = next_costs
        yield min(costs.values())


def handcheck():
    online = CreditCache(3, [2, 1, 2], [4, 1, 3])
    online.stock = {0, 1}
    online.credit = list(map(Q, [4, 1, 2]))
    assert online.step(Request(2, Q(5))) == 3
    assert online.credit == list(map(Q, [0, 0, 3]))
    assert online.stock == {2}


def random_checks(count, length):
    rng = Random(260121)
    for _ in range(count):
        k, n = rng.randrange(1, 7), rng.randrange(2, 7)
        sizes = [rng.randrange(1, k + 1) for _ in range(n)]
        prices = [Q(rng.randrange(21), rng.randrange(1, 8)) for _ in range(n)]
        requests = [Request(rng.randrange(n), Q(rng.randrange(31), rng.randrange(1, 11)))
                    for _ in range(length)]
        online = CreditCache(k, sizes, prices)
        total = Q(0)
        for request, opt in zip(requests, offline_prefixes(k, sizes, prices, requests)):
            total += online.step(request)
            assert total <= (2*k+1)*opt
            assert sum(sizes[g] for g in online.stock) <= k
            assert all(0 <= online.credit[g] <= prices[g] for g in range(n))
    print(f"PASS: manuscript example and {count * length:,} exact-rational prefixes.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--trials", default=1500, type=int)
    parser.add_argument("--length", default=24, type=int)
    args = parser.parse_args()
    if not __debug__ or min(args.trials, args.length) < 1:
        parser.error("Use positive counts and run without -O.")
    handcheck()
    random_checks(args.trials, args.length)
