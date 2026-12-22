"""Independent NumPy checks. Uses the vacuum covariance convention of the paper."""
from itertools import combinations
import math
import numpy as np

def matrix(m, n, sign, sparse=False, q=0.25):
    """Order sites by a/b, layer, then copy index."""
    assert m >= 4 and m % 2 == 0
    if sparse:
        assert n >= 4 and n % 2 == 0 and 0 < q < 1
        a = b = math.sqrt(0.5)
        t = 2 * math.sqrt(q) / (1 + q)
    else:
        assert n >= 9
        a, b, t = 3/5, 4/5, 5/6
    S = np.roll(np.eye(m), 1, axis=0)
    S[0, -1] = sign
    X = a*b*(S + S.T)
    Y = b*b*S - a*a*S.T
    P = np.kron(np.block([[X, Y], [Y.T, -X]]), np.eye(n))
    U = np.eye(2*m*n)
    for j in range(m):
        lo = (m+j)*n
        if sparse:
            O = np.kron(np.eye(n//2), np.array([[1,1],[1,-1]])/math.sqrt(2))
            if j % 2:
                O = np.roll(O, (1,1), axis=(0,1))
        else:
            O = np.eye(n) if j%2 else np.eye(n)-2*np.ones((n,n))/n
        U[lo:lo+n,lo:lo+n] = O
    P = U @ P @ U.T
    I = np.eye(len(P))
    assert np.allclose(P @ P, I) and np.max(abs(P.diagonal())) < 1e-12
    edges = np.abs(P) > 1e-11
    reached = {0}
    while True:
        enlarged = reached.union(np.flatnonzero(edges[list(reached)].any(axis=0)))
        if enlarged == reached:
            break
        reached = enlarged
    assert len(reached) == len(P)
    if sparse:
        assert edges.sum(axis=1).max() == 12
    assert np.array_equal(np.isclose(np.abs(P), a*b).any(axis=1), np.arange(len(P)) < m*n)
    K = I-t*P
    G = np.linalg.inv(K)
    assert np.linalg.eigvalsh(K).min() > 0
    assert np.allclose((np.diag(K)+np.diag(G)-2)/4, t*t/(4*(1-t*t)))
    return K, G

def modes(pair, A):
    ix = np.ix_(A, A)
    K, G = pair
    B = np.linalg.cholesky(K[ix])
    return np.linalg.eigvalsh(B.T @ G[ix] @ B)

def entropy(y):
    z = np.maximum((np.sqrt(y)-1)/2, 0)
    active = z[z>1e-12]
    return np.log(y).sum()/2, ((1+z)*np.log1p(z)).sum()-(active*np.log(active)).sum()

def compare(m, n, sparse, exhaustive=False):
    D = 2*m*n
    states = [matrix(m,n,s,sparse) for s in (-1,1)]
    rng = np.random.default_rng(2126+m+n)
    cuts = (A for j in range(1,m) for A in combinations(range(D), j)) if exhaustive else (
        rng.choice(D, int(rng.integers(1,m)), replace=False) for _ in range(400))
    worst, count = 0, 0
    for A in cuts:
        y0, y1 = [modes(M,A) for M in states]
        worst = max(worst, np.abs(y0-y1).max())
        count += 1
    assert worst < 2e-11
    y0, y1 = [modes(M,range(m*n)) for M in states]
    diff = np.subtract(entropy(y0),entropy(y1))
    assert np.isclose(diff[0], 4*n*math.atanh(0.5**m), rtol=1e-9, atol=1e-11)
    assert diff[1] > diff[0]
    print(f"{'sparse' if sparse else 'tilted'}  m={m} n={n} D={D}  "
          f"small cuts={count} max error={worst:.2e}  S2 gap={diff[0]:.9f}  S gap={diff[1]:.9f}")

if __name__ == '__main__':
    for m in (4,6,8):
        compare(m,9,False,m==4)
        compare(m,4,True,m==4)
    print("Sparse family, q=1/4. Scaled von Neumann gap m^3 * gap / D")
    for m in (8,16,32,64,128,256,512):
        def ys(b):
            theta = (2*np.arange(m)+b)*np.pi/m
            return (1-0.8**2*np.cos(theta)**2)/(1-0.8**2)
        scaled = m*m/2*(entropy(ys(1))[1] - entropy(ys(0))[1])
        print(f"{m:4d}  {scaled:.8f}")
    limit = 7/4 * 1.202056903159594 * (25/9 - 1)
    print(f"Predicted limit {limit:.8f}")
    assert abs(scaled-limit)<1e-3
    print("All checks passed.")
