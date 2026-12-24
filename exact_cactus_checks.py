#!/usr/bin/env python3
"""Independent Fraction arithmetic regression of weighted cycle and cactus bounds.
These finite tests are not a proof of the general theorem; no third-party packages.
"""
from fractions import Fraction as Q
from random import Random
from itertools import product
R=Random(20261224)

def determinant(A):
    A=[row[:] for row in A]; n=len(A); det=Q(1)
    for i in range(n):
        k=next((j for j in range(i,n) if A[j][i]),None)
        if k is None:return Q(0)
        if k!=i:A[k],A[i]=A[i],A[k];det=-det
        p=A[i][i];det*=p
        for j in range(i+1,n):
            if A[j][i]:
                a=A[j][i]/p
                for k in range(i+1,n): A[j][k]-=a*A[i][k]
                A[j][i]=Q(0)
    return det

def det_I(A,z):
    return determinant([[Q(i==j)-z*a for j,a in enumerate(row)] for i,row in enumerate(A)])

def uniform(m):
    A=[[Q(0)]*m for _ in range(m)]
    for i in range(m): A[i][(i+1)%m]=A[(i+1)%m][i]=Q(1,2)
    return A

def flip(A,i,j):
    B=[row[:] for row in A];B[i][j]=-B[i][j];B[j][i]=-B[j][i];return B

zvals=[Q(1,10),Q(1,2),Q(9,10),Q(99,100)]
count=0
for m in [4,6,8,10,12]:
    for trial in range(15):
        p=[Q(R.randrange(1,20),20) for _ in range(m//2)]
        p=p+[1-x for x in p];R.shuffle(p)
        q=[1-x for x in p]
        B=Q(1)
        for x in p:B*=x
        assert B==__import__('functools').reduce(lambda x,y:x*y,q,Q(1))
        A=[[Q(0)]*m for _ in range(m)]
        for i in range(m): A[i][(i+1)%m]=p[i];A[i][(i-1)%m]=q[i]
        for z in zvals:
            D=det_I(A,z);U=uniform(m);DU=det_I(U,z)
            assert D>0 and DU>0
            assert D/B >= DU/(Q(1,2)**m)
            Dminus=det_I(flip(A,0,m-1),z)
            assert Dminus-D==4*z**m*B
            assert 1<Dminus/D<=det_I(flip(U,0,m-1),z)/DU
            if any(x!=Q(1,2) for x in p):assert D/B>DU/(Q(1,2)**m)
            count+=1
print('weighted stochastic cycle exact cases:',count)

# Cycles joined at one vertex, and via a path; extra leaves. Row-substochastic
# rational magnitudes guarantee spectral-norm contraction by symmetry.
cycles=[[0,1,2,3],[0,4,5,6,7,8],[10,11,12,13]]
edges=[(v[i],v[(i+1)%len(v)]) for v in cycles for i in range(len(v))]+[(5,9),(9,10),(3,14),(12,15)]
N=16; count=0
for trial in range(15):
    A=[[Q(0)]*N for _ in range(N)]
    for i,j in edges:A[i][j]=A[j][i]=Q(R.randrange(1,10),10)
    scale=max(sum(row) for row in A)
    A=[[a/scale for a in row] for row in A]
    assert max(sum(row) for row in A)==1
    for signs in product([0,1],repeat=len(cycles)):
        As=A
        for s,v in zip(signs,cycles):
            if s:As=flip(As,v[0],v[1])
        for C in cycles:
            for z in zvals:
                D=det_I(As,z);D2=det_I(flip(As,C[0],C[1]),z)
                U=uniform(len(C)); Uratio=det_I(flip(U,0,1),z)/det_I(U,z)
                assert D>0 and D2>0
                assert max(D2/D,D/D2)<=Uratio
                count+=1
print('weighted cactus one-flip exact cases:',count)
print('PASS all exact rational tests; proof is separate.')
