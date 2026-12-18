"""Batched matrix products on the entire grid, dense columns only on active rows."""
import numpy as np


class Grid:
    def __init__(self, base, tensors, tt, uu, omega, n):
        self.pool = None
        self.base = base
        self.tensors = tensors
        self.nu = len(uu)
        self.logt = np.log(tt)
        self.omega = omega
        self.shape = (len(base), n)
        self.blocks = []
        self.tail = np.zeros(n)
        self.tail[:base.shape[1]] = base[-1]
        self.seen = np.zeros(len(base),bool)
        self.cache = np.empty(self.shape)
        self.cache[-1] = self.tail
        self.seen[-1] = True

    def block(self, kind, ids, frequencies, Q, tail):
        angle = self.logt[:,None]*self.omega[frequencies]
        self.blocks.append((kind,np.array(ids),np.cos(angle),np.sin(angle),
                            np.ascontiguousarray(Q.real),np.ascontiguousarray(Q.imag)))
        self.tail[ids] = tail
        self.cache[-1,ids] = tail

    def __getitem__(self, rows):
        new = rows[~self.seen[rows]]
        if len(new):
            self.cache[new,:self.base.shape[1]] = self.base[new]
            times = new//self.nu
            for kind,idx,co,si,qr,qi in self.blocks:
                t = self.tensors[kind][new]
                v = (t@qr.T)*co[times] - (t@qi.T)*si[times]
                self.cache[np.ix_(new,idx)] = v
            self.seen[new] = True
        return self.cache[rows]

    def __matmul__(self, x):
        z = self.base@x[:self.base.shape[1]]
        z[-1] = self.tail@x
        for kind,idx,co,si,qr,qi in self.blocks:
            T = self.tensors[kind].reshape(len(co),self.nu,-1)
            w = x[idx]
            q = (co*w)@qr - (si*w)@qi
            z[:-1] += np.einsum('ijk,ik->ij',T,q).ravel()
        return z

    def partial(self,x,b):
        r = np.full(len(b),-1.)
        r[self.pool] = self.dense@x-b[self.pool]
        return r
