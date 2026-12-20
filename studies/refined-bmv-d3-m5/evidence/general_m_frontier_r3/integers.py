"""Small GMP integer adapter for large Kronecker products in the spectral certificate."""
import ctypes as C
from ctypes.util import find_library

_lib=C.CDLL(find_library('gmp'))


class _Store(C.Structure):
    _fields_=[('allocated',C.c_int),('size',C.c_int),('limbs',C.c_void_p)]


P=C.POINTER(_Store)


def function(name,*args,result=None):
    fn=getattr(_lib,'__gmpz_'+name)
    fn.argtypes=args
    fn.restype=result
    return fn


_init=function('init',P)
_clear=function('clear',P)
_import=function('import',P,C.c_size_t,C.c_int,C.c_size_t,C.c_int,C.c_size_t,C.c_void_p)
_export=function('export',C.c_void_p,C.c_void_p,C.c_int,C.c_size_t,C.c_int,C.c_size_t,P,result=C.c_void_p)
_neg=function('neg',P,P)
_add=function('add',P,P,P)
_sub=function('sub',P,P,P)
_mul=function('mul',P,P,P)
_pow=function('pow_ui',P,P,C.c_ulong)
_bits=function('sizeinbase',P,C.c_int,result=C.c_size_t)


class Integer:
    def __init__(self,value=0):
        self.z=_Store()
        _init(self.z)
        if value:
            raw=abs(value).to_bytes((abs(value).bit_length()+7)//8,'little')
            _import(self.z,len(raw),-1,1,0,0,raw)
            if value<0:
                _neg(self.z,self.z)

    def __del__(self):
        _clear(self.z)

    def binary(self,other,fn):
        if not isinstance(other,Integer):
            other=Integer(other)
        out=Integer()
        fn(out.z,self.z,other.z)
        return out

    def __add__(self,other):return self.binary(other,_add)
    __radd__=__add__

    def __sub__(self,other):return self.binary(other,_sub)
    def __rsub__(self,other):return Integer(other).binary(self,_sub)

    def __mul__(self,other):return self.binary(other,_mul)
    __rmul__=__mul__

    def __pow__(self,n):
        out=Integer()
        _pow(out.z,self.z,n)
        return out

    def __int__(self):
        size=(_bits(self.z,2)+7)//8
        buf=C.create_string_buffer(size)
        _export(buf,None,-1,1,0,0,self.z)
        x=int.from_bytes(buf.raw,'little')
        return -x if self.z.size<0 else x
