"""Keep room under vm.max_map_count for large Lean objects.

Lean 4.34 reads a compacted region into heap memory if its preferred fixed-address
file mapping is unavailable. Restrict only one-page private, writable file
mappings with MAP_FIXED_NOREPLACE in this bwrap invocation. This leaves ordinary
allocations alone, and needs no change to the host or to any imported file.
"""
import ctypes as c
import errno
import mmap
import os
from pathlib import Path
import sys


class Comparison(c.Structure):
    _fields_ = [("arg", c.c_uint), ("op", c.c_int),
                ("value", c.c_uint64), ("mask", c.c_uint64)]


def limit_small_maps(fd):
    lib = c.CDLL("libseccomp.so.2")
    lib.seccomp_init.restype = c.c_void_p
    lib.seccomp_syscall_resolve_name.argtypes = [c.c_char_p]
    syscall = lib.seccomp_syscall_resolve_name(b"mmap")
    if syscall < 0:
        raise OSError("mmap unavailable")
    allow, deny = 0x7fff0000, 0x00050000 | errno.ENOMEM
    context = c.c_void_p(lib.seccomp_init(allow))
    if not context:
        raise MemoryError("seccomp_init")
    try:
        le, eq = 3, 4  # SCMP_CMP_LE, SCMP_CMP_EQ
        fixed_noreplace = 0x100000
        args = (Comparison * 4)(
            Comparison(1, le, 4096),
            Comparison(2, eq, mmap.PROT_READ | mmap.PROT_WRITE),
            Comparison(3, eq, mmap.MAP_PRIVATE | fixed_noreplace),
            Comparison(5, eq, 0))
        rc = lib.seccomp_rule_add_array(context, deny, syscall, len(args), args)
        if rc == 0:
            rc = lib.seccomp_export_bpf(context, fd)
        if rc:
            raise OSError(-rc, os.strerror(-rc))
    finally:
        lib.seccomp_release(context)


if __name__ == "__main__":
    args = sys.argv[1:]
    if int(Path("/proc/sys/vm/max_map_count").read_text()) < 75000:
        fd = os.memfd_create("box-small-imports", flags=0)
        limit_small_maps(fd)
        os.lseek(fd, 0, os.SEEK_SET)
        args = ["--seccomp", str(fd), *args]
        print("[box build] one-page compacted imports use Lean's read fallback", flush=True)
    os.execvp("bwrap", ["bwrap", *args])
