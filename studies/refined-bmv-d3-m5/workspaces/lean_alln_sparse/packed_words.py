"""Emit kernel-reducible random access to fixed-width monomial records."""

def table(namespace, accessor, values, bits):
    block_len = 256
    lines = [f"namespace {namespace}", "set_option maxRecDepth 4000"]
    blocks = []
    for lo in range(0, len(values), block_len):
        chunk = values[lo:lo+block_len]
        assert all(0 <= n < 2**bits for n in chunk)
        packed = sum(n << (bits*j) for j,n in enumerate(chunk))
        name = f"{accessor}Block{lo//block_len}"
        lines.append(f"private def {name} : Nat := 0x{packed:x}")
        blocks.append(name)

    def subtree(lo, hi):
        if hi-lo == 1:
            return blocks[lo]
        mid = (lo+hi)//2
        left, right = subtree(lo,mid), subtree(mid,hi)
        name = f"{accessor}Select{lo}To{hi}"
        lines.append(f"private def {name} (i : Nat) := if i < {mid*block_len} then {left} else {right}")
        return name+" i"

    root = subtree(0,len(blocks))
    lines += [f"def {accessor} (i : Nat) : Nat :=",f"  if i < {len(values)} then (({root}) >>> ({bits}*(i%{block_len}))) % 2^{bits} else 0",
              f"end {namespace}"]
    return "\n".join(lines)+"\n"
