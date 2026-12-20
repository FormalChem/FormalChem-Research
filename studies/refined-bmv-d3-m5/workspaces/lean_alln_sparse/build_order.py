"""Order local Lean dependencies and skip outputs that are already current."""
from pathlib import Path
import sys

def main():
    src=Path(sys.argv[1]);obj=src/'.olean_sparse'
    current={};active=set()
    def visit(m):
        if m in current:
            return current[m]
        source=src/(m+'.lean')
        if not source.is_file(): source=obj/(m+'.lean')
        if not source.is_file(): raise FileNotFoundError(m)
        if m in active: raise ValueError('import cycle at '+m)
        active.add(m);deps=[]
        with source.open() as f:
            for line in f:
                line=line.strip()
                if line.startswith('import '):
                    deps.extend(d for d in line.split()[1:] if (src/(d+'.lean')).is_file())
                elif line and not line.startswith('--'): break
        dep_current=[visit(d) for d in deps]
        target=obj/(m+'.olean')
        valid=target.is_file() and all(dep_current)
        if valid:
            required=max([source.stat().st_mtime_ns]+[(obj/(d+'.olean')).stat().st_mtime_ns for d in deps])
            valid=target.stat().st_mtime_ns>=required
        if not valid:
            print(m)
        current[m]=valid
        active.remove(m)
        return valid
    for m in sys.argv[2:]: visit(m)

if __name__=='__main__':main()
