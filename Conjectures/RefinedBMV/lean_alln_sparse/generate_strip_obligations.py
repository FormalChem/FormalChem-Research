from generate_terms import HERE,NS,append_parts
from generate_placements import store
scope=NS+'.Phase4AStrip'

def join(nodes):
    result=nodes[-1]
    for n in reversed(nodes[:-1]):result=f'(CheckedRange.join {n} {result})'
    return result
def cons(names):
    z='List.forall_mem_nil _'
    for nm in reversed(names): z=f'List.forall_mem_cons.mpr ⟨{nm},{z}⟩'
    return z
def append(names):
    z=names[-1]
    for nm in reversed(names[:-1]): z=f'List.forall_mem_append.mpr ⟨{nm},{z}⟩'
    return z

def main():
    from generate_matrix_obligations import row_predicate, run
    for gap,direction,start,stop,shards in [(True,'Gap',5,53,5),(False,'Beta',18,392,38)]:
        run(gap,[])
        pred=row_predicate(direction)
        mode='gap' if gap else 'beta'
        lines=['open Finset','private def allOrders := '+append_parts(f'fixedOrders{i}' for i in range(shards)),
               f"private theorem allOrders_eq : allOrders = List.range' {start} {stop-start} := by decide +kernel",
               f'private theorem allOrders_checked : ∀ k∈allOrders, {pred} k := '+
               append([f'checkedOrders{i}' for i in range(shards)]),
               f'theorem checked_{mode} (k : Nat) (lo : {start}≤k) (hi : k<{stop}) : {pred} k := by',
               "  apply allOrders_checked; rw [allOrders_eq,List.mem_range'_1]; omega"]
        store(f'Phase4A{direction}Complete',[f'Phase4A{direction}Strip{i}' for i in range(shards)],
              scope+'.'+direction,lines)

if __name__=='__main__':main()
