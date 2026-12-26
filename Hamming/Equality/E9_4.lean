module
public import Hamming.EqualityLists
public import Hamming.Equality.E9_4_0

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def aE9_4 : Word := [0, 0, 0, 0, 0, 0, 1, 1, 1]
def qE9_4 : Batch := (List.append qE9_4_0_0 qE9_4_0_1)
theorem vE9_4 : Checked 9 aE9_4 qE9_4 := (join vE9_4_0_0 vE9_4_0_1)
theorem oE9_4 : output aE9_4 qE9_4 = l9_4 :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
