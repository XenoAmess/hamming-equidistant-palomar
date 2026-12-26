module
public import Hamming.EqualityLists
public import Hamming.Equality.E9_7_0

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def aE9_7 : Word := [0, 0, 0, 0, 0, 1, 1, 1, 1]
def qE9_7 : Batch := (List.append qE9_7_0_0 qE9_7_0_1)
theorem vE9_7 : Checked 9 aE9_7 qE9_7 := (join vE9_7_0_0 vE9_7_0_1)
theorem oE9_7 : output aE9_7 qE9_7 = l9_7 :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
