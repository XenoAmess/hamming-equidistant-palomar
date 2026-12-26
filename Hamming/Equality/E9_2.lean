module
public import Hamming.EqualityLists
public import Hamming.Equality.E9_2_0

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def aE9_2 : Word := [0, 0, 0, 0, 0, 0, 0, 1, 1]
def qE9_2 : Batch := (List.append qE9_2_0_0 qE9_2_0_1)
theorem vE9_2 : Checked 9 aE9_2 qE9_2 := (join vE9_2_0_0 vE9_2_0_1)
theorem oE9_2 : output aE9_2 qE9_2 = l9_2 :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
