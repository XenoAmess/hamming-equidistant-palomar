module
public import Hamming.EqualityLists
public import Hamming.Equality.E9_6_0

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def aE9_6 : Word := [0, 0, 0, 0, 0, 0, 1, 2, 3]
def qE9_6 : Batch := (List.append qE9_6_0_0 (List.append qE9_6_0_1 qE9_6_0_2))
theorem vE9_6 : Checked 9 aE9_6 qE9_6 := (join vE9_6_0_0 (join vE9_6_0_1 vE9_6_0_2))
theorem oE9_6 : output aE9_6 qE9_6 = l9_6 :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
