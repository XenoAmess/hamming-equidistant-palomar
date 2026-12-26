module
public import Hamming.EqualityLists
public import Hamming.Equality.E9_3_0

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def aE9_3 : Word := [0, 0, 0, 0, 0, 0, 0, 1, 2]
def qE9_3 : Batch := (List.append (List.append qE9_3_0_0 qE9_3_0_1) (List.append qE9_3_0_2 qE9_3_0_3))
theorem vE9_3 : Checked 9 aE9_3 qE9_3 := (join (join vE9_3_0_0 vE9_3_0_1) (join vE9_3_0_2 vE9_3_0_3))
theorem oE9_3 : output aE9_3 qE9_3 = l9_3 :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
