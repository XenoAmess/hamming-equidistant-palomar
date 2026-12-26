module
public import Hamming.EqualityLists
public import Hamming.Equality.E7_3_0

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def aE7_3 : Word := [0, 0, 0, 0, 0, 1, 2]
def qE7_3 : Batch := (List.append qE7_3_0_0 (List.append qE7_3_0_1 qE7_3_0_2))
theorem vE7_3 : Checked 7 aE7_3 qE7_3 := (join vE7_3_0_0 (join vE7_3_0_1 vE7_3_0_2))
theorem oE7_3 : output aE7_3 qE7_3 = l7_3 :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
