module
public import Hamming.EqualityLists
public import Hamming.Equality.E7_7_0

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def aE7_7 : Word := [0, 0, 0, 1, 1, 1, 2]
def qE7_7 : Batch := (List.append qE7_7_0_0 (List.append qE7_7_0_1 qE7_7_0_2))
theorem vE7_7 : Checked 7 aE7_7 qE7_7 := (join vE7_7_0_0 (join vE7_7_0_1 vE7_7_0_2))
theorem oE7_7 : output aE7_7 qE7_7 = l7_7 :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
