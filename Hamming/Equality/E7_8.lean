module
public import Hamming.EqualityLists
public import Hamming.Equality.E7_8_0

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def aE7_8 : Word := [0, 0, 0, 1, 1, 2, 2]
def qE7_8 : Batch := (List.append (List.append qE7_8_0_0 qE7_8_0_1) (List.append qE7_8_0_2 qE7_8_0_3))
theorem vE7_8 : Checked 7 aE7_8 qE7_8 := (join (join vE7_8_0_0 vE7_8_0_1) (join vE7_8_0_2 vE7_8_0_3))
theorem oE7_8 : output aE7_8 qE7_8 = l7_8 :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
