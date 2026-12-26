module
public import Hamming.EqualityLists
public import Hamming.Equality.E8_3_0

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def aE8_3 : Word := [0, 0, 0, 0, 0, 0, 1, 2]
def qE8_3 : Batch := (List.append qE8_3_0_0 (List.append qE8_3_0_1 qE8_3_0_2))
theorem vE8_3 : Checked 8 aE8_3 qE8_3 := (join vE8_3_0_0 (join vE8_3_0_1 vE8_3_0_2))
theorem oE8_3 : output aE8_3 qE8_3 = l8_3 :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
