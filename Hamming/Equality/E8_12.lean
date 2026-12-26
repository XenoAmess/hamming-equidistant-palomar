module
public import Hamming.EqualityLists
public import Hamming.Equality.E8_12_0

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def aE8_12 : Word := [0, 0, 0, 1, 1, 1, 2, 2]
def qE8_12 : Batch := (List.append qE8_12_0_0 (List.append qE8_12_0_1 qE8_12_0_2))
theorem vE8_12 : Checked 8 aE8_12 qE8_12 := (join vE8_12_0_0 (join vE8_12_0_1 vE8_12_0_2))
theorem oE8_12 : output aE8_12 qE8_12 = l8_12 :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
