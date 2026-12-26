module
public import Hamming.EqualityLists
public import Hamming.Equality.E8_5_0

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def aE8_5 : Word := [0, 0, 0, 0, 0, 1, 1, 2]
def qE8_5 : Batch := (List.append qE8_5_0_0 (List.append qE8_5_0_1 qE8_5_0_2))
theorem vE8_5 : Checked 8 aE8_5 qE8_5 := (join vE8_5_0_0 (join vE8_5_0_1 vE8_5_0_2))
theorem oE8_5 : output aE8_5 qE8_5 = l8_5 :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
