module
public import Hamming.EqualityLists
public import Hamming.Equality.E8_17_0

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def aE8_17 : Word := [0, 0, 1, 1, 2, 2, 3, 3]
def qE8_17 : Batch := (List.append qE8_17_0_0 (List.append qE8_17_0_1 qE8_17_0_2))
theorem vE8_17 : Checked 8 aE8_17 qE8_17 := (join vE8_17_0_0 (join vE8_17_0_1 vE8_17_0_2))
theorem oE8_17 : output aE8_17 qE8_17 = l8_17 :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
