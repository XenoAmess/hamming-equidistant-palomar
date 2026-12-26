module
public import Hamming.EqualityLists
public import Hamming.Equality.E8_6_0

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def aE8_6 : Word := [0, 0, 0, 0, 0, 1, 2, 3]
def qE8_6 : Batch := (List.append qE8_6_0_0 qE8_6_0_1)
theorem vE8_6 : Checked 8 aE8_6 qE8_6 := (join vE8_6_0_0 vE8_6_0_1)
theorem oE8_6 : output aE8_6 qE8_6 = l8_6 :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
