module
public import Hamming.EqualityLists
public import Hamming.Equality.E8_10_0

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def aE8_10 : Word := [0, 0, 0, 0, 1, 1, 2, 3]
def qE8_10 : Batch := (List.append (List.append qE8_10_0_0 qE8_10_0_1) (List.append qE8_10_0_2 (List.append qE8_10_0_3 qE8_10_0_4)))
theorem vE8_10 : Checked 8 aE8_10 qE8_10 := (join (join vE8_10_0_0 vE8_10_0_1) (join vE8_10_0_2 (join vE8_10_0_3 vE8_10_0_4)))
theorem oE8_10 : output aE8_10 qE8_10 = l8_10 :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
