module
public import Hamming.EqualityLists
public import Hamming.Equality.E8_14_0
public import Hamming.Equality.E8_14_1

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def aE8_14 : Word := [0, 0, 0, 1, 1, 2, 2, 3]
def qE8_14 : Batch := (List.append (List.append qE8_14_0_0 (List.append qE8_14_0_1 qE8_14_0_2)) (List.append (List.append qE8_14_0_3 qE8_14_0_4) (List.append qE8_14_0_5 qE8_14_1_0)))
theorem vE8_14 : Checked 8 aE8_14 qE8_14 := (join (join vE8_14_0_0 (join vE8_14_0_1 vE8_14_0_2)) (join (join vE8_14_0_3 vE8_14_0_4) (join vE8_14_0_5 vE8_14_1_0)))
theorem oE8_14 : output aE8_14 qE8_14 = l8_14 :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
