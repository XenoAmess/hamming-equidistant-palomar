module
public import Hamming.EqualityLists
public import Hamming.Equality.E8_13_0

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def aE8_13 : Word := [0, 0, 0, 1, 1, 1, 2, 3]
def qE8_13 : Batch := (List.append (List.append qE8_13_0_0 qE8_13_0_1) (List.append qE8_13_0_2 qE8_13_0_3))
theorem vE8_13 : Checked 8 aE8_13 qE8_13 := (join (join vE8_13_0_0 vE8_13_0_1) (join vE8_13_0_2 vE8_13_0_3))
theorem oE8_13 : output aE8_13 qE8_13 = l8_13 :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
