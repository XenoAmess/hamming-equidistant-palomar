module
public import Hamming.EqualityLists
public import Hamming.Equality.E8_8_0

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def aE8_8 : Word := [0, 0, 0, 0, 1, 1, 1, 2]
def qE8_8 : Batch := (List.append (List.append qE8_8_0_0 qE8_8_0_1) (List.append qE8_8_0_2 qE8_8_0_3))
theorem vE8_8 : Checked 8 aE8_8 qE8_8 := (join (join vE8_8_0_0 vE8_8_0_1) (join vE8_8_0_2 vE8_8_0_3))
theorem oE8_8 : output aE8_8 qE8_8 = l8_8 :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
