module
public import Hamming.EqualityLists
public import Hamming.Equality.E8_9_0

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def aE8_9 : Word := [0, 0, 0, 0, 1, 1, 2, 2]
def qE8_9 : Batch := (List.append qE8_9_0_0 (List.append qE8_9_0_1 qE8_9_0_2))
theorem vE8_9 : Checked 8 aE8_9 qE8_9 := (join vE8_9_0_0 (join vE8_9_0_1 vE8_9_0_2))
theorem oE8_9 : output aE8_9 qE8_9 = l8_9 :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
