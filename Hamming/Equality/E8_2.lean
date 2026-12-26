module
public import Hamming.EqualityLists
public import Hamming.Equality.E8_2_0

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def aE8_2 : Word := [0, 0, 0, 0, 0, 0, 1, 1]
def qE8_2 : Batch := qE8_2_0_0
theorem vE8_2 : Checked 8 aE8_2 qE8_2 := vE8_2_0_0
theorem oE8_2 : output aE8_2 qE8_2 = l8_2 :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
