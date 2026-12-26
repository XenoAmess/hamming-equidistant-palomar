module
public import Hamming.EqualityLists
public import Hamming.Equality.E8_1_0

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def aE8_1 : Word := [0, 0, 0, 0, 0, 0, 0, 1]
def qE8_1 : Batch := qE8_1_0_0
theorem vE8_1 : Checked 8 aE8_1 qE8_1 := vE8_1_0_0
theorem oE8_1 : output aE8_1 qE8_1 = l8_1 :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
