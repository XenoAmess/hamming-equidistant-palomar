module
public import Hamming.EqualityLists
public import Hamming.Equality.E8_4_0

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def aE8_4 : Word := [0, 0, 0, 0, 0, 1, 1, 1]
def qE8_4 : Batch := qE8_4_0_0
theorem vE8_4 : Checked 8 aE8_4 qE8_4 := vE8_4_0_0
theorem oE8_4 : output aE8_4 qE8_4 = l8_4 :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
