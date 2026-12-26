module
public import Hamming.EqualityLists
public import Hamming.Equality.E8_7_0

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def aE8_7 : Word := [0, 0, 0, 0, 1, 1, 1, 1]
def qE8_7 : Batch := qE8_7_0_0
theorem vE8_7 : Checked 8 aE8_7 qE8_7 := vE8_7_0_0
theorem oE8_7 : output aE8_7 qE8_7 = l8_7 :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
