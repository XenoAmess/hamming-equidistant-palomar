module
public import Hamming.EqualityLists
public import Hamming.Equality.E8_0_0

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def aE8_0 : Word := [0, 0, 0, 0, 0, 0, 0, 0]
def qE8_0 : Batch := qE8_0_0_0
theorem vE8_0 : Checked 8 aE8_0 qE8_0 := vE8_0_0_0
theorem oE8_0 : output aE8_0 qE8_0 = l8_0 :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
