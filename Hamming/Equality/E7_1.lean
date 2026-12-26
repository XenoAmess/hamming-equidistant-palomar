module
public import Hamming.EqualityLists
public import Hamming.Equality.E7_1_0

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def aE7_1 : Word := [0, 0, 0, 0, 0, 0, 1]
def qE7_1 : Batch := qE7_1_0_0
theorem vE7_1 : Checked 7 aE7_1 qE7_1 := vE7_1_0_0
theorem oE7_1 : output aE7_1 qE7_1 = l7_1 :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
