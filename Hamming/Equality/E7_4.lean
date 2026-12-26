module
public import Hamming.EqualityLists
public import Hamming.Equality.E7_4_0

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def aE7_4 : Word := [0, 0, 0, 0, 1, 1, 1]
def qE7_4 : Batch := qE7_4_0_0
theorem vE7_4 : Checked 7 aE7_4 qE7_4 := vE7_4_0_0
theorem oE7_4 : output aE7_4 qE7_4 = l7_4 :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
