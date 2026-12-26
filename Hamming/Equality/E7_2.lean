module
public import Hamming.EqualityLists
public import Hamming.Equality.E7_2_0

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def aE7_2 : Word := [0, 0, 0, 0, 0, 1, 1]
def qE7_2 : Batch := qE7_2_0_0
theorem vE7_2 : Checked 7 aE7_2 qE7_2 := vE7_2_0_0
theorem oE7_2 : output aE7_2 qE7_2 = l7_2 :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
