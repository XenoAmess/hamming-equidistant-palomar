module
public import Hamming.EqualityLists
public import Hamming.Equality.E7_0_0

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def aE7_0 : Word := [0, 0, 0, 0, 0, 0, 0]
def qE7_0 : Batch := qE7_0_0_0
theorem vE7_0 : Checked 7 aE7_0 qE7_0 := vE7_0_0_0
theorem oE7_0 : output aE7_0 qE7_0 = l7_0 :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
