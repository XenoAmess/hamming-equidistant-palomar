module
public import Hamming.EqualityLists
public import Hamming.Equality.E9_0_0

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def aE9_0 : Word := [0, 0, 0, 0, 0, 0, 0, 0, 0]
def qE9_0 : Batch := qE9_0_0_0
theorem vE9_0 : Checked 9 aE9_0 qE9_0 := vE9_0_0_0
theorem oE9_0 : output aE9_0 qE9_0 = l9_0 :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
