module
public import Hamming.EqualityLists
public import Hamming.Equality.E9_1_0

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def aE9_1 : Word := [0, 0, 0, 0, 0, 0, 0, 0, 1]
def qE9_1 : Batch := qE9_1_0_0
theorem vE9_1 : Checked 9 aE9_1 qE9_1 := vE9_1_0_0
theorem oE9_1 : output aE9_1 qE9_1 = l9_1 :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
