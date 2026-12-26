module
public import Hamming.EqualityLists
public import Hamming.Equality.E7_5_0

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def aE7_5 : Word := [0, 0, 0, 0, 1, 1, 2]
def qE7_5 : Batch := (List.append (List.append qE7_5_0_0 qE7_5_0_1) (List.append qE7_5_0_2 qE7_5_0_3))
theorem vE7_5 : Checked 7 aE7_5 qE7_5 := (join (join vE7_5_0_0 vE7_5_0_1) (join vE7_5_0_2 vE7_5_0_3))
theorem oE7_5 : output aE7_5 qE7_5 = l7_5 :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
