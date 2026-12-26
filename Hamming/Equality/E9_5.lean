module
public import Hamming.EqualityLists
public import Hamming.Equality.E9_5_0

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def aE9_5 : Word := [0, 0, 0, 0, 0, 0, 1, 1, 2]
def qE9_5 : Batch := (List.append (List.append qE9_5_0_0 qE9_5_0_1) (List.append qE9_5_0_2 (List.append qE9_5_0_3 qE9_5_0_4)))
theorem vE9_5 : Checked 9 aE9_5 qE9_5 := (join (join vE9_5_0_0 vE9_5_0_1) (join vE9_5_0_2 (join vE9_5_0_3 vE9_5_0_4)))
theorem oE9_5 : output aE9_5 qE9_5 = l9_5 :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
