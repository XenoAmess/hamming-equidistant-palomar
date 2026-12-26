module
public import Hamming.EqualityLists
public import Hamming.Equality.E9_18_0
public import Hamming.Equality.E9_18_1

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def aE9_18 : Word := [0, 0, 0, 1, 1, 1, 2, 2, 2]
def qE9_18 : Batch := (List.append (List.append qE9_18_0_0 (List.append qE9_18_0_1 qE9_18_0_2)) (List.append (List.append qE9_18_0_3 qE9_18_0_4) (List.append qE9_18_0_5 qE9_18_1_0)))
theorem vE9_18 : Checked 9 aE9_18 qE9_18 := (join (join vE9_18_0_0 (join vE9_18_0_1 vE9_18_0_2)) (join (join vE9_18_0_3 vE9_18_0_4) (join vE9_18_0_5 vE9_18_1_0)))
theorem oE9_18 : output aE9_18 qE9_18 = l9_18 :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
