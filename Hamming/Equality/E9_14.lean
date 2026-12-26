module
public import Hamming.EqualityLists
public import Hamming.Equality.E9_14_0
public import Hamming.Equality.E9_14_1
public import Hamming.Equality.E9_14_2

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def aE9_14 : Word := [0, 0, 0, 0, 1, 1, 1, 2, 3]
def qE9_14 : Batch := (List.append (List.append (List.append qE9_14_0_0 (List.append qE9_14_0_1 qE9_14_0_2)) (List.append (List.append qE9_14_0_3 qE9_14_0_4) (List.append qE9_14_0_5 qE9_14_1_0))) (List.append (List.append qE9_14_1_1 (List.append qE9_14_1_2 qE9_14_1_3)) (List.append (List.append qE9_14_1_4 qE9_14_1_5) (List.append qE9_14_2_0 qE9_14_2_1))))
theorem vE9_14 : Checked 9 aE9_14 qE9_14 := (join (join (join vE9_14_0_0 (join vE9_14_0_1 vE9_14_0_2)) (join (join vE9_14_0_3 vE9_14_0_4) (join vE9_14_0_5 vE9_14_1_0))) (join (join vE9_14_1_1 (join vE9_14_1_2 vE9_14_1_3)) (join (join vE9_14_1_4 vE9_14_1_5) (join vE9_14_2_0 vE9_14_2_1))))
theorem oE9_14 : output aE9_14 qE9_14 = l9_14 :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
