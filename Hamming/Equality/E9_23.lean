module
public import Hamming.EqualityLists
public import Hamming.Equality.E9_23_0
public import Hamming.Equality.E9_23_1
public import Hamming.Equality.E9_23_2
public import Hamming.Equality.E9_23_3
public import Hamming.Equality.E9_23_4

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def aE9_23 : Word := [0, 0, 0, 1, 1, 2, 3, 4, 5]
def qE9_23 : Batch := (List.append (List.append (List.append (List.append qE9_23_0_0 (List.append qE9_23_0_1 qE9_23_0_2)) (List.append (List.append qE9_23_0_3 qE9_23_0_4) (List.append qE9_23_0_5 qE9_23_1_0))) (List.append (List.append qE9_23_1_1 (List.append qE9_23_1_2 qE9_23_1_3)) (List.append (List.append qE9_23_1_4 qE9_23_1_5) (List.append qE9_23_2_0 qE9_23_2_1)))) (List.append (List.append (List.append qE9_23_2_2 (List.append qE9_23_2_3 qE9_23_2_4)) (List.append (List.append qE9_23_2_5 qE9_23_3_0) (List.append qE9_23_3_1 qE9_23_3_2))) (List.append (List.append qE9_23_3_3 (List.append qE9_23_3_4 qE9_23_3_5)) (List.append (List.append qE9_23_4_0 qE9_23_4_1) (List.append qE9_23_4_2 qE9_23_4_3)))))
theorem vE9_23 : Checked 9 aE9_23 qE9_23 := (join (join (join (join vE9_23_0_0 (join vE9_23_0_1 vE9_23_0_2)) (join (join vE9_23_0_3 vE9_23_0_4) (join vE9_23_0_5 vE9_23_1_0))) (join (join vE9_23_1_1 (join vE9_23_1_2 vE9_23_1_3)) (join (join vE9_23_1_4 vE9_23_1_5) (join vE9_23_2_0 vE9_23_2_1)))) (join (join (join vE9_23_2_2 (join vE9_23_2_3 vE9_23_2_4)) (join (join vE9_23_2_5 vE9_23_3_0) (join vE9_23_3_1 vE9_23_3_2))) (join (join vE9_23_3_3 (join vE9_23_3_4 vE9_23_3_5)) (join (join vE9_23_4_0 vE9_23_4_1) (join vE9_23_4_2 vE9_23_4_3)))))
theorem oE9_23 : output aE9_23 qE9_23 = l9_23 :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
