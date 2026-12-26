module
public import Hamming.EqualityLists
public import Hamming.Equality.E9_25_0
public import Hamming.Equality.E9_25_1
public import Hamming.Equality.E9_25_2
public import Hamming.Equality.E9_25_3
public import Hamming.Equality.E9_25_4

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def aE9_25 : Word := [0, 0, 1, 1, 2, 2, 3, 4, 5]
def qE9_25 : Batch := (List.append (List.append (List.append (List.append qE9_25_0_0 (List.append qE9_25_0_1 qE9_25_0_2)) (List.append qE9_25_0_3 (List.append qE9_25_0_4 qE9_25_0_5))) (List.append (List.append qE9_25_1_0 (List.append qE9_25_1_1 qE9_25_1_2)) (List.append (List.append qE9_25_1_3 qE9_25_1_4) (List.append qE9_25_1_5 qE9_25_2_0)))) (List.append (List.append (List.append qE9_25_2_1 (List.append qE9_25_2_2 qE9_25_2_3)) (List.append (List.append qE9_25_2_4 qE9_25_2_5) (List.append qE9_25_3_0 qE9_25_3_1))) (List.append (List.append qE9_25_3_2 (List.append qE9_25_3_3 qE9_25_3_4)) (List.append (List.append qE9_25_3_5 qE9_25_4_0) (List.append qE9_25_4_1 qE9_25_4_2)))))
theorem vE9_25 : Checked 9 aE9_25 qE9_25 := (join (join (join (join vE9_25_0_0 (join vE9_25_0_1 vE9_25_0_2)) (join vE9_25_0_3 (join vE9_25_0_4 vE9_25_0_5))) (join (join vE9_25_1_0 (join vE9_25_1_1 vE9_25_1_2)) (join (join vE9_25_1_3 vE9_25_1_4) (join vE9_25_1_5 vE9_25_2_0)))) (join (join (join vE9_25_2_1 (join vE9_25_2_2 vE9_25_2_3)) (join (join vE9_25_2_4 vE9_25_2_5) (join vE9_25_3_0 vE9_25_3_1))) (join (join vE9_25_3_2 (join vE9_25_3_3 vE9_25_3_4)) (join (join vE9_25_3_5 vE9_25_4_0) (join vE9_25_4_1 vE9_25_4_2)))))
theorem oE9_25 : output aE9_25 qE9_25 = l9_25 :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
