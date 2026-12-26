module
public import Hamming.EqualityLists
public import Hamming.Equality.E9_22_0
public import Hamming.Equality.E9_22_1
public import Hamming.Equality.E9_22_2
public import Hamming.Equality.E9_22_3
public import Hamming.Equality.E9_22_4
public import Hamming.Equality.E9_22_5
public import Hamming.Equality.E9_22_6

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def aE9_22 : Word := [0, 0, 0, 1, 1, 2, 2, 3, 4]
def qE9_22 : Batch := (List.append (List.append (List.append (List.append (List.append qE9_22_0_0 qE9_22_0_1) (List.append qE9_22_0_2 (List.append qE9_22_0_3 qE9_22_0_4))) (List.append (List.append qE9_22_0_5 qE9_22_1_0) (List.append qE9_22_1_1 (List.append qE9_22_1_2 qE9_22_1_3)))) (List.append (List.append (List.append qE9_22_1_4 qE9_22_1_5) (List.append qE9_22_2_0 (List.append qE9_22_2_1 qE9_22_2_2))) (List.append (List.append qE9_22_2_3 (List.append qE9_22_2_4 qE9_22_2_5)) (List.append qE9_22_3_0 (List.append qE9_22_3_1 qE9_22_3_2))))) (List.append (List.append (List.append (List.append qE9_22_3_3 qE9_22_3_4) (List.append qE9_22_3_5 (List.append qE9_22_4_0 qE9_22_4_1))) (List.append (List.append qE9_22_4_2 qE9_22_4_3) (List.append qE9_22_4_4 (List.append qE9_22_4_5 qE9_22_5_0)))) (List.append (List.append (List.append qE9_22_5_1 qE9_22_5_2) (List.append qE9_22_5_3 (List.append qE9_22_5_4 qE9_22_5_5))) (List.append (List.append qE9_22_6_0 (List.append qE9_22_6_1 qE9_22_6_2)) (List.append qE9_22_6_3 (List.append qE9_22_6_4 qE9_22_6_5))))))
theorem vE9_22 : Checked 9 aE9_22 qE9_22 := (join (join (join (join (join vE9_22_0_0 vE9_22_0_1) (join vE9_22_0_2 (join vE9_22_0_3 vE9_22_0_4))) (join (join vE9_22_0_5 vE9_22_1_0) (join vE9_22_1_1 (join vE9_22_1_2 vE9_22_1_3)))) (join (join (join vE9_22_1_4 vE9_22_1_5) (join vE9_22_2_0 (join vE9_22_2_1 vE9_22_2_2))) (join (join vE9_22_2_3 (join vE9_22_2_4 vE9_22_2_5)) (join vE9_22_3_0 (join vE9_22_3_1 vE9_22_3_2))))) (join (join (join (join vE9_22_3_3 vE9_22_3_4) (join vE9_22_3_5 (join vE9_22_4_0 vE9_22_4_1))) (join (join vE9_22_4_2 vE9_22_4_3) (join vE9_22_4_4 (join vE9_22_4_5 vE9_22_5_0)))) (join (join (join vE9_22_5_1 vE9_22_5_2) (join vE9_22_5_3 (join vE9_22_5_4 vE9_22_5_5))) (join (join vE9_22_6_0 (join vE9_22_6_1 vE9_22_6_2)) (join vE9_22_6_3 (join vE9_22_6_4 vE9_22_6_5))))))
theorem oE9_22 : output aE9_22 qE9_22 = l9_22 :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
