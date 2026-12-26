module
public import Hamming.EqualityLists
public import Hamming.Equality.E9_19_0
public import Hamming.Equality.E9_19_1
public import Hamming.Equality.E9_19_2
public import Hamming.Equality.E9_19_3

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def aE9_19 : Word := [0, 0, 0, 1, 1, 1, 2, 2, 3]
def qE9_19 : Batch := (List.append (List.append (List.append (List.append qE9_19_0_0 qE9_19_0_1) (List.append qE9_19_0_2 (List.append qE9_19_0_3 qE9_19_0_4))) (List.append (List.append qE9_19_0_5 (List.append qE9_19_1_0 qE9_19_1_1)) (List.append qE9_19_1_2 (List.append qE9_19_1_3 qE9_19_1_4)))) (List.append (List.append (List.append qE9_19_1_5 (List.append qE9_19_2_0 qE9_19_2_1)) (List.append qE9_19_2_2 (List.append qE9_19_2_3 qE9_19_2_4))) (List.append (List.append qE9_19_2_5 (List.append qE9_19_3_0 qE9_19_3_1)) (List.append qE9_19_3_2 (List.append qE9_19_3_3 qE9_19_3_4)))))
theorem vE9_19 : Checked 9 aE9_19 qE9_19 := (join (join (join (join vE9_19_0_0 vE9_19_0_1) (join vE9_19_0_2 (join vE9_19_0_3 vE9_19_0_4))) (join (join vE9_19_0_5 (join vE9_19_1_0 vE9_19_1_1)) (join vE9_19_1_2 (join vE9_19_1_3 vE9_19_1_4)))) (join (join (join vE9_19_1_5 (join vE9_19_2_0 vE9_19_2_1)) (join vE9_19_2_2 (join vE9_19_2_3 vE9_19_2_4))) (join (join vE9_19_2_5 (join vE9_19_3_0 vE9_19_3_1)) (join vE9_19_3_2 (join vE9_19_3_3 vE9_19_3_4)))))
theorem oE9_19 : output aE9_19 qE9_19 = l9_19 :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
