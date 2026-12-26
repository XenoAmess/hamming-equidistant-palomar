module
public import Hamming.EqualityLists
public import Hamming.Equality.E9_16_0
public import Hamming.Equality.E9_16_1
public import Hamming.Equality.E9_16_2
public import Hamming.Equality.E9_16_3

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def aE9_16 : Word := [0, 0, 0, 0, 1, 1, 2, 3, 4]
def qE9_16 : Batch := (List.append (List.append (List.append (List.append qE9_16_0_0 qE9_16_0_1) (List.append qE9_16_0_2 qE9_16_0_3)) (List.append (List.append qE9_16_0_4 qE9_16_0_5) (List.append qE9_16_1_0 (List.append qE9_16_1_1 qE9_16_1_2)))) (List.append (List.append (List.append qE9_16_1_3 qE9_16_1_4) (List.append qE9_16_1_5 (List.append qE9_16_2_0 qE9_16_2_1))) (List.append (List.append qE9_16_2_2 qE9_16_2_3) (List.append qE9_16_2_4 (List.append qE9_16_2_5 qE9_16_3_0)))))
theorem vE9_16 : Checked 9 aE9_16 qE9_16 := (join (join (join (join vE9_16_0_0 vE9_16_0_1) (join vE9_16_0_2 vE9_16_0_3)) (join (join vE9_16_0_4 vE9_16_0_5) (join vE9_16_1_0 (join vE9_16_1_1 vE9_16_1_2)))) (join (join (join vE9_16_1_3 vE9_16_1_4) (join vE9_16_1_5 (join vE9_16_2_0 vE9_16_2_1))) (join (join vE9_16_2_2 vE9_16_2_3) (join vE9_16_2_4 (join vE9_16_2_5 vE9_16_3_0)))))
theorem oE9_16 : output aE9_16 qE9_16 = l9_16 :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
