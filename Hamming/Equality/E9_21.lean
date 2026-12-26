module
public import Hamming.EqualityLists
public import Hamming.Equality.E9_21_0
public import Hamming.Equality.E9_21_1
public import Hamming.Equality.E9_21_2

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def aE9_21 : Word := [0, 0, 0, 1, 1, 2, 2, 3, 3]
def qE9_21 : Batch := (List.append (List.append (List.append (List.append qE9_21_0_0 qE9_21_0_1) (List.append qE9_21_0_2 qE9_21_0_3)) (List.append (List.append qE9_21_0_4 qE9_21_0_5) (List.append qE9_21_1_0 qE9_21_1_1))) (List.append (List.append (List.append qE9_21_1_2 qE9_21_1_3) (List.append qE9_21_1_4 qE9_21_1_5)) (List.append (List.append qE9_21_2_0 qE9_21_2_1) (List.append qE9_21_2_2 (List.append qE9_21_2_3 qE9_21_2_4)))))
theorem vE9_21 : Checked 9 aE9_21 qE9_21 := (join (join (join (join vE9_21_0_0 vE9_21_0_1) (join vE9_21_0_2 vE9_21_0_3)) (join (join vE9_21_0_4 vE9_21_0_5) (join vE9_21_1_0 vE9_21_1_1))) (join (join (join vE9_21_1_2 vE9_21_1_3) (join vE9_21_1_4 vE9_21_1_5)) (join (join vE9_21_2_0 vE9_21_2_1) (join vE9_21_2_2 (join vE9_21_2_3 vE9_21_2_4)))))
theorem oE9_21 : output aE9_21 qE9_21 = l9_21 :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
