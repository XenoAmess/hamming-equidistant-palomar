module
public import Hamming.EqualityLists
public import Hamming.Equality.E9_15_0
public import Hamming.Equality.E9_15_1
public import Hamming.Equality.E9_15_2

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def aE9_15 : Word := [0, 0, 0, 0, 1, 1, 2, 2, 3]
def qE9_15 : Batch := (List.append (List.append (List.append (List.append qE9_15_0_0 qE9_15_0_1) (List.append qE9_15_0_2 qE9_15_0_3)) (List.append (List.append qE9_15_0_4 qE9_15_0_5) (List.append qE9_15_1_0 (List.append qE9_15_1_1 qE9_15_1_2)))) (List.append (List.append (List.append qE9_15_1_3 qE9_15_1_4) (List.append qE9_15_1_5 qE9_15_2_0)) (List.append (List.append qE9_15_2_1 qE9_15_2_2) (List.append qE9_15_2_3 (List.append qE9_15_2_4 qE9_15_2_5)))))
theorem vE9_15 : Checked 9 aE9_15 qE9_15 := (join (join (join (join vE9_15_0_0 vE9_15_0_1) (join vE9_15_0_2 vE9_15_0_3)) (join (join vE9_15_0_4 vE9_15_0_5) (join vE9_15_1_0 (join vE9_15_1_1 vE9_15_1_2)))) (join (join (join vE9_15_1_3 vE9_15_1_4) (join vE9_15_1_5 vE9_15_2_0)) (join (join vE9_15_2_1 vE9_15_2_2) (join vE9_15_2_3 (join vE9_15_2_4 vE9_15_2_5)))))
theorem oE9_15 : output aE9_15 qE9_15 = l9_15 :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
