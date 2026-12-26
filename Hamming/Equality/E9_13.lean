module
public import Hamming.EqualityLists
public import Hamming.Equality.E9_13_0
public import Hamming.Equality.E9_13_1
public import Hamming.Equality.E9_13_2

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def aE9_13 : Word := [0, 0, 0, 0, 1, 1, 1, 2, 2]
def qE9_13 : Batch := (List.append (List.append (List.append (List.append qE9_13_0_0 qE9_13_0_1) (List.append qE9_13_0_2 qE9_13_0_3)) (List.append (List.append qE9_13_0_4 qE9_13_0_5) (List.append qE9_13_1_0 qE9_13_1_1))) (List.append (List.append (List.append qE9_13_1_2 qE9_13_1_3) (List.append qE9_13_1_4 qE9_13_1_5)) (List.append (List.append qE9_13_2_0 qE9_13_2_1) (List.append qE9_13_2_2 qE9_13_2_3))))
theorem vE9_13 : Checked 9 aE9_13 qE9_13 := (join (join (join (join vE9_13_0_0 vE9_13_0_1) (join vE9_13_0_2 vE9_13_0_3)) (join (join vE9_13_0_4 vE9_13_0_5) (join vE9_13_1_0 vE9_13_1_1))) (join (join (join vE9_13_1_2 vE9_13_1_3) (join vE9_13_1_4 vE9_13_1_5)) (join (join vE9_13_2_0 vE9_13_2_1) (join vE9_13_2_2 vE9_13_2_3))))
theorem oE9_13 : output aE9_13 qE9_13 = l9_13 :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
