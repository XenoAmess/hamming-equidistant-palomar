module
public import Hamming.EqualityLists
public import Hamming.Equality.E9_20_0
public import Hamming.Equality.E9_20_1
public import Hamming.Equality.E9_20_2

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def aE9_20 : Word := [0, 0, 0, 1, 1, 1, 2, 3, 4]
def qE9_20 : Batch := (List.append (List.append (List.append (List.append qE9_20_0_0 qE9_20_0_1) (List.append qE9_20_0_2 qE9_20_0_3)) (List.append (List.append qE9_20_0_4 qE9_20_0_5) (List.append qE9_20_1_0 qE9_20_1_1))) (List.append (List.append (List.append qE9_20_1_2 qE9_20_1_3) (List.append qE9_20_1_4 qE9_20_1_5)) (List.append (List.append qE9_20_2_0 qE9_20_2_1) (List.append qE9_20_2_2 qE9_20_2_3))))
theorem vE9_20 : Checked 9 aE9_20 qE9_20 := (join (join (join (join vE9_20_0_0 vE9_20_0_1) (join vE9_20_0_2 vE9_20_0_3)) (join (join vE9_20_0_4 vE9_20_0_5) (join vE9_20_1_0 vE9_20_1_1))) (join (join (join vE9_20_1_2 vE9_20_1_3) (join vE9_20_1_4 vE9_20_1_5)) (join (join vE9_20_2_0 vE9_20_2_1) (join vE9_20_2_2 vE9_20_2_3))))
theorem oE9_20 : output aE9_20 qE9_20 = l9_20 :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
