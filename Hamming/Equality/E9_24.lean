module
public import Hamming.EqualityLists
public import Hamming.Equality.E9_24_0
public import Hamming.Equality.E9_24_1
public import Hamming.Equality.E9_24_2

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def aE9_24 : Word := [0, 0, 1, 1, 2, 2, 3, 3, 4]
def qE9_24 : Batch := (List.append (List.append (List.append (List.append qE9_24_0_0 qE9_24_0_1) (List.append qE9_24_0_2 qE9_24_0_3)) (List.append (List.append qE9_24_0_4 qE9_24_0_5) (List.append qE9_24_1_0 qE9_24_1_1))) (List.append (List.append (List.append qE9_24_1_2 qE9_24_1_3) (List.append qE9_24_1_4 qE9_24_1_5)) (List.append (List.append qE9_24_2_0 qE9_24_2_1) (List.append qE9_24_2_2 (List.append qE9_24_2_3 qE9_24_2_4)))))
theorem vE9_24 : Checked 9 aE9_24 qE9_24 := (join (join (join (join vE9_24_0_0 vE9_24_0_1) (join vE9_24_0_2 vE9_24_0_3)) (join (join vE9_24_0_4 vE9_24_0_5) (join vE9_24_1_0 vE9_24_1_1))) (join (join (join vE9_24_1_2 vE9_24_1_3) (join vE9_24_1_4 vE9_24_1_5)) (join (join vE9_24_2_0 vE9_24_2_1) (join vE9_24_2_2 (join vE9_24_2_3 vE9_24_2_4)))))
theorem oE9_24 : output aE9_24 qE9_24 = l9_24 :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
