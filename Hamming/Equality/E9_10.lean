module
public import Hamming.EqualityLists
public import Hamming.Equality.E9_10_0
public import Hamming.Equality.E9_10_1

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def aE9_10 : Word := [0, 0, 0, 0, 0, 1, 1, 2, 3]
def qE9_10 : Batch := (List.append (List.append (List.append qE9_10_0_0 qE9_10_0_1) (List.append qE9_10_0_2 qE9_10_0_3)) (List.append (List.append qE9_10_0_4 qE9_10_0_5) (List.append qE9_10_1_0 (List.append qE9_10_1_1 qE9_10_1_2))))
theorem vE9_10 : Checked 9 aE9_10 qE9_10 := (join (join (join vE9_10_0_0 vE9_10_0_1) (join vE9_10_0_2 vE9_10_0_3)) (join (join vE9_10_0_4 vE9_10_0_5) (join vE9_10_1_0 (join vE9_10_1_1 vE9_10_1_2))))
theorem oE9_10 : output aE9_10 qE9_10 = l9_10 :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
