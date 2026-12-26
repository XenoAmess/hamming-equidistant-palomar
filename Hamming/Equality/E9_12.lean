module
public import Hamming.EqualityLists
public import Hamming.Equality.E9_12_0
public import Hamming.Equality.E9_12_1

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def aE9_12 : Word := [0, 0, 0, 0, 1, 1, 1, 1, 2]
def qE9_12 : Batch := (List.append (List.append qE9_12_0_0 (List.append qE9_12_0_1 qE9_12_0_2)) (List.append (List.append qE9_12_0_3 qE9_12_0_4) (List.append qE9_12_0_5 qE9_12_1_0)))
theorem vE9_12 : Checked 9 aE9_12 qE9_12 := (join (join vE9_12_0_0 (join vE9_12_0_1 vE9_12_0_2)) (join (join vE9_12_0_3 vE9_12_0_4) (join vE9_12_0_5 vE9_12_1_0)))
theorem oE9_12 : output aE9_12 qE9_12 = l9_12 :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
