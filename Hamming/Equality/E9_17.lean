module
public import Hamming.EqualityLists
public import Hamming.Equality.E9_17_0
public import Hamming.Equality.E9_17_1

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def aE9_17 : Word := [0, 0, 0, 0, 1, 2, 3, 4, 5]
def qE9_17 : Batch := (List.append (List.append qE9_17_0_0 (List.append qE9_17_0_1 qE9_17_0_2)) (List.append (List.append qE9_17_0_3 qE9_17_0_4) (List.append qE9_17_0_5 qE9_17_1_0)))
theorem vE9_17 : Checked 9 aE9_17 qE9_17 := (join (join vE9_17_0_0 (join vE9_17_0_1 vE9_17_0_2)) (join (join vE9_17_0_3 vE9_17_0_4) (join vE9_17_0_5 vE9_17_1_0)))
theorem oE9_17 : output aE9_17 qE9_17 = l9_17 :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
