module
public import Hamming.EqualityLists
public import Hamming.Equality.E9_9_0
public import Hamming.Equality.E9_9_1

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def aE9_9 : Word := [0, 0, 0, 0, 0, 1, 1, 2, 2]
def qE9_9 : Batch := (List.append (List.append qE9_9_0_0 (List.append qE9_9_0_1 qE9_9_0_2)) (List.append (List.append qE9_9_0_3 qE9_9_0_4) (List.append qE9_9_0_5 qE9_9_1_0)))
theorem vE9_9 : Checked 9 aE9_9 qE9_9 := (join (join vE9_9_0_0 (join vE9_9_0_1 vE9_9_0_2)) (join (join vE9_9_0_3 vE9_9_0_4) (join vE9_9_0_5 vE9_9_1_0)))
theorem oE9_9 : output aE9_9 qE9_9 = l9_9 :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
