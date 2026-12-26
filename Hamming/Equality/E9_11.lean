module
public import Hamming.EqualityLists
public import Hamming.Equality.E9_11_0
public import Hamming.Equality.E9_11_1

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def aE9_11 : Word := [0, 0, 0, 0, 0, 1, 2, 3, 4]
def qE9_11 : Batch := (List.append (List.append (List.append qE9_11_0_0 qE9_11_0_1) (List.append qE9_11_0_2 qE9_11_0_3)) (List.append (List.append qE9_11_0_4 qE9_11_0_5) (List.append qE9_11_1_0 qE9_11_1_1)))
theorem vE9_11 : Checked 9 aE9_11 qE9_11 := (join (join (join vE9_11_0_0 vE9_11_0_1) (join vE9_11_0_2 vE9_11_0_3)) (join (join vE9_11_0_4 vE9_11_0_5) (join vE9_11_1_0 vE9_11_1_1)))
theorem oE9_11 : output aE9_11 qE9_11 = l9_11 :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
