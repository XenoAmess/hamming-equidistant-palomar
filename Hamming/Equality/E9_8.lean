module
public import Hamming.EqualityLists
public import Hamming.Equality.E9_8_0
public import Hamming.Equality.E9_8_1

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def aE9_8 : Word := [0, 0, 0, 0, 0, 1, 1, 1, 2]
def qE9_8 : Batch := (List.append (List.append (List.append qE9_8_0_0 qE9_8_0_1) (List.append qE9_8_0_2 qE9_8_0_3)) (List.append (List.append qE9_8_0_4 qE9_8_0_5) (List.append qE9_8_1_0 (List.append qE9_8_1_1 qE9_8_1_2))))
theorem vE9_8 : Checked 9 aE9_8 qE9_8 := (join (join (join vE9_8_0_0 vE9_8_0_1) (join vE9_8_0_2 vE9_8_0_3)) (join (join vE9_8_0_4 vE9_8_0_5) (join vE9_8_1_0 (join vE9_8_1_1 vE9_8_1_2))))
theorem oE9_8 : output aE9_8 qE9_8 = l9_8 :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
