module
public import Hamming.Equality.L9_2
public import Hamming.Equality.E9_2

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem dL9_2 : choices aL9_2 = qL9_2.map (decode 9) :=
  beq_iff_eq.mp (by decide +kernel)
theorem mL9_2 : tL9_2.all = qE9_2.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
