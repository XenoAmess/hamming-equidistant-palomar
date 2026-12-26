module
public import Hamming.Equality.L9_3
public import Hamming.Equality.E9_3

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem dL9_3 : choices aL9_3 = qL9_3.map (decode 9) :=
  beq_iff_eq.mp (by decide +kernel)
theorem mL9_3 : tL9_3.all = qE9_3.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
