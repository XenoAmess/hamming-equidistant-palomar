module
public import Hamming.Equality.L9_15
public import Hamming.Equality.E9_15

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem dL9_15 : choices aL9_15 = qL9_15.map (decode 9) :=
  beq_iff_eq.mp (by decide +kernel)
theorem mL9_15 : tL9_15.all = qE9_15.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
