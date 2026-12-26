module
public import Hamming.Equality.L7_0
public import Hamming.Equality.E7_0

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem dL7_0 : choices aL7_0 = qL7_0.map (decode 7) :=
  beq_iff_eq.mp (by decide +kernel)
theorem mL7_0 : tL7_0.all = qE7_0.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
