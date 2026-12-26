module
public import Hamming.Equality.L7_7
public import Hamming.Equality.E7_7

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem dL7_7 : choices aL7_7 = qL7_7.map (decode 7) :=
  beq_iff_eq.mp (by decide +kernel)
theorem mL7_7 : tL7_7.all = qE7_7.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
