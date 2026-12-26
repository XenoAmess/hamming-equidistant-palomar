module
public import Hamming.Equality.L7_5
public import Hamming.Equality.E7_5

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem dL7_5 : choices aL7_5 = qL7_5.map (decode 7) :=
  beq_iff_eq.mp (by decide +kernel)
theorem mL7_5 : tL7_5.all = qE7_5.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
