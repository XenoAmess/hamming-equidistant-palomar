module
public import Hamming.Equality.L7_3
public import Hamming.Equality.E7_3

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem dL7_3 : choices aL7_3 = qL7_3.map (decode 7) :=
  beq_iff_eq.mp (by decide +kernel)
theorem mL7_3 : tL7_3.all = qE7_3.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
