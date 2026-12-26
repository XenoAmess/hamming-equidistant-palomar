module
public import Hamming.Equality.L7_4
public import Hamming.Equality.E7_4

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem dL7_4 : choices aL7_4 = qL7_4.map (decode 7) :=
  beq_iff_eq.mp (by decide +kernel)
theorem mL7_4 : tL7_4.all = qE7_4.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
