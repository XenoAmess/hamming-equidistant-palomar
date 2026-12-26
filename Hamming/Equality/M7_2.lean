module
public import Hamming.Equality.L7_2
public import Hamming.Equality.E7_2

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem dL7_2 : choices aL7_2 = qL7_2.map (decode 7) :=
  beq_iff_eq.mp (by decide +kernel)
theorem mL7_2 : tL7_2.all = qE7_2.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
