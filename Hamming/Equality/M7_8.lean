module
public import Hamming.Equality.L7_8
public import Hamming.Equality.E7_8

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem dL7_8 : choices aL7_8 = qL7_8.map (decode 7) :=
  beq_iff_eq.mp (by decide +kernel)
theorem mL7_8 : tL7_8.all = qE7_8.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
