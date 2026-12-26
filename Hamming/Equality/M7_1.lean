module
public import Hamming.Equality.L7_1
public import Hamming.Equality.E7_1

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem dL7_1 : choices aL7_1 = qL7_1.map (decode 7) :=
  beq_iff_eq.mp (by decide +kernel)
theorem mL7_1 : tL7_1.all = qE7_1.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
