module
public import Hamming.Equality.L8_0
public import Hamming.Equality.E8_0

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem dL8_0 : choices aL8_0 = qL8_0.map (decode 8) :=
  beq_iff_eq.mp (by decide +kernel)
theorem mL8_0 : tL8_0.all = qE8_0.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
