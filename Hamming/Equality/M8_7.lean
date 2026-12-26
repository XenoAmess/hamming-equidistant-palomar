module
public import Hamming.Equality.L8_7
public import Hamming.Equality.E8_7

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem dL8_7 : choices aL8_7 = qL8_7.map (decode 8) :=
  beq_iff_eq.mp (by decide +kernel)
theorem mL8_7 : tL8_7.all = qE8_7.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
