module
public import Hamming.Equality.L8_12
public import Hamming.Equality.E8_12

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem dL8_12 : choices aL8_12 = qL8_12.map (decode 8) :=
  beq_iff_eq.mp (by decide +kernel)
theorem mL8_12 : tL8_12.all = qE8_12.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
