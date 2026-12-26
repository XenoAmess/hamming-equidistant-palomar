module
public import Hamming.Equality.L8_13
public import Hamming.Equality.E8_13

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem dL8_13 : choices aL8_13 = qL8_13.map (decode 8) :=
  beq_iff_eq.mp (by decide +kernel)
theorem mL8_13 : tL8_13.all = qE8_13.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
