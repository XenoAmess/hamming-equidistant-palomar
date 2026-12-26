module
public import Hamming.Equality.L8_14
public import Hamming.Equality.E8_14

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem dL8_14 : choices aL8_14 = qL8_14.map (decode 8) :=
  beq_iff_eq.mp (by decide +kernel)
theorem mL8_14 : tL8_14.all = qE8_14.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
