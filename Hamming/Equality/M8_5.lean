module
public import Hamming.Equality.L8_5
public import Hamming.Equality.E8_5

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem dL8_5 : choices aL8_5 = qL8_5.map (decode 8) :=
  beq_iff_eq.mp (by decide +kernel)
theorem mL8_5 : tL8_5.all = qE8_5.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
