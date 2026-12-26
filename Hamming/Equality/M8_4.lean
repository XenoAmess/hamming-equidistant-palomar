module
public import Hamming.Equality.L8_4
public import Hamming.Equality.E8_4

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem dL8_4 : choices aL8_4 = qL8_4.map (decode 8) :=
  beq_iff_eq.mp (by decide +kernel)
theorem mL8_4 : tL8_4.all = qE8_4.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
