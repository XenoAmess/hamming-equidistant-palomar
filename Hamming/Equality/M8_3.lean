module
public import Hamming.Equality.L8_3
public import Hamming.Equality.E8_3

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem dL8_3 : choices aL8_3 = qL8_3.map (decode 8) :=
  beq_iff_eq.mp (by decide +kernel)
theorem mL8_3 : tL8_3.all = qE8_3.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
