module
public import Hamming.Equality.L8_2
public import Hamming.Equality.E8_2

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem dL8_2 : choices aL8_2 = qL8_2.map (decode 8) :=
  beq_iff_eq.mp (by decide +kernel)
theorem mL8_2 : tL8_2.all = qE8_2.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
