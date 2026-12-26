module
public import Hamming.Equality.L8_6
public import Hamming.Equality.E8_6

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem dL8_6 : choices aL8_6 = qL8_6.map (decode 8) :=
  beq_iff_eq.mp (by decide +kernel)
theorem mL8_6 : tL8_6.all = qE8_6.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
