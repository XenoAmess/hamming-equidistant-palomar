module
public import Hamming.Equality.L8_8
public import Hamming.Equality.E8_8

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem dL8_8 : choices aL8_8 = qL8_8.map (decode 8) :=
  beq_iff_eq.mp (by decide +kernel)
theorem mL8_8 : tL8_8.all = qE8_8.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
