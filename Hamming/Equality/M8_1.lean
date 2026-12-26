module
public import Hamming.Equality.L8_1
public import Hamming.Equality.E8_1

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem dL8_1 : choices aL8_1 = qL8_1.map (decode 8) :=
  beq_iff_eq.mp (by decide +kernel)
theorem mL8_1 : tL8_1.all = qE8_1.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
