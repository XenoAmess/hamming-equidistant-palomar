module
public import Hamming.Equality.L8_9
public import Hamming.Equality.E8_9

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem dL8_9 : choices aL8_9 = qL8_9.map (decode 8) :=
  beq_iff_eq.mp (by decide +kernel)
theorem mL8_9 : tL8_9.all = qE8_9.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
