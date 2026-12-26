module
public import Hamming.Equality.L8_17
public import Hamming.Equality.E8_17

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem dL8_17 : choices aL8_17 = qL8_17.map (decode 8) :=
  beq_iff_eq.mp (by decide +kernel)
theorem mL8_17 : tL8_17.all = qE8_17.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
