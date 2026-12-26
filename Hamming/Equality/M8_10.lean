module
public import Hamming.Equality.L8_10
public import Hamming.Equality.E8_10

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem dL8_10 : choices aL8_10 = qL8_10.map (decode 8) :=
  beq_iff_eq.mp (by decide +kernel)
theorem mL8_10 : tL8_10.all = qE8_10.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
