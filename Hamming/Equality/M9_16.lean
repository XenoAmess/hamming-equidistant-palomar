module
public import Hamming.Equality.L9_16
public import Hamming.Equality.E9_16

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem dL9_16 : choices aL9_16 = qL9_16.map (decode 9) :=
  beq_iff_eq.mp (by decide +kernel)
theorem mL9_16 : tL9_16.all = qE9_16.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
