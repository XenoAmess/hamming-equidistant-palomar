module
public import Hamming.Equality.L9_12
public import Hamming.Equality.E9_12

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem dL9_12 : choices aL9_12 = qL9_12.map (decode 9) :=
  beq_iff_eq.mp (by decide +kernel)
theorem mL9_12 : tL9_12.all = qE9_12.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
