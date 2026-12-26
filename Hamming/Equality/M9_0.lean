module
public import Hamming.Equality.L9_0
public import Hamming.Equality.E9_0

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem dL9_0 : choices aL9_0 = qL9_0.map (decode 9) :=
  beq_iff_eq.mp (by decide +kernel)
theorem mL9_0 : tL9_0.all = qE9_0.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
