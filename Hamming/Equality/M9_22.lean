module
public import Hamming.Equality.L9_22
public import Hamming.Equality.E9_22

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem dL9_22 : choices aL9_22 = qL9_22.map (decode 9) :=
  beq_iff_eq.mp (by decide +kernel)
theorem mL9_22 : tL9_22.all = qE9_22.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
