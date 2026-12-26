module
public import Hamming.Equality.L9_23
public import Hamming.Equality.E9_23

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem dL9_23 : choices aL9_23 = qL9_23.map (decode 9) :=
  beq_iff_eq.mp (by decide +kernel)
theorem mL9_23 : tL9_23.all = qE9_23.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
