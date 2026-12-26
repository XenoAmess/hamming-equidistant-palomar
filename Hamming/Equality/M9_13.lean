module
public import Hamming.Equality.L9_13
public import Hamming.Equality.E9_13

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem dL9_13 : choices aL9_13 = qL9_13.map (decode 9) :=
  beq_iff_eq.mp (by decide +kernel)
theorem mL9_13 : tL9_13.all = qE9_13.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
