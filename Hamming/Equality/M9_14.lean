module
public import Hamming.Equality.L9_14
public import Hamming.Equality.E9_14

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem dL9_14 : choices aL9_14 = qL9_14.map (decode 9) :=
  beq_iff_eq.mp (by decide +kernel)
theorem mL9_14 : tL9_14.all = qE9_14.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
