module
public import Hamming.Equality.L9_7
public import Hamming.Equality.E9_7

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem dL9_7 : choices aL9_7 = qL9_7.map (decode 9) :=
  beq_iff_eq.mp (by decide +kernel)
theorem mL9_7 : tL9_7.all = qE9_7.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
