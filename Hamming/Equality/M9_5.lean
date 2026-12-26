module
public import Hamming.Equality.L9_5
public import Hamming.Equality.E9_5

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem dL9_5 : choices aL9_5 = qL9_5.map (decode 9) :=
  beq_iff_eq.mp (by decide +kernel)
theorem mL9_5 : tL9_5.all = qE9_5.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
