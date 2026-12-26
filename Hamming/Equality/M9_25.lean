module
public import Hamming.Equality.L9_25
public import Hamming.Equality.E9_25

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem dL9_25 : choices aL9_25 = qL9_25.map (decode 9) :=
  beq_iff_eq.mp (by decide +kernel)
theorem mL9_25 : tL9_25.all = qE9_25.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
