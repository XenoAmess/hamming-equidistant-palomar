module
public import Hamming.Equality.L9_9
public import Hamming.Equality.E9_9

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem dL9_9 : choices aL9_9 = qL9_9.map (decode 9) :=
  beq_iff_eq.mp (by decide +kernel)
theorem mL9_9 : tL9_9.all = qE9_9.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
