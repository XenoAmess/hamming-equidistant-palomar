module
public import Hamming.Equality.L9_17
public import Hamming.Equality.E9_17

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem dL9_17 : choices aL9_17 = qL9_17.map (decode 9) :=
  beq_iff_eq.mp (by decide +kernel)
theorem mL9_17 : tL9_17.all = qE9_17.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
