module
public import Hamming.Equality.L9_11
public import Hamming.Equality.E9_11

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem dL9_11 : choices aL9_11 = qL9_11.map (decode 9) :=
  beq_iff_eq.mp (by decide +kernel)
theorem mL9_11 : tL9_11.all = qE9_11.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
