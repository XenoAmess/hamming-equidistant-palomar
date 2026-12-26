module
public import Hamming.Equality.L9_21
public import Hamming.Equality.E9_21

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem dL9_21 : choices aL9_21 = qL9_21.map (decode 9) :=
  beq_iff_eq.mp (by decide +kernel)
theorem mL9_21 : tL9_21.all = qE9_21.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
