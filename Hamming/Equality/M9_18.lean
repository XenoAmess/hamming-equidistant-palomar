module
public import Hamming.Equality.L9_18
public import Hamming.Equality.E9_18

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem dL9_18 : choices aL9_18 = qL9_18.map (decode 9) :=
  beq_iff_eq.mp (by decide +kernel)
theorem mL9_18 : tL9_18.all = qE9_18.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
