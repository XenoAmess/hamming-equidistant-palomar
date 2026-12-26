module
public import Hamming.Equality.L9_4
public import Hamming.Equality.E9_4

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem dL9_4 : choices aL9_4 = qL9_4.map (decode 9) :=
  beq_iff_eq.mp (by decide +kernel)
theorem mL9_4 : tL9_4.all = qE9_4.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
