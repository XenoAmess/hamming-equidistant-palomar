module
public import Hamming.Equality.L9_1
public import Hamming.Equality.E9_1

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem dL9_1 : choices aL9_1 = qL9_1.map (decode 9) :=
  beq_iff_eq.mp (by decide +kernel)
theorem mL9_1 : tL9_1.all = qE9_1.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
