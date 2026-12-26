module
public import Hamming.Equality.L9_10
public import Hamming.Equality.E9_10

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem dL9_10 : choices aL9_10 = qL9_10.map (decode 9) :=
  beq_iff_eq.mp (by decide +kernel)
theorem mL9_10 : tL9_10.all = qE9_10.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
