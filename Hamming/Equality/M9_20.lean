module
public import Hamming.Equality.L9_20
public import Hamming.Equality.E9_20

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem dL9_20 : choices aL9_20 = qL9_20.map (decode 9) :=
  beq_iff_eq.mp (by decide +kernel)
theorem mL9_20 : tL9_20.all = qE9_20.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
