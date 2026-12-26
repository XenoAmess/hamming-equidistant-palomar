module
public import Hamming.Equality.L9_24
public import Hamming.Equality.E9_24

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem dL9_24 : choices aL9_24 = qL9_24.map (decode 9) :=
  beq_iff_eq.mp (by decide +kernel)
theorem mL9_24 : tL9_24.all = qE9_24.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
