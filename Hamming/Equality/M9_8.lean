module
public import Hamming.Equality.L9_8
public import Hamming.Equality.E9_8

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem dL9_8 : choices aL9_8 = qL9_8.map (decode 9) :=
  beq_iff_eq.mp (by decide +kernel)
theorem mL9_8 : tL9_8.all = qE9_8.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
