module
public import Hamming.Equality.L9_6
public import Hamming.Equality.E9_6

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem dL9_6 : choices aL9_6 = qL9_6.map (decode 9) :=
  beq_iff_eq.mp (by decide +kernel)
theorem mL9_6 : tL9_6.all = qE9_6.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
