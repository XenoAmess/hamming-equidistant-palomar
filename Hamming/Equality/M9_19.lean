module
public import Hamming.Equality.L9_19
public import Hamming.Equality.E9_19

@[expose] public section
namespace Hamming.Equality
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem dL9_19 : choices aL9_19 = qL9_19.map (decode 9) :=
  beq_iff_eq.mp (by decide +kernel)
theorem mL9_19 : tL9_19.all = qE9_19.map Prod.fst :=
  beq_iff_eq.mp (by decide +kernel)
end Hamming.Equality
