module
public import Hamming.Formula.Invert

@[expose] public section
namespace Hamming.Formula

set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem rebuild9 : (rebuild 9).Perm (Changes.table9.map signature) := by decide +kernel

end Hamming.Formula
