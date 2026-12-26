module
public import Hamming.Formula.Invert

@[expose] public section
namespace Hamming.Formula

set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem rebuild7 : (rebuild 7).Perm (Changes.table7.map signature) := by decide +kernel

end Hamming.Formula
