module
public import Hamming.Formula.Check

@[expose] public section
namespace Hamming.Formula

set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem agrees8 : agrees 8 = true := by decide +kernel

end Hamming.Formula
