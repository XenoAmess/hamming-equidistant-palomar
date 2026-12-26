module
public import Hamming.Exhaust
public import Hamming.Table.R6_0

@[expose] public section
namespace Hamming.Mask
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem cR6_0 : Closed 6 aR6_0 := assembled vR6_0 (by decide +kernel)
end Hamming.Mask
