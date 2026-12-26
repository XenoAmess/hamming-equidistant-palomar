module
public import Hamming.Exhaust
public import Hamming.Table.R6_7

@[expose] public section
namespace Hamming.Mask
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem cR6_7 : Closed 6 aR6_7 := assembled vR6_7 (by decide +kernel)
end Hamming.Mask
