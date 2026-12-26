module
public import Hamming.Exhaust
public import Hamming.Table.R6_3

@[expose] public section
namespace Hamming.Mask
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem cR6_3 : Closed 6 aR6_3 := assembled vR6_3 (by decide +kernel)
end Hamming.Mask
