module
public import Hamming.Exhaust
public import Hamming.Table.R6_1

@[expose] public section
namespace Hamming.Mask
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem cR6_1 : Closed 6 aR6_1 := assembled vR6_1 (by decide +kernel)
end Hamming.Mask
