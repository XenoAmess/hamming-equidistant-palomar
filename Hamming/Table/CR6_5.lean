module
public import Hamming.Exhaust
public import Hamming.Table.R6_5

@[expose] public section
namespace Hamming.Mask
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem cR6_5 : Closed 6 aR6_5 := assembled vR6_5 (by decide +kernel)
end Hamming.Mask
