module
public import Hamming.Exhaust
public import Hamming.Table.R7_12

@[expose] public section
namespace Hamming.Mask
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem cR7_12 : Closed 7 aR7_12 := assembled vR7_12 (by decide +kernel)
end Hamming.Mask
