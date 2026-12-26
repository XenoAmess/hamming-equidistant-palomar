module
public import Hamming.Exhaust
public import Hamming.Table.R7_13

@[expose] public section
namespace Hamming.Mask
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem cR7_13 : Closed 7 aR7_13 := assembled vR7_13 (by decide +kernel)
end Hamming.Mask
