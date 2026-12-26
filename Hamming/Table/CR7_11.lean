module
public import Hamming.Exhaust
public import Hamming.Table.R7_11

@[expose] public section
namespace Hamming.Mask
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem cR7_11 : Closed 7 aR7_11 := assembled vR7_11 (by decide +kernel)
end Hamming.Mask
