module
public import Hamming.Exhaust
public import Hamming.Table.R7_3

@[expose] public section
namespace Hamming.Mask
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem cR7_3 : Closed 7 aR7_3 := assembled vR7_3 (by decide +kernel)
end Hamming.Mask
