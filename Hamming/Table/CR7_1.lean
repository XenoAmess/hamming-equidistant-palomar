module
public import Hamming.Exhaust
public import Hamming.Table.R7_1

@[expose] public section
namespace Hamming.Mask
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem cR7_1 : Closed 7 aR7_1 := assembled vR7_1 (by decide +kernel)
end Hamming.Mask
