module
public import Hamming.Exhaust
public import Hamming.Table.R7_4

@[expose] public section
namespace Hamming.Mask
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem cR7_4 : Closed 7 aR7_4 := assembled vR7_4 (by decide +kernel)
end Hamming.Mask
