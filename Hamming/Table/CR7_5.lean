module
public import Hamming.Exhaust
public import Hamming.Table.R7_5

@[expose] public section
namespace Hamming.Mask
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem cR7_5 : Closed 7 aR7_5 := assembled vR7_5 (by decide +kernel)
end Hamming.Mask
