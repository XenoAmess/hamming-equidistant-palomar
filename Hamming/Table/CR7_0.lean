module
public import Hamming.Exhaust
public import Hamming.Table.R7_0

@[expose] public section
namespace Hamming.Mask
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem cR7_0 : Closed 7 aR7_0 := assembled vR7_0 (by decide +kernel)
end Hamming.Mask
