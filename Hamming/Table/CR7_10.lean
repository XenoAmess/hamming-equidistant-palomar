module
public import Hamming.Exhaust
public import Hamming.Table.R7_10

@[expose] public section
namespace Hamming.Mask
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem cR7_10 : Closed 7 aR7_10 := assembled vR7_10 (by decide +kernel)
end Hamming.Mask
