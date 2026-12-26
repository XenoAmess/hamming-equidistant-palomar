module
public import Hamming.Exhaust
public import Hamming.Table.R7_2

@[expose] public section
namespace Hamming.Mask
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem cR7_2 : Closed 7 aR7_2 := assembled vR7_2 (by decide +kernel)
end Hamming.Mask
