module
public import Hamming.Exhaust
public import Hamming.Table.R6_4

@[expose] public section
namespace Hamming.Mask
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem cR6_4 : Closed 6 aR6_4 := assembled vR6_4 (by decide +kernel)
end Hamming.Mask
