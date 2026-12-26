module
public import Hamming.Exhaust
public import Hamming.Table.R6_6

@[expose] public section
namespace Hamming.Mask
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem cR6_6 : Closed 6 aR6_6 := assembled vR6_6 (by decide +kernel)
end Hamming.Mask
