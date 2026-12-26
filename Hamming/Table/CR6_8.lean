module
public import Hamming.Exhaust
public import Hamming.Table.R6_8

@[expose] public section
namespace Hamming.Mask
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem cR6_8 : Closed 6 aR6_8 := assembled vR6_8 (by decide +kernel)
end Hamming.Mask
