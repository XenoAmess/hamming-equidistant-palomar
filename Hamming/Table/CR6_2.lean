module
public import Hamming.Exhaust
public import Hamming.Table.R6_2

@[expose] public section
namespace Hamming.Mask
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem cR6_2 : Closed 6 aR6_2 := assembled vR6_2 (by decide +kernel)
end Hamming.Mask
