module
public import Hamming.Exhaust
public import Hamming.Table.R6_10

@[expose] public section
namespace Hamming.Mask
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem cR6_10 : Closed 6 aR6_10 := assembled vR6_10 (by decide +kernel)
end Hamming.Mask
