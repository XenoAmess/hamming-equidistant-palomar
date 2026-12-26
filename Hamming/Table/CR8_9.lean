module
public import Hamming.Exhaust
public import Hamming.Table.R8_9

@[expose] public section
namespace Hamming.Mask
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem cR8_9 : Closed 8 aR8_9 := assembled vR8_9 (by decide +kernel)
end Hamming.Mask
