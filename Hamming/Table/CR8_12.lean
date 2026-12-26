module
public import Hamming.Exhaust
public import Hamming.Table.R8_12

@[expose] public section
namespace Hamming.Mask
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem cR8_12 : Closed 8 aR8_12 := assembled vR8_12 (by decide +kernel)
end Hamming.Mask
