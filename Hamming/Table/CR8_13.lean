module
public import Hamming.Exhaust
public import Hamming.Table.R8_13

@[expose] public section
namespace Hamming.Mask
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem cR8_13 : Closed 8 aR8_13 := assembled vR8_13 (by decide +kernel)
end Hamming.Mask
