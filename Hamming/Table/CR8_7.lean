module
public import Hamming.Exhaust
public import Hamming.Table.R8_7

@[expose] public section
namespace Hamming.Mask
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem cR8_7 : Closed 8 aR8_7 := assembled vR8_7 (by decide +kernel)
end Hamming.Mask
