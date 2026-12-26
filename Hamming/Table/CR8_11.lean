module
public import Hamming.Exhaust
public import Hamming.Table.R8_11

@[expose] public section
namespace Hamming.Mask
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem cR8_11 : Closed 8 aR8_11 := assembled vR8_11 (by decide +kernel)
end Hamming.Mask
