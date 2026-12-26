module
public import Hamming.Exhaust
public import Hamming.Table.R8_8

@[expose] public section
namespace Hamming.Mask
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem cR8_8 : Closed 8 aR8_8 := assembled vR8_8 (by decide +kernel)
end Hamming.Mask
