module
public import Hamming.Exhaust
public import Hamming.Table.R8_3

@[expose] public section
namespace Hamming.Mask
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem cR8_3 : Closed 8 aR8_3 := assembled vR8_3 (by decide +kernel)
end Hamming.Mask
