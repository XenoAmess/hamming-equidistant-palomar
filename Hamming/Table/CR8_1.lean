module
public import Hamming.Exhaust
public import Hamming.Table.R8_1

@[expose] public section
namespace Hamming.Mask
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem cR8_1 : Closed 8 aR8_1 := assembled vR8_1 (by decide +kernel)
end Hamming.Mask
