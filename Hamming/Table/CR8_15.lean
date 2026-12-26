module
public import Hamming.Exhaust
public import Hamming.Table.R8_15

@[expose] public section
namespace Hamming.Mask
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem cR8_15 : Closed 8 aR8_15 := assembled vR8_15 (by decide +kernel)
end Hamming.Mask
