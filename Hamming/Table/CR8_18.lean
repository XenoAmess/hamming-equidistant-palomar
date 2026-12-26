module
public import Hamming.Exhaust
public import Hamming.Table.R8_18

@[expose] public section
namespace Hamming.Mask
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem cR8_18 : Closed 8 aR8_18 := assembled vR8_18 (by decide +kernel)
end Hamming.Mask
