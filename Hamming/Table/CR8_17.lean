module
public import Hamming.Exhaust
public import Hamming.Table.R8_17

@[expose] public section
namespace Hamming.Mask
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem cR8_17 : Closed 8 aR8_17 := assembled vR8_17 (by decide +kernel)
end Hamming.Mask
