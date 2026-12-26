module
public import Hamming.Exhaust
public import Hamming.Table.R8_0

@[expose] public section
namespace Hamming.Mask
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem cR8_0 : Closed 8 aR8_0 := assembled vR8_0 (by decide +kernel)
end Hamming.Mask
