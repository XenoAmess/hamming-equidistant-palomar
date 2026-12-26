module
public import Hamming.Exhaust
public import Hamming.Table.R8_14

@[expose] public section
namespace Hamming.Mask
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem cR8_14 : Closed 8 aR8_14 := assembled vR8_14 (by decide +kernel)
end Hamming.Mask
