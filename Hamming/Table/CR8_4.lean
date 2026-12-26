module
public import Hamming.Exhaust
public import Hamming.Table.R8_4

@[expose] public section
namespace Hamming.Mask
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem cR8_4 : Closed 8 aR8_4 := assembled vR8_4 (by decide +kernel)
end Hamming.Mask
