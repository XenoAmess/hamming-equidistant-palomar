module
public import Hamming.Exhaust
public import Hamming.Table.R8_6

@[expose] public section
namespace Hamming.Mask
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem cR8_6 : Closed 8 aR8_6 := assembled vR8_6 (by decide +kernel)
end Hamming.Mask
