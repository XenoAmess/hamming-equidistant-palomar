module
public import Hamming.Exhaust
public import Hamming.Table.R8_5

@[expose] public section
namespace Hamming.Mask
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem cR8_5 : Closed 8 aR8_5 := assembled vR8_5 (by decide +kernel)
end Hamming.Mask
