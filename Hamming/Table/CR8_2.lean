module
public import Hamming.Exhaust
public import Hamming.Table.R8_2

@[expose] public section
namespace Hamming.Mask
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem cR8_2 : Closed 8 aR8_2 := assembled vR8_2 (by decide +kernel)
end Hamming.Mask
