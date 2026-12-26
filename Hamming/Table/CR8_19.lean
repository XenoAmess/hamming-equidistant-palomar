module
public import Hamming.Exhaust
public import Hamming.Table.R8_19

@[expose] public section
namespace Hamming.Mask
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem cR8_19 : Closed 8 aR8_19 := assembled vR8_19 (by decide +kernel)
end Hamming.Mask
