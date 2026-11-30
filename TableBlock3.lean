import TableData

namespace CubicCertificate
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block15_valid : block15.all exactValid = true := by decide +kernel
theorem block16_valid : block16.all exactValid = true := by decide +kernel
theorem block17_valid : block17.all exactValid = true := by decide +kernel
theorem block18_valid : block18.all exactValid = true := by decide +kernel
theorem block19_valid : block19.all exactValid = true := by decide +kernel

end CubicCertificate
