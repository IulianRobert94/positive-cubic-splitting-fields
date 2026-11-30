import TableData

namespace CubicCertificate
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block20_valid : block20.all exactValid = true := by decide +kernel
theorem block21_valid : block21.all exactValid = true := by decide +kernel
theorem block22_valid : block22.all exactValid = true := by decide +kernel
theorem block23_valid : block23.all exactValid = true := by decide +kernel
theorem block24_valid : block24.all exactValid = true := by decide +kernel

end CubicCertificate
