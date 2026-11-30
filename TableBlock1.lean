import TableData

namespace CubicCertificate
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block5_valid : block5.all exactValid = true := by decide +kernel
theorem block6_valid : block6.all exactValid = true := by decide +kernel
theorem block7_valid : block7.all exactValid = true := by decide +kernel
theorem block8_valid : block8.all exactValid = true := by decide +kernel
theorem block9_valid : block9.all exactValid = true := by decide +kernel

end CubicCertificate
