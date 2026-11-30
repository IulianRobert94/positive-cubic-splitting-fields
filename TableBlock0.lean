import TableData

namespace CubicCertificate
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block0_valid : block0.all exactValid = true := by decide +kernel
theorem block1_valid : block1.all exactValid = true := by decide +kernel
theorem block2_valid : block2.all exactValid = true := by decide +kernel
theorem block3_valid : block3.all exactValid = true := by decide +kernel
theorem block4_valid : block4.all exactValid = true := by decide +kernel

end CubicCertificate
