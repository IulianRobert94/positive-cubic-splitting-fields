import TableData

namespace CubicCertificate
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block10_valid : block10.all exactValid = true := by decide +kernel
theorem block11_valid : block11.all exactValid = true := by decide +kernel
theorem block12_valid : block12.all exactValid = true := by decide +kernel
theorem block13_valid : block13.all exactValid = true := by decide +kernel
theorem block14_valid : block14.all exactValid = true := by decide +kernel

end CubicCertificate
