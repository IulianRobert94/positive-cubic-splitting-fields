import TableData

namespace CubicCertificate
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem block25_valid : block25.all exactValid = true := by decide +kernel
theorem block26_valid : block26.all exactValid = true := by decide +kernel

end CubicCertificate
