import TableData

namespace CubicCertificate
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem covered : table.map (fun r => (r.t, r.h)) = bounds := by decide +kernel

#print axioms covered

end CubicCertificate
