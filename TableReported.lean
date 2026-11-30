import TableData

namespace CubicCertificate
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem reported : (table.flatMap positivePairs).toFinset = seven.toFinset := by decide +kernel

#print axioms reported

end CubicCertificate
