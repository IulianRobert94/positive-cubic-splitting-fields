import TraceIdentities

namespace TraceClassification

theorem twice_e2 (B : M) : 2*e2 B=B.trace^2-(B*B).trace := by
  simp only [e2,Matrix.trace_fin_three,Matrix.mul_apply,Fin.sum_univ_three]
  ring

theorem calculated_e2 (B : M) : (B.trace^2-(B*B).trace)/2=e2 B := by
  rw [←twice_e2];omega

#print axioms calculated_e2
end TraceClassification
