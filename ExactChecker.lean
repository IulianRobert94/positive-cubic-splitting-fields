import PrimeCertificates
namespace CubicCertificate
def checkExactOrbit (t h p : ℤ) (roots : List ℤ) (o : ℕ) (i : ℕ) (a : Coeff) : ℕ → Bool
  | 0 => true
  | n+1 => (decide ((tr t h a - 3) % p = 0) == roots.any (fun k => decide (k % (o:ℤ) = i))) &&
           checkExactOrbit t h p roots o (i+1) (step t h 0 a) n

def exactValid (r : Cert) : Bool :=
  let t := r.t
  let h : ℤ := r.h
  let p : ℤ := r.p
  let o := r.period
  let a := xp t h 0 o
  let d : Coeff := ((a.1-1)/p, a.2.1/p, a.2.2/p)
  decide (r.p.Prime ∧ 3 ≤ r.p ∧ 0 < o) &&
  r.roots.contains 0 &&
  r.roots.all (fun k => decide (tr t h (xp t h 0 k) = 3)) &&
  decide ((a.1-1)%p=0 ∧ a.2.1%p=0 ∧ a.2.2%p=0) &&
  decide (((tr t h d)^2-tr t h (mult t h 0 d d))%p ≠ 0) &&
  r.roots.all (fun k => decide (k=0 ∨ tr t h (mult t h 0 (xp t h 0 k) d)%p ≠ 0)) &&
  checkExactOrbit t h p r.roots o 0 (1,0,0) o

end CubicCertificate
