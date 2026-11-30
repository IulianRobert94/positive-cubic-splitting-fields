import Mathlib

namespace CubicCertificate

abbrev Coeff := ℤ × ℤ × ℤ

/-- Coordinates in Z[X]/(X³−tX²+(t+h)X−1), reduced coefficientwise modulo m. -/
def mult (t h m : ℤ) (a b : Coeff) : Coeff :=
  let v4 := a.2.2*b.2.2
  let v3 := a.2.1*b.2.2 + a.2.2*b.2.1 + t*v4
  ((a.1*b.1 + v3) % m,
   (a.1*b.2.1 + a.2.1*b.1 + v4 - (t+h)*v3) % m,
   (a.1*b.2.2 + a.2.2*b.1 + a.2.1*b.2.1 + t*v3 - (t+h)*v4) % m)

def step (t h m : ℤ) (a : Coeff) : Coeff :=
  (a.2.2 % m, (a.1 - (t+h)*a.2.2) % m, (a.2.1 + t*a.2.2) % m)

def tr (t h : ℤ) (a : Coeff) := 3*a.1+t*a.2.1+(t*t-2*(t+h))*a.2.2

def xp (t h m k : ℤ) : Coeff :=
  if 0 ≤ k then Nat.iterate (step t h m) k.natAbs (1,0,0)
  else Nat.iterate (mult t h m (t+h,-t,1)) k.natAbs (1,0,0)

structure Cert where
  t : ℤ
  h : ℕ
  p : ℕ
  period : ℕ
  roots : List ℤ
deriving DecidableEq

def checkOrbit (t h p : ℤ) (roots : List ℤ) (o : ℕ) (i : ℕ) (a : Coeff) : ℕ → Bool
  | 0 => true
  | n+1 => (decide ((tr t h a - 3) % p = 0) == roots.any (fun k => decide (k % (o:ℤ) = i))) &&
           checkOrbit t h p roots o (i+1) (step t h p a) n

def valid (r : Cert) : Bool :=
  let t := r.t
  let h : ℤ := r.h
  let p : ℤ := r.p
  let o := r.period
  let a := xp t h (p*p) o
  let d : Coeff := ((a.1-1)/p, a.2.1/p, a.2.2/p)
  decide (r.p.Prime ∧ 3 ≤ r.p ∧ 0 < o) &&
  r.roots.contains 0 &&
  decide ((r.roots.map (fun k => k % (o:ℤ))).Nodup) &&
  r.roots.all (fun k => decide (tr t h (xp t h 0 k) = 3)) &&
  decide ((a.1-1)%p=0 ∧ a.2.1%p=0 ∧ a.2.2%p=0) &&
  decide (((tr t h d)^2-tr t h (mult t h p d d))%p ≠ 0) &&
  r.roots.all (fun k => decide (k=0 ∨ tr t h (mult t h p (xp t h p k) d)%p ≠ 0)) &&
  checkOrbit t h p r.roots o 0 (1,0,0) o

def admissible (t : ℤ) (h : ℕ) : Bool :=
  let s := t+h
  decide (h ∣ 120 ∧ h>0 ∧ -2-2*t-h ≠ 0 ∧ t*t*s*s-4*s^3-4*t^3-27+18*t*s<0)

def bounds : List (ℤ × ℕ) :=
  (List.range 55).flatMap fun i =>
    ((List.range 120).map (·+1)).filterMap fun h =>
      let t : ℤ := (i:ℤ)-27
      if admissible t h then some (t,h) else none

end CubicCertificate
