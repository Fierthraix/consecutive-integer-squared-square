import Std

/- A minimal Lean 4.36 Bézout interface for the two source files using
Lean 4.37's Nat.extendedGcd. No external or native computation is used. -/
namespace Nat
structure AuditCoefficients where
  coeffA : Int
  coeffB : Int

def extendedGcd (a b : Nat) : AuditCoefficients :=
  if _h : a = 0 then ⟨0,1⟩ else
    let w := extendedGcd (b%a) a
    ⟨w.coeffB - ((b/a : Nat) : Int) * w.coeffA, w.coeffA⟩
termination_by a
decreasing_by exact Nat.mod_lt b (Nat.pos_of_ne_zero _h)

theorem extendedGcd_bezout (a b : Nat) :
    (Nat.gcd a b : Int) = a * (extendedGcd a b).coeffA + b * (extendedGcd a b).coeffB := by
  induction a,b using Nat.gcd.induction with
  | H0 b => simp [extendedGcd]
  | H1 a b ha ih =>
    have hd := congrArg (fun k : Nat => (k : Int)) (Nat.mod_add_div b a)
    simp only [Int.natCast_add, Int.natCast_mul] at hd
    rw [Nat.gcd_rec a b, ih, extendedGcd.eq_def a b, dite_eq_right (Nat.ne_of_gt ha)]
    let s := (extendedGcd (b%a) a).coeffA
    let t := (extendedGcd (b%a) a).coeffB
    change ((b%a : Nat) : Int)*s + a*t = a * (t - ((b/a : Nat) : Int) * s) + b*s
    have h := congrArg (fun i : Int => i*s) hd
    simp only [Int.add_mul,Int.mul_assoc] at h
    rw [Int.mul_sub]
    omega
end Nat
