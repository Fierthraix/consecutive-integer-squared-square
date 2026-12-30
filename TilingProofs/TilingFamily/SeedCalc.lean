import Seed
import Mathlib.Tactic.Ring

namespace Progression.Seed
variable (b : Seed)

/- All arithmetic below is symbolic. No reduction of the seed is needed. -/
def q (t : ℕ) := t*(2*b.k+b.P*t)
def K (t : ℕ) := b.k + b.P*t
def A (t : ℕ) := b.a + b.e*b.q t
def B (t : ℕ) := b.H + b.f*b.q t
def N (t : ℕ) := b.A t + (b.K t)^2
def W (t : ℕ) := b.K t * b.B t

theorem area (t : ℕ) :
    6 * (b.W t * b.W t) + b.A t*(b.A t+1)*(2*b.A t+1) =
      b.N t*(b.N t+1)*(2*b.N t+1) := by
  have sq : b.K t ^ 2 = b.k^2 + b.P*b.q t := by unfold K q; ring
  have shift :
      12*b.B t^2+1 = 3*(2*b.A t+b.K t^2+1)^2+(b.K t^2)^2 := by
    unfold A B
    rw [sq]
    calc
      _ = (12*b.H^2+1) + (24*b.H*b.f)*b.q t + (12*b.f^2)*b.q t^2 := by ring
      _ = _ := by rw [b.constant,b.linear,b.quadratic]; ring
  apply Nat.eq_of_mul_eq_mul_left (by decide : (0:ℕ)<2)
  apply Nat.add_right_cancel (m:=b.K t^2)
  unfold W N
  calc
    _ = b.K t^2*(12*b.B t^2+1) + 2*b.A t*(b.A t+1)*(2*b.A t+1) := by ring
    _ = _ := by rw [shift]; ring

theorem count (t : ℕ) : b.N t + 1 - (b.A t + 1) = b.K t ^ 2 := by
  unfold N
  omega

theorem distinct {s t : ℕ} (h : s < t) :
    b.N s + 1 - (b.A s + 1) < b.N t + 1 - (b.A t + 1) := by
  rw [count,count]
  exact Nat.pow_lt_pow_left (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left h b.P_low) b.k) (by decide)

end Progression.Seed
