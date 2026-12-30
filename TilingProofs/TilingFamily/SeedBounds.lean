import SeedCalc

namespace Progression.Seed
set_option exponentiation.threshold 3100000
private def E (n : ℕ) := 2^n
private theorem grow {i j : ℕ} (h : i ≤ j) : E i ≤ E j :=
  Nat.pow_le_pow_right (by decide) h
private theorem emul (i j : ℕ) : E i * E j = E (i+j) :=
  (Nat.pow_add 2 i j).symm
private theorem escale (i j : ℕ) : E (i+j) = 2^j * E i := by
  unfold E
  rw [Nat.pow_add,Nat.mul_comm]
private theorem twice (i : ℕ) : E i + E i = E (i+1) := by
  rw [escale, Nat.pow_one,Nat.two_mul]

variable (b : Seed) (t : ℕ) (ht : t ≤ 2^150000)

include ht in
private theorem shift_bound : b.P*t ≤ E 992000 :=
  (Nat.mul_le_mul b.P_high ht).trans (emul 842000 150000).le

private theorem k_low' : E 1000000 ≤ b.k := by
  have h : 3*E 999999 ≤ b.k := b.k_low
  have ee := escale 999999 1
  change E 1000000 = 2 * E 999999 at ee
  omega

private theorem k_high' : b.k ≤ E 1000001 := by
  have h : b.k ≤ 25*E 999996 := b.k_high
  have ee := escale 999996 5
  change E 1000001 = 32 * E 999996 at ee
  omega

theorem K_low : E 1000000 ≤ b.K t :=
  b.k_low'.trans (Nat.le_add_right _ _)

include ht in
private theorem K_high : b.K t ≤ 7*E 999998 := by
  have h : b.k ≤ 25*E 999996 := b.k_high
  have m := (b.shift_bound t ht).trans (grow (show 992000 ≤ 999996 by decide))
  have ee := escale 999996 2
  change E 999998 = 4 * E 999996 at ee
  unfold K
  omega

include ht in
private theorem q_high : b.q t ≤ E 1150003 := by
  have h := (b.shift_bound t ht).trans (grow (show 992000 ≤ 1000002 by decide))
  have r : 2*b.k + b.P*t ≤ E 1000003 := by
    rw [Nat.two_mul]
    exact (Nat.add_le_add ((Nat.add_le_add b.k_high' b.k_high').trans
      (twice 1000001).le) h).trans (twice 1000002).le
  exact (Nat.mul_le_mul ht r).trans (emul 150000 1000003).le

theorem A_low : 1 ≤ b.A t := b.a_low.trans (Nat.le_add_right _ _)

include ht in
theorem A_high : b.A t < 2^1600000 := by
  have h := ((Nat.mul_le_mul b.e_high (b.q_high t ht)).trans
    (emul 430000 1150003).le).trans (grow (show 1580003 ≤ 1599999 by decide))
  exact (Nat.add_lt_add_of_lt_of_le b.a_high h).trans_le (twice 1599999).le

theorem N_low : 2^2000000 ≤ b.N t := by
  have h := Nat.mul_le_mul (b.K_low t) (b.K_low t)
  unfold N
  rw [Nat.pow_two]
  exact ((emul 1000000 1000000).symm.le.trans h).trans (Nat.le_add_left _ _)

include ht in
theorem N_high : b.N t ≤ 2^2000002 := by
  have h : b.A t ≤ E 1999996 :=
    (b.A_high t ht).le.trans (grow (show 1600000 ≤ 1999996 by decide))
  have g : b.K t ^ 2 ≤ 49*E 1999996 := by
    rw [Nat.pow_two]
    apply (Nat.mul_le_mul (b.K_high t ht) (b.K_high t ht)).trans
    rw [Nat.mul_mul_mul_comm,emul]
  have ee := escale 1999996 6
  change E 2000002 = 64 * E 1999996 at ee
  change b.A t + b.K t ^ 2 ≤ E 2000002
  omega

theorem W_low : 2^3000000 ≤ b.W t :=
  (emul 1000000 2000000).symm.le.trans
    (Nat.mul_le_mul (b.K_low t) (b.H_low.trans (Nat.le_add_right _ _)))

include ht in
theorem W_high : b.W t ≤ 2^3000002 := by
  have h := ((Nat.mul_le_mul b.f_high (b.q_high t ht)).trans
    (emul 845000 1150003).le).trans (grow (show 1995003 ≤ 1999999 by decide))
  have j : b.B t ≤ E 2000001 := by
    have hh : b.H ≤ 3*E 1999999 := b.H_high
    have ee := escale 1999999 2
    change E 2000001 = 4 * E 1999999 at ee
    unfold B
    omega
  have k : b.K t ≤ E 1000001 := by
    have g := b.K_high t ht
    have ee := escale 999998 3
    change E 1000001 = 8 * E 999998 at ee
    omega
  exact (Nat.mul_le_mul k j).trans (emul 1000001 2000001).le

end Progression.Seed
