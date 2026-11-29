import OMAReductions.R_oeis_a278741_R1

/-! Known factors from Wilfrid Keller's Fermat number factor table
(https://homes.cerias.purdue.edu/~ssw/keller.html) certify indices 25 through 32.
Repeated modular squaring keeps every intermediate small. -/

namespace OMA.R_oeis_a278741_R1_H1_R1

lemma residue (d i : ℕ) :
    (2 ^ (2 ^ i) : ℕ) % d = (fun x : ℕ => (x * x) % d)^[i] (2 % d) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', Nat.pow_succ 2 i, pow_mul, pow_two, Nat.mul_mod, ih]

lemma factor_certificate (i d : ℕ) (hd : 2 ≤ d) (hs : d ≤ 2 ^ 100)
    (hi : 7 ≤ i) (h : (fun x : ℕ => (x * x) % d)^[i] (2 % d) + 1 = d) :
    ¬ (2 ^ 2 ^ i + 1 : ℕ).Prime := by
  apply OMA.R_oeis_a278741_R1.not_prime_of_mod (f := d)
  · rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < d), residue, h, Nat.mod_self]
  · exact hd
  · have he : 100 ≤ 2 ^ i := le_trans (by decide : 100 ≤ 2 ^ 7)
        (Nat.pow_le_pow_right (by decide) hi)
    have hn := Nat.pow_le_pow_right (n := 2) (by decide) he
    omega

/-- The remaining Fermat number at index 20 is composite. -/
def H1 : Prop := ¬ (2 ^ 2 ^ 20 + 1 : ℕ).Prime

/-- The remaining Fermat number at index 24 is composite. -/
def H2 : Prop := ¬ (2 ^ 2 ^ 24 + 1 : ℕ).Prime

theorem main : H1 → H2 → OMA.R_oeis_a278741_R1.H1 := by
  intro h20 h24 i lo hi h21 h22 h23
  have cases : i = 20 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h20
  · exact h24
  · exact factor_certificate 25 25991531462657 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact factor_certificate 26 76861124116481 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact factor_certificate 27 151413703311361 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact factor_certificate 28 1766730974551267606529 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact factor_certificate 29 2405286912458753 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact factor_certificate 30 640126220763137 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact factor_certificate 31 46931635677864055013377 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact factor_certificate 32 25409026523137 (by decide) (by decide) (by decide) (by decide +kernel)

end OMA.R_oeis_a278741_R1_H1_R1
