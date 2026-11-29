import OMAStatements.S_oeis_a336344

namespace OMA.R_oeis_a336344_R1
open OMA.S_oeis_a336344

/-- Every odd numerator from 71 onward admits a witness. -/
def H1 : Prop := ∀ n : ℕ, 71 ≤ n → Odd n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧
    cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k

/-- Every numerator congruent to two modulo four from 71 onward admits a witness. -/
def H2 : Prop := ∀ n : ℕ, 71 ≤ n → n % 4 = 2 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧
    cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k

/-- An integer at least two is a one-digit continued fraction. -/
lemma terminal (a : ℕ) (ha : 2 ≤ a) :
    0 < 1 ∧ 1 < a ∧ Nat.gcd a 1 = 1 ∧ cfLen a 1 = 1 := by
  refine ⟨by decide, ha, Nat.gcd_one_right _, ?_⟩
  rw [cfLen, Nat.mod_one, cfLen]

/-- Prepending a positive quotient preserves coprimality and adds one digit. -/
lemma prepend (q : ℕ) (hq : 0 < q) {a b l : ℕ}
    (h : 0 < b ∧ b < a ∧ Nat.gcd a b = 1 ∧ cfLen a b = l) :
    0 < a ∧ a < q*a+b ∧ Nat.gcd (q*a+b) a = 1 ∧ cfLen (q*a+b) a = l+1 := by
  obtain ⟨hb, hba, hg, hl⟩ := h
  have hm : (q*a+b) % a = b := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hba]
  refine ⟨by omega, by nlinarith [Nat.mul_le_mul_right a hq], ?_, ?_⟩
  · rw [Nat.gcd_comm, Nat.gcd_rec, hm, Nat.gcd_comm, hg]
  · obtain ⟨u, hu⟩ : ∃ u, a = u+1 := ⟨a-1, by omega⟩
    rw [hu, cfLen, ← hu, hm, hl]

lemma residue0 (t : ℕ) :
    1 ≤ (8*t+17) ∧ (8*t+17) ≤ (16*t+32) ∧ Nat.gcd (16*t+32) (8*t+17) = 1 ∧
    cfLen ((16*t+32)^2) ((8*t+17)^2) = 2 * cfLen (16*t+32) (8*t+17) := by
  have small0 := terminal 2 (by decide)
  have small1 := prepend (7+4*t) (by omega) small0
  have small2 := prepend (1) (by omega) small1
  have small3 := prepend (1) (by omega) small2
  have small : cfLen (16*t+32) (8*t+17) = 4 := by
    convert small3.2.2.2 using 1
    congr 1 <;> ring
  have square0 := terminal 3 (by decide)
  have square1 := prepend (1) (by omega) square0
  have square2 := prepend (1+t) (by omega) square1
  have square3 := prepend (3) (by omega) square2
  have square4 := prepend (5) (by omega) square3
  have square5 := prepend (1+t) (by omega) square4
  have square6 := prepend (1) (by omega) square5
  have square7 := prepend (3) (by omega) square6
  have square : cfLen ((16*t+32)^2) ((8*t+17)^2) = 8 := by
    convert square7.2.2.2 using 1
    congr 1 <;> ring
  have coprime : Nat.gcd (16*t+32) (8*t+17) = 1 := by
    convert small3.2.2.1 using 1
    congr 1 <;> ring
  exact ⟨by omega, by omega, coprime, by rw [small, square]⟩

lemma residue4 (t : ℕ) :
    1 ≤ (8*t+17) ∧ (8*t+17) ≤ (16*t+36) ∧ Nat.gcd (16*t+36) (8*t+17) = 1 ∧
    cfLen ((16*t+36)^2) ((8*t+17)^2) = 2 * cfLen (16*t+36) (8*t+17) := by
  have small0 := terminal 2 (by decide)
  have small1 := prepend (8+4*t) (by omega) small0
  have small2 := prepend (2) (by omega) small1
  have small : cfLen (16*t+36) (8*t+17) = 3 := by
    convert small2.2.2.2 using 1
    congr 1 <;> ring
  have square0 := terminal 4 (by decide)
  have square1 := prepend (1+t) (by omega) square0
  have square2 := prepend (1) (by omega) square1
  have square3 := prepend (15) (by omega) square2
  have square4 := prepend (2+t) (by omega) square3
  have square5 := prepend (4) (by omega) square4
  have square : cfLen ((16*t+36)^2) ((8*t+17)^2) = 6 := by
    convert square5.2.2.2 using 1
    congr 1 <;> ring
  have coprime : Nat.gcd (16*t+36) (8*t+17) = 1 := by
    convert small2.2.2.1 using 1
    congr 1 <;> ring
  exact ⟨by omega, by omega, coprime, by rw [small, square]⟩

lemma residue8 (t : ℕ) :
    1 ≤ (8*t+11) ∧ (8*t+11) ≤ (16*t+24) ∧ Nat.gcd (16*t+24) (8*t+11) = 1 ∧
    cfLen ((16*t+24)^2) ((8*t+11)^2) = 2 * cfLen (16*t+24) (8*t+11) := by
  have small0 := terminal 2 (by decide)
  have small1 := prepend (5+4*t) (by omega) small0
  have small2 := prepend (2) (by omega) small1
  have small : cfLen (16*t+24) (8*t+11) = 3 := by
    convert small2.2.2.2 using 1
    congr 1 <;> ring
  have square0 := terminal 4 (by decide)
  have square1 := prepend (1+t) (by omega) square0
  have square2 := prepend (5) (by omega) square1
  have square3 := prepend (3) (by omega) square2
  have square4 := prepend (1+t) (by omega) square3
  have square5 := prepend (4) (by omega) square4
  have square : cfLen ((16*t+24)^2) ((8*t+11)^2) = 6 := by
    convert square5.2.2.2 using 1
    congr 1 <;> ring
  have coprime : Nat.gcd (16*t+24) (8*t+11) = 1 := by
    convert small2.2.2.1 using 1
    congr 1 <;> ring
  exact ⟨by omega, by omega, coprime, by rw [small, square]⟩

lemma residue12 (t : ℕ) :
    1 ≤ (8*t+23) ∧ (8*t+23) ≤ (16*t+44) ∧ Nat.gcd (16*t+44) (8*t+23) = 1 ∧
    cfLen ((16*t+44)^2) ((8*t+23)^2) = 2 * cfLen (16*t+44) (8*t+23) := by
  have small0 := terminal 2 (by decide)
  have small1 := prepend (10+4*t) (by omega) small0
  have small2 := prepend (1) (by omega) small1
  have small3 := prepend (1) (by omega) small2
  have small : cfLen (16*t+44) (8*t+23) = 4 := by
    convert small3.2.2.2 using 1
    congr 1 <;> ring
  have square0 := terminal 3 (by decide)
  have square1 := prepend (1) (by omega) square0
  have square2 := prepend (2+t) (by omega) square1
  have square3 := prepend (15) (by omega) square2
  have square4 := prepend (1) (by omega) square3
  have square5 := prepend (1+t) (by omega) square4
  have square6 := prepend (1) (by omega) square5
  have square7 := prepend (3) (by omega) square6
  have square : cfLen ((16*t+44)^2) ((8*t+23)^2) = 8 := by
    convert square7.2.2.2 using 1
    congr 1 <;> ring
  have coprime : Nat.gcd (16*t+44) (8*t+23) = 1 := by
    convert small3.2.2.1 using 1
    congr 1 <;> ring
  exact ⟨by omega, by omega, coprime, by rw [small, square]⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a336344.main := by
  intro oddCase twiceOdd n hn
  by_cases ho : Odd n
  · exact oddCase n hn ho
  by_cases ht : n % 4 = 2
  · exact twiceOdd n hn ht
  have even := Nat.not_odd_iff_even.mp ho
  obtain ⟨j, hj⟩ := even
  have residues : n % 16 = 0 ∨ n % 16 = 4 ∨ n % 16 = 8 ∨ n % 16 = 12 := by omega
  rcases residues with h | h | h | h
  · let t := (n - 32) / 16
    have eqn : n = 16*t+32 := by dsimp [t]; omega
    exact eqn ▸ ⟨8*t+17, residue0 t⟩
  · let t := (n - 36) / 16
    have eqn : n = 16*t+36 := by dsimp [t]; omega
    exact eqn ▸ ⟨8*t+17, residue4 t⟩
  · let t := (n - 24) / 16
    have eqn : n = 16*t+24 := by dsimp [t]; omega
    exact eqn ▸ ⟨8*t+11, residue8 t⟩
  · let t := (n - 44) / 16
    have eqn : n = 16*t+44 := by dsimp [t]; omega
    exact eqn ▸ ⟨8*t+23, residue12 t⟩

end OMA.R_oeis_a336344_R1
