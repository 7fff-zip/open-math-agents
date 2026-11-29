import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R3
import Mathlib.Tactic

open scoped BigOperators Classical

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R3_H2_R1

/-- The contribution mandated by a new prime exponent exceeds the tail allowed when the first leaf is absent. -/
private theorem ratio_lower {x : ℚ} {q : ℕ} (hx : 4 ≤ x) (hq : 2 ≤ q) :
    1 + 1/(2*x) ≤ (1+1/x)/(1+1/x^q) := by
  have hx0 : 0 < x := by linarith
  have hpower : x^2 ≤ x^q := pow_le_pow_right₀ (by linarith) hq
  have hi : 1/x^q ≤ 1/x^2 := one_div_le_one_div_of_le (by positivity) hpower
  have hid : 1+1/x - (1+1/(2*x))*(1+1/x^2) = (x^2-2*x-1)/(2*x^3) := by
    field_simp [hx0.ne'] <;> ring
  have hn : 0 ≤ (x^2-2*x-1)/(2*x^3) :=
    div_nonneg (by nlinarith [sq_nonneg (x-2)]) (by positivity)
  apply (le_div_iff₀ (by positivity : 0 < 1+1/x^q)).2
  calc
    (1+1/(2*x))*(1+1/x^q) ≤ (1+1/(2*x))*(1+1/x^2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ 1+1/x := by linarith

/-- An odd-exponent Mersenne leaf spectrum with sufficient mass must start at index zero. -/
private theorem first_leaf {v : ℕ} (hv : 4 ≤ v) {T : Finset ℕ}
    (h : 1+1/(v:ℚ) ≤ ∏ j ∈ T, (((v:ℚ)*4^j) / ((v:ℚ)*4^j-2))) : 0 ∈ T := by
  classical
  by_contra h0
  have hj : ∀ j ∈ T, 1 ≤ j := by
    intro j hj
    exact Nat.one_le_iff_ne_zero.mpr (fun e => h0 (e ▸ hj))
  have hsize : 2+2 ≤ v*4^1 := by omega
  have tail := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.geom_bound
    (z:=4) (c:=2) (v:=v) (by decide) T.card T 1 rfl hsize hj
  have hcap : 1+1/(v:ℚ) ≤ ((v:ℚ)*4)/((v:ℚ)*4-3) :=
    h.trans (by norm_num at tail ⊢ <;> exact tail)
  have hvq : (4:ℚ) ≤ v := by exact_mod_cast hv
  have hv0 : 0 < (v:ℚ) := by linarith
  have hd : 0 < (v:ℚ)*4-3 := by linarith
  have hgap : 1+1/(v:ℚ)-((v:ℚ)*4)/((v:ℚ)*4-3) =
      ((v:ℚ)-3)/((v:ℚ)*((v:ℚ)*4-3)) := by
    field_simp [hv0.ne',hd.ne'] <;> ring
  have : 0 < ((v:ℚ)-3)/((v:ℚ)*((v:ℚ)*4-3)) :=
    div_pos (by linarith) (mul_pos hv0 hd)
  linarith

/-- Disjoint Mersenne leaf spectra for the cyclotomic factors, outside the factors using a share of the five-adic budget. -/
def H1 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    Even (padicValNat 2 n) → 128 ≤ padicValNat 2 n →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    ∀ b : ℕ, 2 ≤ b → Even b → b ∣ padicValNat 2 n → Odd (padicValNat 2 n / b) →
      let Q := (padicValNat 2 n / b).primeFactors.filter (fun q => ¬ q ∣ 2^(padicValNat 2 n)+1)
      ∃ E : Finset ℕ, E ⊆ Q ∧ E.card ≤ (if 8 ≤ b ∧ 4 ∣ b then 1 else 2) ∧
        ∃ T : ℕ → Finset ℕ,
          (∀ q ∈ Q \ E, ∀ r ∈ Q \ E, q ≠ r → Disjoint (T q) (T r)) ∧
          ∀ q ∈ Q \ E,
            (∀ j ∈ T q, (2^(b+1+2*j)-1).Prime ∧ 2^(b+1+2*j)-1 ∣ n) ∧
            (1 + 1/(2:ℚ)^b) / (1 + 1/((2:ℚ)^b)^q) ≤
              ∏ j ∈ T q, ((((2^(b+1):ℕ):ℚ)*4^j) / (((2^(b+1):ℕ):ℚ)*4^j-2))

/-- Bound the remaining primes after applying the leaf count at every even divisor with odd cofactor. -/
def H2 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    Even (padicValNat 2 n) → 128 ≤ padicValNat 2 n →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ b : ℕ, 2 ≤ b → Even b → b ∣ padicValNat 2 n → Odd (padicValNat 2 n / b) →
      let Q := (padicValNat 2 n / b).primeFactors.filter (fun q => ¬ q ∣ 2^(padicValNat 2 n)+1)
      Q.card ≤ (if 8 ≤ b ∧ 4 ∣ b then 1 else 2) +
        (if (2^(b+1)-1).Prime ∧ 2^(b+1)-1 ∣ n then 1 else 0)) →
    ∀ q : ℕ, q.Prime → q ∣ padicValNat 2 n → ¬ q ∣ 2 ^ padicValNat 2 n + 1 → q ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R3.H2 := by
  classical
  intro structureHyp boundHyp
  obtain ⟨B,hB⟩ := boundHyp
  refine ⟨B,?_⟩
  intro n hn hr hf he ha excluded
  refine hB n hn hr hf he ha excluded ?_
  intro b hb hbe hd ho
  dsimp only
  let Q := (padicValNat 2 n / b).primeFactors.filter (fun q => ¬q ∣ 2^(padicValNat 2 n)+1)
  obtain ⟨E,hsub,hcard,T,hdis,hs⟩ := structureHyp n hn hr hf he ha excluded b hb hbe hd ho
  have hx : (4:ℚ) ≤ (2:ℚ)^b := by
    calc (4:ℚ) = 2^2 := by norm_num
         _ ≤ (2:ℚ)^b := pow_le_pow_right₀ (by norm_num) hb
  have hv : 4 ≤ (2:ℕ)^(b+1) := by
    calc 4 = (2:ℕ)^2 := by decide
         _ ≤ 2^(b+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have castV : ((2^(b+1):ℕ):ℚ) = 2*(2:ℚ)^b := by
    push_cast
    rw [pow_succ, mul_comm]
  have zeroMem : ∀ q ∈ Q \ E, 0 ∈ T q := by
    intro q hq
    have hQ : q ∈ Q := (Finset.mem_sdiff.mp hq).1
    have hfac : q ∈ (padicValNat 2 n / b).primeFactors := (Finset.mem_filter.mp hQ).1
    have hprime := Nat.prime_of_mem_primeFactors hfac
    have hlow := ratio_lower hx hprime.two_le
    apply first_leaf hv
    exact (by simpa only [castV] using hlow : 1+1/((2^(b+1):ℕ):ℚ) ≤ _).trans (hs q hq).2
  have hone : (Q \ E).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro q hq r hrr
    by_contra hne
    exact (Finset.disjoint_left.mp (hdis q hq r hrr hne)) (zeroMem q hq) (zeroMem r hrr)
  have htotal : (Q \ E).card + E.card = Q.card :=
    Finset.card_sdiff_add_card_eq_card hsub
  change Q.card ≤ _
  by_cases hp : (2^(b+1)-1).Prime ∧ 2^(b+1)-1 ∣ n
  · rw [if_pos hp]
    omega
  · have hempty : Q \ E = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q hq
      exact hp (by simpa only [Nat.mul_zero, Nat.add_zero] using (hs q hq).1 0 (zeroMem q hq))
    rw [if_neg hp]
    rw [hempty, Finset.card_empty, zero_add] at htotal
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R3_H2_R1
