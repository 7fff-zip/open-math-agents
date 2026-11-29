import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H2_R1
import Mathlib.Tactic

/-! A uniform obstruction to uncharged binary quotients at high dyadic exponents. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1

open scoped Classical BigOperators

private theorem dyadic_classes (k : ℕ) :
    2^(k+1)%30 = 2 ∨ 2^(k+1)%30 = 4 ∨ 2^(k+1)%30 = 8 ∨ 2^(k+1)%30 = 16 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have next : 2^(k+1+1)%30 = (2^(k+1)%30)*2%30 := by
      rw [pow_succ, Nat.mul_mod]
    change 2^(k+1+1)%30 = 2 ∨ 2^(k+1+1)%30 = 4 ∨
      2^(k+1+1)%30 = 8 ∨ 2^(k+1+1)%30 = 16
    rcases ih with e | e | e | e <;> rw [next,e] <;> decide

private theorem companion_mod (k : ℕ) : 2^(10*k+8)%11 = 3 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 10*(k+1)+8 = (10*k+8)+10 by omega, pow_add, Nat.mul_mod, ih] <;> decide

private theorem masks {s : ℕ} (hs : 3 ≤ s) :
    let t := 2^s
    ¬ (t+1).Prime ∨ (¬ (2^(t+2)-3).Prime ∧ ¬ (t+5).Prime) := by
  let t := 2^s
  change ¬ (t+1).Prime ∨ (¬ (2^(t+2)-3).Prime ∧ ¬ (t+5).Prime)
  have ht : 8 ≤ t := Nat.pow_le_pow_right (by decide : 0 < 2) hs
  have step : s-1+1 = s := by omega
  have cycle := dyadic_classes (s-1)
  rw [step] at cycle
  change t%30 = 2 ∨ t%30 = 4 ∨ t%30 = 8 ∨ t%30 = 16 at cycle
  have reject (n p : ℕ) (lo : 1 < p) (hi : p < n) (div : p ∣ n) : ¬ n.Prime := by
    intro hp
    rcases hp.eq_one_or_self_of_dvd p div with h | h <;> omega
  have split := Nat.mod_add_div t 30
  rcases cycle with h | h | h | h
  · exact Or.inl (reject _ 3 (by decide) (by omega) ⟨10*(t/30)+1,by omega⟩)
  · exact Or.inl (reject _ 5 (by decide) (by omega) ⟨6*(t/30)+1,by omega⟩)
  · exact Or.inl (reject _ 3 (by decide) (by omega) ⟨10*(t/30)+3,by omega⟩)
  · right
    have e : t+2 = 10*(3*(t/30)+1)+8 := by omega
    have cmp : 2^(t+2)%11=3 := by
      rw [e]
      exact companion_mod (3*(t/30)+1)
    have large : 32 ≤ 2^(t+2) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ t+2 by omega)
    exact ⟨reject _ 11 (by decide) (by omega) (by omega),
      reject _ 3 (by decide) (by omega) ⟨10*(t/30)+7,by omega⟩⟩

private theorem spectrum_cap (J : Finset ℕ) (w : ℕ → ℚ) (z₀ z₁ z₂ : ℚ)
    (nz₀ : 0 ≤ z₀) (nz₁ : 0 ≤ z₁) (nz₂ : 0 ≤ z₂)
    (h₀ : 0 ∈ J → w 0 ≤ z₀) (h₁ : 1 ∈ J → w 1 ≤ z₁)
    (h₂ : 2 ∈ J → w 2 ≤ z₂)
    (rest : ∀ n : ℕ, n+3 ∈ J → w (n+3) ≤ (1/4:ℚ)^(n+3)) :
    ∑ j ∈ J, w j ≤ z₀+z₁+z₂+1/48 := by
  classical
  let f : ℕ → ℚ
    | 0 => z₀
    | 1 => z₁
    | 2 => z₂
    | n+3 => (1/4:ℚ)^(n+3)
  have nonneg (j : ℕ) : 0 ≤ f j := by
    match j with
    | 0 => exact nz₀
    | 1 => exact nz₁
    | 2 => exact nz₂
    | n+3 => exact pow_nonneg (by norm_num : (0:ℚ) ≤ 1/4) _
  have cmp (j : ℕ) (m : j ∈ J) : w j ≤ f j := by
    match j with
    | 0 => exact h₀ m
    | 1 => exact h₁ m
    | 2 => exact h₂ m
    | n+3 => exact rest n m
  have partialSum (n : ℕ) :
      (∑ j ∈ Finset.range (n+3), f j) + (4/3:ℚ)*(1/4:ℚ)^(n+3) =
        z₀+z₁+z₂+1/48 := by
    induction n with
    | zero => norm_num [Finset.sum_range_succ,f]
    | succ n ih =>
      rw [show n.succ+3 = (n+3)+1 by omega, Finset.sum_range_succ, pow_succ]
      change (∑ j ∈ Finset.range (n+3), f j) + (1/4:ℚ)^(n+3) +
        (4/3:ℚ)*((1/4:ℚ)^(n+3)*(1/4)) = _
      linarith only [ih]
  let N := J.sup id
  have sub : J ⊆ Finset.range (N+3) := by
    intro j hj
    have bound : j ≤ N := Finset.le_sup (f:=id) hj
    exact Finset.mem_range.mpr (by omega)
  calc
    _ ≤ ∑ j ∈ J, f j := Finset.sum_le_sum cmp
    _ ≤ ∑ j ∈ Finset.range (N+3), f j :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => nonneg j)
    _ ≤ _ := by
      have pos : 0 ≤ (4/3:ℚ)*(1/4:ℚ)^(N+3) := by positivity
      linarith only [partialSum N,pos]

private theorem excluded {s : ℕ} (hs : 3 ≤ s) (J : Finset ℕ)
    (leaves : ∀ j ∈ J, (2^s+1+2*j).Prime)
    (mass : (63/64:ℚ) ≤ ∑ j ∈ J,
      (if j=0 ∧ ¬ (2^(2^s+2)-3).Prime then 2/3 else (1/4:ℚ)^j)) : False := by
  classical
  let w (j : ℕ) : ℚ := if j=0 ∧ ¬ (2^(2^s+2)-3).Prime then 2/3 else (1/4:ℚ)^j
  change (63/64:ℚ) ≤ ∑ j ∈ J, w j at mass
  have tail (n : ℕ) (_ : n+3 ∈ J) : w (n+3) ≤ (1/4:ℚ)^(n+3) := by simp [w]
  have h₁ (_ : 1 ∈ J) : w 1 ≤ 1/4 := by norm_num [w]
  rcases masks hs with first | ⟨comp,last⟩
  · have absent : 0 ∉ J := fun h => first (by simpa using leaves 0 h)
    have cap := spectrum_cap J w 0 (1/4) (1/16) (by norm_num) (by norm_num) (by norm_num)
      (fun h => (absent h).elim) h₁ (fun _ => by norm_num [w]) tail
    linarith only [cap,mass]
  · have absent : 2 ∉ J := by
      intro h
      apply last
      exact leaves 2 h
    have cap := spectrum_cap J w (2/3) (1/4) 0 (by norm_num) (by norm_num) (by norm_num)
      (fun _ => by simp [w,comp]) h₁ (fun h => (absent h).elim) tail
    linarith only [cap,mass]

/-- The fixed odd core pays for the exceptional quotients; the other quotients have a Mersenne terminal spectrum. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * (∏ q ∈ S, q) →
      a.divMaxPow 2 ≠ 1 → ¬ (a.divMaxPow 2).Prime → 3 ≤ padicValNat 2 a →
      let s := padicValNat 2 a
      let Q := (a.divMaxPow 2).primeFactors
      ∃ E : Finset ℕ, E ⊆ Q ∧ E.card ≤ (∑ p ∈ c.primeFactors, c.factorization p) ∧
        ∀ q ∈ Q \ E, ∃ J : Finset ℕ,
          (∀ j ∈ J, (2^s+1+2*j).Prime) ∧
          (63/64:ℚ) ≤ ∑ j ∈ J,
            (if j=0 ∧ ¬ (2^(2^s+2)-3).Prime then 2/3 else (1/4:ℚ)^j)

/-- Bound the simple primes after restricting the number of distinct odd factors of the binary exponent. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * (∏ q ∈ S, q) →
      a.divMaxPow 2 ≠ 1 → ¬ (a.divMaxPow 2).Prime → (3 ≤ padicValNat 2 a → (a.divMaxPow 2).primeFactors.card ≤ (∑ p ∈ c.primeFactors, c.factorization p)) → S.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H2_R1.H1 := by
  classical
  intro layers bounded c odd core
  obtain ⟨K,bound⟩ := bounded c odd core
  refine ⟨K,?_⟩
  intro a S b u amin cards inside primes balance notOne notPrime
  apply bound a S amin cards inside primes balance notOne notPrime
  intro hs
  obtain ⟨E,_,cost,cert⟩ := layers c odd core a S amin cards inside primes balance notOne notPrime hs
  have sub : (a.divMaxPow 2).primeFactors ⊆ E := by
    intro q hq
    by_contra he
    obtain ⟨J,spec,mass⟩ := cert q (Finset.mem_sdiff.mpr ⟨hq,he⟩)
    exact excluded hs J spec mass
  exact (Finset.card_le_card sub).trans cost

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1
