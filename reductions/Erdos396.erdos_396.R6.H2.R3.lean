import OMAReductions.R_Erdos396_erdos_396_R6

/-! A smooth-window density estimate and a conditional carry sieve for step H2. -/

namespace OMA.R_Erdos396_erdos_396_R6_H2_R3

open Finset Nat
open scoped Classical

/-- Simultaneous power-smooth values of the shifted linear forms have positive
upper density on the factorial-primorial progression, for each fixed exponent. -/
def H1 : Prop := ∀ k u : ℕ, 0 < u →
  let M := (k+1).factorial * primorial (k+2)
  ∃ α : ℝ, 0 < α ∧ ∀ L : ℕ, ∃ T ≥ L,
    α * (T : ℝ) ≤ ((range T).filter fun t =>
      ∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ M*(t+1)-1-i → p^u ≤ T).card

/-- Conditional single-shift sieve. Within a sufficiently smooth window,
the proportion lost to primes of one shift with no doubling carry is at most
one half of the per-shift union-bound budget. -/
def H2 : Prop := ∀ k : ℕ,
  let M := (k+1).factorial * primorial (k+2)
  ∃ u C L : ℕ, 0 < u ∧ ∀ T ≥ L,
    let S := (range T).filter fun t =>
      ∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ M*(t+1)-1-i → p^u ≤ T
    ∀ i ≤ k,
      2*(k+1)*(S.filter fun t => ∃ p : ℕ, p.Prime ∧ C < p ∧ p^u ≤ T ∧
        p ∣ M*(t+1)-1-i ∧ ∀ r : ℕ, 2*((M*(t+1)-1) % p^r) < p^r).card ≤ S.card

private lemma carry_divides {n p r : ℕ} (hp : p.Prime)
    (hc : p^r ≤ 2*(n % p^r)) : p ∣ n.centralBinom := by
  let : Fact p.Prime := ⟨hp⟩
  have hr : 0 < r := by
    by_contra! hz
    simp [show r = 0 by omega, Nat.mod_one] at hc
  have reach := Nat.le_log_of_pow_le hp.one_lt (hc.trans (Nat.mul_le_mul_left 2 (Nat.mod_le _ _)))
  have hval : padicValNat p n.centralBinom =
      ((Ico 1 (Nat.log p (2*n)+1)).filter (fun j => p^j ≤ 2*(n%p^j))).card := by
    simpa only [Nat.centralBinom,two_mul] using
      (padicValNat_choose' (p:=p) (n:=n) (k:=n) (Nat.lt_succ_self (Nat.log p (n+n))))
  apply (dvd_iff_padicValNat_ne_zero (Nat.centralBinom_pos n).ne').mpr
  rw [hval]
  exact card_ne_zero.mpr ⟨r,mem_filter.mpr ⟨mem_Ico.mpr ⟨hr,by omega⟩,hc⟩⟩

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R6.H2 := by
  intro density sieve k
  let M := (k+1).factorial * primorial (k+2)
  obtain ⟨u,C,L,hu,bound⟩ := sieve k
  obtain ⟨α,hα,scales⟩ := density k u hu
  refine ⟨k+2,by omega,by omega,α/2,by positivity,?_⟩
  intro d A
  let Q := max (k+2) (max A C)
  obtain ⟨T,hT,hmass⟩ := scales (max L (max (M*A^2+A+2) (Q^(2*d+1))))
  have hL : L ≤ T := le_trans (le_max_left ..) hT
  have hscale := le_trans (le_max_right ..) hT
  let S := (range T).filter fun t =>
    ∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ M*(t+1)-1-i → p^u ≤ T
  let bad (i : ℕ) := S.filter fun t => ∃ p : ℕ, p.Prime ∧ C < p ∧ p^u ≤ T ∧
    p ∣ M*(t+1)-1-i ∧ ∀ r : ℕ, 2*((M*(t+1)-1) % p^r) < p^r
  let E := (range (k+1)).biUnion bad
  have hE : 2*(k+1)*E.card ≤ (k+1)*S.card := calc
    _ ≤ (2*(k+1)) * ∑ i ∈ range (k+1), (bad i).card :=
      Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ i ∈ range (k+1), 2*(k+1)*(bad i).card := Finset.mul_sum ..
    _ ≤ ∑ _i ∈ range (k+1), S.card := sum_le_sum fun i hi =>
      bound T hL i (by have := mem_range.mp hi; omega)
    _ = _ := by simp
  have cancel : (k+1)*(2*E.card) ≤ (k+1)*S.card := by
    calc
      _ = 2*(k+1)*E.card := by ring
      _ ≤ _ := hE
  have hhalf := Nat.le_of_mul_le_mul_left cancel (by omega)
  have hc : S.card ≤ 2*(S \ E).card := by
    rw [card_sdiff]
    have := card_le_card (inter_subset_left (s₁ := E) (s₂ := S))
    omega
  change α * (T : ℝ) ≤ S.card at hmass
  refine ⟨Q,T,le_max_left ..,(le_max_left A C).trans (le_max_right ..),
    (le_max_left ..).trans hscale,(le_max_right ..).trans hscale,S \ E,?_,?_,?_⟩
  · exact sdiff_subset.trans (filter_subset ..)
  · have hc' : (S.card : ℝ) ≤ 2*((S \ E).card : ℝ) := by exact_mod_cast hc
    linarith
  · intro t ht p hp hQ hdiv
    let n := M*(t+1)-1
    change p ∣ n.descFactorial (k+1) at hdiv
    change p ∣ n.centralBinom
    rw [Nat.descFactorial_eq_prod_range] at hdiv
    obtain ⟨i,hi,hd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdiv
    have hik : i ≤ k := by have := mem_range.mp hi; omega
    obtain ⟨hs,he⟩ := mem_sdiff.mp ht
    by_contra hfail
    apply he
    apply mem_biUnion.mpr ⟨i,hi,?_⟩
    refine mem_filter.mpr ⟨hs,p,hp,?_,(mem_filter.mp hs).2 i hik p hp hd,hd,?_⟩
    · exact lt_of_le_of_lt ((le_max_right A C).trans (le_max_right ..)) hQ
    · intro r
      exact lt_of_not_ge fun hc => hfail (carry_divides hp hc)

end OMA.R_Erdos396_erdos_396_R6_H2_R3
