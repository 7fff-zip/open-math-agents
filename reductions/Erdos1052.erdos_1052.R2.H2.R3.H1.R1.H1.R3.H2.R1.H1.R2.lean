import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H2_R1

/-! The unitary balance forces core-free odd half-shifts to factor over the simple primes. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H2_R1_H1_R2

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Omega Classical
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1 (sigma_power_two_times)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H2_R1
  (omega_prime_product_local omega_le_of_dvd_local shifts_four_mod_five_bound)

/-- Count roots whose odd half-shift is a product of at least two distinct simple primes. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → a % 4 = 1 → 4 ≤ S.card → S ⊆ Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p => p ∣ 2 ^ a + 1 ∧
        (p % 120 = 1 ∨ p % 120 = 73 ∨ p % 120 = 97) ∧
        ∃ U : Finset ℕ, U ⊆ S ∧ 2 ≤ U.card ∧ p + 1 = 2 * ∏ r ∈ U, r)).card ≤ K

/-- Count roots with a prime half-shift whose own odd half-shift is a nonempty product
of distinct simple primes. Only two root residue classes survive the factor-five bound. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → a % 4 = 1 → 4 ≤ S.card → S ⊆ Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p => p ∣ 2 ^ a + 1 ∧ (p % 120 = 1 ∨ p % 120 = 73) ∧
        (p + 1) / 2 ∈ S ∧ ∃ U : Finset ℕ, U ⊆ S ∧ U.Nonempty ∧
          (p + 1) / 2 + 1 = 2 * ∏ r ∈ U, r)).card ≤ K

/-- A simple prime with a half-shift sharing any core prime consumes one factor of the core. -/
theorem core_shift_count {a c V : ℕ} {S : Finset ℕ} (hc : c ≠ 0) (hcodd : Odd c)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) (hmin : ∀ p ∈ S, 3 ≤ p)
    (E : (2 ^ a + 1) * V * (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p) :
    (S.filter fun x => ¬ ((x + 1) / 2).Coprime c).card ≤ Ω c := by
  let D := S.filter fun x => ¬ ((x + 1) / 2).Coprime c
  have witness (x : ℕ) (hx : x ∈ D) :
      ∃ r, r.Prime ∧ r ∣ (x + 1) / 2 ∧ r ∣ c :=
    Nat.Prime.not_coprime_iff_dvd.mp (mem_filter.mp hx).2
  let f (x : ℕ) := if hx : x ∈ D then Classical.choose (witness x hx) else 1
  have hf (x : ℕ) (hx : x ∈ D) : (f x).Prime ∧ f x ∣ (x + 1) / 2 ∧ f x ∣ c := by
    simpa only [f, dif_pos hx] using Classical.choose_spec (witness x hx)
  have hshifts : (∏ x ∈ D, f x) ∣ ∏ x ∈ S, (1 + x) := by
    refine (prod_dvd_prod_of_dvd f (fun x => 1 + x) fun x hx => ?_).trans
      (prod_dvd_prod_of_subset D S (fun x => 1 + x) (filter_subset _ _))
    have hxS : x ∈ S := (mem_filter.mp hx).1
    have hxmin := hmin x hxS
    have hodd := (hp x hxS).1.odd_of_ne_two (by omega)
    have hodd' := Nat.odd_iff.mp hodd
    exact (hf x hx).2.1.trans ⟨2, by omega⟩
  have hall := hshifts.mul_left ((2 ^ a + 1) * V)
  rw [E] at hall
  have hcop : (∏ x ∈ D, f x).Coprime (2 ^ (a + 1) * ∏ p ∈ S, p) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro x hx
    have htwo := hcodd.coprime_two_right.coprime_dvd_left (hf x hx).2.2
    refine (htwo.pow_right _).mul_right (Nat.coprime_prod_right_iff.mpr fun p hpS => ?_)
    refine (hf x hx).1.coprime_iff_not_dvd.mpr fun hdiv => ?_
    have heq := (Nat.prime_dvd_prime_iff_eq (hf x hx).1 (hp p hpS).1).mp hdiv
    exact (hp p hpS).2 (dvd_mul_of_dvd_right (heq ▸ (hf x hx).2.2) _)
  have hD : (∏ x ∈ D, f x) ∣ c := hcop.dvd_of_dvd_mul_left (by
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hall)
  have hbound := omega_le_of_dvd_local hc hD
  rwa [omega_prime_product_local (fun x hx => (hf x hx).1)] at hbound

/-- Outside the core, an odd half-shift is a product of distinct simple primes. -/
theorem clean_half_shift {a c V x : ℕ} {S : Finset ℕ}
    (hp : ∀ p ∈ S, p.Prime) (hx : x ∈ S) (hx4 : x % 4 = 1)
    (hcop : ((x + 1) / 2).Coprime c)
    (E : (2 ^ a + 1) * V * (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p) :
    ∃ U : Finset ℕ, U ⊆ S ∧ U.Nonempty ∧ x + 1 = 2 * ∏ r ∈ U, r := by
  let m := (x + 1) / 2
  have hx2 : x + 1 = 2 * m := by dsimp [m]; omega
  have hm : 1 < m := by
    have := (hp x hx).two_le
    dsimp [m]
    omega
  have hd : m ∣ 1 + x := ⟨2, by omega⟩
  have hprod : m ∣ ∏ p ∈ S, (1 + p) := hd.trans (dvd_prod_of_mem _ hx)
  have hall := hprod.mul_left ((2 ^ a + 1) * V)
  rw [E] at hall
  have hodd : Odd m := Nat.odd_iff.mpr (by dsimp [m]; omega)
  have hsimple : m ∣ ∏ p ∈ S, p := by
    apply ((hodd.coprime_two_right.pow_right (a + 1)).mul_right hcop).dvd_of_dvd_mul_left
    simpa only [mul_assoc] using hall
  have hsq : Squarefree (∏ p ∈ S, p) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hpS q hqS hpq
      exact Nat.coprime_iff_isRelPrime.mp ((hp p hpS).coprime_iff_not_dvd.mpr
        fun h => hpq ((Nat.prime_dvd_prime_iff_eq (hp p hpS) (hp q hqS)).mp h))
    · intro p hpS
      exact (hp p hpS).squarefree
  have hfact := Nat.primeFactors_mono hsimple hsq.ne_zero
  rw [Nat.primeFactors_prod hp] at hfact
  have heq := Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd hsimple)
  refine ⟨m.primeFactors, hfact, ?_, by rw [heq, ← hx2]⟩
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty.mp hempty, prod_empty] at heq
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H2_R1.H1 := by
  intro h1 h2 c hc hpower
  obtain ⟨K1, hK1⟩ := h1 c hc hpower
  obtain ⟨K2, hK2⟩ := h2 c hc hpower
  refine ⟨Ω c + (Ω c + (c.factorization 5 + 1)) + K1 + K2, ?_⟩
  intro a S b u ha ha4 hSc hRange hp hbal
  specialize hK1 a S ha ha4 hSc hRange hp hbal
  specialize hK2 a S ha ha4 hSc hRange hp hbal
  let V := ∏ r ∈ c.primeFactors, (1 + r ^ c.factorization r)
  have E : (2 ^ a + 1) * V * (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ S, p := by
    have h := hbal
    dsimp [b,u] at h
    rw [sigma_power_two_times (by omega : 0 < a) hc] at h
    simpa only [V, pow_succ, mul_assoc, mul_comm, mul_left_comm] using h
  have hpr : ∀ p ∈ S, p.Prime := fun p hpS => (hp p hpS).1
  let D := S.filter fun x => ¬ ((x + 1) / 2).Coprime c
  let F := S.filter fun x => x % 5 = 4
  let L := S.filter fun p => p % 4 = 1 ∧ (p + 1) / 2 ∈ D ∪ F
  let B := S.filter (fun p => p ∣ 2 ^ a + 1 ∧
    (p % 120 = 1 ∨ p % 120 = 73 ∨ p % 120 = 97) ∧
    ∃ U : Finset ℕ, U ⊆ S ∧ 2 ≤ U.card ∧ p + 1 = 2 * ∏ r ∈ U, r)
  let J := S.filter (fun p => p ∣ 2 ^ a + 1 ∧ (p % 120 = 1 ∨ p % 120 = 73) ∧
    (p + 1) / 2 ∈ S ∧ ∃ U : Finset ℕ, U ⊆ S ∧ U.Nonempty ∧
      (p + 1) / 2 + 1 = 2 * ∏ r ∈ U, r)
  change B.card ≤ K1 at hK1
  change J.card ≤ K2 at hK2
  have hD : D.card ≤ Ω c :=
    core_shift_count hc.pos.ne' hc hp (fun p hpS => (mem_Icc.mp (hRange hpS)).1) E
  have hF : F.card ≤ c.factorization 5 + 1 :=
    shifts_four_mod_five_bound (a := a) (V := V) hc.pos.ne' hpr
      (by simpa only [Nat.add_comm 1] using E)
  have hL : L.card ≤ (D ∪ F).card := by
    apply card_le_card_of_injOn (fun p => (p + 1) / 2)
    · intro p hpL
      exact (mem_filter.mp (show p ∈ L from hpL)).2.2
    · intro p hpL q hqL heq
      have hp4 := (mem_filter.mp (show p ∈ L from hpL)).2.1
      have hq4 := (mem_filter.mp (show q ∈ L from hqL)).2.1
      dsimp at heq
      omega
  apply le_trans (card_le_card (t := ((D ∪ L) ∪ B) ∪ J) ?_)
  · have hDF := card_union_le D F
    have hDL := card_union_le D L
    have hDLB := card_union_le (D ∪ L) B
    have hDLBJ := card_union_le ((D ∪ L) ∪ B) J
    omega
  intro p hp0
  obtain ⟨hpS, hpseed, hpclass, hhalf⟩ := mem_filter.mp hp0
  let q := (p + 1) / 2
  have hp4 : p % 4 = 1 := by rcases hpclass with h | h | h <;> omega
  have hq4 : q % 4 = 1 := by dsimp [q]; rcases hpclass with h | h | h <;> omega
  by_cases hpc : q.Coprime c
  · by_cases hq : q.Prime
    · have hqS : q ∈ S := hhalf hq
      by_cases hqc : ((q + 1) / 2).Coprime c
      · rcases hpclass with h | h | h
        · exact mem_union_right _ (mem_filter.mpr
            ⟨hpS, hpseed, Or.inl h, hqS, clean_half_shift hpr hqS hq4 hqc E⟩)
        · exact mem_union_right _ (mem_filter.mpr
            ⟨hpS, hpseed, Or.inr h, hqS, clean_half_shift hpr hqS hq4 hqc E⟩)
        · have hq5 : q % 5 = 4 := by dsimp [q]; omega
          exact mem_union_left _ (mem_union_left _ (mem_union_right _
            (mem_filter.mpr ⟨hpS, hp4, mem_union_right _ (mem_filter.mpr ⟨hqS, hq5⟩)⟩)))
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _
          (mem_filter.mpr ⟨hpS, hp4, mem_union_left _ (mem_filter.mpr ⟨hqS, hqc⟩)⟩)))
    · obtain ⟨U, hUS, hUne, hUeq⟩ := clean_half_shift hpr hpS hp4 hpc E
      have hUcard : 2 ≤ U.card := by
        have hpos := card_pos.mpr hUne
        by_contra hlt
        obtain ⟨r, rfl⟩ := card_eq_one.mp (show U.card = 1 by omega)
        rw [prod_singleton] at hUeq
        have hqr : q = r := by dsimp [q]; omega
        exact hq (hqr ▸ hpr r (hUS (mem_singleton_self r)))
      exact mem_union_left _ (mem_union_right _
        (mem_filter.mpr ⟨hpS, hpseed, hpclass, U, hUS, hUcard, hUeq⟩))
  · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hpS, hpc⟩)))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H2_R1_H1_R2
