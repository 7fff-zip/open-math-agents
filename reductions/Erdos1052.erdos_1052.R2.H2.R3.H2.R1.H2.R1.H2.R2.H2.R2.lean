import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R2

/-! Count eligible primes by their suppliers, then use the valuation at 3 to bound two classes of suppliers. -/

-- Credit: @FeralDrak

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R2_H2_R2

open Finset
open scoped Classical

/-- Bound the number of eligible factors of a single supplier's successor. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let T := S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3))
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ s ∈ S, (T.filter (fun q => ∃ p' ∈ S, ∃ m : ℕ,
        p' ≠ q ∧ L < m ∧ p' ∣ ordCompl[2] m ∧ ¬ (ordCompl[2] m).Prime ∧
        1 + s = m * q)).card ≤ K

/-- Bound only the suppliers for which the multiplier is 2 modulo 3 and has odd 2-adic valuation. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let T := S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3))
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun s => ∃ q ∈ T, ∃ p' ∈ S, ∃ m : ℕ,
        p' ≠ q ∧ L < m ∧ p' ∣ ordCompl[2] m ∧ ¬ (ordCompl[2] m).Prime ∧
        1 + s = m * q ∧ m % 3 = 2 ∧ Odd (m.factorization 2))).card ≤ K

lemma count_mod_three_two (a c u : ℕ) (S : Finset ℕ) (hc : c ≠ 0)
    (hS : ∀ s ∈ S, s.Prime)
    (hbal : u * (∏ s ∈ S, (1 + s)) = (2 ^ a * c) * (∏ s ∈ S, s)) :
    (S.filter fun s => s % 3 = 2).card ≤ c.factorization 3 + 1 := by
  let R := S.filter fun s => s % 3 = 2
  have hD : 3 ^ R.card ∣ (∏ s ∈ S, (1 + s)) := by
    rw [← Finset.prod_const (s := R)]
    exact (Finset.prod_dvd_prod_of_dvd _ _ fun s hs => by
      have hm := (mem_filter.mp hs).2
      exact Nat.dvd_of_mod_eq_zero (by omega)).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _))
  have hD' : 3 ^ R.card ∣ (2 ^ a * c) * (∏ s ∈ S, s) := hbal ▸ dvd_mul_of_dvd_right hD u
  have hpow : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have hprod : (∏ s ∈ S, s) ≠ 0 := prod_ne_zero_iff.mpr fun s hs => (hS s hs).ne_zero
  have hfac := (Nat.prime_three.pow_dvd_iff_le_factorization (mul_ne_zero (mul_ne_zero hpow hc) hprod)).mp hD'
  have hthree : (∏ s ∈ S, s).factorization 3 ≤ 1 := by
    rw [Nat.factorization_prod_apply (fun s hs => (hS s hs).ne_zero)]
    calc
      _ ≤ ∑ s ∈ S, (if s = 3 then (1 : ℕ) else 0) := by
        apply sum_le_sum
        intro s hs
        simp [Nat.Prime.factorization (hS s hs), Finsupp.single_apply]
      _ ≤ 1 := by simp only [Finset.sum_ite_eq']; split_ifs <;> decide
  rw [Nat.factorization_mul (mul_ne_zero hpow hc) hprod, Nat.factorization_mul hpow hc,
    Nat.prime_two.factorization_pow] at hfac
  simp [Finsupp.add_apply] at hfac
  change R.card ≤ c.factorization 3 + 1
  omega

lemma count_charged_suppliers (a c u : ℕ) (S : Finset ℕ) (hc : c ≠ 0)
    (hS : ∀ s ∈ S, s.Prime)
    (hbal : u * (∏ s ∈ S, (1 + s)) = (2 ^ a * c) * (∏ s ∈ S, s)) :
    (S.filter fun s => ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p % 3 = 2 ∧ p ∣ 1 + s).card ≤
      (c.primeFactorsList.filter fun p => p != 2 && p % 3 == 2).length + c.factorization 3 + 1 := by
  classical
  let charge (n : ℕ) := (n.primeFactorsList.filter fun p => p != 2 && p % 3 == 2).length
  have charge_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
      charge (a * b) = charge a + charge b := by
    simpa only [charge, List.filter_append, List.length_append] using
      (Nat.perm_primeFactorsList_mul ha hb).filter (fun p => p != 2 && p % 3 == 2) |>.length_eq

  have charge_prime {p : ℕ} (hp : p.Prime) :
      charge p = if p ≠ 2 ∧ p % 3 = 2 then 1 else 0 := by
    dsimp only [charge]
    rw [Nat.primeFactorsList_prime hp]
    by_cases h : p ≠ 2 ∧ p % 3 = 2 <;> simp [h]

  have charge_power_two (a : ℕ) : charge (2 ^ a) = 0 := by
    simp [charge, Nat.prime_two.primeFactorsList_pow]

  have charge_prod {α : Type} {P : Finset α} {f : α → ℕ} (hf : ∀ p ∈ P, f p ≠ 0) :
      charge (∏ p ∈ P, f p) = ∑ p ∈ P, charge (f p) := by
    classical
    induction P using Finset.induction_on with
    | empty => simp [charge]
    | @insert p P hP ih =>
      have hprod : (∏ q ∈ P, f q) ≠ 0 := prod_ne_zero_iff.mpr (fun q hq => hf q (mem_insert_of_mem hq))
      simp only [prod_insert hP, sum_insert hP, charge_mul (hf p (mem_insert_self _ _)) hprod,
        ih (fun q hq => hf q (mem_insert_of_mem hq))]

  have charge_le_of_dvd {a b : ℕ} (hb : b ≠ 0) (h : a ∣ b) : charge a ≤ charge b := by
    obtain ⟨k, rfl⟩ := h
    rw [charge_mul (left_ne_zero_of_mul hb) (right_ne_zero_of_mul hb)]
    omega

  let R := S.filter fun s => ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p % 3 = 2 ∧ p ∣ 1 + s
  have pick (s : R) := (mem_filter.mp s.property).2
  choose p hp htwo hmod hdvd using pick
  let d := ∏ s ∈ R.attach, p s
  have hd : d ∣ (∏ s ∈ S, (1 + s)) := by
    have h := Finset.prod_dvd_prod_of_dvd (s := R.attach) p (fun s => 1 + (s : ℕ)) (fun s _ => hdvd s)
    rw [Finset.prod_attach R (fun s => 1+s)] at h
    exact h.trans (Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _))
  have hcard : charge d = R.card := by
    change charge (∏ s ∈ R.attach, p s) = R.card
    rw [charge_prod (P := R.attach) (f := p) (fun s _ => (hp s).ne_zero)]
    simp [charge_prime, hp, htwo, hmod]
  have hpow : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have hprod : (∏ s ∈ S, s) ≠ 0 := prod_ne_zero_iff.mpr fun s hs => (hS s hs).ne_zero
  have h := charge_le_of_dvd (mul_ne_zero (mul_ne_zero hpow hc) hprod)
    (hbal ▸ dvd_mul_of_dvd_right hd u)
  rw [hcard, charge_mul (mul_ne_zero hpow hc) hprod, charge_mul hpow hc, charge_power_two,
    zero_add] at h
  have hSbound : charge (∏ s ∈ S, s) ≤ (S.filter fun s => s % 3 = 2).card := by
    have hprod_eq : charge (∏ s ∈ S, s) = ∑ s ∈ S, charge s :=
      charge_prod (P := S) (f := fun s => s) (fun s hs => (hS s hs).ne_zero)
    rw [hprod_eq, card_eq_sum_ones, Finset.sum_filter]
    apply sum_le_sum
    intro s hs
    rw [charge_prime (hS s hs)]
    split_ifs <;> simp_all
  have hthree := count_mod_three_two a c u S hc hS hbal
  change R.card ≤ charge c + c.factorization 3 + 1
  omega

lemma prime_neg_mod_three : ∀ m : ℕ, m % 3 = 2 → ∃ p, p.Prime ∧ p % 3 = 2 ∧ p ∣ m := by
  refine Nat.recOnMul (by simp) (by simp) (fun p hp h => ⟨p, hp, h, dvd_rfl⟩) ?_
  intro a b ha hb h
  have h' : a % 3 = 2 ∨ b % 3 = 2 := by
    by_contra! hn
    have ha' : a % 3 = 0 ∨ a % 3 = 1 := by omega
    have hb' : b % 3 = 0 ∨ b % 3 = 1 := by omega
    rw [Nat.mul_mod] at h
    rcases ha' with h0 | h1 <;> rcases hb' with h2 | h3 <;> simp_all
  rcases h' with h' | h'
  · obtain ⟨p, hp, hm, hd⟩ := ha h'
    exact ⟨p, hp, hm, hd.trans (dvd_mul_right _ _)⟩
  · obtain ⟨p, hp, hm, hd⟩ := hb h'
    exact ⟨p, hp, hm, hd.trans (dvd_mul_left _ _)⟩

lemma even_valuation_cofactor {s m q : ℕ} (hm : m % 3 = 2)
    (he : Even (m.factorization 2)) (hs : 1 + s = m * q) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p % 3 = 2 ∧ p ∣ 1 + s := by
  have hm0 : m ≠ 0 := by omega
  have decomp := Nat.ordProj_mul_ordCompl_eq_self m 2
  have htwo : (2 : ℕ) ^ m.factorization 2 % 3 = 1 := by
    obtain ⟨k, hk⟩ := he
    rw [hk, ← two_mul, pow_mul, Nat.pow_mod]
    norm_num
  have hord : ordCompl[2] m % 3 = 2 := by
    rw [← decomp, Nat.mul_mod, htwo, one_mul, Nat.mod_mod] at hm
    exact hm
  obtain ⟨p, hp, hmod, hd⟩ := prime_neg_mod_three _ hord
  refine ⟨p, hp, ?_, hmod, ?_⟩
  · rintro rfl
    exact Nat.not_dvd_ordCompl Nat.prime_two hm0 hd
  · rw [hs]
    exact (hd.trans (Nat.ordCompl_dvd m 2)).trans (dvd_mul_right _ _)


set_option maxHeartbeats 2500000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R2.H2 := by
  intro width residual c hc hcfac
  obtain ⟨L₁, W, hW⟩ := width c hc hcfac
  obtain ⟨L₂, K, hK⟩ := residual c hc hcfac
  let L := max L₁ L₂
  let B := c.factorization 3 + 1
  let C := (c.primeFactorsList.filter fun p => p != 2 && p % 3 == 2).length
  refine ⟨L, (B + (C + B) + K) * W, ?_⟩
  intro a S
  dsimp only
  intro ha hScard hSsub hS hbal
  let b := 2 ^ a * c
  let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
  let T := S.filter (fun q =>
    let r := ordCompl[2] (1 + q)
    r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
    r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3))
  let chain := fun (l s q : ℕ) => ∃ p' ∈ S, ∃ m : ℕ,
    p' ≠ q ∧ l < m ∧ p' ∣ ordCompl[2] m ∧ ¬ (ordCompl[2] m).Prime ∧ 1 + s = m * q
  let F := fun s => T.filter (chain L₁ s)
  let Q := T.filter (fun q => ∃ s ∈ S, chain L s q)
  let A := S.filter (fun s => ∃ q ∈ T, chain L s q)
  let A₃ := S.filter (fun s => s % 3 = 2)
  let Aₑ := S.filter (fun s => ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p % 3 = 2 ∧ p ∣ 1 + s)
  let Aₒ := S.filter (fun s => ∃ q ∈ T, ∃ p' ∈ S, ∃ m : ℕ,
    p' ≠ q ∧ L₂ < m ∧ p' ∣ ordCompl[2] m ∧ ¬ (ordCompl[2] m).Prime ∧
    1 + s = m * q ∧ m % 3 = 2 ∧ Odd (m.factorization 2))
  have hW' (s : ℕ) (hs : s ∈ A) : (F s).card ≤ W :=
    hW a S ha hScard hSsub hS hbal s (mem_filter.mp hs).1
  have hAₒ : Aₒ.card ≤ K := hK a S ha hScard hSsub hS hbal
  have hbalance : u * (∏ s ∈ S, (1+s)) = (2 ^ (a+1) * c) * (∏ s ∈ S, s) := by
    simpa [b, pow_succ', mul_assoc] using hbal
  have hnz : c ≠ 0 := hc.pos.ne'
  have hprime : ∀ s ∈ S, s.Prime := fun s hs => (hS s hs).1
  have hA₃ : A₃.card ≤ B := count_mod_three_two (a+1) c u S hnz hprime hbalance
  have hAₑ : Aₑ.card ≤ C+B := by
    simpa [Aₑ, C, B, Nat.add_assoc] using count_charged_suppliers (a+1) c u S hnz hprime hbalance
  have hcover : Q ⊆ A.biUnion F := by
    intro q hq
    obtain ⟨hqT, s, hs, p', hp', m, hne, hm, hd, hnp, heq⟩ := mem_filter.mp hq
    have hl₁ : L₁ < m := (le_max_left _ _).trans_lt hm
    exact mem_biUnion.mpr ⟨s, mem_filter.mpr ⟨hs, q, hqT, p', hp', m, hne, hm, hd, hnp, heq⟩,
      mem_filter.mpr ⟨hqT, p', hp', m, hne, hl₁, hd, hnp, heq⟩⟩
  have hclass : A ⊆ A₃ ∪ Aₑ ∪ Aₒ := by
    intro s hs
    obtain ⟨hsS, q, hqT, p', hp', m, hne, hm, hd, hnp, heq⟩ := mem_filter.mp hs
    obtain ⟨_, _, hq32, _, _, hq3, _⟩ := mem_filter.mp hqT
    have hmod : (1+s) % 3 = m % 3 := by rw [heq, Nat.mul_mod, hq3, mul_one, Nat.mod_mod]
    have hm1 : m % 3 ≠ 1 := by
      intro hm1
      have hs0 : s % 3 = 0 := by omega
      have hs3 : s = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hprime s hsS)).mp
        (Nat.dvd_of_mod_eq_zero hs0)).symm
      have hqd : q ∣ 1 + s := heq ▸ dvd_mul_left q m
      have qle := Nat.le_of_dvd (by positivity : 0 < 1 + s) hqd
      have big := Nat.le_of_dvd (by positivity : 0 < 1 + q) hq32
      omega
    by_cases hm0 : m % 3 = 0
    · have hs2 : s % 3 = 2 := by omega
      exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hsS, hs2⟩))))
    · have hm2 : m % 3 = 2 := by omega
      by_cases he : Even (m.factorization 2)
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr
          (mem_filter.mpr ⟨hsS, even_valuation_cofactor hm2 he heq⟩))))
      · have ho := Nat.not_even_iff_odd.mp he
        have hl₂ : L₂ < m := (le_max_right _ _).trans_lt hm
        exact mem_union.mpr (Or.inr (mem_filter.mpr
          ⟨hsS, q, hqT, p', hp', m, hne, hl₂, hd, hnp, heq, hm2, ho⟩))
  have hA : A.card ≤ B + (C+B) + K := calc
    _ ≤ (A₃ ∪ Aₑ ∪ Aₒ).card := card_le_card hclass
    _ ≤ A₃.card + Aₑ.card + Aₒ.card :=
      (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add hA₃ hAₑ) hAₒ
  change Q.card ≤ (B + (C+B) + K) * W
  calc
    _ ≤ (A.biUnion F).card := card_le_card hcover
    _ ≤ ∑ s ∈ A, (F s).card := card_biUnion_le
    _ ≤ ∑ _ ∈ A, W := sum_le_sum hW'
    _ = A.card * W := by simp
    _ ≤ _ := Nat.mul_le_mul_right W hA

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R2_H2_R2
