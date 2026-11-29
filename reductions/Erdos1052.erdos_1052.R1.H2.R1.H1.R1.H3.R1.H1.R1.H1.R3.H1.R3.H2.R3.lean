import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R3.H1.R3.H2.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R3.H1.R3.H2
-- Credit: @proxical

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R3_H2_R3

open Classical

private theorem supplier_exists {n t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ht : t ∈ n.primeFactors) :
    ∃ p ∈ n.primeFactors, t ∣ 1 + p ^ n.factorization p := by
  have hdvd : t ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors ht) 2
  exact (Prime.dvd_finsetProd_iff (Nat.prime_of_mem_primeFactors ht).prime _).mp hdvd

-- uses note #282394
-- uses note #312335
private theorem supplier_mod_eight {t p e : ℕ} (htprime : t.Prime) (h8 : 8 ∣ t + 1)
    (hd : t ∣ 1 + p ^ e) : p ≠ 2 ∧ e % 2 = 1 := by
  have htne : t ≠ 2 := by omega
  have hmod8 : t % 8 = 7 := by omega
  have hmod4 : t % 4 = 3 := by omega
  letI : Fact t.Prime := ⟨htprime⟩
  have hzero : (1 : ZMod t) + (p : ZMod t) ^ e = 0 := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow] using
      (ZMod.natCast_eq_zero_iff _ _).2 hd
  have hval : (p : ZMod t) ^ e = -1 := by
    exact eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using hzero)
  have hneg : ¬ IsSquare (-1 : ZMod t) := fun h =>
    (ZMod.exists_sq_eq_neg_one_iff.mp h) hmod4
  constructor
  · rintro rfl
    have hsq := ((ZMod.exists_sq_eq_two_iff htne).mpr (Or.inr hmod8)).pow e
    change (2 : ZMod t) ^ e = -1 at hval
    rw [hval] at hsq
    exact hneg hsq
  · by_contra h
    have he : e = e / 2 + e / 2 := by omega
    apply hneg
    rw [← hval]
    refine ⟨(p : ZMod t) ^ (e / 2), ?_⟩
    calc
      (p : ZMod t) ^ e = (p : ZMod t) ^ (e / 2 + e / 2) :=
        congrArg (fun a : ℕ => (p : ZMod t) ^ a) he
      _ = _ := pow_add _ _ _

private theorem simple_supplier_gt {p t : ℕ} (hp : p.Prime) (ht : t.Prime)
    (hpne : p ≠ 2) (ht3 : 3 < t) (hd : t ∣ p + 1) : t < p := by
  have htne : t ≠ 2 := by omega
  have hle := Nat.le_of_dvd (by omega : 0 < p + 1) hd
  have hne : p ≠ t := by
    rintro rfl
    exact ht.not_dvd_one ((Nat.dvd_add_iff_right (dvd_refl _)).mpr hd)
  obtain ⟨i, hi⟩ := hp.odd_of_ne_two hpne
  obtain ⟨j, hj⟩ := ht.odd_of_ne_two htne
  omega

private theorem trace_supplier {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (t : ℕ) (ht : t ∈ n.primeFactors) (ht3 : 3 < t) :
    ∃ u ∈ n.primeFactors, Relation.ReflTransGen (fun a b =>
        a < b ∧ b ∈ n.primeFactors ∧ n.factorization b = 1 ∧ a ∣ b + 1) t u ∧
      ((u ∣ 1 + 3 ^ n.factorization 3 ∧
        (8 ∣ u + 1 → n.factorization 3 % 2 = 1)) ∨ (∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 3 ∧ 1 < n.factorization p ∧
        u ∣ 1 + p ^ n.factorization p ∧ (8 ∣ u + 1 → n.factorization p % 2 = 1)) ∨ (u ∣ 1 + 2 ^ n.factorization 2 ∧ ¬8 ∣ u + 1)) := by
  obtain ⟨p, hp, hd⟩ := supplier_exists hn ht
  have htprime := Nat.prime_of_mem_primeFactors ht
  have hpprime := Nat.prime_of_mem_primeFactors hp
  by_cases hp2 : p = 2
  · subst p
    exact ⟨t, ht, .refl, Or.inr (Or.inr
      ⟨hd, fun h8 => (supplier_mod_eight htprime h8 hd).1 rfl⟩)⟩
  by_cases hp3 : p = 3
  · subst p
    exact ⟨t, ht, .refl, Or.inl ⟨hd, fun h8 => (supplier_mod_eight htprime h8 hd).2⟩⟩
  by_cases he : n.factorization p = 1
  · have hd' : t ∣ p + 1 := by simpa only [he, pow_one, Nat.add_comm] using hd
    have hlt := simple_supplier_gt hpprime htprime hp2 ht3 hd'
    obtain ⟨u, hu, hpath, hterm⟩ := trace_supplier hn p hp (lt_trans ht3 hlt)
    exact ⟨u, hu, Relation.ReflTransGen.head ⟨hlt, hp, he, hd'⟩ hpath, hterm⟩
  · have hpos := hpprime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    exact ⟨t, ht, .refl, Or.inr (Or.inl
      ⟨p, hp, hp2, hp3, by omega, hd, fun h8 => (supplier_mod_eight htprime h8 hd).2⟩)⟩
termination_by n - t
decreasing_by
  have hp_le : p ≤ n := Nat.le_of_dvd hn.2 (Nat.dvd_of_mem_primeFactors hp)
  omega

/-- Paired targets whose upper prime is connected by simple suppliers to a component based at 3. -/
def H1 : Prop :=
  ∀ q : ℕ, ∃ B : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ∈ S → q ∈ S → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32,
      33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) = d) →
    (n.primeFactors.erase 2).card + 2 * q + 1 < n.factorization 2 + 1 →
    (n.primeFactors.filter (fun r => 3 < r ∧
      ∃ s ∈ n.primeFactors, ∃ t ∈ n.primeFactors, s < t ∧
        n.factorization s = 1 ∧ n.factorization t = 1 ∧ 8 ∣ t + 1 ∧
        ∃ a k : ℕ, s + 1 = 2 ^ a * r ∧ t + 1 = 4 ^ (k + 1) * (s + 1) ∧
          ∃ u ∈ n.primeFactors, Relation.ReflTransGen (fun a b =>
        a < b ∧ b ∈ n.primeFactors ∧ n.factorization b = 1 ∧ a ∣ b + 1) t u ∧
          (u ∣ 1 + 3 ^ n.factorization 3 ∧
        (8 ∣ u + 1 → n.factorization 3 % 2 = 1)))).card ≤ B

/-- Paired targets whose upper prime is connected by simple suppliers to another repeated odd component. -/
def H2 : Prop :=
  ∀ q : ℕ, ∃ B : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ∈ S → q ∈ S → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32,
      33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) = d) →
    (n.primeFactors.erase 2).card + 2 * q + 1 < n.factorization 2 + 1 →
    (n.primeFactors.filter (fun r => 3 < r ∧
      ∃ s ∈ n.primeFactors, ∃ t ∈ n.primeFactors, s < t ∧
        n.factorization s = 1 ∧ n.factorization t = 1 ∧ 8 ∣ t + 1 ∧
        ∃ a k : ℕ, s + 1 = 2 ^ a * r ∧ t + 1 = 4 ^ (k + 1) * (s + 1) ∧
          ∃ u ∈ n.primeFactors, Relation.ReflTransGen (fun a b =>
        a < b ∧ b ∈ n.primeFactors ∧ n.factorization b = 1 ∧ a ∣ b + 1) t u ∧
          (∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 3 ∧ 1 < n.factorization p ∧
        u ∣ 1 + p ^ n.factorization p ∧ (8 ∣ u + 1 → n.factorization p % 2 = 1)))).card ≤ B

/-- Paired targets whose upper prime is connected by simple suppliers to the binary component. -/
def H3 : Prop :=
  ∀ q : ℕ, ∃ B : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ∈ S → q ∈ S → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32,
      33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) = d) →
    (n.primeFactors.erase 2).card + 2 * q + 1 < n.factorization 2 + 1 →
    (n.primeFactors.filter (fun r => 3 < r ∧
      ∃ s ∈ n.primeFactors, ∃ t ∈ n.primeFactors, s < t ∧
        n.factorization s = 1 ∧ n.factorization t = 1 ∧ 8 ∣ t + 1 ∧
        ∃ a k : ℕ, s + 1 = 2 ^ a * r ∧ t + 1 = 4 ^ (k + 1) * (s + 1) ∧
          ∃ u ∈ n.primeFactors, Relation.ReflTransGen (fun a b =>
        a < b ∧ b ∈ n.primeFactors ∧ n.factorization b = 1 ∧ a ∣ b + 1) t u ∧
          (u ∣ 1 + 2 ^ n.factorization 2 ∧ ¬8 ∣ u + 1))).card ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R3.H2 := by
  classical
  intro h₁ h₂ h₃ q
  obtain ⟨B₁, b₁⟩ := h₁ q
  obtain ⟨B₂, b₂⟩ := h₂ q
  obtain ⟨B₃, b₃⟩ := h₃ q
  refine ⟨B₁ + B₂ + B₃, ?_⟩
  intro n hn S hS hthree hq hq3 htable hbudget
  let targets (P : ℕ → Prop) : Finset ℕ :=
    n.primeFactors.filter (fun r => 3 < r ∧
      ∃ s ∈ n.primeFactors, ∃ t ∈ n.primeFactors, s < t ∧
        n.factorization s = 1 ∧ n.factorization t = 1 ∧ 8 ∣ t + 1 ∧
        ∃ a k : ℕ, s + 1 = 2 ^ a * r ∧ t + 1 = 4 ^ (k + 1) * (s + 1) ∧
        ∃ u ∈ n.primeFactors, Relation.ReflTransGen (fun a b =>
        a < b ∧ b ∈ n.primeFactors ∧ n.factorization b = 1 ∧ a ∣ b + 1) t u ∧ P u)
  let A := targets (fun u => u ∣ 1 + 3 ^ n.factorization 3 ∧
        (8 ∣ u + 1 → n.factorization 3 % 2 = 1))
  let B := targets (fun u => ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 3 ∧ 1 < n.factorization p ∧
        u ∣ 1 + p ^ n.factorization p ∧ (8 ∣ u + 1 → n.factorization p % 2 = 1))
  let C := targets (fun u => u ∣ 1 + 2 ^ n.factorization 2 ∧ ¬8 ∣ u + 1)
  have ha : A.card ≤ B₁ := b₁ n hn S hS hthree hq hq3 htable hbudget
  have hb : B.card ≤ B₂ := b₂ n hn S hS hthree hq hq3 htable hbudget
  have hc : C.card ≤ B₃ := b₃ n hn S hS hthree hq hq3 htable hbudget
  have cover : (n.primeFactors.filter (fun r => 3 < r ∧
      ∃ s ∈ n.primeFactors, ∃ t ∈ n.primeFactors, s < t ∧
        n.factorization s = 1 ∧ n.factorization t = 1 ∧ 8 ∣ t + 1 ∧
        ∃ a k : ℕ, s + 1 = 2 ^ a * r ∧ t + 1 = 4 ^ (k + 1) * (s + 1))) ⊆ (A ∪ B) ∪ C := by
    intro r hr
    obtain ⟨hrn, hr3, s, hs, t, ht, hst, hse, hte, h8, a, k, hsa, htk⟩ :=
      Finset.mem_filter.mp hr
    obtain ⟨u, hu, hpath, hterm⟩ := trace_supplier hn t ht (by omega)
    rcases hterm with hA | hB | hC
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨hrn, hr3, s, hs, t, ht, hst, hse, hte, h8, a, k, hsa, htk, u, hu, hpath, hA⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨hrn, hr3, s, hs, t, ht, hst, hse, hte, h8, a, k, hsa, htk, u, hu, hpath, hB⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨hrn, hr3, s, hs, t, ht, hst, hse, hte, h8, a, k, hsa, htk, u, hu, hpath, hC⟩)
  have hunion := (Finset.card_le_card cover).trans (Finset.card_union_le (A ∪ B) C)
  have hab := Finset.card_union_le A B
  exact hunion.trans (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R3_H2_R3
