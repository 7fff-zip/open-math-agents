import OMAReductions.R_Green60_green_60_R1
import Mathlib

/-!
# Solymosi cube extraction (step `H1` of reduction `Green60.green_60.R1`)

Induction on `d`. The base sets `X` of a `d`-cube lie in `A`, so `|X + X| ≤ |A + A| = s`.
By Cauchy-Schwarz (`le_card_add_mul_addEnergy`) the additive energy of `X` is at least
`|X|^4 / s`; splitting the energy over pairs `(a, c)` shows that some positive difference `b`
outside the at most `4^d` differences of subset sums of the current steps has at least
`|X|^2 / s - 1 - 2 * 4^d` pairs `(y, y + b)` in `X`. Adding `b` as a new step keeps all subset
sums distinct, and the stated threshold for `d + 1` gives the threshold for `d` with a larger `M`.
The steps are sorted at the end with `Finset.orderEmbOfFin`.
-/

open Finset
open scoped Pointwise Combinatorics.Additive

namespace G60H1

/-- The number of `y ∈ X` with `y + δ ∈ X`. -/
def rep (X : Finset ℕ) (δ : ℕ) : ℕ := (X.filter (fun y => y + δ ∈ X)).card

/-- Number of `q ∈ X × X` with `p.1 + q.1 = p.2 + q.2`. -/
def fib (X : Finset ℕ) (p : ℕ × ℕ) : ℕ := ((X ×ˢ X).filter (fun q => p.1 + q.1 = p.2 + q.2)).card

lemma energy_eq (X : Finset ℕ) : E[X, X] = ∑ p ∈ X ×ˢ X, fib X p := by
  unfold Finset.addEnergy fib
  rw [card_filter, sum_product]
  simp only [card_filter]

lemma fib_le_card (X : Finset ℕ) (p : ℕ × ℕ) : fib X p ≤ X.card := by
  unfold fib
  apply card_le_card_of_injOn (fun q => q.1)
  · intro q hq
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hq
    exact hq.1.1
  · intro q1 hq1 q2 hq2 he
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hq1 hq2
    simp only at he
    ext
    · exact he
    · omega

lemma fib_le_rep_lt (X : Finset ℕ) (p : ℕ × ℕ) (h : p.1 < p.2) :
    fib X p ≤ rep X (p.2 - p.1) := by
  unfold fib rep
  apply card_le_card_of_injOn (fun q => q.2)
  · intro q hq
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hq
    simp only [coe_filter, Set.mem_ofPred_eq]
    refine ⟨hq.1.2, ?_⟩
    have : q.2 + (p.2 - p.1) = q.1 := by omega
    rw [this]; exact hq.1.1
  · intro q1 hq1 q2 hq2 he
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hq1 hq2
    simp only at he
    ext
    · omega
    · exact he

lemma fib_le_rep_gt (X : Finset ℕ) (p : ℕ × ℕ) (h : p.2 < p.1) :
    fib X p ≤ rep X (p.1 - p.2) := by
  unfold fib rep
  apply card_le_card_of_injOn (fun q => q.1)
  · intro q hq
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hq
    simp only [coe_filter, Set.mem_ofPred_eq]
    refine ⟨hq.1.1, ?_⟩
    have : q.1 + (p.1 - p.2) = q.2 := by omega
    rw [this]; exact hq.1.2
  · intro q1 hq1 q2 hq2 he
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hq1 hq2
    simp only at he
    ext
    · exact he
    · omega

/-- The special pairs: diagonal, or a difference in `Bad`. -/
def Sp (Bad : Finset ℕ) (p : ℕ × ℕ) : Prop :=
  p.1 = p.2 ∨ (p.1 < p.2 ∧ p.2 - p.1 ∈ Bad) ∨ (p.2 < p.1 ∧ p.1 - p.2 ∈ Bad)

instance (Bad : Finset ℕ) : DecidablePred (Sp Bad) := by
  intro p; unfold Sp; infer_instance

lemma card_special (X Bad : Finset ℕ) :
    ((X ×ˢ X).filter (Sp Bad)).card ≤ X.card + Bad.card * X.card + Bad.card * X.card := by
  have hsub : (X ×ˢ X).filter (Sp Bad) ⊆
      (X.image (fun a => (a, a)) ∪ Bad.biUnion (fun δ => X.image (fun a => (a, a + δ)))) ∪
        Bad.biUnion (fun δ => X.image (fun a => (a + δ, a))) := by
    intro p hp
    simp only [mem_filter, mem_product, Sp] at hp
    obtain ⟨⟨h1, h2⟩, h | ⟨hlt, hb⟩ | ⟨hlt, hb⟩⟩ := hp
    · apply mem_union_left; apply mem_union_left
      exact mem_image.2 ⟨p.1, h1, by ext <;> simp [h]⟩
    · apply mem_union_left; apply mem_union_right
      exact mem_biUnion.2 ⟨_, hb, mem_image.2 ⟨p.1, h1, by ext <;> simp; omega⟩⟩
    · apply mem_union_right
      exact mem_biUnion.2 ⟨_, hb, mem_image.2 ⟨p.2, h2, by ext <;> simp; omega⟩⟩
  refine (card_le_card hsub).trans ?_
  refine (card_union_le _ _).trans ?_
  refine add_le_add ((card_union_le _ _).trans (add_le_add card_image_le ?_)) ?_
  · exact (card_biUnion_le).trans (by
      calc ∑ δ ∈ Bad, (X.image (fun a => (a, a + δ))).card ≤ ∑ δ ∈ Bad, X.card :=
            sum_le_sum (fun _ _ => card_image_le)
        _ = Bad.card * X.card := by rw [sum_const, smul_eq_mul])
  · exact (card_biUnion_le).trans (by
      calc ∑ δ ∈ Bad, (X.image (fun a => (a + δ, a))).card ≤ ∑ δ ∈ Bad, X.card :=
            sum_le_sum (fun _ _ => card_image_le)
        _ = Bad.card * X.card := by rw [sum_const, smul_eq_mul])

/-- Popular difference avoiding a bad set. -/
lemma popular_diff (X Bad : Finset ℕ) (s : ℕ) (hs : (X + X).card ≤ s) :
    ∃ b, 0 < b ∧ b ∉ Bad ∧ X.card ^ 2 ≤ s * (rep X b + 1 + 2 * Bad.card) := by
  set L := X.sup id
  set b0 := L + 1 + Bad.sup id
  have hb0 : b0 ∉ Bad := by
    intro h
    have := le_sup (f := id) h
    simp only [id] at this
    omega
  set D := ((range (L + 1)).filter (fun δ => 0 < δ ∧ δ ∉ Bad)) ∪ {b0}
  have hD : D.Nonempty := ⟨b0, by simp [D]⟩
  obtain ⟨b, hbD, hbmax⟩ := exists_max_image D (rep X) hD
  have hbgood : 0 < b ∧ b ∉ Bad := by
    simp only [D, mem_union, mem_filter, mem_range, mem_singleton] at hbD
    rcases hbD with ⟨_, h⟩ | h
    · exact h
    · subst h; exact ⟨by omega, hb0⟩
  refine ⟨b, hbgood.1, hbgood.2, ?_⟩
  set m := rep X b
  set x := X.card
  -- pointwise bound
  have hpt : ∀ p ∈ X ×ˢ X, fib X p ≤ (if Sp Bad p then x else 0) + m := by
    intro p hp
    rw [mem_product] at hp
    by_cases hS : Sp Bad p
    · rw [if_pos hS]; exact (fib_le_card X p).trans (Nat.le_add_right _ _)
    · rw [if_neg hS, zero_add]
      simp only [Sp, not_or, not_and] at hS
      have hp1 : p.1 ≤ L := le_sup (f := id) hp.1
      have hp2 : p.2 ≤ L := le_sup (f := id) hp.2
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · refine (fib_le_rep_lt X p h).trans (hbmax _ ?_)
        simp only [D, mem_union, mem_filter, mem_range]
        left; exact ⟨by omega, by omega, hS.2.1 h⟩
      · exact absurd h hS.1
      · refine (fib_le_rep_gt X p h).trans (hbmax _ ?_)
        simp only [D, mem_union, mem_filter, mem_range]
        left; exact ⟨by omega, by omega, hS.2.2 h⟩
  have hE : E[X, X] ≤ x * (x + Bad.card * x + Bad.card * x) + x * x * m := by
    rw [energy_eq]
    refine (sum_le_sum hpt).trans ?_
    rw [sum_add_distrib, sum_ite, sum_const_zero, add_zero, sum_const, sum_const, card_product,
      smul_eq_mul, smul_eq_mul]
    have := card_special X Bad
    have h2 : #({p ∈ X ×ˢ X | Sp Bad p}) * x ≤ (x + Bad.card * x + Bad.card * x) * x :=
      Nat.mul_le_mul_right _ this
    nlinarith
  have hCS := le_card_add_mul_addEnergy X X
  have key : x ^ 2 * x ^ 2 ≤ x ^ 2 * (s * (m + 1 + 2 * Bad.card)) := by
    calc x ^ 2 * x ^ 2 ≤ (X + X).card * E[X, X] := hCS
      _ ≤ s * (x * (x + Bad.card * x + Bad.card * x) + x * x * m) :=
          Nat.mul_le_mul hs hE
      _ = x ^ 2 * (s * (m + 1 + 2 * Bad.card)) := by ring
  rcases Nat.eq_zero_or_pos x with h0 | hpos
  · rw [h0]; simp
  · exact Nat.le_of_mul_le_mul_left key (by positivity)


/-- Distinct subset sums on `B`. -/
def SSI (B : Finset ℕ) : Prop :=
  Set.InjOn (fun T : Finset ℕ => ∑ i ∈ T, i) (B.powerset : Set (Finset ℕ))

/-- Differences of subset sums. -/
def bad (B : Finset ℕ) : Finset ℕ :=
  (B.powerset ×ˢ B.powerset).image (fun p => ∑ i ∈ p.2, i - ∑ i ∈ p.1, i)

lemma card_bad (B : Finset ℕ) : (bad B).card ≤ 4 ^ B.card := by
  refine card_image_le.trans (le_of_eq ?_)
  rw [card_product, card_powerset, ← mul_pow]
  norm_num

lemma mem_bad {B T1 T2 : Finset ℕ} (h1 : T1 ⊆ B) (h2 : T2 ⊆ B) {b : ℕ}
    (h : b + ∑ i ∈ T1, i = ∑ i ∈ T2, i) : b ∈ bad B := by
  refine mem_image.2 ⟨(T1, T2), mem_product.2 ⟨mem_powerset.2 h1, mem_powerset.2 h2⟩, ?_⟩
  simp only
  omega

lemma ssi_insert {B : Finset ℕ} (hB : SSI B) {b : ℕ} (hb : b ∉ bad B) :
    b ∉ B ∧ SSI (insert b B) := by
  have hnot : b ∉ B := by
    intro hm
    apply hb
    apply mem_bad (T1 := ∅) (T2 := {b}) (empty_subset _) (singleton_subset_iff.2 hm)
    simp
  refine ⟨hnot, ?_⟩
  intro T1 hT1 T2 hT2 heq
  simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset] at hT1 hT2
  simp only at heq
  have e1 := subset_insert_iff.1 hT1
  have e2 := subset_insert_iff.1 hT2
  by_cases b1 : b ∈ T1 <;> by_cases b2 : b ∈ T2
  · have s1 := add_sum_erase T1 (fun i => i) b1
    have s2 := add_sum_erase T2 (fun i => i) b2
    have : T1.erase b = T2.erase b := by
      apply hB
      · exact mem_coe.2 (mem_powerset.2 e1)
      · exact mem_coe.2 (mem_powerset.2 e2)
      · simp only; omega
    rw [← insert_erase b1, ← insert_erase b2, this]
  · exfalso
    have s1 := add_sum_erase T1 (fun i => i) b1
    rw [erase_eq_of_notMem b2] at e2
    exact hb (mem_bad e1 e2 (by omega))
  · exfalso
    have s2 := add_sum_erase T2 (fun i => i) b2
    rw [erase_eq_of_notMem b1] at e1
    exact hb (mem_bad e2 e1 (by omega))
  · rw [erase_eq_of_notMem b1] at e1
    rw [erase_eq_of_notMem b2] at e2
    exact hB (mem_coe.2 (mem_powerset.2 e1)) (mem_coe.2 (mem_powerset.2 e2)) heq

lemma numeric (s M K q P Y : ℕ) (hK : 1 ≤ K) (hs : 2 * (4 * K) + 1 ≤ s)
    (hq : q * q ≤ s * (M + 1 + 2 * K))
    (h : (M + 2 * (4 * K) + 1) * (P * P * (2 * s)) ≤ Y * Y) :
    (q + 1 + 2 * K + 1) * P ≤ Y := by
  have h1 : (q + 1 + 2 * K + 1) * (q + 1 + 2 * K + 1) ≤ 2 * s * (M + 2 * (4 * K) + 1) := by
    nlinarith [sq_nonneg ((q : ℤ) - (2 * K + 2)), Nat.zero_le q, Nat.zero_le M]
  have h2 : ((q + 1 + 2 * K + 1) * P) * ((q + 1 + 2 * K + 1) * P) ≤ Y * Y := by
    calc ((q + 1 + 2 * K + 1) * P) * ((q + 1 + 2 * K + 1) * P)
        = ((q + 1 + 2 * K + 1) * (q + 1 + 2 * K + 1)) * (P * P) := by ring
      _ ≤ (2 * s * (M + 2 * (4 * K) + 1)) * (P * P) := Nat.mul_le_mul_right _ h1
      _ = (M + 2 * (4 * K) + 1) * (P * P * (2 * s)) := by ring
      _ ≤ Y * Y := h
  exact Nat.mul_self_le_mul_self_iff.1 h2

lemma cube_ind (s : ℕ) (A : Finset ℕ) (hA : (A + A).card ≤ s) : ∀ d M : ℕ,
    2 * 4 ^ d + 1 ≤ s →
    (M + 2 * 4 ^ d + 1) * (2 * s) ^ (2 ^ d - 1) ≤ A.card ^ (2 ^ d) →
    ∃ B X : Finset ℕ, B.card = d ∧ (∀ b ∈ B, 0 < b) ∧ SSI B ∧ M ≤ X.card ∧ X ⊆ A ∧
      ∀ x ∈ X, ∀ T ⊆ B, x + ∑ i ∈ T, i ∈ A := by
  intro d
  induction d with
  | zero =>
    intro M _ h
    refine ⟨∅, A, rfl, by simp, ?_, ?_, Subset.rfl, ?_⟩
    · intro T1 hT1 T2 hT2 _
      simp only [powerset_empty, coe_singleton, Set.mem_singleton_iff] at hT1 hT2
      rw [hT1, hT2]
    · simp at h; omega
    · intro x hx T hT
      rw [subset_empty.1 hT, sum_empty, add_zero]; exact hx
  | succ d ih =>
    intro M hs h
    set K := 4 ^ d with hKdef
    have hK : 1 ≤ K := Nat.one_le_pow _ _ (by norm_num)
    have h4 : 4 ^ (d + 1) = 4 * K := by rw [pow_succ]; ring
    rw [h4] at hs h
    set q := Nat.sqrt (s * (M + 1 + 2 * K))
    have hq1 : q * q ≤ s * (M + 1 + 2 * K) := Nat.sqrt_le _
    have hq2 : s * (M + 1 + 2 * K) < (q + 1) * (q + 1) := Nat.lt_succ_sqrt _
    have hpow : 2 ^ (d + 1) - 1 = (2 ^ d - 1) + (2 ^ d - 1) + 1 := by
      have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      rw [pow_succ]; omega
    have hY : A.card ^ 2 ^ (d + 1) = A.card ^ 2 ^ d * A.card ^ 2 ^ d := by
      rw [pow_succ, pow_mul, sq]
    rw [hpow, pow_succ, pow_add, hY] at h
    have hC : (q + 1 + 2 * K + 1) * (2 * s) ^ (2 ^ d - 1) ≤ A.card ^ 2 ^ d :=
      numeric s M K q _ _ hK hs hq1 h
    obtain ⟨B, X, hBc, hBpos, hBssi, hXc, hXA, hcube⟩ := ih (q + 1) (by omega) hC
    have hXX : (X + X).card ≤ s := (card_le_card (add_subset_add hXA hXA)).trans hA
    obtain ⟨b, hb0, hbbad, hbig⟩ := popular_diff X (bad B) s hXX
    have hbc := card_bad B
    rw [hBc] at hbc
    obtain ⟨hbB, hssi'⟩ := ssi_insert hBssi hbbad
    refine ⟨insert b B, X.filter (fun y => y + b ∈ X), ?_, ?_, hssi', ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hbB, hBc]
    · intro c hc
      rcases mem_insert.1 hc with rfl | hc
      · exact hb0
      · exact hBpos c hc
    · -- counting
      have hX2 : (q + 1) * (q + 1) ≤ X.card ^ 2 := by rw [sq]; exact Nat.mul_le_mul hXc hXc
      have hlt : s * (M + 1 + 2 * K) < s * (rep X b + 1 + 2 * K) := by
        have : s * (rep X b + 1 + 2 * (bad B).card) ≤ s * (rep X b + 1 + 2 * K) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      have := Nat.lt_of_mul_lt_mul_left hlt
      unfold rep at this
      omega
    · exact (filter_subset _ _).trans hXA
    · intro x hx T hT
      rw [mem_filter] at hx
      by_cases hbT : b ∈ T
      · have s1 := add_sum_erase T (fun i => i) hbT
        have hT' : T.erase b ⊆ B := subset_insert_iff.1 hT
        have := hcube (x + b) hx.2 (T.erase b) hT'
        rw [← s1]
        simpa [add_assoc] using this
      · have hT' : T ⊆ B := (subset_insert_iff_of_notMem hbT).1 hT
        exact hcube x hx.1 T hT'


theorem h1_proof : ∀ (d M : ℕ) (A : Finset ℕ), 1 ≤ A.card →
    (M + 2 * 4 ^ d + 1) * (2 * (A + A).card) ^ (2 ^ d - 1) ≤ A.card ^ (2 ^ d) →
    ∃ (b : Fin d → ℕ) (X : Finset ℕ),
      (∀ i, 0 < b i) ∧
      StrictMono b ∧
      Function.Injective (fun S : Finset (Fin d) => ∑ i ∈ S, b i) ∧
      M ≤ X.card ∧
      ∀ x ∈ X, ∀ S : Finset (Fin d), x + ∑ i ∈ S, b i ∈ A := by
  intro d M A hA h
  set s := (A + A).card with hsdef
  have hAne : A.Nonempty := card_pos.1 (by omega)
  have hxs : A.card ≤ s := card_le_card_add_left hAne
  have hs1 : 1 ≤ s := le_trans hA hxs
  have hsbig : 2 * 4 ^ d + 1 ≤ s := by
    have hpos : 0 < s ^ (2 ^ d - 1) := by positivity
    have e : s ^ 2 ^ d = s ^ (2 ^ d - 1) * s := by
      rw [← pow_succ]; congr 1; have : 1 ≤ 2 ^ d := Nat.one_le_two_pow; omega
    have c1 : (2 * 4 ^ d + 1) * s ^ (2 ^ d - 1) ≤ (M + 2 * 4 ^ d + 1) * (2 * s) ^ (2 ^ d - 1) :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
    have c2 : A.card ^ 2 ^ d ≤ s ^ 2 ^ d := Nat.pow_le_pow_left hxs _
    have c3 : (2 * 4 ^ d + 1) * s ^ (2 ^ d - 1) ≤ s * s ^ (2 ^ d - 1) := by
      rw [mul_comm s, ← e]; omega
    exact Nat.le_of_mul_le_mul_right c3 hpos
  obtain ⟨B, X, hBc, hBpos, hBssi, hXc, _, hcube⟩ := cube_ind s A le_rfl d M hsbig h
  let e := B.orderEmbOfFin hBc
  have hmap : ∀ S : Finset (Fin d), ∑ i ∈ S, e i = ∑ y ∈ S.map e.toEmbedding, y := by
    intro S; rw [sum_map]; rfl
  have hsub : ∀ S : Finset (Fin d), S.map e.toEmbedding ⊆ B := by
    intro S y hy
    obtain ⟨i, _, rfl⟩ := mem_map.1 hy
    exact B.orderEmbOfFin_mem hBc i
  refine ⟨fun i => e i, X, fun i => hBpos _ (B.orderEmbOfFin_mem hBc i), e.strictMono, ?_, hXc, ?_⟩
  · intro S1 S2 heq
    simp only at heq
    rw [hmap, hmap] at heq
    have := hBssi (mem_coe.2 (mem_powerset.2 (hsub S1))) (mem_coe.2 (mem_powerset.2 (hsub S2))) heq
    exact map_injective e.toEmbedding this
  · intro x hx S
    simp only
    rw [hmap]
    exact hcube x hx _ (hsub S)

end G60H1

theorem OMA.solution : OMA.R_Green60_green_60_R1.H1 := by
  unfold OMA.R_Green60_green_60_R1.H1
  exact G60H1.h1_proof
