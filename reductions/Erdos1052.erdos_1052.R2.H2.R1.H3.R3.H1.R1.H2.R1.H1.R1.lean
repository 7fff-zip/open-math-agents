import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H2_R1
import Mathlib

/-!
# Saturation and Anchoring Trichotomy for Pure Binary Cunningham Descendants (R1)

For a multi-prime odd powerful core c >= 225 and a pure binary Cunningham edge
p -> r in S (2p <= r + 1 and ordCompl[2](r + 1) = p), the squarefreeness of S and
coprimality of p with b = 2^a c saturate the p-adic valuation of the unitary-perfect
equation at 1 via 1 + r alone. Hence p does not divide u and r is the unique supplier
of p in S. Furthermore, since r itself divides u times prod over S of (1 + s),
the parent dichotomy classifies r into three anchoring regimes:

1. H1 (unconditional structural theorem): proves p does not divide u, uniqueness of
   the supplier r in S, and the exact anchoring trichotomy for r.
2. H2 (seed-core anchored descendants): r divides u.
3. H3 (rapid-descent anchored descendants): r has a composite-cofactor supplier w in S
   with 6r <= w + 1, r | w + 1, and r < ordCompl[2](w + 1).
4. H4 (binary chain-interior descendants): r has a pure binary supplier w in S with
   2r <= w + 1 and ordCompl[2](w + 1) = r, forming a length-2 binary chain p -> r -> w.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H2_R1_H1_R1

open scoped BigOperators

/-- Unconditional p-adic saturation, supplier uniqueness, and anchoring trichotomy for
pure binary Cunningham edges in S over multi-prime odd powerful cores. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    2 ≤ c.primeFactors.card → 225 ≤ c →
    ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      ∀ p ∈ S, ∀ r ∈ S, 2 * p ≤ r + 1 → ordCompl[2] (r + 1) = p →
        ¬ p ∣ u ∧
        (∀ r' ∈ S, p ∣ r' + 1 → r' = r) ∧
        (r ∣ u ∨
          (∃ w ∈ S, 6 * r ≤ w + 1 ∧ r ∣ w + 1 ∧ r < ordCompl[2] (w + 1)) ∨
          (∃ w ∈ S, 2 * r ≤ w + 1 ∧ ordCompl[2] (w + 1) = r))

/-- Pure binary descendants whose supplier r divides the seed-core numerator u. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    2 ≤ c.primeFactors.card → 225 ≤ c →
    ∃ Mu : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      S.card + ∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2 ≤ a + 1 →
      (S.filter (fun p => ¬ p ∣ u ∧
        ∃ r ∈ S, 2 * p ≤ r + 1 ∧ ordCompl[2] (r + 1) = p ∧ r ∣ u)).card ≤ Mu

/-- Pure binary descendants whose supplier r enters a composite-cofactor rapid-descent edge. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    2 ≤ c.primeFactors.card → 225 ≤ c →
    ∃ Md : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      S.card + ∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2 ≤ a + 1 →
      (S.filter (fun p => ¬ p ∣ u ∧
        ∃ r ∈ S, 2 * p ≤ r + 1 ∧ ordCompl[2] (r + 1) = p ∧
          ∃ w ∈ S, 6 * r ≤ w + 1 ∧ r ∣ w + 1 ∧ r < ordCompl[2] (w + 1))).card ≤ Md

/-- Pure binary descendants continuing to a length-2 binary Cunningham chain in S. -/
def H4 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    2 ≤ c.primeFactors.card → 225 ≤ c →
    ∃ Mc : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      S.card + ∑ q ∈ c.primeFactors, (1 + q ^ c.factorization q).factorization 2 ≤ a + 1 →
      (S.filter (fun p => ¬ p ∣ u ∧
        ∃ r ∈ S, 2 * p ≤ r + 1 ∧ ordCompl[2] (r + 1) = p ∧
          ∃ w ∈ S, 2 * r ≤ w + 1 ∧ ordCompl[2] (w + 1) = r)).card ≤ Mc

theorem main :
    H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 c hc_odd hc_pow hc_card hc225
  obtain ⟨Mu, hMu⟩ := h2 c hc_odd hc_pow hc_card hc225
  obtain ⟨Md, hMd⟩ := h3 c hc_odd hc_pow hc_card hc225
  obtain ⟨Mc, hMc⟩ := h4 c hc_odd hc_pow hc_card hc225
  refine ⟨Mu + Md + Mc, fun a S => ?_⟩
  dsimp only
  intro ha5 hS4 hSub hSprime heq hcard
  set b := 2 ^ a * c
  set u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
  set S1 := S.filter (fun p => ∃ r ∈ S, 2 * p ≤ r + 1 ∧ ordCompl[2] (r + 1) = p)
  set Su := S.filter (fun p => ¬ p ∣ u ∧
    ∃ r ∈ S, 2 * p ≤ r + 1 ∧ ordCompl[2] (r + 1) = p ∧ r ∣ u)
  set Sd := S.filter (fun p => ¬ p ∣ u ∧
    ∃ r ∈ S, 2 * p ≤ r + 1 ∧ ordCompl[2] (r + 1) = p ∧
      ∃ w ∈ S, 6 * r ≤ w + 1 ∧ r ∣ w + 1 ∧ r < ordCompl[2] (w + 1))
  set Sc := S.filter (fun p => ¬ p ∣ u ∧
    ∃ r ∈ S, 2 * p ≤ r + 1 ∧ ordCompl[2] (r + 1) = p ∧
      ∃ w ∈ S, 2 * r ≤ w + 1 ∧ ordCompl[2] (w + 1) = r)
  have hsub : S1 ⊆ Su ∪ (Sd ∪ Sc) := by
    intro p hp
    obtain ⟨hpS, r, hrS, h2p, hoc⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp_ndvd_u, _, htri⟩ :=
      h1 c hc_odd hc_pow hc_card hc225 a S ha5 hS4 hSub hSprime heq p hpS r hrS h2p hoc
    rcases htri with hru | hdesc | hchain
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpS, hp_ndvd_u, r, hrS, h2p, hoc, hru⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hpS, hp_ndvd_u, r, hrS, h2p, hoc, hdesc⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hpS, hp_ndvd_u, r, hrS, h2p, hoc, hchain⟩))
  have hMu' : Su.card ≤ Mu := hMu a S ha5 hS4 hSub hSprime heq hcard
  have hMd' : Sd.card ≤ Md := hMd a S ha5 hS4 hSub hSprime heq hcard
  have hMc' : Sc.card ≤ Mc := hMc a S ha5 hS4 hSub hSprime heq hcard
  calc S1.card
      ≤ (Su ∪ (Sd ∪ Sc)).card := Finset.card_le_card hsub
    _ ≤ Su.card + (Sd ∪ Sc).card := Finset.card_union_le Su (Sd ∪ Sc)
    _ ≤ Su.card + (Sd.card + Sc.card) := add_le_add le_rfl (Finset.card_union_le Sd Sc)
    _ ≤ Mu + (Md + Mc) := add_le_add hMu' (add_le_add hMd' hMc')
    _ = Mu + Md + Mc := by omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R1_H2_R1_H1_R1
