import OMAReductions.R_Erdos101_erdos_101_R4_H2_R3_H2_R1
import Mathlib.Combinatorics.Enumerative.DoubleCounting

-- Credit: @ThatServerGuy

/-! A cut can be chosen by double counting. For each right endpoint of an adjacent
pair, discard the pairs whose half-open interval in the vertex multiset is small.
Every remaining pair admits many choices of a cut. Iterate for the three gaps. -/

namespace FourStripExtraction

open Finset
open scoped Classical

/-- A cut just to the right of `r`: it lies below every strictly larger occupied value. -/
private lemma right_cut {α : Type} (V : Finset α) (x : α → ℝ) (r : ℝ) :
    ∃ s : ℝ, r < s ∧ ∀ b ∈ V, r < x b → s < x b := by
  let above := V.filter (fun b => r < x b)
  by_cases h : above.Nonempty
  · obtain ⟨b, hb, hm⟩ := above.exists_min_image x h
    have hr := (mem_filter.mp hb).2
    refine ⟨(r + x b) / 2, by linarith, ?_⟩
    intro a ha hra
    have hba := hm a (mem_filter.mpr ⟨ha, hra⟩)
    linarith
  · exact ⟨r+1, by linarith, fun b hb hr => (h ⟨b, mem_filter.mpr ⟨hb, hr⟩⟩).elim⟩

/-- Fixing the second endpoint, all short pairs lie in a single short interval:
take the smallest first coordinate among them. This counts ties with multiplicity. -/
private lemma bad_fiber {α β : Type} (V : Finset α) (Q : Finset β) (x : α → ℝ)
    (a b : β → α) (hmem : ∀ q ∈ Q, a q ∈ V ∧ b q ∈ V ∧ x (a q) < x (b q))
    (hinj : Set.InjOn (fun q => (a q, b q)) (Q : Set β)) (k : ℝ) (hk : 0 ≤ k) (v : α) :
    ((Q.filter (fun q => b q = v ∧
      ((V.filter (fun w => x (a q) ≤ x w ∧ x w < x (b q))).card : ℝ) < k)).card : ℝ) ≤ k := by
  let F := Q.filter (fun q => b q = v ∧
    ((V.filter (fun w => x (a q) ≤ x w ∧ x w < x (b q))).card : ℝ) < k)
  change (F.card : ℝ) ≤ k
  by_cases hF : F.Nonempty
  · obtain ⟨p, hp, hmin⟩ := F.exists_min_image (fun q => x (a q)) hF
    obtain ⟨_, hpV, hpShort⟩ := mem_filter.mp hp
    refine le_trans ?_ hpShort.le
    exact_mod_cast (Finset.card_le_card_of_injOn (s := F)
      (t := V.filter (fun w => x (a p) ≤ x w ∧ x w < x (b p))) a (by
        intro q hq
        obtain ⟨hqQ, hqV, _⟩ := mem_filter.mp hq
        exact mem_filter.mpr ⟨(hmem q hqQ).1, hmin q hq, by simpa [hpV, hqV] using (hmem q hqQ).2.2⟩)
      (by
        intro q hq t ht he
        obtain ⟨hqQ, hqV, _⟩ := mem_filter.mp hq
        obtain ⟨htQ, htV, _⟩ := mem_filter.mp ht
        exact hinj hqQ htQ (Prod.ext he (hqV.trans htV.symm))))
  · simpa [Finset.not_nonempty_iff_eq_empty.mp hF] using hk

/-- A dense family with an injective strictly ordered pair projection admits a common
cut in that gap on a subfamily of density `(c/2)^2`. The only size assumption is `|V|>0`. -/
private lemma one_cut {α β : Type} (V : Finset α) (Q : Finset β) (x : α → ℝ)
    (a b : β → α) {c : ℝ} (hc : 0 < c) (hn : 0 < V.card)
    (hd : c * (V.card : ℝ)^2 ≤ Q.card)
    (hmem : ∀ q ∈ Q, a q ∈ V ∧ b q ∈ V ∧ x (a q) < x (b q))
    (hinj : Set.InjOn (fun q => (a q, b q)) (Q : Set β)) :
    ∃ s : ℝ, (c/2)^2 * (V.card : ℝ)^2 ≤ (Q.filter (fun q => x (a q) < s ∧ s < x (b q))).card := by
  let n : ℝ := V.card
  have hn' : 0 < n := by dsimp [n]; exact_mod_cast hn
  let k := c / 2 * n
  have hk : 0 ≤ k := by dsimp [k]; positivity
  let between (q : β) (w : α) := x (a q) ≤ x w ∧ x w < x (b q)
  let short (q : β) := ((V.filter (between q)).card : ℝ) < k
  let B := Q.filter short
  let G := Q.filter (fun q => ¬ short q)
  have badBound : (B.card : ℝ) ≤ n*k := by
    have maps : Set.MapsTo b (B : Set β) (V : Set α) := fun q hq => (hmem q (mem_filter.mp hq).1).2.1
    calc
      (B.card : ℝ) = ∑ v ∈ V, (((B.filter (fun q => b q = v)).card) : ℝ) := by
        exact_mod_cast (Finset.card_eq_sum_card_fiberwise maps)
      _ ≤ V.card • k := by
        apply Finset.sum_le_card_nsmul
        intro v _
        have h := bad_fiber V Q x a b hmem hinj k hk v
        simpa only [B, short, between, filter_filter, and_comm] using h
      _ = n*k := nsmul_eq_mul _ _
  have sizes : (B.card : ℝ) + (G.card : ℝ) = Q.card := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := Q) short)
  change c*n^2 ≤ Q.card at hd
  have goodBound : n*k ≤ (G.card : ℝ) := by dsimp [k] at *; linarith
  let score (w : α) := (G.filter (fun q => between q w)).card
  obtain ⟨w, hw, hmax⟩ := V.exists_max_image score (Finset.card_pos.mp hn)
  have hmass := Finset.card_nsmul_le_card_nsmul (R := ℝ) (s := G) (t := V) between
    (m := k) (n := (score w : ℝ)) (fun q hq => le_of_not_gt (mem_filter.mp hq).2)
    (fun v hv => by exact_mod_cast hmax v hv)
  simp only [nsmul_eq_mul] at hmass
  change (G.card : ℝ)*k ≤ n*(score w : ℝ) at hmass
  have hscore : k^2 ≤ (score w : ℝ) := by
    apply le_of_mul_le_mul_left _ hn'
    calc n*k^2 = (n*k)*k := by ring
         _ ≤ (G.card : ℝ)*k := mul_le_mul_of_nonneg_right goodBound hk
         _ ≤ n*(score w : ℝ) := hmass
  obtain ⟨s, hws, hs⟩ := right_cut V x (x w)
  refine ⟨s, ?_⟩
  have hle : score w ≤ (Q.filter (fun q => x (a q) < s ∧ s < x (b q))).card := by
    apply Finset.card_le_card
    intro q hq
    obtain ⟨hqG, haw, hwb⟩ := mem_filter.mp hq
    have hqQ := (mem_filter.mp hqG).1
    exact mem_filter.mpr ⟨hqQ, haw.trans_lt hws, hs _ (hmem q hqQ).2.1 hwb⟩
  calc (c/2)^2 * (V.card : ℝ)^2 = k^2 := by dsimp [k,n]; ring
       _ ≤ (score w : ℝ) := hscore
       _ ≤ _ := by exact_mod_cast hle

end FourStripExtraction

open Finset FourStripExtraction
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R1.H1 := by
  intro c hc
  let next (d : ℝ) := (d/2)^2
  have next_pos {d : ℝ} (hd : 0 < d) : 0 < next d := by dsimp [next]; positivity
  let δ := next (next (next c))
  have hδ : 0 < δ := next_pos (next_pos (next_pos hc))
  refine ⟨δ, hδ, 1, ?_⟩
  intro α x V Q hn hd hq hab hbc hcd
  let a := fun q : α × α × α × α => q.1
  let b := fun q : α × α × α × α => q.2.1
  let third := fun q : α × α × α × α => q.2.2.1
  let fourth := fun q : α × α × α × α => q.2.2.2
  let crosses (f g : α × α × α × α → α) (s : ℝ) (q : α × α × α × α) := x (f q) < s ∧ s < x (g q)
  obtain ⟨s, hs⟩ := one_cut V Q x a b hc hn hd
    (fun q h => ⟨(hq q h).1, (hq q h).2.1, (hq q h).2.2.2.2.1⟩) hab
  let S := Q.filter (crosses a b s)
  have hS : S ⊆ Q := filter_subset _ _
  obtain ⟨t, ht⟩ := one_cut V S x b third (next_pos hc) hn hs
    (fun q h => ⟨(hq q (hS h)).2.1, (hq q (hS h)).2.2.1, (hq q (hS h)).2.2.2.2.2.1⟩)
    (hbc.mono hS)
  let T := S.filter (crosses b third t)
  have hT : T ⊆ Q := (filter_subset _ S).trans hS
  obtain ⟨u, hu⟩ := one_cut V T x third fourth (next_pos (next_pos hc)) hn ht
    (fun q h => ⟨(hq q (hT h)).2.2.1, (hq q (hT h)).2.2.2.1, (hq q (hT h)).2.2.2.2.2.2⟩)
    (hcd.mono hT)
  let U := T.filter (crosses third fourth u)
  change δ * (V.card : ℝ)^2 ≤ U.card at hu
  have hn' : (0 : ℝ) < V.card := by exact_mod_cast (show 0 < V.card from hn)
  have hUpos : (0 : ℝ) < U.card := (mul_pos hδ (sq_pos_of_pos hn')).trans_le hu
  obtain ⟨q, hqu⟩ := card_pos.mp (show 0 < U.card by exact_mod_cast hUpos)
  have hqt := (mem_filter.mp hqu).1
  have hqs := (mem_filter.mp hqt).1
  refine ⟨s, t, u, (mem_filter.mp hqs).2.2.trans (mem_filter.mp hqt).2.1,
    (mem_filter.mp hqt).2.2.trans (mem_filter.mp hqu).2.1, hu.trans ?_⟩
  apply Nat.cast_le.mpr
  apply card_le_card
  intro q h
  obtain ⟨h₂, hdu, hue⟩ := mem_filter.mp h
  obtain ⟨h₁, hbt, htd⟩ := mem_filter.mp h₂
  obtain ⟨h₀, has, hsb⟩ := mem_filter.mp h₁
  exact mem_filter.mpr ⟨h₀, has, hsb, hbt, htd, hdu, hue⟩
