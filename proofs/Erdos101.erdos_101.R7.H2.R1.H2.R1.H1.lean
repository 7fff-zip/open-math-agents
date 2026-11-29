import OMAReductions.R_Erdos101_erdos_101_R7_H2_R1_H2_R1
import Mathlib

/-!
Ordered cuts for a pair-linear four-uniform hypergraph. The parent reduction
of @bennybuoy suggests the equal-population partition. We rank distinct real
coordinates, charge every bad edge to a pair of vertices, and recover cuts
from the smallest occupied coordinate at each of three thresholds.
-/

open scoped Classical BigOperators
open Finset

namespace OrderedCut101

private noncomputable def rank (X : Finset ℝ) (t : ℝ) : ℕ :=
  (X.filter (fun u => u < t)).card

private lemma rank_mono (X : Finset ℝ) : Monotone (rank X) := by
  intro a b hab
  apply Finset.card_le_card
  intro u hu
  obtain ⟨huX, hua⟩ := Finset.mem_filter.mp hu
  exact Finset.mem_filter.mpr ⟨huX, hua.trans_le hab⟩

private lemma rank_lt (X : Finset ℝ) {a c : ℝ} (ha : a ∈ X) (hac : a < c) :
    rank X a < rank X c := by
  apply Finset.card_lt_card
  apply lt_of_le_of_ne
  · intro u hu
    obtain ⟨huX, hua⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨huX, hua.trans hac⟩
  · intro h
    have hc : a ∈ X.filter (fun t => t < c) := Finset.mem_filter.mpr ⟨ha, hac⟩
    rw [← h] at hc
    exact (lt_irrefl a) (Finset.mem_filter.mp hc).2

private lemma rank_inj (X : Finset ℝ) : Set.InjOn (rank X) X := by
  intro a ha c hc h
  rcases lt_trichotomy a c with hlt | heq | hgt
  · exact ((rank_lt X ha hlt).ne h).elim
  · exact heq
  · exact ((rank_lt X hc hgt).ne h.symm).elim

private lemma vertex_fiber {V : Type} (W : Finset V) (x : V → ℝ)
    (hx : ∀ t, (W.filter (fun p => x p = t)).card ≤ 4)
    {b : ℕ} (hb : 0 < b) (k : ℕ) :
    (W.filter (fun p => rank (W.image x) (x p) / b = k)).card ≤ 4 * b := by
  classical
  let X := W.image x
  let Z := X.filter (fun t => rank X t / b = k)
  let U := W.filter (fun p => rank X (x p) / b = k)
  have hZ : Z.card ≤ b := by
    rw [← Finset.card_range b]
    apply Finset.card_le_card_of_injOn (fun t => rank X t % b)
    · intro t _
      exact Finset.mem_range.mpr (Nat.mod_lt _ hb)
    · intro t ht v hv hev
      change rank X t % b = rank X v % b at hev
      obtain ⟨htX, htk⟩ := Finset.mem_filter.mp ht
      obtain ⟨hvX, hvk⟩ := Finset.mem_filter.mp hv
      apply rank_inj X htX hvX
      calc rank X t = rank X t % b + b * (rank X t / b) := (Nat.mod_add_div _ _).symm
        _ = rank X v % b + b * (rank X v / b) := by rw [hev, htk, hvk]
        _ = rank X v := Nat.mod_add_div _ _
  have maps : (U : Set V).MapsTo x Z := by
    intro p hp
    obtain ⟨hpW, htag⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem x hpW, htag⟩
  change U.card ≤ 4 * b
  calc U.card = ∑ t ∈ Z, (U.filter (fun p => x p = t)).card :=
         Finset.card_eq_sum_card_fiberwise maps
    _ ≤ ∑ _t ∈ Z, 4 := by
      apply Finset.sum_le_sum
      intro t _
      apply le_trans _ (hx t)
      apply Finset.card_le_card
      intro p hp
      obtain ⟨hpU, hpt⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpU).1, hpt⟩
    _ = 4 * Z.card := by simp [Nat.mul_comm]
    _ ≤ 4 * b := Nat.mul_le_mul_left _ hZ

private lemma bad_bound {V I : Type} (W : Finset V) (F : Finset I)
    (E : I → Finset V) (tag : V → ℕ) (K : ℕ)
    (hK : ∀ k, (W.filter (fun p => tag p = k)).card ≤ K)
    (hE : ∀ i ∈ F, E i ⊆ W)
    (hlin : ∀ i ∈ F, ∀ j ∈ F, ∀ p ∈ E i, ∀ q ∈ E i,
      p ≠ q → p ∈ E j → q ∈ E j → i = j) :
    (F.filter (fun i => ¬ Set.InjOn tag (E i))).card ≤ W.card * K := by
  classical
  let B := F.filter (fun i => ¬ Set.InjOn tag (E i))
  let pairs := W.biUnion (fun p => (W.filter (fun q => tag q = tag p)).image (fun q => (p,q)))
  have choosePair (i : ↥B) : ∃ z : V × V, z.1 ∈ E i ∧ z.2 ∈ E i ∧
        z.1 ≠ z.2 ∧ tag z.1 = tag z.2 := by
    have h := (Finset.mem_filter.mp i.property).2
    by_contra hh
    apply h
    intro p hp q hq ht
    by_contra hn
    exact hh ⟨(p,q), hp, hq, hn, ht⟩
  choose pair hp hq hne heq using choosePair
  have hBp : B.card ≤ pairs.card := by
    calc B.card = B.attach.card := Finset.card_attach.symm
         _ ≤ pairs.card := ?_
    apply Finset.card_le_card_of_injOn pair
    · intro i _
      have hi := (Finset.mem_filter.mp i.property).1
      apply Finset.mem_biUnion.mpr
      refine ⟨(pair i).1, hE i hi (hp i), ?_⟩
      exact Finset.mem_image.mpr ⟨(pair i).2, Finset.mem_filter.mpr
        ⟨hE i hi (hq i), (heq i).symm⟩, rfl⟩
    · intro i _ j _ hij
      apply Subtype.ext
      apply hlin _ (Finset.mem_filter.mp i.property).1 _ (Finset.mem_filter.mp j.property).1
        _ (hp i) _ (hq i) (hne i)
      · rw [hij]; exact hp j
      · rw [hij]; exact hq j
  calc B.card ≤ pairs.card := hBp
    _ ≤ ∑ p ∈ W, ((W.filter (fun q => tag q = tag p)).image (fun q => (p,q))).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ W, K := by
      apply Finset.sum_le_sum
      intro p _
      exact (Finset.card_image_le).trans (hK (tag p))
    _ = W.card * K := by simp

private lemma label_cut (X : Finset ℝ) (f : ℝ → ℕ) (mono : Monotone f)
    (k : ℕ) (hk : ∃ t ∈ X, k ≤ f t) :
    ∃ c : ℝ, ∀ t ∈ X, (f t < k → t < c) ∧ (k ≤ f t → c ≤ t) := by
  classical
  let S := X.filter (fun t => k ≤ f t)
  obtain ⟨t, ht, htk⟩ := hk
  have hs : S.Nonempty := ⟨t, Finset.mem_filter.mpr ⟨ht, htk⟩⟩
  refine ⟨S.min' hs, fun u hu => ⟨?_, ?_⟩⟩
  · intro hlt
    by_contra! hle
    have hc := (Finset.mem_filter.mp (S.min'_mem hs)).2
    exact (not_lt_of_ge (hc.trans (mono hle))) hlt
  · intro hle
    exact S.min'_le _ (Finset.mem_filter.mpr ⟨hu, hle⟩)

private lemma common_cuts {V I : Type} (W : Finset V) (E : I → Finset V) (x : V → ℝ)
    (f : ℝ → ℕ) (hm : Monotone f) (T : Finset I) (pat : Finset ℕ)
    (hT : T.Nonempty) (hp : pat.card = 4) (hW : ∀ i ∈ T, E i ⊆ W)
    (hsame : ∀ i ∈ T, (E i).image (fun v => f (x v)) = pat) :
    ∃ a b c : ℝ, a < b ∧ b < c ∧ ∀ i ∈ T,
      (∃ p ∈ E i, x p < a) ∧ (∃ q ∈ E i, a ≤ x q ∧ x q < b) ∧
      (∃ r ∈ E i, b ≤ x r ∧ x r < c) ∧ (∃ s ∈ E i, c ≤ x s) := by
  classical
  let z := pat.orderEmbOfFin hp
  have get (i : I) (hi : i ∈ T) (j : Fin 4) : ∃ p ∈ E i, f (x p) = z j := by
    have hj : z j ∈ pat := Finset.orderEmbOfFin_mem _ _ _
    rw [← hsame i hi] at hj
    exact Finset.mem_image.mp hj
  obtain ⟨i₀, hi₀⟩ := hT
  let X := W.image x
  have inX (i : I) (hi : i ∈ T) (p : V) (hp : p ∈ E i) : x p ∈ X :=
    Finset.mem_image_of_mem x (hW i hi hp)
  have occupied (j : Fin 4) : ∃ t ∈ X, z j ≤ f t := by
    obtain ⟨p,hp,he⟩ := get i₀ hi₀ j
    exact ⟨x p, inX i₀ hi₀ p hp, he.ge⟩
  obtain ⟨a,ha⟩ := label_cut X f hm (z 1) (occupied 1)
  obtain ⟨b,hb⟩ := label_cut X f hm (z 2) (occupied 2)
  obtain ⟨c,hc⟩ := label_cut X f hm (z 3) (occupied 3)
  have l01 : z 0 < z 1 := z.strictMono (by decide)
  have l12 : z 1 < z 2 := z.strictMono (by decide)
  have l23 : z 2 < z 3 := z.strictMono (by decide)
  have bands (i : I) (hi : i ∈ T) :
      (∃ p ∈ E i, x p < a) ∧ (∃ q ∈ E i, a ≤ x q ∧ x q < b) ∧
      (∃ r ∈ E i, b ≤ x r ∧ x r < c) ∧ (∃ s ∈ E i, c ≤ x s) := by
    obtain ⟨p,hp,ep⟩ := get i hi 0
    obtain ⟨q,hq,eq⟩ := get i hi 1
    obtain ⟨r,hr,er⟩ := get i hi 2
    obtain ⟨s,hs,es⟩ := get i hi 3
    exact ⟨⟨p,hp,(ha _ (inX i hi p hp)).1 (ep.trans_lt l01)⟩,
      ⟨q,hq,(ha _ (inX i hi q hq)).2 eq.ge,(hb _ (inX i hi q hq)).1 (eq.trans_lt l12)⟩,
      ⟨r,hr,(hb _ (inX i hi r hr)).2 er.ge,(hc _ (inX i hi r hr)).1 (er.trans_lt l23)⟩,
      ⟨s,hs,(hc _ (inX i hi s hs)).2 es.ge⟩⟩
  obtain ⟨_,⟨q,_,haq,hqb⟩,⟨r,_,hbr,hrc⟩,_⟩ := bands i₀ hi₀
  exact ⟨a,b,c,haq.trans_lt hqb,hbr.trans_lt hrc,bands⟩

end OrderedCut101

open OrderedCut101 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R1_H2_R1.H1 := by
  classical
  intro η hη
  obtain ⟨m, hm⟩ := exists_nat_gt (max (16 / η) (1 : ℝ))
  have hmR : (0 : ℝ) < m := lt_trans zero_lt_one ((le_max_right _ _).trans_lt hm)
  have hmN : 0 < m := by exact_mod_cast hmR
  have hm16 : 16 < (m : ℝ) * η := (div_lt_iff₀ hη).mp ((le_max_left _ _).trans_lt hm)
  let δ : ℝ := (η / 2) / (2 : ℝ)^m
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ,hδ,m,?_⟩
  intro V I W F x E hn hF hx hE hlin
  let b := W.card / m + 1
  have hb : 0 < b := Nat.succ_pos _
  have hbm : b * m ≤ 2 * W.card := by
    dsimp [b]; rw [Nat.add_mul, Nat.one_mul]
    have h := Nat.div_mul_le_self W.card m
    omega
  have hgap : W.card < m * b := by
    have e := Nat.mod_add_div W.card m
    have h := Nat.mod_lt W.card hmN
    dsimp [b]; nlinarith only [e,h]
  let X := W.image x
  let f := fun t => rank X t / b
  let tag := fun p => f (x p)
  have hmono : Monotone f := fun _ _ h => Nat.div_le_div_right (rank_mono X h)
  have ht (p : V) : tag p < m := by
    apply (Nat.div_lt_iff_lt_mul hb).mpr
    have hr : rank X (x p) ≤ W.card :=
      (Finset.card_le_card (Finset.filter_subset _ X)).trans Finset.card_image_le
    exact hr.trans_lt hgap
  let G := F.filter (fun i => Set.InjOn tag (E i))
  let B := F.filter (fun i => ¬ Set.InjOn tag (E i))
  have hbad : B.card ≤ W.card * (4*b) :=
    bad_bound W F E tag (4*b) (vertex_fiber W x hx hb) (fun i hi => (hE i hi).1) hlin
  have hbmR : (b : ℝ) * m ≤ 2 * W.card := by exact_mod_cast hbm
  have hn0 : (0 : ℝ) < W.card := by exact_mod_cast (lt_of_lt_of_le hmN hn)
  have hbR : (4 : ℝ) * b ≤ η/2 * W.card := by
    apply (mul_le_mul_iff_left₀ hmR).mp
    have h := mul_le_mul_of_nonneg_right hm16.le hn0.le
    nlinarith only [hbmR,h]
  have hbadR : (B.card : ℝ) ≤ η/2 * (W.card : ℝ)^2 := by
    have hb' : (B.card : ℝ) ≤ W.card * ((4:ℝ) * b) := by exact_mod_cast hbad
    have h := mul_le_mul_of_nonneg_left hbR hn0.le
    nlinarith only [hb',h]
  have hsplit : G.card + B.card = F.card := Finset.card_filter_add_card_filter_not _
  have hsplitR : (G.card : ℝ) + B.card = F.card := by exact_mod_cast hsplit
  have hgood : η/2 * (W.card:ℝ)^2 ≤ G.card := by linarith only [hsplitR,hF,hbadR]
  let pattern := fun i => (E i).image tag
  let palette := (Finset.range m).powerset
  have hmap : ∀ i ∈ G, pattern i ∈ palette := by
    intro i _
    apply Finset.mem_powerset.mpr
    intro j hj
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (ht p)
  have hpal : (palette.card : ℝ) = (2 : ℝ)^m := by simp [palette]
  have hbudget : palette.card • (δ * (W.card : ℝ)^2) ≤ (G.card : ℝ) := by
    rw [nsmul_eq_mul, hpal]
    calc (2 : ℝ)^m * (δ * (W.card:ℝ)^2) = η/2 * (W.card:ℝ)^2 := by
          dsimp [δ]; field_simp
      _ ≤ (G.card:ℝ) := hgood
  have hpal_ne : palette.Nonempty := ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  obtain ⟨pat, _, hmass⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmap hpal_ne hbudget
  let T := G.filter (fun i => pattern i = pat)
  change δ * (W.card:ℝ)^2 ≤ (T.card:ℝ) at hmass
  have hTne : T.Nonempty := by
    apply Finset.card_pos.mp
    have hpos : 0 < (T.card:ℝ) := lt_of_lt_of_le (mul_pos hδ (sq_pos_of_pos hn0)) hmass
    exact_mod_cast hpos
  have hTG : T ⊆ G := Finset.filter_subset _ _
  have hTF : T ⊆ F := hTG.trans (Finset.filter_subset _ _)
  have same (i : I) (hi : i ∈ T) : (E i).image tag = pat := (Finset.mem_filter.mp hi).2
  obtain ⟨i,hi⟩ := hTne
  have hpat : pat.card = 4 := by
    rw [← same i hi, Finset.card_image_of_injOn (Finset.mem_filter.mp (hTG hi)).2]
    exact (hE i (hTF hi)).2
  obtain ⟨a,b',c,hab,hbc,hbands⟩ := common_cuts W E x f hmono T pat ⟨i,hi⟩ hpat
    (fun j hj => (hE j (hTF hj)).1) same
  exact ⟨a,b',c,hab,hbc,T,hTF,hmass,hbands⟩
