import FormalConjectures.GreensOpenProblems.«19»

/-!
# Proof of Ben Green's Open Problem 19 (`C = 4`)

This file contains a self-contained proof of `Green19.green_19 : Green19.C = 4`:
- **Lower bound (`4 ≤ C`)**: We construct a Behrend 3-AP-free set `B`, build the associated
  Ruzsa–Szemerédi triforce triple system `T ⊆ (Fin M)³`, and pull `T` back along uniformly random
  maps `π₁, π₂, π₃ : 𝔽₂ n → Fin M`. A 2nd-moment bound on `|A|` and a 4th-moment bound on `|S_d A|`
  (with a union bound over `d ≠ 0`) yield for every `c < 4` that `¬ ValidExponent c`.
- **Upper bound (`ValidExponent 4`, hence `C ≤ 4`)**: We combine an iterative box-norm partition
  refinement with 1-variable Fourier regularity on subspaces `W ≤ 𝔽₂ n`, control the structured
  part via the `U²(W)` norm, and apply an elementary deletion lower bound for triforces
  (`≥ α⁴ / 256`) together with Jensen's inequality.
-/

open Finset Real Green19

namespace Green19Proof

/- ## Section 1: Basic arithmetic in `𝔽₂ n` -/

lemma f2_add_self {n : ℕ} (x : 𝔽₂ n) : x + x = 0 := by
  funext i
  change x i + x i = 0
  generalize x i = a
  fin_cases a <;> rfl

lemma f2_add_cancel_left {n : ℕ} (x y : 𝔽₂ n) : x + (x + y) = y := by
  rw [← add_assoc, f2_add_self, zero_add]

lemma f2_add_cancel_right {n : ℕ} (x y : 𝔽₂ n) : x + y + y = x := by
  rw [add_assoc, f2_add_self, add_zero]

lemma f2_eq_add_iff {n : ℕ} (x y d : 𝔽₂ n) : x + d = y ↔ x = y + d := by
  constructor <;> intro h
  · rw [← h, f2_add_cancel_right]
  · rw [h, f2_add_cancel_right]

lemma f2_card (n : ℕ) : Fintype.card (𝔽₂ n) = 2 ^ n := by
  simp [𝔽₂, 𝔽, ZMod.card]

lemma f2_add_ne_self {n : ℕ} (x d : 𝔽₂ n) (hd : d ≠ 0) : x + d ≠ x := by
  intro h
  apply hd
  have h1 : x + (x + d) = x + x := congrArg (x + ·) h
  rw [f2_add_cancel_left, f2_add_self] at h1
  exact h1

/- ## Section 2: Behrend's 3-AP-free set -/

def baseEncode (b : ℕ) {D : ℕ} (a : Fin D → ℕ) : ℕ :=
  ∑ i : Fin D, a i * b ^ i.val

lemma baseEncode_lt {b D : ℕ} (a : Fin D → ℕ) (ha : ∀ i, a i < b) :
    baseEncode b a < b ^ D := by
  induction D with
  | zero =>
    simp [baseEncode]
  | succ D ih =>
    unfold baseEncode
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
    have hpull :
        ∑ i : Fin D, a i.succ * (b * b ^ i.val) =
          b * baseEncode b (fun i => a i.succ) := by
      unfold baseEncode
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hpull]
    have h0 : a 0 < b := ha 0
    have hrest : baseEncode b (fun i => a i.succ) < b ^ D :=
      ih (fun i => a i.succ) (fun i => ha i.succ)
    have h1 : baseEncode b (fun i => a i.succ) + 1 ≤ b ^ D := hrest
    nlinarith

lemma baseEncode_inj {b D : ℕ} (hb : 0 < b) (a₁ a₂ : Fin D → ℕ)
    (h₁ : ∀ i, a₁ i < b) (h₂ : ∀ i, a₂ i < b)
    (heq : baseEncode b a₁ = baseEncode b a₂) : a₁ = a₂ := by
  induction D with
  | zero =>
    exact Subsingleton.elim a₁ a₂
  | succ D ih =>
    have expand : ∀ a : Fin (D + 1) → ℕ,
        baseEncode b a = a 0 + b * baseEncode b (fun i => a i.succ) := by
      intro a
      unfold baseEncode
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ']
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [expand a₁, expand a₂] at heq
    have hmod : a₁ 0 = a₂ 0 := by
      have hm := congrArg (· % b) heq
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (h₁ 0), Nat.mod_eq_of_lt (h₂ 0)] at hm
      exact hm
    have htail_mul :
        b * baseEncode b (fun i => a₁ i.succ) = b * baseEncode b (fun i => a₂ i.succ) := by
      omega
    have htail : baseEncode b (fun i => a₁ i.succ) = baseEncode b (fun i => a₂ i.succ) :=
      Nat.eq_of_mul_eq_mul_left hb htail_mul
    have hsucc : (fun i : Fin D => a₁ i.succ) = (fun i : Fin D => a₂ i.succ) :=
      ih (fun i => a₁ i.succ) (fun i => a₂ i.succ)
        (fun i => h₁ i.succ) (fun i => h₂ i.succ) htail
    funext i
    refine Fin.cases hmod (fun j => congrFun hsucc j) i

lemma exists_behrend_set (D : ℕ) (hD : 1 ≤ D) :
    let L := 2 ^ D
    let m := (2 * L) ^ D
    ∃ B : Finset ℕ,
      (∀ x ∈ B, x < m) ∧
      L ^ D ≤ B.card * (D * L ^ 2) ∧
      (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x + z = 2 * y → x = y ∧ z = y) := by
  intro L m
  have hL_pos : 0 < L := Nat.pos_of_ne_zero (by positivity)
  have hDL2_pos : 0 < D * L ^ 2 := by positivity
  let normSq : (Fin D → Fin L) → ℕ := fun v => ∑ i : Fin D, (v i).val ^ 2
  have hnorm_lt : ∀ v : Fin D → Fin L, normSq v < D * L ^ 2 := by
    intro v
    have hne : (univ : Finset (Fin D)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
    calc
      normSq v = ∑ i : Fin D, (v i).val ^ 2 := rfl
      _ < ∑ _i : Fin D, L ^ 2 := by
        refine Finset.sum_lt_sum_of_nonempty hne fun i _ => ?_
        exact Nat.pow_lt_pow_left (v i).isLt (by norm_num)
      _ = D * L ^ 2 := by simp
  have hpigeon :
      ∃ R : Fin (D * L ^ 2),
        L ^ D ≤ (univ.filter (fun v : Fin D → Fin L => normSq v = R.val)).card * (D * L ^ 2) := by
    by_contra h
    push Not at h
    have hsum_lt :
        (∑ R : Fin (D * L ^ 2),
            (univ.filter (fun v : Fin D → Fin L => normSq v = R.val)).card) * (D * L ^ 2) <
          (D * L ^ 2) * L ^ D := by
      rw [Finset.sum_mul]
      have hne : (univ : Finset (Fin (D * L ^ 2))).Nonempty := ⟨⟨0, hDL2_pos⟩, mem_univ _⟩
      calc
        ∑ R : Fin (D * L ^ 2),
            (univ.filter (fun v : Fin D → Fin L => normSq v = R.val)).card * (D * L ^ 2)
          < ∑ _R : Fin (D * L ^ 2), L ^ D :=
            Finset.sum_lt_sum_of_nonempty hne (fun R _ => h R)
        _ = (D * L ^ 2) * L ^ D := by simp
    have hsum_eq :
        ∑ R : Fin (D * L ^ 2),
            (univ.filter (fun v : Fin D → Fin L => normSq v = R.val)).card = L ^ D := by
      have hpart :=
        Finset.card_eq_sum_card_fiberwise
          (f := fun v : Fin D → Fin L => (⟨normSq v, hnorm_lt v⟩ : Fin (D * L ^ 2)))
          (s := (univ : Finset (Fin D → Fin L)))
          (t := (univ : Finset (Fin (D * L ^ 2))))
          (fun _ _ => mem_univ _)
      have hcardX : (univ : Finset (Fin D → Fin L)).card = L ^ D := by
        simp [Fintype.card_pi]
      rw [hcardX] at hpart
      rw [hpart]
      refine Finset.sum_congr rfl fun R _ => ?_
      congr 1
      ext v
      simp [Fin.ext_iff]
    rw [hsum_eq, mul_comm] at hsum_lt
    exact lt_irrefl _ hsum_lt
  rcases hpigeon with ⟨R, hR⟩
  let SR : Finset (Fin D → Fin L) := univ.filter (fun v => normSq v = R.val)
  let φ : (Fin D → Fin L) → ℕ := fun v => baseEncode (2 * L) (fun i => (v i).val)
  have hφ_inj : Function.Injective φ := by
    intro v₁ v₂ h12
    have hval := baseEncode_inj (by omega : 0 < 2 * L)
      (fun i => (v₁ i).val) (fun i => (v₂ i).val)
      (fun i => by have := (v₁ i).isLt; omega)
      (fun i => by have := (v₂ i).isLt; omega) h12
    funext i
    exact Fin.ext (congrFun hval i)
  refine ⟨SR.image φ, ?_, ?_, ?_⟩
  · intro x hx
    rcases mem_image.mp hx with ⟨v, _, rfl⟩
    exact baseEncode_lt (fun i => (v i).val) (fun i => by have := (v i).isLt; omega)
  · rw [Finset.card_image_of_injective SR hφ_inj]
    exact hR
  · intro x hx y hy z hz h3ap
    rcases mem_image.mp hx with ⟨u, hu, rfl⟩
    rcases mem_image.mp hy with ⟨v, hv, rfl⟩
    rcases mem_image.mp hz with ⟨w, hw, rfl⟩
    have huR : normSq u = R.val := (mem_filter.mp hu).2
    have hvR : normSq v = R.val := (mem_filter.mp hv).2
    have hwR : normSq w = R.val := (mem_filter.mp hw).2
    have hadd : φ u + φ w = baseEncode (2 * L) (fun i => (u i).val + (w i).val) := by
      simp only [φ, baseEncode, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hmul : 2 * φ v = baseEncode (2 * L) (fun i => 2 * (v i).val) := by
      simp only [φ, baseEncode, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hadd, hmul] at h3ap
    have hcoord : (fun i => (u i).val + (w i).val) = (fun i => 2 * (v i).val) :=
      baseEncode_inj (by omega : 0 < 2 * L) _ _
        (fun i => by have := (u i).isLt; have := (w i).isLt; omega)
        (fun i => by have := (v i).isLt; omega) h3ap
    have hdiff_sq :
        ∑ i : Fin D, (((u i).val : ℤ) - ((w i).val : ℤ)) ^ 2 = 0 := by
      have hid :
          ∑ i : Fin D, (((u i).val : ℤ) - ((w i).val : ℤ)) ^ 2 =
            2 * (∑ i : Fin D, ((u i).val : ℤ) ^ 2) +
            2 * (∑ i : Fin D, ((w i).val : ℤ) ^ 2) -
            4 * (∑ i : Fin D, ((v i).val : ℤ) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi : ((u i).val : ℤ) + ((w i).val : ℤ) = 2 * ((v i).val : ℤ) := by
          exact_mod_cast congrFun hcoord i
        nlinarith
      rw [hid]
      have huZ : ∑ i : Fin D, ((u i).val : ℤ) ^ 2 = (R.val : ℤ) := by
        exact_mod_cast huR
      have hvZ : ∑ i : Fin D, ((v i).val : ℤ) ^ 2 = (R.val : ℤ) := by
        exact_mod_cast hvR
      have hwZ : ∑ i : Fin D, ((w i).val : ℤ) ^ 2 = (R.val : ℤ) := by
        exact_mod_cast hwR
      rw [huZ, hvZ, hwZ]
      ring
    have heq_uw : u = w := by
      funext i
      have hi0 : (((u i).val : ℤ) - ((w i).val : ℤ)) ^ 2 = 0 := by
        have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hdiff_sq
        exact hall i (mem_univ i)
      have hi1 : ((u i).val : ℤ) = ((w i).val : ℤ) := by nlinarith
      exact Fin.ext (by exact_mod_cast hi1)
    have heq_uv : u = v := by
      funext i
      have hi := congrFun hcoord i
      rw [← heq_uw] at hi
      exact Fin.ext (by omega)
    rw [heq_uv, ← heq_uw, heq_uv]
    exact ⟨rfl, rfl⟩

/- ## Section 3: Ruzsa–Szemerédi triforce triple system -/

def triforceSet {M : ℕ} (T : Finset (Fin M × Fin M × Fin M)) : Finset (Fin 6 → Fin M) :=
  univ.filter fun q =>
    (q 0, q 2, q 4) ∈ T ∧ (q 1, q 2, q 5) ∈ T ∧ (q 0, q 3, q 5) ∈ T

lemma exists_triforce_system (D : ℕ) (hD : 1 ≤ D) :
    let L := 2 ^ D
    let m := (2 * L) ^ D
    let M := 3 * m
    ∃ (Bcard : ℕ) (T : Finset (Fin M × Fin M × Fin M)),
      0 < Bcard ∧
      Bcard ≤ m ∧
      L ^ D ≤ Bcard * (D * L ^ 2) ∧
      T.card = m * Bcard ∧
      (triforceSet T).card = T.card := by
  intro L m M
  rcases exists_behrend_set D hD with ⟨B, hBlt, hBcard, hB3ap⟩
  have hL_pos : 0 < L := by positivity
  have hm_pos : 0 < m := by positivity
  have hB_pos : 0 < B.card := by
    by_contra h0
    have h0' : B.card = 0 := by omega
    have hLD_pos : 0 < L ^ D := by positivity
    rw [h0', zero_mul] at hBcard
    exact absurd (Nat.lt_of_lt_of_le hLD_pos hBcard) (lt_irrefl 0)
  have hB_le : B.card ≤ m := by
    have hsub : B ⊆ Finset.range m := fun x hx => Finset.mem_range.mpr (hBlt x hx)
    calc
      B.card ≤ (Finset.range m).card := Finset.card_le_card hsub
      _ = m := Finset.card_range m
  let BFin : Finset (Fin m) := univ.filter (fun r => r.val ∈ B)
  have hBFin_card : BFin.card = B.card := by
    refine Finset.card_bij (fun r _ => r.val) (fun r hr => (mem_filter.mp hr).2)
      (fun _ _ _ _ h => Fin.ext h) ?_
    intro x hx
    exact ⟨⟨x, hBlt x hx⟩, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩
  let enc : Fin m × Fin m → Fin M × Fin M × Fin M := fun p =>
    (⟨p.1.val, by have := p.1.isLt; omega⟩,
     ⟨p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩,
     ⟨p.1.val + 2 * p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩)
  have henc_inj : Function.Injective enc := by
    intro p₁ p₂ h
    have h1 : p₁.1.val = p₂.1.val := congrArg (fun t => t.1.val) h
    have h2 : p₁.1.val + p₁.2.val = p₂.1.val + p₂.2.val := congrArg (fun t => t.2.1.val) h
    exact Prod.ext (Fin.ext h1) (Fin.ext (by omega))
  let T : Finset (Fin M × Fin M × Fin M) := (univ ×ˢ BFin).image enc
  have hT_card : T.card = m * B.card := by
    rw [Finset.card_image_of_injective _ henc_inj, Finset.card_product, Finset.card_univ,
      Fintype.card_fin, hBFin_card]
  have htrif_card : (triforceSet T).card = T.card := by
    refine Finset.card_bij
      (fun q _ => (q 0, q 2, q 4))
      (fun q hq => (mem_filter.mp hq).2.1)
      ?_ ?_
    · intro q₁ hq₁ q₂ hq₂ heq
      have hdiag : ∀ q ∈ triforceSet T, q 1 = q 0 ∧ q 3 = q 2 ∧ q 5 = q 4 := by
        intro q hq
        obtain ⟨h1, h2, h3⟩ := (mem_filter.mp hq).2
        rcases mem_image.mp h1 with ⟨⟨x₁, r₁⟩, hxr₁, he₁⟩
        rcases mem_image.mp h2 with ⟨⟨x₂, r₂⟩, hxr₂, he₂⟩
        rcases mem_image.mp h3 with ⟨⟨x₃, r₃⟩, hxr₃, he₃⟩
        have hr₁B : r₁.val ∈ B := (mem_filter.mp (mem_product.mp hxr₁).2).2
        have hr₂B : r₂.val ∈ B := (mem_filter.mp (mem_product.mp hxr₂).2).2
        have hr₃B : r₃.val ∈ B := (mem_filter.mp (mem_product.mp hxr₃).2).2
        have ha1 : x₁.val = (q 0).val := congrArg (fun t => t.1.val) he₁
        have hb1 : x₁.val + r₁.val = (q 2).val := congrArg (fun t => t.2.1.val) he₁
        have hc1 : x₁.val + 2 * r₁.val = (q 4).val := congrArg (fun t => t.2.2.val) he₁
        have ha2 : x₂.val = (q 1).val := congrArg (fun t => t.1.val) he₂
        have hb1' : x₂.val + r₂.val = (q 2).val := congrArg (fun t => t.2.1.val) he₂
        have hc2 : x₂.val + 2 * r₂.val = (q 5).val := congrArg (fun t => t.2.2.val) he₂
        have ha3 : x₃.val = (q 0).val := congrArg (fun t => t.1.val) he₃
        have hb2 : x₃.val + r₃.val = (q 3).val := congrArg (fun t => t.2.1.val) he₃
        have hc2' : x₃.val + 2 * r₃.val = (q 5).val := congrArg (fun t => t.2.2.val) he₃
        have h3ap : r₁.val + r₂.val = 2 * r₃.val := by omega
        obtain ⟨hr13, hr23⟩ := hB3ap r₁.val hr₁B r₃.val hr₃B r₂.val hr₂B h3ap
        refine ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩
      obtain ⟨h11, h13, h15⟩ := hdiag q₁ hq₁
      obtain ⟨h21, h23, h25⟩ := hdiag q₂ hq₂
      have h0 : q₁ 0 = q₂ 0 := congrArg Prod.fst heq
      have h2 : q₁ 2 = q₂ 2 := congrArg (fun t => t.2.1) heq
      have h4 : q₁ 4 = q₂ 4 := congrArg (fun t => t.2.2) heq
      funext i
      fin_cases i
      · exact h0
      · change q₁ 1 = q₂ 1; rw [h11, h21, h0]
      · exact h2
      · change q₁ 3 = q₂ 3; rw [h13, h23, h2]
      · exact h4
      · change q₁ 5 = q₂ 5; rw [h15, h25, h4]
    · intro t ht
      refine ⟨![t.1, t.1, t.2.1, t.2.1, t.2.2, t.2.2], ?_, rfl⟩
      exact mem_filter.mpr ⟨mem_univ _, ht, ht, ht⟩
  exact ⟨B.card, T, hB_pos, hB_le, hBcard, hT_card, htrif_card⟩

/- ## Section 4: Product-space expectation and independence -/

section ProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def prodAvg (M : ℕ) (F : (ι → Fin M) → ℝ) : ℝ :=
  (∑ ω : ι → Fin M, F ω) / (Fintype.card (ι → Fin M) : ℝ)

def DependsOnlyOn {M : ℕ} (S : Finset ι) (F : (ι → Fin M) → ℝ) : Prop :=
  ∀ ω₁ ω₂ : ι → Fin M, (∀ i ∈ S, ω₁ i = ω₂ i) → F ω₁ = F ω₂

def piSplitEquiv (M : ℕ) (S : Finset ι) :
    (ι → Fin M) ≃ ({i : ι // i ∈ S} → Fin M) × ({i : ι // i ∉ S} → Fin M) where
  toFun ω := (fun i => ω i.1, fun i => ω i.1)
  invFun p i := if h : i ∈ S then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩
  left_inv ω := by
    funext i
    by_cases h : i ∈ S <;> simp [h]
  right_inv p := by
    ext i
    · simp [i.2]
    · simp [i.2]

lemma prodAvg_add {M : ℕ} (F G : (ι → Fin M) → ℝ) :
    prodAvg M (fun ω => F ω + G ω) = prodAvg M F + prodAvg M G := by
  simp [prodAvg, Finset.sum_add_distrib, add_div]

lemma prodAvg_sub {M : ℕ} (F G : (ι → Fin M) → ℝ) :
    prodAvg M (fun ω => F ω - G ω) = prodAvg M F - prodAvg M G := by
  simp [prodAvg, Finset.sum_sub_distrib, sub_div]

lemma prodAvg_const {M : ℕ} (hM : 0 < M) (c : ℝ) :
    prodAvg (ι := ι) M (fun _ => c) = c := by
  have hcard : (Fintype.card (ι → Fin M) : ℝ) ≠ 0 := by
    have : 0 < Fintype.card (ι → Fin M) := by
      rw [Fintype.card_pi]
      exact Finset.prod_pos fun _ _ => by simpa using hM
    exact ne_of_gt (Nat.cast_pos.mpr this)
  unfold prodAvg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard]

lemma prodAvg_sum {κ : Type*} {M : ℕ} (s : Finset κ) (F : κ → (ι → Fin M) → ℝ) :
    prodAvg M (fun ω => ∑ k ∈ s, F k ω) = ∑ k ∈ s, prodAvg M (F k) := by
  unfold prodAvg
  rw [Finset.sum_comm, Finset.sum_div]

lemma prodAvg_le_of_le {M : ℕ} (F G : (ι → Fin M) → ℝ) (h : ∀ ω, F ω ≤ G ω) :
    prodAvg M F ≤ prodAvg M G := by
  unfold prodAvg
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h ω) (Nat.cast_nonneg _)

lemma prodAvg_eq_sub {M : ℕ} (hM : 0 < M) (S : Finset ι) (F : (ι → Fin M) → ℝ)
    (hF : DependsOnlyOn S F) :
    prodAvg M F =
      (∑ σ : {i : ι // i ∈ S} → Fin M,
        F (fun i => if h : i ∈ S then σ ⟨i, h⟩ else ⟨0, hM⟩)) / (M : ℝ) ^ S.card := by
  unfold prodAvg
  have hsum :
      ∑ ω : ι → Fin M, F ω =
        ∑ p : ({i : ι // i ∈ S} → Fin M) × ({i : ι // i ∉ S} → Fin M),
          F ((piSplitEquiv M S).symm p) := by
    exact (Equiv.sum_comp (piSplitEquiv M S).symm F).symm
  rw [hsum, Fintype.sum_prod_type]
  have hinner :
      ∀ σ : {i : ι // i ∈ S} → Fin M,
        ∑ τ : {i : ι // i ∉ S} → Fin M, F ((piSplitEquiv M S).symm (σ, τ)) =
          (Fintype.card ({i : ι // i ∉ S} → Fin M) : ℝ) *
            F (fun i => if h : i ∈ S then σ ⟨i, h⟩ else ⟨0, hM⟩) := by
    intro σ
    have hconst : ∀ τ : {i : ι // i ∉ S} → Fin M,
        F ((piSplitEquiv M S).symm (σ, τ)) =
          F (fun i => if h : i ∈ S then σ ⟨i, h⟩ else ⟨0, hM⟩) := by
      intro τ
      apply hF
      intro i hi
      simp [piSplitEquiv, hi]
    simp [hconst]
  simp_rw [hinner, ← Finset.mul_sum]
  have hcard_eq :
      (Fintype.card (ι → Fin M) : ℝ) =
        (Fintype.card ({i : ι // i ∉ S} → Fin M) : ℝ) * (M : ℝ) ^ S.card := by
    have h1 : Fintype.card (ι → Fin M) =
        Fintype.card ({i : ι // i ∈ S} → Fin M) * Fintype.card ({i : ι // i ∉ S} → Fin M) := by
      rw [← Fintype.card_prod]
      exact Fintype.card_congr (piSplitEquiv M S)
    have h2 : Fintype.card ({i : ι // i ∈ S} → Fin M) = M ^ S.card := by
      simp [Fintype.card_pi]
    rw [h1, h2, mul_comm]
    push_cast
    rfl
  have hne : (Fintype.card ({i : ι // i ∉ S} → Fin M) : ℝ) ≠ 0 := by
    have hpos : 0 < Fintype.card ({i : ι // i ∉ S} → Fin M) := by
      rw [Fintype.card_pi]
      exact Finset.prod_pos fun _ _ => by simpa using hM
    exact ne_of_gt (Nat.cast_pos.mpr hpos)
  rw [hcard_eq, mul_div_mul_left _ _ hne]

lemma prodAvg_mul_eq_zero_of_disjoint {M : ℕ} (hM : 0 < M)
    (S₁ S₂ : Finset ι) (F₁ F₂ : (ι → Fin M) → ℝ)
    (h₁ : DependsOnlyOn S₁ F₁) (h₂ : DependsOnlyOn S₂ F₂)
    (hdisj : Disjoint S₁ S₂) (hzero : prodAvg M F₁ = 0) :
    prodAvg M (fun ω => F₁ ω * F₂ ω) = 0 := by
  unfold prodAvg
  have hsum :
      ∑ ω : ι → Fin M, F₁ ω * F₂ ω =
        ∑ p : ({i : ι // i ∈ S₁} → Fin M) × ({i : ι // i ∉ S₁} → Fin M),
          F₁ ((piSplitEquiv M S₁).symm p) * F₂ ((piSplitEquiv M S₁).symm p) :=
    (Equiv.sum_comp (piSplitEquiv M S₁).symm (fun ω => F₁ ω * F₂ ω)).symm
  rw [hsum, Fintype.sum_prod_type]
  have hfactor :
      ∑ σ : {i : ι // i ∈ S₁} → Fin M, ∑ τ : {i : ι // i ∉ S₁} → Fin M,
          F₁ ((piSplitEquiv M S₁).symm (σ, τ)) * F₂ ((piSplitEquiv M S₁).symm (σ, τ)) =
        (∑ σ : {i : ι // i ∈ S₁} → Fin M,
          F₁ (fun i => if h : i ∈ S₁ then σ ⟨i, h⟩ else ⟨0, hM⟩)) *
        (∑ τ : {i : ι // i ∉ S₁} → Fin M,
          F₂ (fun i => if h : i ∉ S₁ then τ ⟨i, h⟩ else ⟨0, hM⟩)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hf1 :
        F₁ ((piSplitEquiv M S₁).symm (σ, τ)) =
          F₁ (fun i => if h : i ∈ S₁ then σ ⟨i, h⟩ else ⟨0, hM⟩) := by
      apply h₁
      intro i hi
      simp [piSplitEquiv, hi]
    have hf2 :
        F₂ ((piSplitEquiv M S₁).symm (σ, τ)) =
          F₂ (fun i => if h : i ∉ S₁ then τ ⟨i, h⟩ else ⟨0, hM⟩) := by
      apply h₂
      intro i hi
      have hnot : i ∉ S₁ := Finset.disjoint_right.mp hdisj hi
      simp [piSplitEquiv, hnot]
    rw [hf1, hf2]
  rw [hfactor]
  have hsum1_zero :
      ∑ σ : {i : ι // i ∈ S₁} → Fin M,
        F₁ (fun i => if h : i ∈ S₁ then σ ⟨i, h⟩ else ⟨0, hM⟩) = 0 := by
    rw [prodAvg_eq_sub hM S₁ F₁ h₁] at hzero
    have hpow : (M : ℝ) ^ S₁.card ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (ne_of_gt hM))
    exact (div_eq_zero_iff.mp hzero).resolve_right hpow
  rw [hsum1_zero, zero_mul, zero_div]

end ProductSpace

/- ## Section 5: Random pullback concentration and `4 ≤ C` -/

section RandomPullback

variable {n M : ℕ}

def pullbackSet (T : Finset (Fin M × Fin M × Fin M)) (ω : Fin 3 × 𝔽₂ n → Fin M) :
    Finset (𝔽₂ n × 𝔽₂ n) :=
  univ.filter fun p => (ω (0, p.1), ω (1, p.2), ω (2, p.1 + p.2)) ∈ T

def supp3 (p : 𝔽₂ n × 𝔽₂ n) : Finset (Fin 3 × 𝔽₂ n) :=
  {(0, p.1), (1, p.2), (2, p.1 + p.2)}

def supp6 (d : 𝔽₂ n) (p : 𝔽₂ n × 𝔽₂ n) : Finset (Fin 3 × 𝔽₂ n) :=
  {(0, p.1), (0, p.1 + d), (1, p.2), (1, p.2 + d), (2, p.1 + p.2), (2, p.1 + p.2 + d)}

lemma card_supp3 (p : 𝔽₂ n × 𝔽₂ n) : (supp3 p).card = 3 := by
  unfold supp3
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp
  · simp

lemma card_supp6 {d : 𝔽₂ n} (hd : d ≠ 0) (p : 𝔽₂ n × 𝔽₂ n) : (supp6 d p).card = 6 := by
  unfold supp6
  have h1 : p.1 ≠ p.1 + d := (f2_add_ne_self p.1 d hd).symm
  have h2 : p.2 ≠ p.2 + d := (f2_add_ne_self p.2 d hd).symm
  have h3 : p.1 + p.2 ≠ p.1 + p.2 + d := (f2_add_ne_self (p.1 + p.2) d hd).symm
  repeat' rw [Finset.card_insert_of_notMem]
  · simp
  · simp [h3]
  · simp
  · simp [h2]
  · simp
  · simp [h1]

lemma indicator_A_avg (hM : 0 < M) (T : Finset (Fin M × Fin M × Fin M)) (p : 𝔽₂ n × 𝔽₂ n) :
    prodAvg M (fun ω : Fin 3 × 𝔽₂ n → Fin M =>
      if p ∈ pullbackSet T ω then (1 : ℝ) else 0) = (T.card : ℝ) / (M : ℝ) ^ 3 := by
  have hdep : DependsOnlyOn (supp3 p)
      (fun ω : Fin 3 × 𝔽₂ n → Fin M => if p ∈ pullbackSet T ω then (1 : ℝ) else 0) := by
    intro ω₁ ω₂ h
    have h0 : ω₁ (0, p.1) = ω₂ (0, p.1) := h _ (by simp [supp3])
    have h1 : ω₁ (1, p.2) = ω₂ (1, p.2) := h _ (by simp [supp3])
    have h2 : ω₁ (2, p.1 + p.2) = ω₂ (2, p.1 + p.2) := h _ (by simp [supp3])
    simp [pullbackSet, h0, h1, h2]
  rw [prodAvg_eq_sub hM (supp3 p) _ hdep, card_supp3]
  congr 1
  let e : Fin 3 ≃ {i : Fin 3 × 𝔽₂ n // i ∈ supp3 p} :=
    Equiv.ofBijective
      (fun k => match k with
        | 0 => ⟨(0, p.1), by simp [supp3]⟩
        | 1 => ⟨(1, p.2), by simp [supp3]⟩
        | 2 => ⟨(2, p.1 + p.2), by simp [supp3]⟩)
      ⟨by
          intro a b hab
          have hv := congrArg (fun x : {i : Fin 3 × 𝔽₂ n // i ∈ supp3 p} => x.1.1) hab
          fin_cases a <;> fin_cases b <;> first | rfl | (simp at hv),
       by
          rintro ⟨x, hx⟩
          simp only [supp3, mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩⟩
  let eProd : (Fin 3 → Fin M) ≃ (Fin M × Fin M × Fin M) :=
    { toFun := fun q => (q 0, q 1, q 2)
      invFun := fun t => ![t.1, t.2.1, t.2.2]
      left_inv := fun q => by funext k; fin_cases k <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  let eFun : ({i : Fin 3 × 𝔽₂ n // i ∈ supp3 p} → Fin M) ≃ (Fin M × Fin M × Fin M) :=
    (Equiv.arrowCongr e.symm (Equiv.refl (Fin M))).trans eProd
  rw [← Equiv.sum_comp eFun.symm]
  have hrew : ∀ t : Fin M × Fin M × Fin M,
      (if p ∈ pullbackSet T (fun i => if h : i ∈ supp3 p then eFun.symm t ⟨i, h⟩ else ⟨0, hM⟩)
        then (1 : ℝ) else 0) = if t ∈ T then (1 : ℝ) else 0 := by
    intro t
    have h0 : (0, p.1) ∈ supp3 p := by simp [supp3]
    have h1 : (1, p.2) ∈ supp3 p := by simp [supp3]
    have h2 : (2, p.1 + p.2) ∈ supp3 p := by simp [supp3]
    have he0 : e.symm ⟨(0, p.1), h0⟩ = 0 := e.symm_apply_eq.mpr rfl
    have he1 : e.symm ⟨(1, p.2), h1⟩ = 1 := e.symm_apply_eq.mpr rfl
    have he2 : e.symm ⟨(2, p.1 + p.2), h2⟩ = 2 := e.symm_apply_eq.mpr rfl
    simp [pullbackSet, h0, h1, h2, eFun, eProd, he0, he1, he2]
  simp_rw [hrew, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

lemma mem_S_pullback_iff (T : Finset (Fin M × Fin M × Fin M)) (ω : Fin 3 × 𝔽₂ n → Fin M)
    (d : 𝔽₂ n) (p : 𝔽₂ n × 𝔽₂ n) :
    p ∈ S d (pullbackSet T ω) ↔
      (ω (0, p.1), ω (1, p.2), ω (2, p.1 + p.2)) ∈ T ∧
      (ω (0, p.1 + d), ω (1, p.2), ω (2, p.1 + p.2 + d)) ∈ T ∧
      (ω (0, p.1), ω (1, p.2 + d), ω (2, p.1 + p.2 + d)) ∈ T := by
  have ha1 : p.1 + d + p.2 = p.1 + p.2 + d := by abel
  have ha2 : p.1 + (p.2 + d) = p.1 + p.2 + d := by abel
  simp [S, Green19.IsCorner, pullbackSet, ha1, ha2]

lemma indicator_S_avg (hM : 0 < M) (T : Finset (Fin M × Fin M × Fin M))
    {d : 𝔽₂ n} (hd : d ≠ 0) (p : 𝔽₂ n × 𝔽₂ n) :
    prodAvg M (fun ω : Fin 3 × 𝔽₂ n → Fin M =>
      if p ∈ S d (pullbackSet T ω) then (1 : ℝ) else 0) =
      ((triforceSet T).card : ℝ) / (M : ℝ) ^ 6 := by
  have hdep : DependsOnlyOn (supp6 d p)
      (fun ω : Fin 3 × 𝔽₂ n → Fin M => if p ∈ S d (pullbackSet T ω) then (1 : ℝ) else 0) := by
    intro ω₁ ω₂ h
    have h0 : ω₁ (0, p.1) = ω₂ (0, p.1) := h _ (by simp [supp6])
    have h1 : ω₁ (0, p.1 + d) = ω₂ (0, p.1 + d) := h _ (by simp [supp6])
    have h2 : ω₁ (1, p.2) = ω₂ (1, p.2) := h _ (by simp [supp6])
    have h3 : ω₁ (1, p.2 + d) = ω₂ (1, p.2 + d) := h _ (by simp [supp6])
    have h4 : ω₁ (2, p.1 + p.2) = ω₂ (2, p.1 + p.2) := h _ (by simp [supp6])
    have h5 : ω₁ (2, p.1 + p.2 + d) = ω₂ (2, p.1 + p.2 + d) := h _ (by simp [supp6])
    simp [mem_S_pullback_iff, h0, h1, h2, h3, h4, h5]
  rw [prodAvg_eq_sub hM (supp6 d p) _ hdep, card_supp6 hd]
  congr 1
  have hn1 : p.1 ≠ p.1 + d := (f2_add_ne_self p.1 d hd).symm
  have hn2 : p.2 ≠ p.2 + d := (f2_add_ne_self p.2 d hd).symm
  have hn3 : p.1 + p.2 ≠ p.1 + p.2 + d := (f2_add_ne_self (p.1 + p.2) d hd).symm
  let e : Fin 6 ≃ {i : Fin 3 × 𝔽₂ n // i ∈ supp6 d p} :=
    Equiv.ofBijective
      (fun k => match k with
        | 0 => ⟨(0, p.1), by simp [supp6]⟩
        | 1 => ⟨(0, p.1 + d), by simp [supp6]⟩
        | 2 => ⟨(1, p.2), by simp [supp6]⟩
        | 3 => ⟨(1, p.2 + d), by simp [supp6]⟩
        | 4 => ⟨(2, p.1 + p.2), by simp [supp6]⟩
        | 5 => ⟨(2, p.1 + p.2 + d), by simp [supp6]⟩)
      ⟨by
          intro a b hab
          have hv := congrArg Subtype.val hab
          fin_cases a <;> fin_cases b <;>
            simp only [Prod.mk.injEq, Fin.reduceEq, false_and, true_and] at hv <;>
            first | rfl | exact absurd hv (by decide) | exact absurd hv hn1 | exact absurd hv hn1.symm |
              exact absurd hv hn2 | exact absurd hv hn2.symm |
              exact absurd hv hn3 | exact absurd hv hn3.symm,
       by
          rintro ⟨x, hx⟩
          simp only [supp6, mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
          · exact ⟨4, rfl⟩
          · exact ⟨5, rfl⟩⟩
  let eFun : ({i : Fin 3 × 𝔽₂ n // i ∈ supp6 d p} → Fin M) ≃ (Fin 6 → Fin M) :=
    Equiv.arrowCongr e.symm (Equiv.refl (Fin M))
  rw [← Equiv.sum_comp eFun.symm]
  have hrew : ∀ q : Fin 6 → Fin M,
      (if p ∈ S d (pullbackSet T
          (fun i => if h : i ∈ supp6 d p then eFun.symm q ⟨i, h⟩ else ⟨0, hM⟩))
        then (1 : ℝ) else 0) = if q ∈ triforceSet T then (1 : ℝ) else 0 := by
    intro q
    have h0 : (0, p.1) ∈ supp6 d p := by simp [supp6]
    have h1 : (0, p.1 + d) ∈ supp6 d p := by simp [supp6]
    have h2 : (1, p.2) ∈ supp6 d p := by simp [supp6]
    have h3 : (1, p.2 + d) ∈ supp6 d p := by simp [supp6]
    have h4 : (2, p.1 + p.2) ∈ supp6 d p := by simp [supp6]
    have h5 : (2, p.1 + p.2 + d) ∈ supp6 d p := by simp [supp6]
    have he0 : e.symm ⟨(0, p.1), h0⟩ = 0 := e.symm_apply_eq.mpr rfl
    have he1 : e.symm ⟨(0, p.1 + d), h1⟩ = 1 := e.symm_apply_eq.mpr rfl
    have he2 : e.symm ⟨(1, p.2), h2⟩ = 2 := e.symm_apply_eq.mpr rfl
    have he3 : e.symm ⟨(1, p.2 + d), h3⟩ = 3 := e.symm_apply_eq.mpr rfl
    have he4 : e.symm ⟨(2, p.1 + p.2), h4⟩ = 4 := e.symm_apply_eq.mpr rfl
    have he5 : e.symm ⟨(2, p.1 + p.2 + d), h5⟩ = 5 := e.symm_apply_eq.mpr rfl
    simp [mem_S_pullback_iff, triforceSet, h0, h1, h2, h3, h4, h5, eFun,
      he0, he1, he2, he3, he4, he5]
  simp_rw [hrew, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

lemma card_filter_fst_eq (a : 𝔽₂ n) :
    (univ.filter fun q : 𝔽₂ n × 𝔽₂ n => q.1 = a).card = Fintype.card (𝔽₂ n) := by
  refine Finset.card_bij (fun q _ => q.2) (fun _ _ => mem_univ _) ?_ ?_
  · intro q₁ h₁ q₂ h₂ heq
    exact Prod.ext ((mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm) heq
  · intro b _
    exact ⟨(a, b), mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩

lemma card_filter_snd_eq (b : 𝔽₂ n) :
    (univ.filter fun q : 𝔽₂ n × 𝔽₂ n => q.2 = b).card = Fintype.card (𝔽₂ n) := by
  refine Finset.card_bij (fun q _ => q.1) (fun _ _ => mem_univ _) ?_ ?_
  · intro q₁ h₁ q₂ h₂ heq
    exact Prod.ext heq ((mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm)
  · intro a _
    exact ⟨(a, b), mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩

lemma card_filter_add_eq (s : 𝔽₂ n) :
    (univ.filter fun q : 𝔽₂ n × 𝔽₂ n => q.1 + q.2 = s).card = Fintype.card (𝔽₂ n) := by
  refine Finset.card_bij (fun q _ => q.1) (fun _ _ => mem_univ _) ?_ ?_
  · intro q₁ h₁ q₂ h₂ heq
    have hs1 : q₁.1 + q₁.2 = s := (mem_filter.mp h₁).2
    have hs2 : q₂.1 + q₂.2 = s := (mem_filter.mp h₂).2
    have hq2 : q₁.2 = q₂.2 := by
      calc
        q₁.2 = q₁.1 + (q₁.1 + q₁.2) := (f2_add_cancel_left _ _).symm
        _ = q₂.1 + (q₂.1 + q₂.2) := by rw [hs1, ← hs2, heq]
        _ = q₂.2 := f2_add_cancel_left _ _
    exact Prod.ext heq hq2
  · intro a _
    exact ⟨(a, a + s), mem_filter.mpr ⟨mem_univ _, f2_add_cancel_left a s⟩, rfl⟩

lemma card_not_disjoint_supp3 (p : 𝔽₂ n × 𝔽₂ n) :
    (univ.filter fun q : 𝔽₂ n × 𝔽₂ n => ¬ Disjoint (supp3 p) (supp3 q)).card ≤
      3 * Fintype.card (𝔽₂ n) := by
  let s1 := univ.filter fun q : 𝔽₂ n × 𝔽₂ n => q.1 = p.1
  let s2 := univ.filter fun q : 𝔽₂ n × 𝔽₂ n => q.2 = p.2
  let s3 := univ.filter fun q : 𝔽₂ n × 𝔽₂ n => q.1 + q.2 = p.1 + p.2
  have hsub :
      (univ.filter fun q : 𝔽₂ n × 𝔽₂ n => ¬ Disjoint (supp3 p) (supp3 q)) ⊆ s1 ∪ s2 ∪ s3 := by
    intro q hq
    have hnd := (mem_filter.mp hq).2
    rw [Finset.not_disjoint_iff] at hnd
    rcases hnd with ⟨x, hxp, hxq⟩
    simp only [supp3, mem_insert, mem_singleton] at hxp hxq
    rcases hxp with rfl | rfl | rfl <;> rcases hxq with h | h | h
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, (Prod.mk.inj h).2.symm⟩))
    · simp at h
    · simp at h
    · simp at h
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, (Prod.mk.inj h).2.symm⟩))
    · simp at h
    · simp at h
    · simp at h
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, (Prod.mk.inj h).2.symm⟩)
  calc
    (univ.filter fun q : 𝔽₂ n × 𝔽₂ n => ¬ Disjoint (supp3 p) (supp3 q)).card
      ≤ (s1 ∪ s2 ∪ s3).card := Finset.card_le_card hsub
    _ ≤ (s1 ∪ s2).card + s3.card := Finset.card_union_le _ _
    _ ≤ s1.card + s2.card + s3.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ = 3 * Fintype.card (𝔽₂ n) := by
      rw [card_filter_fst_eq, card_filter_snd_eq, card_filter_add_eq]
      ring

lemma card_not_disjoint_supp6 (d : 𝔽₂ n) (p : 𝔽₂ n × 𝔽₂ n) :
    (univ.filter fun q : 𝔽₂ n × 𝔽₂ n => ¬ Disjoint (supp6 d p) (supp6 d q)).card ≤
      6 * Fintype.card (𝔽₂ n) := by
  let s1 := univ.filter fun q : 𝔽₂ n × 𝔽₂ n => q.1 = p.1
  let s2 := univ.filter fun q : 𝔽₂ n × 𝔽₂ n => q.1 = p.1 + d
  let s3 := univ.filter fun q : 𝔽₂ n × 𝔽₂ n => q.2 = p.2
  let s4 := univ.filter fun q : 𝔽₂ n × 𝔽₂ n => q.2 = p.2 + d
  let s5 := univ.filter fun q : 𝔽₂ n × 𝔽₂ n => q.1 + q.2 = p.1 + p.2
  let s6 := univ.filter fun q : 𝔽₂ n × 𝔽₂ n => q.1 + q.2 = p.1 + p.2 + d
  have hmem_pair : ∀ a b : 𝔽₂ n, (a = b ∨ a = b + d ∨ a + d = b ∨ a + d = b + d) →
      (a = b ∨ a = b + d) := by
    intro a b h
    rcases h with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inr ((f2_eq_add_iff a b d).mp h)
    · exact Or.inl (by rw [← f2_add_cancel_right a d, h, f2_add_cancel_right])
  have hsub :
      (univ.filter fun q : 𝔽₂ n × 𝔽₂ n => ¬ Disjoint (supp6 d p) (supp6 d q)) ⊆
        s1 ∪ s2 ∪ s3 ∪ s4 ∪ s5 ∪ s6 := by
    intro q hq
    have hnd := (mem_filter.mp hq).2
    rw [Finset.not_disjoint_iff] at hnd
    rcases hnd with ⟨⟨k, v⟩, hxp, hxq⟩
    simp only [supp6, mem_insert, mem_singleton, Prod.mk.injEq] at hxp hxq
    have hdisj :
        q.1 = p.1 ∨ q.1 = p.1 + d ∨ q.2 = p.2 ∨ q.2 = p.2 + d ∨
        q.1 + q.2 = p.1 + p.2 ∨ q.1 + q.2 = p.1 + p.2 + d := by
      fin_cases k
      · simp only [Fin.zero_eta, true_and, Fin.reduceEq, false_and, or_false] at hxp hxq
        have : q.1 = p.1 ∨ q.1 = p.1 + d := by
          apply hmem_pair q.1 p.1
          rcases hxp with rfl | rfl <;> rcases hxq with h | h
          · exact Or.inl h.symm
          · exact Or.inr (Or.inr (Or.inl h.symm))
          · exact Or.inr (Or.inl h.symm)
          · exact Or.inr (Or.inr (Or.inr h.symm))
        rcases this with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · simp only [Fin.mk_one, Fin.reduceEq, false_and, true_and, false_or, or_false] at hxp hxq
        have : q.2 = p.2 ∨ q.2 = p.2 + d := by
          apply hmem_pair q.2 p.2
          rcases hxp with rfl | rfl <;> rcases hxq with h | h
          · exact Or.inl h.symm
          · exact Or.inr (Or.inr (Or.inl h.symm))
          · exact Or.inr (Or.inl h.symm)
          · exact Or.inr (Or.inr (Or.inr h.symm))
        rcases this with h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · simp only [Fin.reduceFinMk, Fin.reduceEq, false_and, true_and, false_or] at hxp hxq
        have : q.1 + q.2 = p.1 + p.2 ∨ q.1 + q.2 = p.1 + p.2 + d := by
          apply hmem_pair (q.1 + q.2) (p.1 + p.2)
          rcases hxp with rfl | rfl <;> rcases hxq with h | h
          · exact Or.inl h.symm
          · exact Or.inr (Or.inr (Or.inl h.symm))
          · exact Or.inr (Or.inl h.symm)
          · exact Or.inr (Or.inr (Or.inr h.symm))
        rcases this with h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    simp only [s1, s2, s3, s4, s5, s6, mem_union, mem_filter, mem_univ, true_and]
    rcases hdisj with h | h | h | h | h | h <;> simp [h]
  calc
    (univ.filter fun q : 𝔽₂ n × 𝔽₂ n => ¬ Disjoint (supp6 d p) (supp6 d q)).card
      ≤ (s1 ∪ s2 ∪ s3 ∪ s4 ∪ s5 ∪ s6).card := Finset.card_le_card hsub
    _ ≤ s1.card + s2.card + s3.card + s4.card + s5.card + s6.card := by
      have := Finset.card_union_le (s1 ∪ s2 ∪ s3 ∪ s4 ∪ s5) s6
      have := Finset.card_union_le (s1 ∪ s2 ∪ s3 ∪ s4) s5
      have := Finset.card_union_le (s1 ∪ s2 ∪ s3) s4
      have := Finset.card_union_le (s1 ∪ s2) s3
      have := Finset.card_union_le s1 s2
      omega
    _ = 6 * Fintype.card (𝔽₂ n) := by
      rw [card_filter_fst_eq, card_filter_fst_eq, card_filter_snd_eq, card_filter_snd_eq,
        card_filter_add_eq, card_filter_add_eq]
      ring

lemma second_moment_A (hM : 0 < M) (T : Finset (Fin M × Fin M × Fin M)) :
    let α₀ : ℝ := (T.card : ℝ) / (M : ℝ) ^ 3
    let N : ℝ := (Fintype.card (𝔽₂ n) : ℝ)
    prodAvg M (fun ω : Fin 3 × 𝔽₂ n → Fin M =>
      (((pullbackSet T ω).card : ℝ) - α₀ * N ^ 2) ^ 2) ≤ 3 * N ^ 3 := by
  intro α₀ N
  have hα₀_nonneg : 0 ≤ α₀ := by positivity
  have hα₀_le_one : α₀ ≤ 1 := by
    have hT : T.card ≤ M ^ 3 := by
      calc
        T.card ≤ Fintype.card (Fin M × Fin M × Fin M) := Finset.card_le_univ T
        _ = M ^ 3 := by simp [pow_succ]; ring
    have hM3 : (0 : ℝ) < (M : ℝ) ^ 3 := by positivity
    rw [div_le_one hM3]
    exact_mod_cast hT
  let I : (𝔽₂ n × 𝔽₂ n) → (Fin 3 × 𝔽₂ n → Fin M) → ℝ :=
    fun p ω => (if p ∈ pullbackSet T ω then (1 : ℝ) else 0) - α₀
  have hI_bound : ∀ p ω, |I p ω| ≤ 1 := by
    intro p ω
    dsimp only [I]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hI_dep : ∀ p, DependsOnlyOn (supp3 p) (I p) := by
    intro p ω₁ ω₂ h
    have h0 : ω₁ (0, p.1) = ω₂ (0, p.1) := h _ (by simp [supp3])
    have h1 : ω₁ (1, p.2) = ω₂ (1, p.2) := h _ (by simp [supp3])
    have h2 : ω₁ (2, p.1 + p.2) = ω₂ (2, p.1 + p.2) := h _ (by simp [supp3])
    simp [I, pullbackSet, h0, h1, h2]
  have hI_zero : ∀ p, prodAvg M (I p) = 0 := by
    intro p
    simp only [I]
    rw [prodAvg_sub, indicator_A_avg hM T p, prodAvg_const hM]
    ring
  have hexpand : ∀ ω : Fin 3 × 𝔽₂ n → Fin M,
      (((pullbackSet T ω).card : ℝ) - α₀ * N ^ 2) ^ 2 =
        ∑ p : 𝔽₂ n × 𝔽₂ n, ∑ q : 𝔽₂ n × 𝔽₂ n, I p ω * I q ω := by
    intro ω
    have hcard :
        ((pullbackSet T ω).card : ℝ) - α₀ * N ^ 2 = ∑ p : 𝔽₂ n × 𝔽₂ n, I p ω := by
      simp only [I, Finset.sum_sub_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
        Finset.univ_inter, Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
      push_cast
      ring
    rw [hcard, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
  simp_rw [hexpand, prodAvg_sum]
  calc
    ∑ p : 𝔽₂ n × 𝔽₂ n, ∑ q : 𝔽₂ n × 𝔽₂ n, prodAvg M (fun ω => I p ω * I q ω)
      ≤ ∑ p : 𝔽₂ n × 𝔽₂ n, ∑ q : 𝔽₂ n × 𝔽₂ n,
          (if Disjoint (supp3 p) (supp3 q) then (0 : ℝ) else 1) := by
        refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
        split_ifs with hdisj
        · rw [prodAvg_mul_eq_zero_of_disjoint hM (supp3 p) (supp3 q) (I p) (I q)
            (hI_dep p) (hI_dep q) hdisj (hI_zero p)]
        · calc
            prodAvg M (fun ω => I p ω * I q ω) ≤ prodAvg M (fun _ => (1 : ℝ)) := by
              refine prodAvg_le_of_le _ _ fun ω => ?_
              have h1 := hI_bound p ω
              have h2 := hI_bound q ω
              have hmul : |I p ω * I q ω| ≤ 1 := by
                rw [abs_mul]
                nlinarith [abs_nonneg (I p ω), abs_nonneg (I q ω)]
              exact (abs_le.mp hmul).2
            _ = 1 := prodAvg_const hM 1
    _ ≤ ∑ _p : 𝔽₂ n × 𝔽₂ n, 3 * N := by
        refine Finset.sum_le_sum fun p _ => ?_
        have hrew :
            ∑ q : 𝔽₂ n × 𝔽₂ n, (if Disjoint (supp3 p) (supp3 q) then (0 : ℝ) else 1) =
              ((univ.filter fun q : 𝔽₂ n × 𝔽₂ n => ¬ Disjoint (supp3 p) (supp3 q)).card : ℝ) := by
          rw [Finset.card_filter]
          push_cast
          refine Finset.sum_congr rfl fun q _ => ?_
          by_cases h : Disjoint (supp3 p) (supp3 q) <;> simp [h]
        rw [hrew]
        dsimp only [N]
        exact_mod_cast card_not_disjoint_supp3 p
    _ = 3 * N ^ 3 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
        push_cast
        ring

lemma fourth_moment_graph_bound {n : ℕ} (d : 𝔽₂ n) :
    let N : ℝ := (Fintype.card (𝔽₂ n) : ℝ)
    let Adj : (𝔽₂ n × 𝔽₂ n) → (𝔽₂ n × 𝔽₂ n) → Prop :=
      fun p q => ¬ Disjoint (supp6 d p) (supp6 d q)
    let _ : DecidableRel Adj := fun _ _ => inferInstanceAs (Decidable (¬ Disjoint _ _))
    let NoIso : (𝔽₂ n × 𝔽₂ n) → (𝔽₂ n × 𝔽₂ n) → (𝔽₂ n × 𝔽₂ n) → (𝔽₂ n × 𝔽₂ n) → Prop :=
      fun p₁ p₂ p₃ p₄ =>
        (Adj p₁ p₂ ∨ Adj p₁ p₃ ∨ Adj p₁ p₄) ∧
        (Adj p₂ p₁ ∨ Adj p₂ p₃ ∨ Adj p₂ p₄) ∧
        (Adj p₃ p₁ ∨ Adj p₃ p₂ ∨ Adj p₃ p₄) ∧
        (Adj p₄ p₁ ∨ Adj p₄ p₂ ∨ Adj p₄ p₃)
    (∑ p₁ : 𝔽₂ n × 𝔽₂ n, ∑ p₂ : 𝔽₂ n × 𝔽₂ n, ∑ p₃ : 𝔽₂ n × 𝔽₂ n, ∑ p₄ : 𝔽₂ n × 𝔽₂ n,
      if NoIso p₁ p₂ p₃ p₄ then (1 : ℝ) else 0) ≤ 2700 * N ^ 6 := by
  intro N Adj _ NoIso
  have hN_ge_one : (1 : ℝ) ≤ N := by
    have : 1 ≤ Fintype.card (𝔽₂ n) := by
      rw [f2_card]
      exact Nat.one_le_pow n 2 (by norm_num)
    dsimp only [N]
    exact_mod_cast this
  have hdeg : ∀ p : 𝔽₂ n × 𝔽₂ n,
      (∑ q : 𝔽₂ n × 𝔽₂ n, if Adj p q then (1 : ℝ) else 0) ≤ 6 * N := by
    intro p
    rw [Finset.sum_boole]
    dsimp only [Adj, N]
    exact_mod_cast card_not_disjoint_supp6 d p
  have hpair_bound : ∀ p₁ p₂ : 𝔽₂ n × 𝔽₂ n,
      (∑ p₃ : 𝔽₂ n × 𝔽₂ n, ∑ p₄ : 𝔽₂ n × 𝔽₂ n,
        if Adj p₃ p₄ ∨ ((Adj p₃ p₁ ∨ Adj p₃ p₂) ∧ (Adj p₄ p₁ ∨ Adj p₄ p₂))
        then (1 : ℝ) else 0) ≤ 150 * N ^ 3 := by
    intro p₁ p₂
    have hsym : ∀ a b, Adj a b ↔ Adj b a := fun a b => by simp [Adj, disjoint_comm]
    have hsplit : ∀ p₃ p₄ : 𝔽₂ n × 𝔽₂ n,
        (if Adj p₃ p₄ ∨ ((Adj p₃ p₁ ∨ Adj p₃ p₂) ∧ (Adj p₄ p₁ ∨ Adj p₄ p₂))
          then (1 : ℝ) else 0) ≤
        (if Adj p₃ p₄ then (1 : ℝ) else 0) +
        ((if Adj p₁ p₃ then (1 : ℝ) else 0) + (if Adj p₂ p₃ then (1 : ℝ) else 0)) *
        ((if Adj p₁ p₄ then (1 : ℝ) else 0) + (if Adj p₂ p₄ then (1 : ℝ) else 0)) := by
      intro p₃ p₄
      have hnn1 : 0 ≤ (if Adj p₁ p₃ then (1 : ℝ) else 0) + (if Adj p₂ p₃ then (1 : ℝ) else 0) := by
        split_ifs <;> norm_num
      have hnn2 : 0 ≤ (if Adj p₁ p₄ then (1 : ℝ) else 0) + (if Adj p₂ p₄ then (1 : ℝ) else 0) := by
        split_ifs <;> norm_num
      have hprod_nn : 0 ≤ ((if Adj p₁ p₃ then (1 : ℝ) else 0) + (if Adj p₂ p₃ then (1 : ℝ) else 0)) *
          ((if Adj p₁ p₄ then (1 : ℝ) else 0) + (if Adj p₂ p₄ then (1 : ℝ) else 0)) :=
        mul_nonneg hnn1 hnn2
      by_cases h34 : Adj p₃ p₄
      · rw [if_pos (Or.inl h34), if_pos h34]; linarith
      · rw [if_neg h34, zero_add]
        by_cases hcond : (Adj p₃ p₁ ∨ Adj p₃ p₂) ∧ (Adj p₄ p₁ ∨ Adj p₄ p₂)
        · rw [if_pos (Or.inr hcond)]
          have hge1 : (1 : ℝ) ≤ (if Adj p₁ p₃ then (1 : ℝ) else 0) + (if Adj p₂ p₃ then (1 : ℝ) else 0) := by
            rcases hcond.1 with h | h
            · rw [if_pos ((hsym p₃ p₁).mp h)]; split_ifs <;> norm_num
            · rw [if_pos ((hsym p₃ p₂).mp h)]; split_ifs <;> norm_num
          have hge2 : (1 : ℝ) ≤ (if Adj p₁ p₄ then (1 : ℝ) else 0) + (if Adj p₂ p₄ then (1 : ℝ) else 0) := by
            rcases hcond.2 with h | h
            · rw [if_pos ((hsym p₄ p₁).mp h)]; split_ifs <;> norm_num
            · rw [if_pos ((hsym p₄ p₂).mp h)]; split_ifs <;> norm_num
          nlinarith only [hge1, hge2]
        · rw [if_neg (not_or.mpr ⟨h34, hcond⟩)]
          exact hprod_nn
    calc
      ∑ p₃ : 𝔽₂ n × 𝔽₂ n, ∑ p₄ : 𝔽₂ n × 𝔽₂ n,
          (if Adj p₃ p₄ ∨ ((Adj p₃ p₁ ∨ Adj p₃ p₂) ∧ (Adj p₄ p₁ ∨ Adj p₄ p₂))
            then (1 : ℝ) else 0)
        ≤ ∑ p₃ : 𝔽₂ n × 𝔽₂ n, ∑ p₄ : 𝔽₂ n × 𝔽₂ n,
            ((if Adj p₃ p₄ then (1 : ℝ) else 0) +
             ((if Adj p₁ p₃ then (1 : ℝ) else 0) + (if Adj p₂ p₃ then (1 : ℝ) else 0)) *
             ((if Adj p₁ p₄ then (1 : ℝ) else 0) + (if Adj p₂ p₄ then (1 : ℝ) else 0))) :=
          Finset.sum_le_sum fun p₃ _ => Finset.sum_le_sum fun p₄ _ => hsplit p₃ p₄
      _ = (∑ p₃ : 𝔽₂ n × 𝔽₂ n, ∑ p₄ : 𝔽₂ n × 𝔽₂ n, if Adj p₃ p₄ then (1 : ℝ) else 0) +
          (∑ p₃ : 𝔽₂ n × 𝔽₂ n,
            ((if Adj p₁ p₃ then (1 : ℝ) else 0) + (if Adj p₂ p₃ then (1 : ℝ) else 0))) *
          (∑ p₄ : 𝔽₂ n × 𝔽₂ n,
            ((if Adj p₁ p₄ then (1 : ℝ) else 0) + (if Adj p₂ p₄ then (1 : ℝ) else 0))) := by
          have h1 : ∀ p₃ : 𝔽₂ n × 𝔽₂ n,
              (∑ p₄ : 𝔽₂ n × 𝔽₂ n,
                ((if Adj p₃ p₄ then (1 : ℝ) else 0) +
                 ((if Adj p₁ p₃ then (1 : ℝ) else 0) + (if Adj p₂ p₃ then (1 : ℝ) else 0)) *
                 ((if Adj p₁ p₄ then (1 : ℝ) else 0) + (if Adj p₂ p₄ then (1 : ℝ) else 0)))) =
              (∑ p₄ : 𝔽₂ n × 𝔽₂ n, if Adj p₃ p₄ then (1 : ℝ) else 0) +
              ((if Adj p₁ p₃ then (1 : ℝ) else 0) + (if Adj p₂ p₃ then (1 : ℝ) else 0)) *
              (∑ p₄ : 𝔽₂ n × 𝔽₂ n,
                ((if Adj p₁ p₄ then (1 : ℝ) else 0) + (if Adj p₂ p₄ then (1 : ℝ) else 0))) := by
            intro p₃
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          simp_rw [h1]
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      _ ≤ (∑ _p₃ : 𝔽₂ n × 𝔽₂ n, 6 * N) + (6 * N + 6 * N) * (6 * N + 6 * N) := by
          have h1 : (∑ p₃ : 𝔽₂ n × 𝔽₂ n, ∑ p₄ : 𝔽₂ n × 𝔽₂ n, if Adj p₃ p₄ then (1 : ℝ) else 0) ≤
              ∑ _p₃ : 𝔽₂ n × 𝔽₂ n, 6 * N :=
            Finset.sum_le_sum fun p₃ _ => hdeg p₃
          have h2 : (∑ p₃ : 𝔽₂ n × 𝔽₂ n,
              ((if Adj p₁ p₃ then (1 : ℝ) else 0) + (if Adj p₂ p₃ then (1 : ℝ) else 0))) ≤
              6 * N + 6 * N := by
            rw [Finset.sum_add_distrib]
            exact add_le_add (hdeg p₁) (hdeg p₂)
          have h2_nn : 0 ≤ ∑ p₃ : 𝔽₂ n × 𝔽₂ n,
              ((if Adj p₁ p₃ then (1 : ℝ) else 0) + (if Adj p₂ p₃ then (1 : ℝ) else 0)) :=
            Finset.sum_nonneg fun _ _ => add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
          have hN6_nn : 0 ≤ 6 * N + 6 * N := by linarith only [hN_ge_one]
          exact add_le_add h1 (mul_le_mul h2 h2 h2_nn hN6_nn)
      _ = 6 * N ^ 3 + 144 * N ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ 150 * N ^ 3 := by
          have : N ^ 2 ≤ N ^ 3 := by nlinarith only [hN_ge_one]
          linarith only [this]
  have hdir_bound :
      (∑ p₁ : 𝔽₂ n × 𝔽₂ n, ∑ p₂ : 𝔽₂ n × 𝔽₂ n, ∑ p₃ : 𝔽₂ n × 𝔽₂ n, ∑ p₄ : 𝔽₂ n × 𝔽₂ n,
        if Adj p₁ p₂ ∧ (Adj p₃ p₄ ∨ ((Adj p₃ p₁ ∨ Adj p₃ p₂) ∧ (Adj p₄ p₁ ∨ Adj p₄ p₂)))
        then (1 : ℝ) else 0) ≤ 900 * N ^ 6 := by
    calc
      ∑ p₁ : 𝔽₂ n × 𝔽₂ n, ∑ p₂ : 𝔽₂ n × 𝔽₂ n, ∑ p₃ : 𝔽₂ n × 𝔽₂ n, ∑ p₄ : 𝔽₂ n × 𝔽₂ n,
          (if Adj p₁ p₂ ∧ (Adj p₃ p₄ ∨ ((Adj p₃ p₁ ∨ Adj p₃ p₂) ∧ (Adj p₄ p₁ ∨ Adj p₄ p₂)))
            then (1 : ℝ) else 0)
        ≤ ∑ p₁ : 𝔽₂ n × 𝔽₂ n, ∑ p₂ : 𝔽₂ n × 𝔽₂ n,
            (if Adj p₁ p₂ then (1 : ℝ) else 0) * (150 * N ^ 3) := by
          refine Finset.sum_le_sum fun p₁ _ => Finset.sum_le_sum fun p₂ _ => ?_
          by_cases h12 : Adj p₁ p₂
          · simp only [h12, true_and, ↓reduceIte, one_mul]
            exact hpair_bound p₁ p₂
          · simp [h12]
      _ = (∑ p₁ : 𝔽₂ n × 𝔽₂ n, ∑ p₂ : 𝔽₂ n × 𝔽₂ n, if Adj p₁ p₂ then (1 : ℝ) else 0) *
            (150 * N ^ 3) := by
          simp_rw [← Finset.sum_mul]
      _ ≤ (∑ _p₁ : 𝔽₂ n × 𝔽₂ n, 6 * N) * (150 * N ^ 3) := by
          refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun p₁ _ => hdeg p₁) (by positivity)
      _ = 900 * N ^ 6 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
          push_cast
          ring
  let P : (𝔽₂ n × 𝔽₂ n) → (𝔽₂ n × 𝔽₂ n) → (𝔽₂ n × 𝔽₂ n) → (𝔽₂ n × 𝔽₂ n) → Prop :=
    fun a b c e => Adj a b ∧ (Adj c e ∨ ((Adj c a ∨ Adj c b) ∧ (Adj e a ∨ Adj e b)))
  have hcover : ∀ p₁ p₂ p₃ p₄ : 𝔽₂ n × 𝔽₂ n,
      (if NoIso p₁ p₂ p₃ p₄ then (1 : ℝ) else 0) ≤
        (if P p₁ p₂ p₃ p₄ then (1 : ℝ) else 0) +
        (if P p₁ p₃ p₂ p₄ then (1 : ℝ) else 0) +
        (if P p₁ p₄ p₂ p₃ then (1 : ℝ) else 0) := by
    intro p₁ p₂ p₃ p₄
    have hnn : ∀ q : Prop, [Decidable q] → (0 : ℝ) ≤ if q then 1 else 0 := by
      intro q _; split_ifs <;> norm_num
    by_cases hni : NoIso p₁ p₂ p₃ p₄
    · rw [if_pos hni]
      obtain ⟨h1, h2, h3, h4⟩ := hni
      have hdisj : P p₁ p₂ p₃ p₄ ∨ P p₁ p₃ p₂ p₄ ∨ P p₁ p₄ p₂ p₃ := by
        rcases h1 with h12 | h13 | h14
        · left; refine ⟨h12, ?_⟩
          by_cases h34 : Adj p₃ p₄
          · exact Or.inl h34
          · right
            have h43 : ¬ Adj p₄ p₃ := fun h => h34 (by simpa [Adj, disjoint_comm] using h)
            refine ⟨?_, ?_⟩
            · rcases h3 with h | h | h
              · exact Or.inl h
              · exact Or.inr h
              · exact absurd h h34
            · rcases h4 with h | h | h
              · exact Or.inl h
              · exact Or.inr h
              · exact absurd h h43
        · right; left; refine ⟨h13, ?_⟩
          by_cases h24 : Adj p₂ p₄
          · exact Or.inl h24
          · right
            have h42 : ¬ Adj p₄ p₂ := fun h => h24 (by simpa [Adj, disjoint_comm] using h)
            refine ⟨?_, ?_⟩
            · rcases h2 with h | h | h
              · exact Or.inl h
              · exact Or.inr h
              · exact absurd h h24
            · rcases h4 with h | h | h
              · exact Or.inl h
              · exact absurd h h42
              · exact Or.inr h
        · right; right; refine ⟨h14, ?_⟩
          by_cases h23 : Adj p₂ p₃
          · exact Or.inl h23
          · right
            have h32 : ¬ Adj p₃ p₂ := fun h => h23 (by simpa [Adj, disjoint_comm] using h)
            refine ⟨?_, ?_⟩
            · rcases h2 with h | h | h
              · exact Or.inl h
              · exact absurd h h23
              · exact Or.inr h
            · rcases h3 with h | h | h
              · exact Or.inl h
              · exact absurd h h32
              · exact Or.inr h
      rcases hdisj with hp | hp | hp
      · rw [if_pos hp]; linarith [hnn (P p₁ p₃ p₂ p₄), hnn (P p₁ p₄ p₂ p₃)]
      · rw [if_pos hp]; linarith [hnn (P p₁ p₂ p₃ p₄), hnn (P p₁ p₄ p₂ p₃)]
      · rw [if_pos hp]; linarith [hnn (P p₁ p₂ p₃ p₄), hnn (P p₁ p₃ p₂ p₄)]
    · rw [if_neg hni]
      linarith [hnn (P p₁ p₂ p₃ p₄), hnn (P p₁ p₃ p₂ p₄), hnn (P p₁ p₄ p₂ p₃)]
  calc
    ∑ p₁ : 𝔽₂ n × 𝔽₂ n, ∑ p₂ : 𝔽₂ n × 𝔽₂ n, ∑ p₃ : 𝔽₂ n × 𝔽₂ n, ∑ p₄ : 𝔽₂ n × 𝔽₂ n,
        (if NoIso p₁ p₂ p₃ p₄ then (1 : ℝ) else 0)
      ≤ ∑ p₁ : 𝔽₂ n × 𝔽₂ n, ∑ p₂ : 𝔽₂ n × 𝔽₂ n, ∑ p₃ : 𝔽₂ n × 𝔽₂ n, ∑ p₄ : 𝔽₂ n × 𝔽₂ n,
          ((if P p₁ p₂ p₃ p₄ then (1 : ℝ) else 0) +
           (if P p₁ p₃ p₂ p₄ then (1 : ℝ) else 0) +
           (if P p₁ p₄ p₂ p₃ then (1 : ℝ) else 0)) := by
        refine Finset.sum_le_sum fun p₁ _ => Finset.sum_le_sum fun p₂ _ =>
          Finset.sum_le_sum fun p₃ _ => Finset.sum_le_sum fun p₄ _ => hcover p₁ p₂ p₃ p₄
    _ = (∑ p₁ : 𝔽₂ n × 𝔽₂ n, ∑ p₂ : 𝔽₂ n × 𝔽₂ n, ∑ p₃ : 𝔽₂ n × 𝔽₂ n, ∑ p₄ : 𝔽₂ n × 𝔽₂ n,
          if P p₁ p₂ p₃ p₄ then (1 : ℝ) else 0) +
        (∑ p₁ : 𝔽₂ n × 𝔽₂ n, ∑ p₂ : 𝔽₂ n × 𝔽₂ n, ∑ p₃ : 𝔽₂ n × 𝔽₂ n, ∑ p₄ : 𝔽₂ n × 𝔽₂ n,
          if P p₁ p₃ p₂ p₄ then (1 : ℝ) else 0) +
        (∑ p₁ : 𝔽₂ n × 𝔽₂ n, ∑ p₂ : 𝔽₂ n × 𝔽₂ n, ∑ p₃ : 𝔽₂ n × 𝔽₂ n, ∑ p₄ : 𝔽₂ n × 𝔽₂ n,
          if P p₁ p₄ p₂ p₃ then (1 : ℝ) else 0) := by
        simp_rw [Finset.sum_add_distrib]
    _ ≤ 900 * N ^ 6 + 900 * N ^ 6 + 900 * N ^ 6 := by
        have h2 :
            (∑ p₁ : 𝔽₂ n × 𝔽₂ n, ∑ p₂ : 𝔽₂ n × 𝔽₂ n, ∑ p₃ : 𝔽₂ n × 𝔽₂ n, ∑ p₄ : 𝔽₂ n × 𝔽₂ n,
              if P p₁ p₃ p₂ p₄ then (1 : ℝ) else 0) =
            (∑ p₁ : 𝔽₂ n × 𝔽₂ n, ∑ p₃ : 𝔽₂ n × 𝔽₂ n, ∑ p₂ : 𝔽₂ n × 𝔽₂ n, ∑ p₄ : 𝔽₂ n × 𝔽₂ n,
              if P p₁ p₃ p₂ p₄ then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_comm
        have h3 :
            (∑ p₁ : 𝔽₂ n × 𝔽₂ n, ∑ p₂ : 𝔽₂ n × 𝔽₂ n, ∑ p₃ : 𝔽₂ n × 𝔽₂ n, ∑ p₄ : 𝔽₂ n × 𝔽₂ n,
              if P p₁ p₄ p₂ p₃ then (1 : ℝ) else 0) =
            (∑ p₁ : 𝔽₂ n × 𝔽₂ n, ∑ p₄ : 𝔽₂ n × 𝔽₂ n, ∑ p₂ : 𝔽₂ n × 𝔽₂ n, ∑ p₃ : 𝔽₂ n × 𝔽₂ n,
              if P p₁ p₄ p₂ p₃ then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun p₁ _ => ?_
          calc
            ∑ p₂, ∑ p₃, ∑ p₄, (if P p₁ p₄ p₂ p₃ then (1 : ℝ) else 0)
              = ∑ p₂, ∑ p₄, ∑ p₃, (if P p₁ p₄ p₂ p₃ then (1 : ℝ) else 0) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ p₄, ∑ p₂, ∑ p₃, (if P p₁ p₄ p₂ p₃ then (1 : ℝ) else 0) := Finset.sum_comm
        rw [h2, h3]
        exact add_le_add (add_le_add hdir_bound hdir_bound) hdir_bound
    _ = 2700 * N ^ 6 := by ring

lemma fourth_moment_S (hM : 0 < M) (T : Finset (Fin M × Fin M × Fin M))
    {d : 𝔽₂ n} (hd : d ≠ 0) :
    let τ : ℝ := ((triforceSet T).card : ℝ) / (M : ℝ) ^ 6
    let N : ℝ := (Fintype.card (𝔽₂ n) : ℝ)
    prodAvg M (fun ω : Fin 3 × 𝔽₂ n → Fin M =>
      (((S d (pullbackSet T ω)).card : ℝ) - τ * N ^ 2) ^ 4) ≤ 2700 * N ^ 6 := by
  intro τ N
  have hτ_nonneg : 0 ≤ τ := by positivity
  have hτ_le_one : τ ≤ 1 := by
    have htr : (triforceSet T).card ≤ M ^ 6 := by
      calc
        (triforceSet T).card ≤ Fintype.card (Fin 6 → Fin M) := Finset.card_le_univ _
        _ = M ^ 6 := by simp [Fintype.card_pi]
    have hM6 : (0 : ℝ) < (M : ℝ) ^ 6 := by positivity
    rw [div_le_one hM6]
    exact_mod_cast htr
  let J : (𝔽₂ n × 𝔽₂ n) → (Fin 3 × 𝔽₂ n → Fin M) → ℝ :=
    fun p ω => (if p ∈ S d (pullbackSet T ω) then (1 : ℝ) else 0) - τ
  have hJ_bound : ∀ p ω, |J p ω| ≤ 1 := by
    intro p ω
    dsimp only [J]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hJ_dep : ∀ p, DependsOnlyOn (supp6 d p) (J p) := by
    intro p ω₁ ω₂ h
    have h0 : ω₁ (0, p.1) = ω₂ (0, p.1) := h _ (by simp [supp6])
    have h1 : ω₁ (0, p.1 + d) = ω₂ (0, p.1 + d) := h _ (by simp [supp6])
    have h2 : ω₁ (1, p.2) = ω₂ (1, p.2) := h _ (by simp [supp6])
    have h3 : ω₁ (1, p.2 + d) = ω₂ (1, p.2 + d) := h _ (by simp [supp6])
    have h4 : ω₁ (2, p.1 + p.2) = ω₂ (2, p.1 + p.2) := h _ (by simp [supp6])
    have h5 : ω₁ (2, p.1 + p.2 + d) = ω₂ (2, p.1 + p.2 + d) := h _ (by simp [supp6])
    simp [J, mem_S_pullback_iff, h0, h1, h2, h3, h4, h5]
  have hJ_zero : ∀ p, prodAvg M (J p) = 0 := by
    intro p
    simp only [J]
    rw [prodAvg_sub, indicator_S_avg hM T hd p, prodAvg_const hM]
    ring
  have hJ_prod3_dep : ∀ p₂ p₃ p₄,
      DependsOnlyOn (supp6 d p₂ ∪ supp6 d p₃ ∪ supp6 d p₄)
        (fun ω => J p₂ ω * J p₃ ω * J p₄ ω) := by
    intro p₂ p₃ p₄ ω₁ ω₂ h
    have h2 := hJ_dep p₂ ω₁ ω₂ fun i hi => h i (mem_union_left _ (mem_union_left _ hi))
    have h3 := hJ_dep p₃ ω₁ ω₂ fun i hi => h i (mem_union_left _ (mem_union_right _ hi))
    have h4 := hJ_dep p₄ ω₁ ω₂ fun i hi => h i (mem_union_right _ hi)
    dsimp only
    rw [h2, h3, h4]
  let Adj : (𝔽₂ n × 𝔽₂ n) → (𝔽₂ n × 𝔽₂ n) → Prop :=
    fun p q => ¬ Disjoint (supp6 d p) (supp6 d q)
  let _ : DecidableRel Adj := fun p q => inferInstanceAs (Decidable (¬ Disjoint _ _))
  let NoIso : (𝔽₂ n × 𝔽₂ n) → (𝔽₂ n × 𝔽₂ n) → (𝔽₂ n × 𝔽₂ n) → (𝔽₂ n × 𝔽₂ n) → Prop :=
    fun p₁ p₂ p₃ p₄ =>
      (Adj p₁ p₂ ∨ Adj p₁ p₃ ∨ Adj p₁ p₄) ∧
      (Adj p₂ p₁ ∨ Adj p₂ p₃ ∨ Adj p₂ p₄) ∧
      (Adj p₃ p₁ ∨ Adj p₃ p₂ ∨ Adj p₃ p₄) ∧
      (Adj p₄ p₁ ∨ Adj p₄ p₂ ∨ Adj p₄ p₃)
  have hterm_le : ∀ p₁ p₂ p₃ p₄ : 𝔽₂ n × 𝔽₂ n,
      prodAvg M (fun ω => J p₁ ω * J p₂ ω * J p₃ ω * J p₄ ω) ≤
        if NoIso p₁ p₂ p₃ p₄ then (1 : ℝ) else 0 := by
    intro p₁ p₂ p₃ p₄
    by_cases hni : NoIso p₁ p₂ p₃ p₄
    · rw [if_pos hni]
      calc
        prodAvg M (fun ω => J p₁ ω * J p₂ ω * J p₃ ω * J p₄ ω)
          ≤ prodAvg M (fun _ => (1 : ℝ)) := by
            refine prodAvg_le_of_le _ _ fun ω => ?_
            have h1 := hJ_bound p₁ ω
            have h2 := hJ_bound p₂ ω
            have h3 := hJ_bound p₃ ω
            have h4 := hJ_bound p₄ ω
            have h12 : |J p₁ ω * J p₂ ω| ≤ 1 := by
              rw [abs_mul]; nlinarith [abs_nonneg (J p₁ ω), abs_nonneg (J p₂ ω)]
            have h34 : |J p₃ ω * J p₄ ω| ≤ 1 := by
              rw [abs_mul]; nlinarith [abs_nonneg (J p₃ ω), abs_nonneg (J p₄ ω)]
            have hall : |J p₁ ω * J p₂ ω * J p₃ ω * J p₄ ω| ≤ 1 := by
              have : J p₁ ω * J p₂ ω * J p₃ ω * J p₄ ω = (J p₁ ω * J p₂ ω) * (J p₃ ω * J p₄ ω) := by
                ring
              rw [this, abs_mul]
              nlinarith [abs_nonneg (J p₁ ω * J p₂ ω), abs_nonneg (J p₃ ω * J p₄ ω)]
            exact (abs_le.mp hall).2
        _ = 1 := prodAvg_const hM 1
    · rw [if_neg hni]
      have hzero_of_iso :
          ∀ a b c e : 𝔽₂ n × 𝔽₂ n, ¬ Adj a b → ¬ Adj a c → ¬ Adj a e →
            prodAvg M (fun ω => J a ω * (J b ω * J c ω * J e ω)) = 0 := by
        intro a b c e hab hac hae
        have hdisj : Disjoint (supp6 d a) (supp6 d b ∪ supp6 d c ∪ supp6 d e) := by
          rw [Finset.disjoint_union_right, Finset.disjoint_union_right]
          exact ⟨⟨of_not_not hab, of_not_not hac⟩, of_not_not hae⟩
        exact prodAvg_mul_eq_zero_of_disjoint hM _ _ _ _
          (hJ_dep a) (hJ_prod3_dep b c e) hdisj (hJ_zero a)
      simp only [NoIso, not_and_or, not_or] at hni
      rcases hni with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · have : (fun ω => J p₁ ω * J p₂ ω * J p₃ ω * J p₄ ω) =
            (fun ω => J p₁ ω * (J p₂ ω * J p₃ ω * J p₄ ω)) := by funext ω; ring
        rw [this, hzero_of_iso p₁ p₂ p₃ p₄ h1 h2 h3]
      · have : (fun ω => J p₁ ω * J p₂ ω * J p₃ ω * J p₄ ω) =
            (fun ω => J p₂ ω * (J p₁ ω * J p₃ ω * J p₄ ω)) := by funext ω; ring
        rw [this, hzero_of_iso p₂ p₁ p₃ p₄ h1 h2 h3]
      · have : (fun ω => J p₁ ω * J p₂ ω * J p₃ ω * J p₄ ω) =
            (fun ω => J p₃ ω * (J p₁ ω * J p₂ ω * J p₄ ω)) := by funext ω; ring
        rw [this, hzero_of_iso p₃ p₁ p₂ p₄ h1 h2 h3]
      · have : (fun ω => J p₁ ω * J p₂ ω * J p₃ ω * J p₄ ω) =
            (fun ω => J p₄ ω * (J p₁ ω * J p₂ ω * J p₃ ω)) := by funext ω; ring
        rw [this, hzero_of_iso p₄ p₁ p₂ p₃ h1 h2 h3]
  have hexpand : ∀ ω : Fin 3 × 𝔽₂ n → Fin M,
      (((S d (pullbackSet T ω)).card : ℝ) - τ * N ^ 2) ^ 4 =
        ∑ p₁ : 𝔽₂ n × 𝔽₂ n, ∑ p₂ : 𝔽₂ n × 𝔽₂ n, ∑ p₃ : 𝔽₂ n × 𝔽₂ n, ∑ p₄ : 𝔽₂ n × 𝔽₂ n,
          J p₁ ω * J p₂ ω * J p₃ ω * J p₄ ω := by
    intro ω
    have hcard :
        ((S d (pullbackSet T ω)).card : ℝ) - τ * N ^ 2 = ∑ p : 𝔽₂ n × 𝔽₂ n, J p ω := by
      simp only [J, Finset.sum_sub_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
        Finset.univ_inter, Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
      push_cast
      ring
    rw [hcard]
    let Ssum := ∑ p : 𝔽₂ n × 𝔽₂ n, J p ω
    have hstep1 : Ssum ^ 4 = ∑ p₁, J p₁ ω * Ssum ^ 3 := by
      rw [show Ssum ^ 4 = Ssum * Ssum ^ 3 by ring, Finset.sum_mul]
    have hstep2 : ∀ p₁, J p₁ ω * Ssum ^ 3 = ∑ p₂, (J p₁ ω * J p₂ ω) * Ssum ^ 2 := by
      intro p₁
      rw [show J p₁ ω * Ssum ^ 3 = Ssum * (J p₁ ω * Ssum ^ 2) by ring, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p₂ _ => by ring
    have hstep3 : ∀ p₁ p₂, (J p₁ ω * J p₂ ω) * Ssum ^ 2 =
        ∑ p₃, (J p₁ ω * J p₂ ω * J p₃ ω) * Ssum := by
      intro p₁ p₂
      rw [show (J p₁ ω * J p₂ ω) * Ssum ^ 2 = Ssum * (J p₁ ω * J p₂ ω * Ssum) by ring,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun p₃ _ => by ring
    have hstep4 : ∀ p₁ p₂ p₃, (J p₁ ω * J p₂ ω * J p₃ ω) * Ssum =
        ∑ p₄, J p₁ ω * J p₂ ω * J p₃ ω * J p₄ ω := by
      intro p₁ p₂ p₃
      exact Finset.mul_sum _ _ _
    change Ssum ^ 4 = _
    rw [hstep1]
    simp_rw [hstep2, hstep3, hstep4]
  simp_rw [hexpand, prodAvg_sum]
  calc
    ∑ p₁ : 𝔽₂ n × 𝔽₂ n, ∑ p₂ : 𝔽₂ n × 𝔽₂ n, ∑ p₃ : 𝔽₂ n × 𝔽₂ n, ∑ p₄ : 𝔽₂ n × 𝔽₂ n,
        prodAvg M (fun ω => J p₁ ω * J p₂ ω * J p₃ ω * J p₄ ω)
      ≤ ∑ p₁ : 𝔽₂ n × 𝔽₂ n, ∑ p₂ : 𝔽₂ n × 𝔽₂ n, ∑ p₃ : 𝔽₂ n × 𝔽₂ n, ∑ p₄ : 𝔽₂ n × 𝔽₂ n,
          (if NoIso p₁ p₂ p₃ p₄ then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun p₁ _ => Finset.sum_le_sum fun p₂ _ =>
          Finset.sum_le_sum fun p₃ _ => Finset.sum_le_sum fun p₄ _ => hterm_le p₁ p₂ p₃ p₄
    _ ≤ 2700 * N ^ 6 := fourth_moment_graph_bound d

lemma exists_pullback_avoiding_corners (hM : 0 < M)
    (T : Finset (Fin M × Fin M × Fin M)) (hTpos : 0 < T.card)
    (htrif : (triforceSet T).card = T.card)
    (hn : 12 / ((T.card : ℝ) / (M : ℝ) ^ 3) ^ 2 +
          2700 / ((T.card : ℝ) / (M : ℝ) ^ 6) ^ 4 < (Fintype.card (𝔽₂ n) : ℝ)) :
    let α₀ : ℝ := (T.card : ℝ) / (M : ℝ) ^ 3
    let τ : ℝ := (T.card : ℝ) / (M : ℝ) ^ 6
    let N : ℝ := (Fintype.card (𝔽₂ n) : ℝ)
    ∃ A : Finset (𝔽₂ n × 𝔽₂ n),
      (A.card : ℝ) ≥ (α₀ / 2) * N ^ 2 ∧
      ∀ d : 𝔽₂ n, d ≠ 0 → ((S d A).card : ℝ) < 2 * τ * N ^ 2 := by
  intro α₀ τ N
  have hα₀_pos : 0 < α₀ := by positivity
  have hτ_pos : 0 < τ := by positivity
  have hN_pos : 0 < N := by
    have : 0 < Fintype.card (𝔽₂ n) := by rw [f2_card]; positivity
    exact Nat.cast_pos.mpr this
  let Ω := Fin 3 × 𝔽₂ n → Fin M
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
    have : 0 < Fintype.card Ω := by
      rw [Fintype.card_pi]
      exact Finset.prod_pos fun _ _ => by simpa using hM
    exact Nat.cast_pos.mpr this
  let badA : Finset Ω := univ.filter fun ω => ((pullbackSet T ω).card : ℝ) < (α₀ / 2) * N ^ 2
  let badD : 𝔽₂ n → Finset Ω := fun d =>
    univ.filter fun ω => 2 * τ * N ^ 2 ≤ ((S d (pullbackSet T ω)).card : ℝ)
  have hbadA : (badA.card : ℝ) / (Fintype.card Ω : ℝ) ≤ 12 / (α₀ ^ 2 * N) := by
    have hmarkov :
        (badA.card : ℝ) / (Fintype.card Ω : ℝ) * ((α₀ / 2) * N ^ 2) ^ 2 ≤
          prodAvg M (fun ω : Ω => (((pullbackSet T ω).card : ℝ) - α₀ * N ^ 2) ^ 2) := by
      unfold prodAvg
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hΩ_pos)
      calc
        (badA.card : ℝ) * ((α₀ / 2) * N ^ 2) ^ 2
          = ∑ _ω ∈ badA, ((α₀ / 2) * N ^ 2) ^ 2 := by simp
        _ ≤ ∑ ω ∈ badA, (((pullbackSet T ω).card : ℝ) - α₀ * N ^ 2) ^ 2 := by
            refine Finset.sum_le_sum fun ω hω => ?_
            have hlt : ((pullbackSet T ω).card : ℝ) < (α₀ / 2) * N ^ 2 := (mem_filter.mp hω).2
            nlinarith
        _ ≤ ∑ ω : Ω, (((pullbackSet T ω).card : ℝ) - α₀ * N ^ 2) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun ω => sq_nonneg _
    have h2m := second_moment_A (n := n) hM T
    have hsq_pos : 0 < ((α₀ / 2) * N ^ 2) ^ 2 := by positivity
    have hle : (badA.card : ℝ) / (Fintype.card Ω : ℝ) * ((α₀ / 2) * N ^ 2) ^ 2 ≤ 3 * N ^ 3 :=
      hmarkov.trans h2m
    have hdiv : (badA.card : ℝ) / (Fintype.card Ω : ℝ) ≤ 3 * N ^ 3 / ((α₀ / 2) * N ^ 2) ^ 2 :=
      (le_div_iff₀ hsq_pos).mpr hle
    refine hdiv.trans_eq ?_
    field_simp
    ring
  have hbadD : ∀ d : 𝔽₂ n, d ≠ 0 →
      ((badD d).card : ℝ) / (Fintype.card Ω : ℝ) ≤ 2700 / (τ ^ 4 * N ^ 2) := by
    intro d hd
    have hmarkov :
        ((badD d).card : ℝ) / (Fintype.card Ω : ℝ) * (τ * N ^ 2) ^ 4 ≤
          prodAvg M (fun ω : Ω => (((S d (pullbackSet T ω)).card : ℝ) - τ * N ^ 2) ^ 4) := by
      unfold prodAvg
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hΩ_pos)
      calc
        ((badD d).card : ℝ) * (τ * N ^ 2) ^ 4
          = ∑ _ω ∈ badD d, (τ * N ^ 2) ^ 4 := by simp
        _ ≤ ∑ ω ∈ badD d, (((S d (pullbackSet T ω)).card : ℝ) - τ * N ^ 2) ^ 4 := by
            refine Finset.sum_le_sum fun ω hω => ?_
            have hge : 2 * τ * N ^ 2 ≤ ((S d (pullbackSet T ω)).card : ℝ) := (mem_filter.mp hω).2
            have h1 : τ * N ^ 2 ≤ ((S d (pullbackSet T ω)).card : ℝ) - τ * N ^ 2 := by linarith
            exact pow_le_pow_left₀ (by positivity) h1 4
        _ ≤ ∑ ω : Ω, (((S d (pullbackSet T ω)).card : ℝ) - τ * N ^ 2) ^ 4 :=
            Finset.sum_le_univ_sum_of_nonneg fun ω => by positivity
    have h4m := fourth_moment_S (n := n) hM T hd
    rw [htrif] at h4m
    have hle : ((badD d).card : ℝ) / (Fintype.card Ω : ℝ) * (τ * N ^ 2) ^ 4 ≤ 2700 * N ^ 6 :=
      hmarkov.trans h4m
    have hpow_pos : 0 < (τ * N ^ 2) ^ 4 := by positivity
    have hdiv : ((badD d).card : ℝ) / (Fintype.card Ω : ℝ) ≤ 2700 * N ^ 6 / (τ * N ^ 2) ^ 4 :=
      (le_div_iff₀ hpow_pos).mpr hle
    refine hdiv.trans_eq ?_
    field_simp
  let badAll : Finset Ω := badA ∪ (univ.filter (fun d : 𝔽₂ n => d ≠ 0)).biUnion badD
  have hbadAll_lt : (badAll.card : ℝ) < (Fintype.card Ω : ℝ) := by
    have hcard_le :
        (badAll.card : ℝ) ≤
          (badA.card : ℝ) + ∑ d ∈ univ.filter (fun d : 𝔽₂ n => d ≠ 0), ((badD d).card : ℝ) := by
      have h1 : badAll.card ≤ badA.card + ((univ.filter (fun d : 𝔽₂ n => d ≠ 0)).biUnion badD).card :=
        Finset.card_union_le _ _
      have h2 : ((univ.filter (fun d : 𝔽₂ n => d ≠ 0)).biUnion badD).card ≤
          ∑ d ∈ univ.filter (fun d : 𝔽₂ n => d ≠ 0), (badD d).card :=
        Finset.card_biUnion_le
      have h3 : badAll.card ≤ badA.card + ∑ d ∈ univ.filter (fun d : 𝔽₂ n => d ≠ 0), (badD d).card :=
        by omega
      exact_mod_cast h3
    have hratio : (badAll.card : ℝ) / (Fintype.card Ω : ℝ) < 1 := by
      calc
        (badAll.card : ℝ) / (Fintype.card Ω : ℝ)
          ≤ (badA.card : ℝ) / (Fintype.card Ω : ℝ) +
              ∑ d ∈ univ.filter (fun d : 𝔽₂ n => d ≠ 0),
                ((badD d).card : ℝ) / (Fintype.card Ω : ℝ) := by
            rw [← Finset.sum_div, ← add_div]
            exact div_le_div_of_nonneg_right hcard_le (le_of_lt hΩ_pos)
        _ ≤ 12 / (α₀ ^ 2 * N) +
              ∑ _d ∈ univ.filter (fun d : 𝔽₂ n => d ≠ 0), 2700 / (τ ^ 4 * N ^ 2) := by
            refine add_le_add hbadA (Finset.sum_le_sum fun d hd => ?_)
            exact hbadD d (mem_filter.mp hd).2
        _ ≤ 12 / (α₀ ^ 2 * N) + N * (2700 / (τ ^ 4 * N ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            refine add_le_add le_rfl ?_
            have hsub : ((univ.filter (fun d : 𝔽₂ n => d ≠ 0)).card : ℝ) ≤ N := by
              dsimp only [N]
              exact_mod_cast Finset.card_le_univ _
            exact mul_le_mul_of_nonneg_right hsub (by positivity)
        _ = (12 / α₀ ^ 2 + 2700 / τ ^ 4) / N := by
            field_simp
        _ < 1 := (div_lt_one hN_pos).mpr hn
    exact (div_lt_one hΩ_pos).mp hratio
  have hex : ∃ ω : Ω, ω ∉ badAll := by
    by_contra hall
    push Not at hall
    have hsub : (univ : Finset Ω) ⊆ badAll := fun ω _ => hall ω
    have hge : Fintype.card Ω ≤ badAll.card := by
      simpa using Finset.card_le_card hsub
    have : (Fintype.card Ω : ℝ) ≤ (badAll.card : ℝ) := by exact_mod_cast hge
    linarith
  rcases hex with ⟨ω, hω⟩
  refine ⟨pullbackSet T ω, ?_, ?_⟩
  · have hnotA : ω ∉ badA := fun h => hω (mem_union_left _ h)
    simp only [badA, mem_filter, mem_univ, true_and, not_lt] at hnotA
    exact hnotA
  · intro d hd
    have hnotD : ω ∉ badD d := fun h =>
      hω (mem_union_right _ (mem_biUnion.mpr ⟨d, mem_filter.mpr ⟨mem_univ _, hd⟩, h⟩))
    simp only [badD, mem_filter, mem_univ, true_and, not_le] at hnotD
    exact hnotD

end RandomPullback

lemma not_validExponent_of_lt_four {c : ℝ} (hc : c < 4) : ¬ ValidExponent c := by
  intro ⟨K, hKpos, hValid⟩
  let A : ℝ := max 0 (c - 1)
  have hA_nn : 0 ≤ A := le_max_left _ _
  have hc1_le_A : c - 1 ≤ A := le_max_right _ _
  let C₂ : ℝ := (729 / 2) * K * (54 : ℝ) ^ (-c)
  have hC₂_pos : 0 < C₂ := by positivity
  obtain ⟨D₁, hD₁⟩ := exists_nat_gt ((4 * A + 1) / (4 - c))
  obtain ⟨D₂, hD₂⟩ := exists_nat_gt (1 / C₂)
  let D : ℕ := max 1 (max D₁ D₂)
  have hD_ge1 : 1 ≤ D := le_max_left _ _
  have hD_geD1 : (D₁ : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast le_trans (le_max_left D₁ D₂) (le_max_right 1 _)
  have hD_geD2 : (D₂ : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast le_trans (le_max_right D₁ D₂) (le_max_right 1 _)
  have h4c_pos : 0 < 4 - c := by linarith
  have hD_quad : 4 * A + 1 ≤ (4 - c) * (D : ℝ) := by
    have h1 : (4 * A + 1) / (4 - c) < (D : ℝ) := lt_of_lt_of_le hD₁ hD_geD1
    have h2 : 4 * A + 1 < (D : ℝ) * (4 - c) := (div_lt_iff₀ h4c_pos).mp h1
    linarith
  have h2D_gt : 1 / C₂ < (2 : ℝ) ^ D := by
    have hD_lt_pow : (D : ℝ) < (2 : ℝ) ^ D := by
      exact_mod_cast Nat.lt_two_pow_self (n := D)
    linarith
  let L : ℕ := 2 ^ D
  let m : ℕ := (2 * L) ^ D
  let M : ℕ := 3 * m
  rcases exists_triforce_system D hD_ge1 with ⟨Bcard, T, hBpos, hBle, hBbound, hTcard, htrif⟩
  change 0 < Bcard at hBpos
  change Bcard ≤ m at hBle
  change L ^ D ≤ Bcard * (D * L ^ 2) at hBbound
  change T.card = m * Bcard at hTcard
  change (triforceSet T).card = T.card at htrif
  have hL_pos : 0 < L := by positivity
  have hm_pos : 0 < m := by positivity
  have hM_pos : 0 < M := by positivity
  have hT_pos : 0 < T.card := by rw [hTcard]; positivity
  let α₀ : ℝ := (T.card : ℝ) / (M : ℝ) ^ 3
  let α : ℝ := α₀ / 2
  let τ : ℝ := (T.card : ℝ) / (M : ℝ) ^ 6
  have hα_pos : 0 < α := by positivity
  have hα_lt1 : α < 1 := by
    have hTle : T.card ≤ m ^ 2 := by
      rw [hTcard, sq]; exact Nat.mul_le_mul_left m hBle
    have h1 : (T.card : ℝ) < (M : ℝ) ^ 3 := by
      have : T.card < M ^ 3 := by
        calc
          T.card ≤ m ^ 2 := hTle
          _ < 27 * m ^ 3 := by nlinarith
          _ = M ^ 3 := by dsimp [M]; ring
      exact_mod_cast this
    have hα0_lt1 : α₀ < 1 := (div_lt_one (by positivity)).mpr h1
    dsimp only [α]
    linarith
  have hτ_lt : 2 * τ < K * α ^ c := by
    have hm_eq : (m : ℝ) = (2 : ℝ) ^ (D ^ 2 + D) := by
      have hm_nat : m = 2 ^ (D ^ 2 + D) := by
        dsimp only [m, L]
        rw [← pow_succ', ← pow_mul]
        congr 1
        ring
      exact_mod_cast hm_nat
    have hratio_ge1 : (1 : ℝ) ≤ (m : ℝ) / (Bcard : ℝ) := by
      rw [one_le_div (by positivity)]
      exact_mod_cast hBle
    have hratio_le : (m : ℝ) / (Bcard : ℝ) ≤ (2 : ℝ) ^ (4 * D) := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : m ≤ 2 ^ (4 * D) * Bcard := by
        have hD_le_pow : D ≤ 2 ^ D := le_of_lt Nat.lt_two_pow_self
        have hm_eq_nat : m = 2 ^ D * L ^ D := by
          dsimp only [m]
          rw [mul_pow]
        calc
          m = 2 ^ D * L ^ D := hm_eq_nat
          _ ≤ 2 ^ D * (Bcard * (D * L ^ 2)) := Nat.mul_le_mul_left _ hBbound
          _ = Bcard * (D * (2 ^ D * L ^ 2)) := by ring
          _ ≤ Bcard * (2 ^ D * (2 ^ D * (2 ^ D) ^ 2)) := by
              exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hD_le_pow)
          _ = 2 ^ (4 * D) * Bcard := by
              rw [mul_comm]
              congr 1
              rw [← pow_mul, ← pow_add, ← pow_add]
              congr 1
              ring
      exact_mod_cast h1
    have hpart1 : ((m : ℝ) / (Bcard : ℝ)) ^ (c - 1) ≤ (2 : ℝ) ^ (4 * A * (D : ℝ)) := by
      calc
        ((m : ℝ) / (Bcard : ℝ)) ^ (c - 1)
          ≤ ((m : ℝ) / (Bcard : ℝ)) ^ A :=
            Real.rpow_le_rpow_of_exponent_le hratio_ge1 hc1_le_A
        _ ≤ ((2 : ℝ) ^ (4 * D : ℕ)) ^ A := by
            refine Real.rpow_le_rpow (by positivity) ?_ hA_nn
            exact hratio_le
        _ = (2 : ℝ) ^ ((4 * D : ℕ) * A) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        _ = (2 : ℝ) ^ (4 * A * (D : ℝ)) := by
            congr 1; push_cast; ring
    have hpart2 : (m : ℝ) ^ (c - 4) ≤ (2 : ℝ) ^ (-(4 - c) * ((D : ℝ) ^ 2)) := by
      rw [hm_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast
      have hDnn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
      nlinarith only [h4c_pos, hDnn]
    have hprod_lt : ((m : ℝ) / (Bcard : ℝ)) ^ (c - 1) * (m : ℝ) ^ (c - 4) < C₂ := by
      calc
        ((m : ℝ) / (Bcard : ℝ)) ^ (c - 1) * (m : ℝ) ^ (c - 4)
          ≤ (2 : ℝ) ^ (4 * A * (D : ℝ)) * (2 : ℝ) ^ (-(4 - c) * ((D : ℝ) ^ 2)) :=
            mul_le_mul hpart1 hpart2 (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (4 * A * (D : ℝ) + -(4 - c) * ((D : ℝ) ^ 2)) := by
            rw [← Real.rpow_add (by norm_num)]
        _ ≤ (2 : ℝ) ^ (-(D : ℝ)) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            have hDnn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
            nlinarith only [hD_quad, hDnn]
        _ = ((2 : ℝ) ^ D)⁻¹ := by
            rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
        _ < C₂ := by
            have h2pos : (0 : ℝ) < (2 : ℝ) ^ D := by positivity
            rw [inv_lt_comm₀ h2pos hC₂_pos, ← one_div]
            exact h2D_gt
    have hα_eq : α = (Bcard : ℝ) / (54 * (m : ℝ) ^ 2) := by
      dsimp only [α, α₀, M]
      rw [hTcard]
      push_cast
      field_simp
      ring
    have hτ_eq : τ = (Bcard : ℝ) / (729 * (m : ℝ) ^ 5) := by
      dsimp only [τ, M]
      rw [hTcard]
      push_cast
      field_simp
      ring
    have hα_pow : α ^ c = (54 : ℝ) ^ (-c) * (Bcard : ℝ) ^ c * (m : ℝ) ^ (-2 * c) := by
      rw [hα_eq, Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow (by norm_num) (by positivity),
        ← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_mul (by positivity)]
      rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg (by norm_num), ← Real.rpow_neg (by positivity)]
      push_cast
      ring_nf
    rw [hτ_eq, hα_pow]
    have hm_neg5 : (m : ℝ) ^ (-5 : ℝ) = ((m : ℝ) ^ 5)⁻¹ := by
      rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
        Real.rpow_natCast]
    have htarget :
        2 * ((Bcard : ℝ) / (729 * (m : ℝ) ^ 5)) =
          (2 / 729) * (Bcard : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ (-5 : ℝ) := by
      rw [Real.rpow_one, hm_neg5]
      field_simp
    have hK_rhs :
        K * ((54 : ℝ) ^ (-c) * (Bcard : ℝ) ^ c * (m : ℝ) ^ (-2 * c)) =
          (2 / 729) * C₂ * (Bcard : ℝ) ^ c * (m : ℝ) ^ (-2 * c) := by
      dsimp only [C₂]; ring
    rw [htarget, hK_rhs]
    have hrewrite :
        (2 / 729 : ℝ) * (Bcard : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ (-5 : ℝ) =
          (2 / 729 : ℝ) * (((m : ℝ) / (Bcard : ℝ)) ^ (c - 1) * (m : ℝ) ^ (c - 4)) *
            (Bcard : ℝ) ^ c * (m : ℝ) ^ (-2 * c) := by
      rw [Real.div_rpow (by positivity) (by positivity)]
      have hB_inv : ((Bcard : ℝ) ^ (c - 1))⁻¹ = (Bcard : ℝ) ^ (-(c - 1)) :=
        (Real.rpow_neg (by positivity) (c - 1)).symm
      rw [div_eq_mul_inv ((m : ℝ) ^ (c - 1)), hB_inv]
      have hBcomb : (Bcard : ℝ) ^ (-(c - 1)) * (Bcard : ℝ) ^ c = (Bcard : ℝ) ^ (1 : ℝ) := by
        rw [← Real.rpow_add (by positivity)]
        congr 1; ring
      have hmcomb : (m : ℝ) ^ (c - 1) * (m : ℝ) ^ (c - 4) * (m : ℝ) ^ (-2 * c) =
          (m : ℝ) ^ (-5 : ℝ) := by
        rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
        congr 1; ring
      calc
        (2 / 729 : ℝ) * (Bcard : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ (-5 : ℝ)
          = (2 / 729 : ℝ) * ((Bcard : ℝ) ^ (-(c - 1)) * (Bcard : ℝ) ^ c) *
              ((m : ℝ) ^ (c - 1) * (m : ℝ) ^ (c - 4) * (m : ℝ) ^ (-2 * c)) := by
            rw [hBcomb, hmcomb]
        _ = (2 / 729 : ℝ) * ((m : ℝ) ^ (c - 1) * (Bcard : ℝ) ^ (-(c - 1)) * (m : ℝ) ^ (c - 4)) *
              (Bcard : ℝ) ^ c * (m : ℝ) ^ (-2 * c) := by ring
    rw [hrewrite]
    have hpos_factor : 0 < (2 / 729 : ℝ) * (Bcard : ℝ) ^ c * (m : ℝ) ^ (-2 * c) := by positivity
    have hmul := mul_lt_mul_of_pos_right hprod_lt hpos_factor
    linarith only [hmul]
  have hev := hValid α hα_pos hα_lt1
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨n₀, hn₀⟩
  let thresh : ℝ := 12 / α₀ ^ 2 + 2700 / τ ^ 4
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt thresh
  let n : ℕ := max n₀ n₁
  have hn_ge : n₀ ≤ n := le_max_left _ _
  have hn_thresh : thresh < (Fintype.card (𝔽₂ n) : ℝ) := by
    rw [f2_card]
    have h1 : (n₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right n₀ n₁
    have h2 : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
    push_cast
    linarith
  rcases exists_pullback_avoiding_corners (n := n) hM_pos T hT_pos htrif hn_thresh with
    ⟨A, hAcard, hSno⟩
  rcases hn₀ n hn_ge A hAcard with ⟨d, hd, hSge⟩
  have hSlt := hSno d hd
  have hN2_pos : 0 < ((Fintype.card (𝔽₂ n) : ℝ) ^ 2) := by
    rw [f2_card]; positivity
  have hlt2 : 2 * τ * (Fintype.card (𝔽₂ n) : ℝ) ^ 2 <
      K * α ^ c * (Fintype.card (𝔽₂ n) : ℝ) ^ 2 :=
    mul_lt_mul_of_pos_right hτ_lt hN2_pos
  linarith


lemma f2_neg_eq {n : ℕ} (x : 𝔽₂ n) : -x = x := by
  have h : x + x = 0 := f2_add_self x
  exact eq_neg_of_add_eq_zero_left h |>.symm

lemma f2_sub_eq_add {n : ℕ} (x y : 𝔽₂ n) : x - y = x + y := by
  rw [sub_eq_add_neg, f2_neg_eq]


/- ## Section B1: Subspace Fourier analysis on `𝔽₂ n` -/

section SubspaceFourier

open scoped Classical

variable {n : ℕ}

def f2Dot (r x : 𝔽₂ n) : ZMod 2 := ∑ i : Fin n, r i * x i

def chi (r x : 𝔽₂ n) : ℝ := if f2Dot r x = 0 then 1 else -1

lemma f2Dot_add_right (r x y : 𝔽₂ n) : f2Dot r (x + y) = f2Dot r x + f2Dot r y := by
  simp only [f2Dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma f2Dot_add_left (r s x : 𝔽₂ n) : f2Dot (r + s) x = f2Dot r x + f2Dot s x := by
  simp only [f2Dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma f2Dot_zero_left (x : 𝔽₂ n) : f2Dot 0 x = 0 := by simp [f2Dot]

lemma f2Dot_zero_right (r : 𝔽₂ n) : f2Dot r 0 = 0 := by simp [f2Dot]

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma chi_add_right (r x y : 𝔽₂ n) : chi r (x + y) = chi r x * chi r y := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  rcases zmod2_cases (f2Dot r x) with hx | hx <;>
    rcases zmod2_cases (f2Dot r y) with hy | hy <;>
    simp [chi, f2Dot_add_right, hx, hy, h10, h11]

lemma chi_add_left (r s x : 𝔽₂ n) : chi (r + s) x = chi r x * chi s x := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  rcases zmod2_cases (f2Dot r x) with hr | hr <;>
    rcases zmod2_cases (f2Dot s x) with hs | hs <;>
    simp [chi, f2Dot_add_left, hr, hs, h10, h11]

lemma chi_zero_left (x : 𝔽₂ n) : chi 0 x = 1 := by simp [chi, f2Dot_zero_left]

lemma chi_zero_right (r : 𝔽₂ n) : chi r 0 = 1 := by simp [chi, f2Dot_zero_right]

lemma chi_sq (r x : 𝔽₂ n) : (chi r x) ^ 2 = 1 := by
  unfold chi; split_ifs <;> norm_num

lemma chi_mul_self (r x : 𝔽₂ n) : chi r x * chi r x = 1 := by
  rw [← sq]; exact chi_sq r x

lemma sum_chi_over_r (x : 𝔽₂ n) :
    (∑ r : 𝔽₂ n, chi r x) = if x = 0 then (Fintype.card (𝔽₂ n) : ℝ) else 0 := by
  split_ifs with hx
  · subst hx
    simp [chi_zero_right]
  · have hex : ∃ i : Fin n, x i ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext h)
    rcases hex with ⟨i, hi⟩
    let e : 𝔽₂ n := Pi.single i (1 : ZMod 2)
    have hdot : f2Dot e x = x i := by
      unfold f2Dot
      rw [Finset.sum_eq_single i]
      · simp [e]
      · intro j _ hji
        simp [e, Pi.single_eq_of_ne hji]
      · intro h; exact absurd (mem_univ i) h
    have hchi_e : chi e x = -1 := by
      simp [chi, hdot, hi]
    let shift : 𝔽₂ n ≃ 𝔽₂ n :=
      { toFun := fun r => r + e
        invFun := fun r => r + e
        left_inv := fun r => f2_add_cancel_right r e
        right_inv := fun r => f2_add_cancel_right r e }
    have hsum : ∑ r : 𝔽₂ n, chi r x = ∑ r : 𝔽₂ n, chi (r + e) x :=
      (Equiv.sum_comp shift (fun r => chi r x)).symm
    have hneg : ∑ r : 𝔽₂ n, chi (r + e) x = -(∑ r : 𝔽₂ n, chi r x) := by
      simp_rw [chi_add_left, hchi_e, mul_neg, mul_one, Finset.sum_neg_distrib]
    linarith

lemma qmk_eq_iff (W : AddSubgroup (𝔽₂ n)) (x y : 𝔽₂ n) :
    (QuotientAddGroup.mk x : 𝔽₂ n ⧸ W) = QuotientAddGroup.mk y ↔ x + y ∈ W := by
  rw [QuotientAddGroup.eq, f2_neg_eq]

noncomputable def cosetEquiv (W : AddSubgroup (𝔽₂ n)) : (𝔽₂ n ⧸ W) × W ≃ 𝔽₂ n where
  toFun p := Quotient.out p.1 + p.2.1
  invFun x :=
    (QuotientAddGroup.mk x,
      ⟨(QuotientAddGroup.mk x : 𝔽₂ n ⧸ W).out + x, by
        rw [← qmk_eq_iff W]
        exact Quotient.out_eq (QuotientAddGroup.mk x : 𝔽₂ n ⧸ W)⟩)
  left_inv p := by
    have hmk : (QuotientAddGroup.mk (Quotient.out p.1 + p.2.1) : 𝔽₂ n ⧸ W) = p.1 := by
      have h1 : (QuotientAddGroup.mk (Quotient.out p.1 + p.2.1) : 𝔽₂ n ⧸ W) =
          QuotientAddGroup.mk (Quotient.out p.1) := by
        rw [qmk_eq_iff W]
        have : Quotient.out p.1 + p.2.1 + Quotient.out p.1 = p.2.1 := by
          rw [add_comm (Quotient.out p.1) p.2.1, add_assoc, f2_add_self, add_zero]
        rw [this]
        exact p.2.2
      rw [h1]
      exact Quotient.out_eq p.1
    refine Prod.ext hmk (Subtype.ext ?_)
    dsimp only
    rw [hmk, f2_add_cancel_left]
  right_inv x := f2_add_cancel_left _ x

lemma card_quot_mul_card_W (W : AddSubgroup (𝔽₂ n)) :
    Fintype.card (𝔽₂ n ⧸ W) * Fintype.card W = Fintype.card (𝔽₂ n) := by
  rw [← Fintype.card_prod]
  exact Fintype.card_congr (cosetEquiv W)

noncomputable def ann (W : AddSubgroup (𝔽₂ n)) : Finset (𝔽₂ n) :=
  univ.filter fun r => ∀ w : W, f2Dot r w.1 = 0

lemma zero_mem_ann (W : AddSubgroup (𝔽₂ n)) : (0 : 𝔽₂ n) ∈ ann W := by
  simp [ann, f2Dot_zero_left]

lemma sum_chi_over_W (W : AddSubgroup (𝔽₂ n)) (r : 𝔽₂ n) :
    (∑ w : W, chi r w.1) = if r ∈ ann W then (Fintype.card W : ℝ) else 0 := by
  split_ifs with hr
  · have hall : ∀ w : W, chi r w.1 = 1 := fun w => by
      simp [chi, (mem_filter.mp hr).2 w]
    simp [hall]
  · simp only [ann, mem_filter, mem_univ, true_and, not_forall] at hr
    rcases hr with ⟨w₀, hw₀⟩
    have hchi_w0 : chi r w₀.1 = -1 := by simp [chi, hw₀]
    let shift : W ≃ W :=
      { toFun := fun w => w + w₀
        invFun := fun w => w + w₀
        left_inv := fun w => Subtype.ext (f2_add_cancel_right w.1 w₀.1)
        right_inv := fun w => Subtype.ext (f2_add_cancel_right w.1 w₀.1) }
    have hsum : ∑ w : W, chi r w.1 = ∑ w : W, chi r (w + w₀).1 :=
      (Equiv.sum_comp shift (fun w : W => chi r w.1)).symm
    have hneg : ∑ w : W, chi r (w + w₀).1 = -(∑ w : W, chi r w.1) := by
      simp_rw [AddSubgroup.coe_add, chi_add_right, hchi_w0, mul_neg, mul_one,
        Finset.sum_neg_distrib]
    linarith

noncomputable def subAvg (W : AddSubgroup (𝔽₂ n)) (h : 𝔽₂ n → ℝ) (x : 𝔽₂ n) : ℝ :=
  (∑ w : W, h (x + w.1)) / (Fintype.card W : ℝ)

noncomputable def subFour (W : AddSubgroup (𝔽₂ n)) (h : 𝔽₂ n → ℝ) (x r : 𝔽₂ n) : ℝ :=
  (∑ w : W, h (x + w.1) * chi r w.1) / (Fintype.card W : ℝ)

lemma card_W_pos (W : AddSubgroup (𝔽₂ n)) : (0 : ℝ) < (Fintype.card W : ℝ) :=
  Nat.cast_pos.mpr Fintype.card_pos

lemma card_G_pos : (0 : ℝ) < (Fintype.card (𝔽₂ n) : ℝ) :=
  Nat.cast_pos.mpr Fintype.card_pos

lemma subAvg_shift (W : AddSubgroup (𝔽₂ n)) (h : 𝔽₂ n → ℝ) (x : 𝔽₂ n) (w₀ : W) :
    subAvg W h (x + w₀.1) = subAvg W h x := by
  unfold subAvg
  congr 1
  let shift : W ≃ W :=
    { toFun := fun w => w + w₀
      invFun := fun w => w + w₀
      left_inv := fun w => Subtype.ext (f2_add_cancel_right w.1 w₀.1)
      right_inv := fun w => Subtype.ext (f2_add_cancel_right w.1 w₀.1) }
  rw [← Equiv.sum_comp shift (fun w : W => h (x + w.1))]
  refine Finset.sum_congr rfl fun w _ => ?_
  change h (x + w₀.1 + w.1) = h (x + (w + w₀).1)
  rw [AddSubgroup.coe_add, add_comm w.1 w₀.1, add_assoc]

lemma subFour_shift (W : AddSubgroup (𝔽₂ n)) (h : 𝔽₂ n → ℝ) (x r : 𝔽₂ n) (w₀ : W) :
    subFour W h (x + w₀.1) r = chi r w₀.1 * subFour W h x r := by
  unfold subFour
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  let shift : W ≃ W :=
    { toFun := fun w => w + w₀
      invFun := fun w => w + w₀
      left_inv := fun w => Subtype.ext (f2_add_cancel_right w.1 w₀.1)
      right_inv := fun w => Subtype.ext (f2_add_cancel_right w.1 w₀.1) }
  rw [← Equiv.sum_comp shift (fun w : W => chi r w₀.1 * (h (x + w.1) * chi r w.1))]
  refine Finset.sum_congr rfl fun w _ => ?_
  change h (x + w₀.1 + w.1) * chi r w.1 =
    chi r w₀.1 * (h (x + (w + w₀).1) * chi r (w + w₀).1)
  rw [AddSubgroup.coe_add, chi_add_right, add_comm w.1 w₀.1, ← add_assoc]
  have h1 : chi r w₀.1 * (h (x + w₀.1 + w.1) * (chi r w.1 * chi r w₀.1)) =
      h (x + w₀.1 + w.1) * chi r w.1 * (chi r w₀.1 * chi r w₀.1) := by ring
  rw [h1, chi_mul_self, mul_one]

lemma subFour_of_mem_ann (W : AddSubgroup (𝔽₂ n)) (h : 𝔽₂ n → ℝ) (x : 𝔽₂ n)
    {r : 𝔽₂ n} (hr : r ∈ ann W) : subFour W h x r = subAvg W h x := by
  unfold subFour subAvg
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  have hdot := (mem_filter.mp hr).2 w
  simp [chi, hdot]

lemma subFour_parseval (W : AddSubgroup (𝔽₂ n)) (h : 𝔽₂ n → ℝ) (x : 𝔽₂ n) :
    (∑ r : 𝔽₂ n, (subFour W h x r) ^ 2) =
      ((Fintype.card (𝔽₂ n) : ℝ) / (Fintype.card W : ℝ)) *
        ((∑ w : W, (h (x + w.1)) ^ 2) / (Fintype.card W : ℝ)) := by
  have hW : (Fintype.card W : ℝ) ≠ 0 := ne_of_gt (card_W_pos W)
  have hexpand : ∀ r : 𝔽₂ n,
      (subFour W h x r) ^ 2 =
        (∑ w₁ : W, ∑ w₂ : W, h (x + w₁.1) * h (x + w₂.1) * chi r (w₁.1 + w₂.1)) /
          (Fintype.card W : ℝ) ^ 2 := by
    intro r
    unfold subFour
    rw [div_pow, sq, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun w₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w₂ _ => ?_
    rw [chi_add_right]
    ring
  simp_rw [hexpand, ← Finset.sum_div]
  rw [Finset.sum_comm]
  have hswap :
      (∑ w₁ : W, ∑ r : 𝔽₂ n, ∑ w₂ : W, h (x + w₁.1) * h (x + w₂.1) * chi r (w₁.1 + w₂.1)) =
        ∑ w₁ : W, ∑ w₂ : W,
          h (x + w₁.1) * h (x + w₂.1) * (∑ r : 𝔽₂ n, chi r (w₁.1 + w₂.1)) := by
    refine Finset.sum_congr rfl fun w₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w₂ _ => (Finset.mul_sum _ _ _).symm
  rw [hswap]
  simp_rw [sum_chi_over_r]
  have hdiag : ∀ w₁ : W,
      (∑ w₂ : W, h (x + w₁.1) * h (x + w₂.1) *
          (if w₁.1 + w₂.1 = 0 then (Fintype.card (𝔽₂ n) : ℝ) else 0)) =
        (h (x + w₁.1)) ^ 2 * (Fintype.card (𝔽₂ n) : ℝ) := by
    intro w₁
    rw [Finset.sum_eq_single w₁]
    · simp [f2_add_self, sq]
    · intro w₂ _ hne
      have hne0 : w₁.1 + w₂.1 ≠ 0 := by
        intro h0
        apply hne
        apply Subtype.ext
        calc
          w₂.1 = w₁.1 + (w₁.1 + w₂.1) := (f2_add_cancel_left _ _).symm
          _ = w₁.1 + 0 := by rw [h0]
          _ = w₁.1 := add_zero _
      simp [hne0]
    · intro h; exact absurd (mem_univ w₁) h
  simp_rw [hdiag, ← Finset.sum_mul]
  field_simp

lemma card_ann_eq (W : AddSubgroup (𝔽₂ n)) :
    ((ann W).card : ℝ) = (Fintype.card (𝔽₂ n) : ℝ) / (Fintype.card W : ℝ) := by
  have hp := subFour_parseval W (fun _ => (1 : ℝ)) 0
  have hW : (Fintype.card W : ℝ) ≠ 0 := ne_of_gt (card_W_pos W)
  have hrhs : ((∑ _w : W, (1 : ℝ) ^ 2) / (Fintype.card W : ℝ)) = 1 := by
    simp [hW]
  rw [hrhs, mul_one] at hp
  rw [← hp]
  have hlhs : ∀ r : 𝔽₂ n, (subFour W (fun _ => (1 : ℝ)) 0 r) ^ 2 =
      if r ∈ ann W then (1 : ℝ) else 0 := by
    intro r
    unfold subFour
    simp only [one_mul, sum_chi_over_W]
    split_ifs <;> simp [hW]
  simp_rw [hlhs, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

lemma conv3_subFour (W : AddSubgroup (𝔽₂ n)) (h₁ h₂ h₃ : 𝔽₂ n → ℝ) (a b : 𝔽₂ n) :
    (∑ u : W, ∑ v : W, h₁ (a + u.1) * h₂ (b + v.1) * h₃ ((a + b) + (u.1 + v.1))) /
        (Fintype.card W : ℝ) ^ 2 =
      (∑ r : 𝔽₂ n, subFour W h₁ a r * subFour W h₂ b r * subFour W h₃ (a + b) r) /
        ((Fintype.card (𝔽₂ n) : ℝ) / (Fintype.card W : ℝ)) := by
  have hW : (Fintype.card W : ℝ) ≠ 0 := ne_of_gt (card_W_pos W)
  have hG : (Fintype.card (𝔽₂ n) : ℝ) ≠ 0 := ne_of_gt card_G_pos
  have hexp :
      ∑ r : 𝔽₂ n, subFour W h₁ a r * subFour W h₂ b r * subFour W h₃ (a + b) r =
        (∑ u : W, ∑ v : W, ∑ w : W,
            h₁ (a + u.1) * h₂ (b + v.1) * h₃ ((a + b) + w.1) *
              (∑ r : 𝔽₂ n, chi r (u.1 + v.1 + w.1))) / (Fintype.card W : ℝ) ^ 3 := by
    have hterm : ∀ r : 𝔽₂ n,
        subFour W h₁ a r * subFour W h₂ b r * subFour W h₃ (a + b) r =
          (∑ u : W, ∑ v : W, ∑ w : W,
              h₁ (a + u.1) * h₂ (b + v.1) * h₃ ((a + b) + w.1) *
                chi r (u.1 + v.1 + w.1)) / (Fintype.card W : ℝ) ^ 3 := by
      intro r
      unfold subFour
      have hdiv : ∀ x y z d : ℝ, (x / d) * (y / d) * (z / d) = (x * y * z) / d ^ 3 := by
        intro x y z d; ring
      rw [hdiv]
      congr 1
      let S₂ := ∑ v : W, h₂ (b + v.1) * chi r v.1
      let S₃ := ∑ w : W, h₃ ((a + b) + w.1) * chi r w.1
      change (∑ u : W, h₁ (a + u.1) * chi r u.1) * S₂ * S₃ = _
      rw [mul_assoc, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← mul_assoc, mul_comm (h₁ (a + u.1) * chi r u.1) S₂, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [chi_add_right, chi_add_right]
      ring
    simp_rw [hterm, ← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => (Finset.mul_sum _ _ _).symm
  rw [hexp]
  simp_rw [sum_chi_over_r]
  have hcollapse : ∀ u v : W,
      (∑ w : W, h₁ (a + u.1) * h₂ (b + v.1) * h₃ ((a + b) + w.1) *
          (if u.1 + v.1 + w.1 = 0 then (Fintype.card (𝔽₂ n) : ℝ) else 0)) =
        h₁ (a + u.1) * h₂ (b + v.1) * h₃ ((a + b) + (u.1 + v.1)) * (Fintype.card (𝔽₂ n) : ℝ) := by
    intro u v
    rw [Finset.sum_eq_single (u + v)]
    · simp [AddSubgroup.coe_add, f2_add_self]
    · intro w _ hne
      have hne0 : u.1 + v.1 + w.1 ≠ 0 := by
        intro h0
        apply hne
        apply Subtype.ext
        rw [AddSubgroup.coe_add]
        calc
          w.1 = (u.1 + v.1) + (u.1 + v.1 + w.1) := (f2_add_cancel_left _ _).symm
          _ = u.1 + v.1 + 0 := by rw [h0]
          _ = u.1 + v.1 := add_zero _
      simp [hne0]
    · intro h; exact absurd (mem_univ (u + v)) h
  simp_rw [hcollapse, ← Finset.sum_mul]
  field_simp

lemma u2_subFour (W : AddSubgroup (𝔽₂ n)) (g : 𝔽₂ n → ℝ) (x : 𝔽₂ n) :
    (∑ p₁ : W, ∑ p₂ : W, ∑ q₁ : W, ∑ q₂ : W,
        g (x + (p₁.1 + q₁.1)) * g (x + (p₁.1 + q₂.1)) *
        g (x + (p₂.1 + q₁.1)) * g (x + (p₂.1 + q₂.1))) / (Fintype.card W : ℝ) ^ 4 =
      (∑ r : 𝔽₂ n, (subFour W g x r) ^ 4) /
        ((Fintype.card (𝔽₂ n) : ℝ) / (Fintype.card W : ℝ)) := by
  have hW : (Fintype.card W : ℝ) ≠ 0 := ne_of_gt (card_W_pos W)
  have hG : (Fintype.card (𝔽₂ n) : ℝ) ≠ 0 := ne_of_gt card_G_pos
  have hrhs :
      (∑ r : 𝔽₂ n, (subFour W g x r) ^ 4) /
          ((Fintype.card (𝔽₂ n) : ℝ) / (Fintype.card W : ℝ)) =
        (∑ u₁ : W, ∑ u₂ : W, ∑ u₃ : W,
            g (x + u₁.1) * g (x + u₂.1) * g (x + u₃.1) * g (x + (u₁.1 + u₂.1 + u₃.1))) /
          (Fintype.card W : ℝ) ^ 3 := by
    have hterm : ∀ r : 𝔽₂ n,
        (subFour W g x r) ^ 4 =
          (∑ u₁ : W, ∑ u₂ : W, ∑ u₃ : W, ∑ u₄ : W,
              g (x + u₁.1) * g (x + u₂.1) * g (x + u₃.1) * g (x + u₄.1) *
                chi r (u₁.1 + u₂.1 + u₃.1 + u₄.1)) / (Fintype.card W : ℝ) ^ 4 := by
      intro r
      unfold subFour
      rw [div_pow]
      congr 1
      let S := ∑ w : W, g (x + w.1) * chi r w.1
      change S ^ 4 = _
      have hs1 : S ^ 4 = ∑ u₁ : W, (g (x + u₁.1) * chi r u₁.1) * S ^ 3 := by
        rw [show S ^ 4 = S * S ^ 3 by ring, Finset.sum_mul]
      have hs2 : ∀ u₁ : W, (g (x + u₁.1) * chi r u₁.1) * S ^ 3 =
          ∑ u₂ : W, (g (x + u₁.1) * g (x + u₂.1) * chi r (u₁.1 + u₂.1)) * S ^ 2 := by
        intro u₁
        rw [show (g (x + u₁.1) * chi r u₁.1) * S ^ 3 = S * ((g (x + u₁.1) * chi r u₁.1) * S ^ 2) by ring,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun u₂ _ => ?_
        rw [chi_add_right]; ring
      have hs3 : ∀ u₁ u₂ : W,
          (g (x + u₁.1) * g (x + u₂.1) * chi r (u₁.1 + u₂.1)) * S ^ 2 =
          ∑ u₃ : W, (g (x + u₁.1) * g (x + u₂.1) * g (x + u₃.1) * chi r (u₁.1 + u₂.1 + u₃.1)) * S := by
        intro u₁ u₂
        rw [show (g (x + u₁.1) * g (x + u₂.1) * chi r (u₁.1 + u₂.1)) * S ^ 2 =
            S * ((g (x + u₁.1) * g (x + u₂.1) * chi r (u₁.1 + u₂.1)) * S) by ring,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun u₃ _ => ?_
        rw [chi_add_right r (u₁.1 + u₂.1) u₃.1]; ring
      have hs4 : ∀ u₁ u₂ u₃ : W,
          (g (x + u₁.1) * g (x + u₂.1) * g (x + u₃.1) * chi r (u₁.1 + u₂.1 + u₃.1)) * S =
          ∑ u₄ : W, g (x + u₁.1) * g (x + u₂.1) * g (x + u₃.1) * g (x + u₄.1) *
            chi r (u₁.1 + u₂.1 + u₃.1 + u₄.1) := by
        intro u₁ u₂ u₃
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u₄ _ => ?_
        rw [chi_add_right r (u₁.1 + u₂.1 + u₃.1) u₄.1]; ring
      rw [hs1]; simp_rw [hs2, hs3, hs4]
    simp_rw [hterm, ← Finset.sum_div]
    have hswap :
        (∑ r : 𝔽₂ n, ∑ u₁ : W, ∑ u₂ : W, ∑ u₃ : W, ∑ u₄ : W,
            g (x + u₁.1) * g (x + u₂.1) * g (x + u₃.1) * g (x + u₄.1) *
              chi r (u₁.1 + u₂.1 + u₃.1 + u₄.1)) =
        ∑ u₁ : W, ∑ u₂ : W, ∑ u₃ : W, ∑ u₄ : W,
            g (x + u₁.1) * g (x + u₂.1) * g (x + u₃.1) * g (x + u₄.1) *
              (∑ r : 𝔽₂ n, chi r (u₁.1 + u₂.1 + u₃.1 + u₄.1)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u₂ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u₃ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u₄ _ => (Finset.mul_sum _ _ _).symm
    rw [hswap]
    simp_rw [sum_chi_over_r]
    have hcollapse : ∀ u₁ u₂ u₃ : W,
        (∑ u₄ : W, g (x + u₁.1) * g (x + u₂.1) * g (x + u₃.1) * g (x + u₄.1) *
            (if u₁.1 + u₂.1 + u₃.1 + u₄.1 = 0 then (Fintype.card (𝔽₂ n) : ℝ) else 0)) =
          g (x + u₁.1) * g (x + u₂.1) * g (x + u₃.1) * g (x + (u₁.1 + u₂.1 + u₃.1)) *
            (Fintype.card (𝔽₂ n) : ℝ) := by
      intro u₁ u₂ u₃
      rw [Finset.sum_eq_single (u₁ + u₂ + u₃)]
      · simp [AddSubgroup.coe_add, f2_add_self]
      · intro u₄ _ hne
        have hne0 : u₁.1 + u₂.1 + u₃.1 + u₄.1 ≠ 0 := by
          intro h0
          apply hne
          apply Subtype.ext
          rw [AddSubgroup.coe_add, AddSubgroup.coe_add]
          calc
            u₄.1 = (u₁.1 + u₂.1 + u₃.1) + (u₁.1 + u₂.1 + u₃.1 + u₄.1) :=
              (f2_add_cancel_left _ _).symm
            _ = u₁.1 + u₂.1 + u₃.1 + 0 := by rw [h0]
            _ = u₁.1 + u₂.1 + u₃.1 := add_zero _
        simp [hne0]
      · intro h; exact absurd (mem_univ _) h
    simp_rw [hcollapse, ← Finset.sum_mul]
    field_simp
  rw [hrhs]
  have hlhs : ∀ p₁ : W,
      (∑ p₂ : W, ∑ q₁ : W, ∑ q₂ : W,
          g (x + (p₁.1 + q₁.1)) * g (x + (p₁.1 + q₂.1)) *
          g (x + (p₂.1 + q₁.1)) * g (x + (p₂.1 + q₂.1))) =
      ∑ u₁ : W, ∑ u₂ : W, ∑ u₃ : W,
          g (x + u₁.1) * g (x + u₂.1) * g (x + u₃.1) * g (x + (u₁.1 + u₂.1 + u₃.1)) := by
    intro p₁
    let e : (W × W × W) ≃ (W × W × W) :=
      { toFun := fun t => (p₁ + t.2.1, p₁ + t.2.2, t.1 + t.2.1)
        invFun := fun u => (u.2.2 + (p₁ + u.1), p₁ + u.1, p₁ + u.2.1)
        left_inv := fun ⟨p₂, q₁, q₂⟩ => by
          refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
          · simp only [AddSubgroup.coe_add]
            rw [f2_add_cancel_left, f2_add_cancel_right]
          · simp only [AddSubgroup.coe_add]; exact f2_add_cancel_left p₁.1 q₁.1
          · simp only [AddSubgroup.coe_add]; exact f2_add_cancel_left p₁.1 q₂.1
        right_inv := fun ⟨u₁, u₂, u₃⟩ => by
          refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
          · simp only [AddSubgroup.coe_add]; exact f2_add_cancel_left p₁.1 u₁.1
          · simp only [AddSubgroup.coe_add]; exact f2_add_cancel_left p₁.1 u₂.1
          · simp only [AddSubgroup.coe_add]; exact f2_add_cancel_right u₃.1 (p₁.1 + u₁.1) }
    have h1 :
        (∑ p₂ : W, ∑ q₁ : W, ∑ q₂ : W,
            g (x + (p₁.1 + q₁.1)) * g (x + (p₁.1 + q₂.1)) *
            g (x + (p₂.1 + q₁.1)) * g (x + (p₂.1 + q₂.1))) =
        ∑ t : W × W × W,
            g (x + (p₁.1 + t.2.1.1)) * g (x + (p₁.1 + t.2.2.1)) *
            g (x + (t.1.1 + t.2.1.1)) * g (x + (t.1.1 + t.2.2.1)) := by
      simp_rw [Fintype.sum_prod_type]
    have h2 :
        (∑ u₁ : W, ∑ u₂ : W, ∑ u₃ : W,
            g (x + u₁.1) * g (x + u₂.1) * g (x + u₃.1) * g (x + (u₁.1 + u₂.1 + u₃.1))) =
        ∑ u : W × W × W,
            g (x + u.1.1) * g (x + u.2.1.1) * g (x + u.2.2.1) *
            g (x + (u.1.1 + u.2.1.1 + u.2.2.1)) := by
      simp_rw [Fintype.sum_prod_type]
    rw [h1, h2]
    symm
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun ⟨p₂, q₁, q₂⟩ _ => ?_
    change g (x + (p₁ + q₁).1) * g (x + (p₁ + q₂).1) *
        g (x + (p₂ + q₁).1) * g (x + ((p₁ + q₁).1 + (p₁ + q₂).1 + (p₂ + q₁).1)) =
      g (x + (p₁.1 + q₁.1)) * g (x + (p₁.1 + q₂.1)) *
        g (x + (p₂.1 + q₁.1)) * g (x + (p₂.1 + q₂.1))
    simp only [AddSubgroup.coe_add]
    have h4 : (p₁.1 + q₁.1) + (p₁.1 + q₂.1) + (p₂.1 + q₁.1) = p₂.1 + q₂.1 := by
      have : (p₁.1 + q₁.1) + (p₁.1 + q₂.1) + (p₂.1 + q₁.1) =
          (p₁.1 + p₁.1) + (q₁.1 + q₁.1) + (p₂.1 + q₂.1) := by abel
      rw [this, f2_add_self, f2_add_self, zero_add, zero_add]
    rw [h4]
  simp_rw [hlhs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

noncomputable def maxFourSq (W : AddSubgroup (𝔽₂ n)) (h : 𝔽₂ n → ℝ) (x : 𝔽₂ n) : ℝ :=
  Finset.sup' (univ : Finset (𝔽₂ n)) univ_nonempty fun r =>
    if r ∈ ann W then 0 else (subFour W h x r) ^ 2

lemma maxFourSq_nonneg (W : AddSubgroup (𝔽₂ n)) (h : 𝔽₂ n → ℝ) (x : 𝔽₂ n) :
    0 ≤ maxFourSq W h x := by
  unfold maxFourSq
  have h0 := Finset.le_sup'
    (f := fun r : 𝔽₂ n => if r ∈ ann W then (0 : ℝ) else (subFour W h x r) ^ 2) (mem_univ 0)
  rw [if_pos (zero_mem_ann W)] at h0
  exact h0

lemma subFour_sq_le_maxFourSq (W : AddSubgroup (𝔽₂ n)) (h : 𝔽₂ n → ℝ) (x : 𝔽₂ n)
    {r : 𝔽₂ n} (hr : r ∉ ann W) : (subFour W h x r) ^ 2 ≤ maxFourSq W h x := by
  unfold maxFourSq
  have hle := Finset.le_sup'
    (f := fun r : 𝔽₂ n => if r ∈ ann W then (0 : ℝ) else (subFour W h x r) ^ 2) (mem_univ r)
  rw [if_neg hr] at hle
  exact hle

lemma maxFourSq_shift (W : AddSubgroup (𝔽₂ n)) (h : 𝔽₂ n → ℝ) (x : 𝔽₂ n) (w₀ : W) :
    maxFourSq W h (x + w₀.1) = maxFourSq W h x := by
  unfold maxFourSq
  congr 1
  funext r
  split_ifs
  · rfl
  · rw [subFour_shift, mul_pow, chi_sq, one_mul]

lemma u2_centered_bound (W : AddSubgroup (𝔽₂ n)) (h : 𝔽₂ n → ℝ)
    (hb : ∀ y, 0 ≤ h y ∧ h y ≤ 1) (x : 𝔽₂ n) :
    let g := fun y => h y - subAvg W h x
    (∑ p₁ : W, ∑ p₂ : W, ∑ q₁ : W, ∑ q₂ : W,
        g (x + (p₁.1 + q₁.1)) * g (x + (p₁.1 + q₂.1)) *
        g (x + (p₂.1 + q₁.1)) * g (x + (p₂.1 + q₂.1))) / (Fintype.card W : ℝ) ^ 4 ≤
      maxFourSq W h x := by
  intro g
  rw [u2_subFour]
  set K : ℝ := (Fintype.card (𝔽₂ n) : ℝ) / (Fintype.card W : ℝ)
  have hKpos : 0 < K := div_pos card_G_pos (card_W_pos W)
  have havg_bound : 0 ≤ subAvg W h x ∧ subAvg W h x ≤ 1 := by
    unfold subAvg
    constructor
    · exact div_nonneg (Finset.sum_nonneg fun w _ => (hb _).1) (le_of_lt (card_W_pos W))
    · rw [div_le_one (card_W_pos W)]
      calc
        ∑ w : W, h (x + w.1) ≤ ∑ _w : W, (1 : ℝ) := Finset.sum_le_sum fun w _ => (hb _).2
        _ = (Fintype.card W : ℝ) := by simp
  have hg_abs : ∀ y, |g y| ≤ 1 := by
    intro y
    have hy := hb y
    rw [abs_le]
    constructor <;> dsimp only [g] <;> linarith
  have hfour_g : ∀ r : 𝔽₂ n,
      subFour W g x r = if r ∈ ann W then 0 else subFour W h x r := by
    intro r
    unfold subFour
    have hsplit :
        ∑ w : W, g (x + w.1) * chi r w.1 =
          (∑ w : W, h (x + w.1) * chi r w.1) - subAvg W h x * (∑ w : W, chi r w.1) := by
      dsimp only [g]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ => by ring
    rw [hsplit, sum_chi_over_W]
    split_ifs with hr
    · have h1 : (∑ w : W, h (x + w.1) * chi r w.1) / (Fintype.card W : ℝ) = subAvg W h x :=
        subFour_of_mem_ann W h x hr
      rw [sub_div, h1, mul_div_cancel_right₀ _ (ne_of_gt (card_W_pos W)), sub_self]
    · simp
  have hpars : ∑ r : 𝔽₂ n, (subFour W g x r) ^ 2 ≤ K := by
    rw [subFour_parseval]
    have h1 : (∑ w : W, (g (x + w.1)) ^ 2) / (Fintype.card W : ℝ) ≤ 1 := by
      rw [div_le_one (card_W_pos W)]
      calc
        ∑ w : W, (g (x + w.1)) ^ 2 ≤ ∑ _w : W, (1 : ℝ) := by
          refine Finset.sum_le_sum fun w _ => ?_
          have hw := abs_le.mp (hg_abs (x + w.1))
          nlinarith
        _ = (Fintype.card W : ℝ) := by simp
    nlinarith
  rw [div_le_iff₀ hKpos]
  calc
    ∑ r : 𝔽₂ n, (subFour W g x r) ^ 4
      ≤ ∑ r : 𝔽₂ n, maxFourSq W h x * (subFour W g x r) ^ 2 := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [hfour_g r]
        split_ifs with hr
        · simp
        · have hle := subFour_sq_le_maxFourSq W h x hr
          have hsq : 0 ≤ (subFour W h x r) ^ 2 := sq_nonneg _
          have h4 : (subFour W h x r) ^ 4 = (subFour W h x r) ^ 2 * (subFour W h x r) ^ 2 := by
            ring
          rw [h4]
          exact mul_le_mul_of_nonneg_right hle hsq
    _ = maxFourSq W h x * ∑ r : 𝔽₂ n, (subFour W g x r) ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ maxFourSq W h x * K := mul_le_mul_of_nonneg_left hpars (maxFourSq_nonneg W h x)

lemma conv3_subFour_err (W : AddSubgroup (𝔽₂ n)) (h₁ h₂ h₃ : 𝔽₂ n → ℝ)
    (hb₁ : ∀ y, |h₁ y| ≤ 1) (hb₂ : ∀ y, |h₂ y| ≤ 1) (a b : 𝔽₂ n) :
    |(∑ u : W, ∑ v : W, h₁ (a + u.1) * h₂ (b + v.1) * h₃ ((a + b) + (u.1 + v.1))) /
        (Fintype.card W : ℝ) ^ 2 -
      subAvg W h₁ a * subAvg W h₂ b * subAvg W h₃ (a + b)| ≤
      Real.sqrt (maxFourSq W h₃ (a + b)) := by
  rw [conv3_subFour]
  set K : ℝ := (Fintype.card (𝔽₂ n) : ℝ) / (Fintype.card W : ℝ)
  have hKpos : 0 < K := div_pos card_G_pos (card_W_pos W)
  have hsplit :
      (∑ r : 𝔽₂ n, subFour W h₁ a r * subFour W h₂ b r * subFour W h₃ (a + b) r) / K -
        subAvg W h₁ a * subAvg W h₂ b * subAvg W h₃ (a + b) =
      (∑ r : 𝔽₂ n, if r ∈ ann W then (0 : ℝ) else
        subFour W h₁ a r * subFour W h₂ b r * subFour W h₃ (a + b) r) / K := by
    have hKeq : K = ((ann W).card : ℝ) := (card_ann_eq W).symm
    have hsum_ann :
        (∑ r : 𝔽₂ n, if r ∈ ann W then
            subFour W h₁ a r * subFour W h₂ b r * subFour W h₃ (a + b) r else 0) =
          K * (subAvg W h₁ a * subAvg W h₂ b * subAvg W h₃ (a + b)) := by
      have hrew : ∀ r : 𝔽₂ n,
          (if r ∈ ann W then subFour W h₁ a r * subFour W h₂ b r * subFour W h₃ (a + b) r else 0) =
          (if r ∈ ann W then (1 : ℝ) else 0) *
            (subAvg W h₁ a * subAvg W h₂ b * subAvg W h₃ (a + b)) := by
        intro r
        split_ifs with hr
        · rw [subFour_of_mem_ann W h₁ a hr, subFour_of_mem_ann W h₂ b hr,
            subFour_of_mem_ann W h₃ (a + b) hr, one_mul]
        · simp
      simp_rw [hrew, ← Finset.sum_mul, Finset.sum_boole, Finset.filter_mem_eq_inter,
        Finset.univ_inter, hKeq]
    have hadd :
        (∑ r : 𝔽₂ n, subFour W h₁ a r * subFour W h₂ b r * subFour W h₃ (a + b) r) =
        (∑ r : 𝔽₂ n, if r ∈ ann W then
            subFour W h₁ a r * subFour W h₂ b r * subFour W h₃ (a + b) r else 0) +
        (∑ r : 𝔽₂ n, if r ∈ ann W then 0 else
            subFour W h₁ a r * subFour W h₂ b r * subFour W h₃ (a + b) r) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> ring
    rw [hadd, hsum_ann, add_div, mul_div_cancel_left₀ _ (ne_of_gt hKpos)]
    ring
  rw [hsplit, abs_div, abs_of_pos hKpos, div_le_iff₀ hKpos]
  set M3 : ℝ := Real.sqrt (maxFourSq W h₃ (a + b))
  have hM3_nn : 0 ≤ M3 := Real.sqrt_nonneg _
  have hpars1 : ∑ r : 𝔽₂ n, (subFour W h₁ a r) ^ 2 ≤ K := by
    rw [subFour_parseval]
    have h1 : (∑ w : W, (h₁ (a + w.1)) ^ 2) / (Fintype.card W : ℝ) ≤ 1 := by
      rw [div_le_one (card_W_pos W)]
      calc
        ∑ w : W, (h₁ (a + w.1)) ^ 2 ≤ ∑ _w : W, (1 : ℝ) := by
          refine Finset.sum_le_sum fun w _ => ?_
          have hw := abs_le.mp (hb₁ (a + w.1))
          nlinarith
        _ = (Fintype.card W : ℝ) := by simp
    nlinarith
  have hpars2 : ∑ r : 𝔽₂ n, (subFour W h₂ b r) ^ 2 ≤ K := by
    rw [subFour_parseval]
    have h2 : (∑ w : W, (h₂ (b + w.1)) ^ 2) / (Fintype.card W : ℝ) ≤ 1 := by
      rw [div_le_one (card_W_pos W)]
      calc
        ∑ w : W, (h₂ (b + w.1)) ^ 2 ≤ ∑ _w : W, (1 : ℝ) := by
          refine Finset.sum_le_sum fun w _ => ?_
          have hw := abs_le.mp (hb₂ (b + w.1))
          nlinarith
        _ = (Fintype.card W : ℝ) := by simp
    nlinarith
  calc
    |∑ r : 𝔽₂ n, if r ∈ ann W then (0 : ℝ) else
        subFour W h₁ a r * subFour W h₂ b r * subFour W h₃ (a + b) r|
      ≤ ∑ r : 𝔽₂ n, |if r ∈ ann W then (0 : ℝ) else
        subFour W h₁ a r * subFour W h₂ b r * subFour W h₃ (a + b) r| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r : 𝔽₂ n, M3 * (((subFour W h₁ a r) ^ 2 + (subFour W h₂ b r) ^ 2) / 2) := by
        refine Finset.sum_le_sum fun r _ => ?_
        split_ifs with hr
        · rw [abs_zero]
          have : 0 ≤ ((subFour W h₁ a r) ^ 2 + (subFour W h₂ b r) ^ 2) / 2 := by positivity
          exact mul_nonneg hM3_nn this
        · rw [abs_mul, abs_mul]
          have h3le : |subFour W h₃ (a + b) r| ≤ M3 := by
            rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt (subFour_sq_le_maxFourSq W h₃ (a + b) hr)
          have ham : |subFour W h₁ a r| * |subFour W h₂ b r| ≤
              ((subFour W h₁ a r) ^ 2 + (subFour W h₂ b r) ^ 2) / 2 := by
            nlinarith [sq_nonneg (|subFour W h₁ a r| - |subFour W h₂ b r|),
              sq_abs (subFour W h₁ a r), sq_abs (subFour W h₂ b r)]
          have hnn : 0 ≤ |subFour W h₁ a r| * |subFour W h₂ b r| := by positivity
          nlinarith
    _ = M3 * (((∑ r : 𝔽₂ n, (subFour W h₁ a r) ^ 2) +
          (∑ r : 𝔽₂ n, (subFour W h₂ b r) ^ 2)) / 2) := by
        rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
    _ ≤ M3 * ((K + K) / 2) := by
        exact mul_le_mul_of_nonneg_left (by linarith) hM3_nn
    _ = M3 * K := by ring

lemma subAvg_energy_mono {W' W : AddSubgroup (𝔽₂ n)} (hle : W' ≤ W) (h : 𝔽₂ n → ℝ) :
    ∑ x : 𝔽₂ n, (subAvg W h x) ^ 2 ≤ ∑ x : 𝔽₂ n, (subAvg W' h x) ^ 2 := by
  have hcross : ∑ x : 𝔽₂ n, subAvg W' h x * subAvg W h x = ∑ x : 𝔽₂ n, (subAvg W h x) ^ 2 := by
    have h1 : ∀ x : 𝔽₂ n, subAvg W' h x * subAvg W h x =
        (∑ w' : W', h (x + w'.1) * subAvg W h x) / (Fintype.card W' : ℝ) := by
      intro x; unfold subAvg; rw [div_mul_eq_mul_div, Finset.sum_mul]
    simp_rw [h1, ← Finset.sum_div]
    rw [Finset.sum_comm]
    have hshift : ∀ w' : W',
        (∑ x : 𝔽₂ n, h (x + w'.1) * subAvg W h x) = ∑ x : 𝔽₂ n, h x * subAvg W h x := by
      intro w'
      let s : 𝔽₂ n ≃ 𝔽₂ n :=
        { toFun := fun x => x + w'.1
          invFun := fun x => x + w'.1
          left_inv := fun x => f2_add_cancel_right x w'.1
          right_inv := fun x => f2_add_cancel_right x w'.1 }
      rw [← Equiv.sum_comp s (fun x => h x * subAvg W h x)]
      refine Finset.sum_congr rfl fun x _ => ?_
      change h (x + w'.1) * subAvg W h x = h (x + w'.1) * subAvg W h (x + w'.1)
      rw [subAvg_shift W h x ⟨w'.1, hle w'.2⟩]
    simp_rw [hshift, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel_left₀ _ (ne_of_gt (card_W_pos W'))]
    have h2 : ∑ x : 𝔽₂ n, (subAvg W h x) ^ 2 =
        (∑ w : W, ∑ x : 𝔽₂ n, h (x + w.1) * subAvg W h x) / (Fintype.card W : ℝ) := by
      rw [Finset.sum_comm]
      have hterm : ∀ x : 𝔽₂ n, (subAvg W h x) ^ 2 =
          (∑ w : W, h (x + w.1) * subAvg W h x) / (Fintype.card W : ℝ) := by
        intro x; rw [sq]; unfold subAvg; rw [div_mul_eq_mul_div, Finset.sum_mul]
      simp_rw [hterm, ← Finset.sum_div]
    have hshiftW : ∀ w : W,
        (∑ x : 𝔽₂ n, h (x + w.1) * subAvg W h x) = ∑ x : 𝔽₂ n, h x * subAvg W h x := by
      intro w
      let s : 𝔽₂ n ≃ 𝔽₂ n :=
        { toFun := fun x => x + w.1
          invFun := fun x => x + w.1
          left_inv := fun x => f2_add_cancel_right x w.1
          right_inv := fun x => f2_add_cancel_right x w.1 }
      rw [← Equiv.sum_comp s (fun x => h x * subAvg W h x)]
      refine Finset.sum_congr rfl fun x _ => ?_
      change h (x + w.1) * subAvg W h x = h (x + w.1) * subAvg W h (x + w.1)
      rw [subAvg_shift W h x w]
    rw [h2]
    simp_rw [hshiftW, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel_left₀ _ (ne_of_gt (card_W_pos W))]
  have hnn : 0 ≤ ∑ x : 𝔽₂ n, (subAvg W' h x - subAvg W h x) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp :
      ∑ x : 𝔽₂ n, (subAvg W' h x - subAvg W h x) ^ 2 =
        (∑ x : 𝔽₂ n, (subAvg W' h x) ^ 2) - 2 * (∑ x : 𝔽₂ n, subAvg W' h x * subAvg W h x) +
          ∑ x : 𝔽₂ n, (subAvg W h x) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  linarith

lemma subAvg_energy_increment_coset {W' W : AddSubgroup (𝔽₂ n)} (hle : W' ≤ W)
    (h : 𝔽₂ n → ℝ) (x₀ r : 𝔽₂ n) (hr : r ∉ ann W)
    (hker : ∀ w' : W', f2Dot r w'.1 = 0) :
    (∑ w : W, (subAvg W' h (x₀ + w.1)) ^ 2) - (Fintype.card W : ℝ) * (subAvg W h x₀) ^ 2 ≥
      (Fintype.card W : ℝ) * (subFour W h x₀ r) ^ 2 := by
  set a : ℝ := subAvg W h x₀
  set c : ℝ := subFour W h x₀ r
  have hsum_avg : ∑ w : W, subAvg W' h (x₀ + w.1) = (Fintype.card W : ℝ) * a := by
    unfold subAvg
    rw [← Finset.sum_div, Finset.sum_comm]
    have hshift : ∀ w' : W',
        (∑ w : W, h (x₀ + w.1 + w'.1)) = ∑ w : W, h (x₀ + w.1) := by
      intro w'
      let s : W ≃ W :=
        { toFun := fun w => w + ⟨w'.1, hle w'.2⟩
          invFun := fun w => w + ⟨w'.1, hle w'.2⟩
          left_inv := fun w => Subtype.ext (f2_add_cancel_right w.1 w'.1)
          right_inv := fun w => Subtype.ext (f2_add_cancel_right w.1 w'.1) }
      rw [← Equiv.sum_comp s (fun w : W => h (x₀ + w.1))]
      refine Finset.sum_congr rfl fun w _ => ?_
      change h (x₀ + w.1 + w'.1) = h (x₀ + (w + ⟨w'.1, hle w'.2⟩).1)
      rw [AddSubgroup.coe_add, add_assoc]
    simp_rw [hshift, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel_left₀ _ (ne_of_gt (card_W_pos W'))]
    dsimp only [a, subAvg]
    rw [mul_div_cancel₀ _ (ne_of_gt (card_W_pos W))]
  have hsum_four : ∑ w : W, subAvg W' h (x₀ + w.1) * chi r w.1 = (Fintype.card W : ℝ) * c := by
    unfold subAvg
    simp_rw [div_mul_eq_mul_div, Finset.sum_mul, ← Finset.sum_div]
    rw [Finset.sum_comm]
    have hshift : ∀ w' : W',
        (∑ w : W, h (x₀ + w.1 + w'.1) * chi r w.1) = ∑ w : W, h (x₀ + w.1) * chi r w.1 := by
      intro w'
      let s : W ≃ W :=
        { toFun := fun w => w + ⟨w'.1, hle w'.2⟩
          invFun := fun w => w + ⟨w'.1, hle w'.2⟩
          left_inv := fun w => Subtype.ext (f2_add_cancel_right w.1 w'.1)
          right_inv := fun w => Subtype.ext (f2_add_cancel_right w.1 w'.1) }
      rw [← Equiv.sum_comp s (fun w : W => h (x₀ + w.1) * chi r w.1)]
      refine Finset.sum_congr rfl fun w _ => ?_
      change h (x₀ + w.1 + w'.1) * chi r w.1 =
        h (x₀ + (w + ⟨w'.1, hle w'.2⟩).1) * chi r (w + ⟨w'.1, hle w'.2⟩).1
      rw [AddSubgroup.coe_add, add_assoc, chi_add_right]
      have h1 : chi r w'.1 = 1 := by simp [chi, hker w']
      rw [h1, mul_one]
    simp_rw [hshift, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel_left₀ _ (ne_of_gt (card_W_pos W'))]
    dsimp only [c, subFour]
    rw [mul_div_cancel₀ _ (ne_of_gt (card_W_pos W))]
  have hsum_chi0 : ∑ w : W, chi r w.1 = 0 := by
    rw [sum_chi_over_W, if_neg hr]
  have hsum_chi2 : ∑ w : W, (chi r w.1) ^ 2 = (Fintype.card W : ℝ) := by
    simp [chi_sq]
  have hnn : 0 ≤ ∑ w : W, (subAvg W' h (x₀ + w.1) - a - c * chi r w.1) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp :
      ∑ w : W, (subAvg W' h (x₀ + w.1) - a - c * chi r w.1) ^ 2 =
        (∑ w : W, (subAvg W' h (x₀ + w.1)) ^ 2) -
        2 * a * (∑ w : W, subAvg W' h (x₀ + w.1)) -
        2 * c * (∑ w : W, subAvg W' h (x₀ + w.1) * chi r w.1) +
        (Fintype.card W : ℝ) * a ^ 2 +
        2 * a * c * (∑ w : W, chi r w.1) +
        c ^ 2 * (∑ w : W, (chi r w.1) ^ 2) := by
    have hconst : (Fintype.card W : ℝ) * a ^ 2 = ∑ _w : W, a ^ 2 := by simp
    rw [hconst, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => by ring
  rw [hsum_avg, hsum_four, hsum_chi0, hsum_chi2] at hexp
  linarith

/- ## Section B2: Inner 1-variable Fourier regularity loop -/

def iterIdx : ℕ → ℕ → ℕ
  | 0, k => k
  | s + 1, k => let k' := iterIdx s k; k' * 2 ^ k'

lemma iterIdx_mono (s : ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : iterIdx s k₁ ≤ iterIdx s k₂ := by
  induction s with
  | zero => exact h
  | succ s ih =>
    dsimp only [iterIdx]
    exact Nat.mul_le_mul ih (Nat.pow_le_pow_right (by norm_num) ih)

lemma iterIdx_ge (s k : ℕ) : k ≤ iterIdx s k := by
  induction s with
  | zero => exact le_rfl
  | succ s ih =>
    dsimp only [iterIdx]
    have h1 : 1 ≤ 2 ^ iterIdx s k := Nat.one_le_pow _ 2 (by norm_num)
    exact ih.trans (Nat.le_mul_of_pos_right _ h1)

noncomputable def fourierEnergy {L : ℕ} (hs : Fin L → 𝔽₂ n → ℝ)
    (W : AddSubgroup (𝔽₂ n)) : ℝ :=
  ∑ ℓ : Fin L, (∑ x : 𝔽₂ n, (subAvg W (hs ℓ) x) ^ 2) / (Fintype.card (𝔽₂ n) : ℝ)

lemma fourierEnergy_le {L : ℕ} (hs : Fin L → 𝔽₂ n → ℝ)
    (hb : ∀ ℓ x, 0 ≤ hs ℓ x ∧ hs ℓ x ≤ 1) (W : AddSubgroup (𝔽₂ n)) :
    fourierEnergy hs W ≤ (L : ℝ) := by
  unfold fourierEnergy
  calc
    ∑ ℓ : Fin L, (∑ x : 𝔽₂ n, (subAvg W (hs ℓ) x) ^ 2) / (Fintype.card (𝔽₂ n) : ℝ)
      ≤ ∑ _ℓ : Fin L, (1 : ℝ) := by
        refine Finset.sum_le_sum fun ℓ _ => ?_
        rw [div_le_one card_G_pos]
        calc
          ∑ x : 𝔽₂ n, (subAvg W (hs ℓ) x) ^ 2 ≤ ∑ _x : 𝔽₂ n, (1 : ℝ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            have h0 : 0 ≤ subAvg W (hs ℓ) x :=
              div_nonneg (Finset.sum_nonneg fun w _ => (hb ℓ _).1) (le_of_lt (card_W_pos W))
            have h1 : subAvg W (hs ℓ) x ≤ 1 := by
              unfold subAvg
              rw [div_le_one (card_W_pos W)]
              calc
                ∑ w : W, hs ℓ (x + w.1) ≤ ∑ _w : W, (1 : ℝ) :=
                  Finset.sum_le_sum fun w _ => (hb ℓ _).2
                _ = (Fintype.card W : ℝ) := by simp
            nlinarith
          _ = (Fintype.card (𝔽₂ n) : ℝ) := by simp
    _ = (L : ℝ) := by simp

lemma fourierEnergy_nonneg {L : ℕ} (hs : Fin L → 𝔽₂ n → ℝ) (W : AddSubgroup (𝔽₂ n)) :
    0 ≤ fourierEnergy hs W := by
  unfold fourierEnergy
  exact Finset.sum_nonneg fun _ _ =>
    div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (le_of_lt card_G_pos)

lemma fourier_regularity_step {L : ℕ} (hs : Fin L → 𝔽₂ n → ℝ)
    (W : AddSubgroup (𝔽₂ n)) {η : ℝ} (ℓ₀ : Fin L)
    (hlarge : η ^ 2 ≤ (∑ x : 𝔽₂ n, maxFourSq W (hs ℓ₀) x) / (Fintype.card (𝔽₂ n) : ℝ)) :
    ∃ W' : AddSubgroup (𝔽₂ n),
      W' ≤ W ∧
      Fintype.card (𝔽₂ n ⧸ W') ≤
        Fintype.card (𝔽₂ n ⧸ W) * 2 ^ Fintype.card (𝔽₂ n ⧸ W) ∧
      fourierEnergy hs W + η ^ 2 ≤ fourierEnergy hs W' := by
  -- For each coset C : 𝔽₂ n ⧸ W, pick r C attaining maxFourSq W (hs ℓ₀) C.out
  have hpick : ∀ C : 𝔽₂ n ⧸ W,
      ∃ r : 𝔽₂ n,
        (if r ∈ ann W then (0 : ℝ) else (subFour W (hs ℓ₀) (Quotient.out C) r) ^ 2) =
          maxFourSq W (hs ℓ₀) (Quotient.out C) := by
    intro C
    obtain ⟨r, _, hr⟩ := Finset.exists_mem_eq_sup' (univ_nonempty : (univ : Finset (𝔽₂ n)).Nonempty)
      (fun r => if r ∈ ann W then (0 : ℝ) else (subFour W (hs ℓ₀) (Quotient.out C) r) ^ 2)
    exact ⟨r, hr.symm⟩
  choose rC hrC using hpick
  let W' : AddSubgroup (𝔽₂ n) :=
    { carrier := {w : 𝔽₂ n | w ∈ W ∧ ∀ C : 𝔽₂ n ⧸ W, f2Dot (rC C) w = 0}
      zero_mem' := ⟨W.zero_mem, fun _ => f2Dot_zero_right _⟩
      add_mem' := fun {a b} ha hb => ⟨W.add_mem ha.1 hb.1, fun C => by
        rw [f2Dot_add_right, ha.2 C, hb.2 C, add_zero]⟩
      neg_mem' := fun {a} ha => by rw [f2_neg_eq]; exact ha }
  have hW'_le : W' ≤ W := fun _ hw => hw.1
  have hcard_le :
      Fintype.card (𝔽₂ n ⧸ W') ≤
        Fintype.card (𝔽₂ n ⧸ W) * 2 ^ Fintype.card (𝔽₂ n ⧸ W) := by
    let emb : (𝔽₂ n ⧸ W') → (𝔽₂ n ⧸ W) × ((𝔽₂ n ⧸ W) → ZMod 2) :=
      fun C' => (QuotientAddGroup.mk C'.out, fun C => f2Dot (rC C) C'.out)
    have hemb_inj : Function.Injective emb := by
      intro C₁' C₂' heq
      have h1 : (QuotientAddGroup.mk C₁'.out : 𝔽₂ n ⧸ W) = QuotientAddGroup.mk C₂'.out :=
        congrArg Prod.fst heq
      have h2 : (fun C => f2Dot (rC C) C₁'.out) = (fun C => f2Dot (rC C) C₂'.out) :=
        congrArg Prod.snd heq
      have hmemW' : C₁'.out + C₂'.out ∈ W' := by
        refine ⟨(qmk_eq_iff W _ _).mp h1, fun C => ?_⟩
        rw [f2Dot_add_right, congrFun h2 C]
        generalize f2Dot (rC C) C₂'.out = z
        fin_cases z <;> rfl
      have hmk : (QuotientAddGroup.mk C₁'.out : 𝔽₂ n ⧸ W') = QuotientAddGroup.mk C₂'.out :=
        (qmk_eq_iff W' _ _).mpr hmemW'
      rw [QuotientAddGroup.out_eq', QuotientAddGroup.out_eq'] at hmk
      exact hmk
    calc
      Fintype.card (𝔽₂ n ⧸ W')
        ≤ Fintype.card ((𝔽₂ n ⧸ W) × ((𝔽₂ n ⧸ W) → ZMod 2)) :=
          Fintype.card_le_of_injective emb hemb_inj
      _ = Fintype.card (𝔽₂ n ⧸ W) * 2 ^ Fintype.card (𝔽₂ n ⧸ W) := by
          simp [Fintype.card_pi, ZMod.card]
  -- Now prove the energy increment
  have hinc_l0 :
      (∑ x : 𝔽₂ n, (subAvg W' (hs ℓ₀) x) ^ 2) - (∑ x : 𝔽₂ n, (subAvg W (hs ℓ₀) x) ^ 2) ≥
        ∑ x : 𝔽₂ n, maxFourSq W (hs ℓ₀) x := by
    have hpt : ∀ x₀ : 𝔽₂ n,
        (∑ w : W, (subAvg W' (hs ℓ₀) (x₀ + w.1)) ^ 2) -
          (Fintype.card W : ℝ) * (subAvg W (hs ℓ₀) x₀) ^ 2 ≥
        (Fintype.card W : ℝ) * maxFourSq W (hs ℓ₀) x₀ := by
      intro x₀
      let C : 𝔽₂ n ⧸ W := QuotientAddGroup.mk x₀
      have hdiffW : C.out + x₀ ∈ W := (qmk_eq_iff W _ _).mp (Quotient.out_eq C)
      let w₀ : W := ⟨C.out + x₀, hdiffW⟩
      have hx₀_eq : x₀ = C.out + w₀.1 := (f2_add_cancel_left C.out x₀).symm
      by_cases hr : rC C ∈ ann W
      · have hm0 : maxFourSq W (hs ℓ₀) x₀ = 0 := by
          rw [hx₀_eq, maxFourSq_shift, ← hrC C, if_pos hr]
        rw [hm0, mul_zero]
        -- Use nonnegativity of variance on the coset x₀ + W
        have hsum_avg : ∑ w : W, subAvg W' (hs ℓ₀) (x₀ + w.1) =
            (Fintype.card W : ℝ) * subAvg W (hs ℓ₀) x₀ := by
          unfold subAvg
          rw [← Finset.sum_div, Finset.sum_comm]
          have hsh : ∀ w' : W',
              (∑ w : W, hs ℓ₀ (x₀ + w.1 + w'.1)) = ∑ w : W, hs ℓ₀ (x₀ + w.1) := by
            intro w'
            let s : W ≃ W :=
              { toFun := fun w => w + ⟨w'.1, hW'_le w'.2⟩
                invFun := fun w => w + ⟨w'.1, hW'_le w'.2⟩
                left_inv := fun w => Subtype.ext (f2_add_cancel_right w.1 w'.1)
                right_inv := fun w => Subtype.ext (f2_add_cancel_right w.1 w'.1) }
            rw [← Equiv.sum_comp s (fun w : W => hs ℓ₀ (x₀ + w.1))]
            refine Finset.sum_congr rfl fun w _ => ?_
            change hs ℓ₀ (x₀ + w.1 + w'.1) = hs ℓ₀ (x₀ + (w + ⟨w'.1, hW'_le w'.2⟩).1)
            rw [AddSubgroup.coe_add, add_assoc]
          simp_rw [hsh, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            mul_div_cancel_left₀ _ (ne_of_gt (card_W_pos W'))]
          rw [mul_div_cancel₀ _ (ne_of_gt (card_W_pos W))]
        have hnn : 0 ≤ ∑ w : W, (subAvg W' (hs ℓ₀) (x₀ + w.1) - subAvg W (hs ℓ₀) x₀) ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hexp :
            ∑ w : W, (subAvg W' (hs ℓ₀) (x₀ + w.1) - subAvg W (hs ℓ₀) x₀) ^ 2 =
              (∑ w : W, (subAvg W' (hs ℓ₀) (x₀ + w.1)) ^ 2) -
              2 * subAvg W (hs ℓ₀) x₀ * (∑ w : W, subAvg W' (hs ℓ₀) (x₀ + w.1)) +
              (Fintype.card W : ℝ) * (subAvg W (hs ℓ₀) x₀) ^ 2 := by
          have hc : (Fintype.card W : ℝ) * (subAvg W (hs ℓ₀) x₀) ^ 2 =
              ∑ _w : W, (subAvg W (hs ℓ₀) x₀) ^ 2 := by simp
          rw [hc, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun w _ => by ring
        rw [hsum_avg] at hexp
        linarith
      · have hinc := subAvg_energy_increment_coset hW'_le (hs ℓ₀) x₀ (rC C) hr
          (fun w' => w'.2.2 C)
        have hmeq : (subFour W (hs ℓ₀) x₀ (rC C)) ^ 2 = maxFourSq W (hs ℓ₀) x₀ := by
          rw [hx₀_eq, maxFourSq_shift, subFour_shift, mul_pow, chi_sq, one_mul, ← hrC C, if_neg hr]
        rw [hmeq] at hinc
        exact hinc
    have hsum := Finset.sum_le_sum fun x₀ (_ : x₀ ∈ univ) => hpt x₀
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    have hswap :
        (∑ x₀ : 𝔽₂ n, ∑ w : W, (subAvg W' (hs ℓ₀) (x₀ + w.1)) ^ 2) =
          (Fintype.card W : ℝ) * ∑ x : 𝔽₂ n, (subAvg W' (hs ℓ₀) x) ^ 2 := by
      rw [Finset.sum_comm]
      have hsh : ∀ w : W,
          (∑ x₀ : 𝔽₂ n, (subAvg W' (hs ℓ₀) (x₀ + w.1)) ^ 2) =
            ∑ x : 𝔽₂ n, (subAvg W' (hs ℓ₀) x) ^ 2 := by
        intro w
        let s : 𝔽₂ n ≃ 𝔽₂ n :=
          { toFun := fun x => x + w.1
            invFun := fun x => x + w.1
            left_inv := fun x => f2_add_cancel_right x w.1
            right_inv := fun x => f2_add_cancel_right x w.1 }
        exact Equiv.sum_comp s (fun x => (subAvg W' (hs ℓ₀) x) ^ 2)
      simp_rw [hsh, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hswap] at hsum
    have hWpos : (0 : ℝ) < (Fintype.card W : ℝ) := card_W_pos W
    nlinarith
  refine ⟨W', hW'_le, hcard_le, ?_⟩
  unfold fourierEnergy
  have hdiff :
      (∑ ℓ : Fin L, (∑ x : 𝔽₂ n, (subAvg W' (hs ℓ) x) ^ 2) / (Fintype.card (𝔽₂ n) : ℝ)) -
      (∑ ℓ : Fin L, (∑ x : 𝔽₂ n, (subAvg W (hs ℓ) x) ^ 2) / (Fintype.card (𝔽₂ n) : ℝ)) =
      ∑ ℓ : Fin L,
        ((∑ x : 𝔽₂ n, (subAvg W' (hs ℓ) x) ^ 2) - (∑ x : 𝔽₂ n, (subAvg W (hs ℓ) x) ^ 2)) /
          (Fintype.card (𝔽₂ n) : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ℓ _ => (sub_div _ _ _).symm
  have hge :
      η ^ 2 ≤
        ∑ ℓ : Fin L,
          ((∑ x : 𝔽₂ n, (subAvg W' (hs ℓ) x) ^ 2) - (∑ x : 𝔽₂ n, (subAvg W (hs ℓ) x) ^ 2)) /
            (Fintype.card (𝔽₂ n) : ℝ) := by
    calc
      η ^ 2 ≤ (∑ x : 𝔽₂ n, maxFourSq W (hs ℓ₀) x) / (Fintype.card (𝔽₂ n) : ℝ) := hlarge
      _ ≤ ((∑ x : 𝔽₂ n, (subAvg W' (hs ℓ₀) x) ^ 2) - (∑ x : 𝔽₂ n, (subAvg W (hs ℓ₀) x) ^ 2)) /
            (Fintype.card (𝔽₂ n) : ℝ) :=
          div_le_div_of_nonneg_right hinc_l0 (le_of_lt card_G_pos)
      _ ≤ ∑ ℓ : Fin L,
            ((∑ x : 𝔽₂ n, (subAvg W' (hs ℓ) x) ^ 2) - (∑ x : 𝔽₂ n, (subAvg W (hs ℓ) x) ^ 2)) /
              (Fintype.card (𝔽₂ n) : ℝ) := by
          refine Finset.single_le_sum
            (f := fun ℓ : Fin L =>
              ((∑ x : 𝔽₂ n, (subAvg W' (hs ℓ) x) ^ 2) - (∑ x : 𝔽₂ n, (subAvg W (hs ℓ) x) ^ 2)) /
                (Fintype.card (𝔽₂ n) : ℝ))
            (fun ℓ _ => ?_) (mem_univ ℓ₀)
          refine div_nonneg ?_ (le_of_lt card_G_pos)
          linarith [subAvg_energy_mono hW'_le (hs ℓ)]
  linarith

lemma fourier_regularity_loop {L : ℕ} (hs : Fin L → 𝔽₂ n → ℝ)
    (hb : ∀ ℓ x, 0 ≤ hs ℓ x ∧ hs ℓ x ≤ 1) {η : ℝ} :
    ∀ (rem K : ℕ) (W : AddSubgroup (𝔽₂ n)),
      Fintype.card (𝔽₂ n ⧸ W) ≤ K →
      (L : ℝ) - fourierEnergy hs W < (rem : ℝ) * η ^ 2 →
      ∃ W' : AddSubgroup (𝔽₂ n),
        Fintype.card (𝔽₂ n ⧸ W') ≤ iterIdx rem K ∧
        ∀ ℓ : Fin L,
          (∑ x : 𝔽₂ n, maxFourSq W' (hs ℓ) x) / (Fintype.card (𝔽₂ n) : ℝ) < η ^ 2 := by
  intro rem
  induction rem with
  | zero =>
    intro K W _ hlt
    have hle := fourierEnergy_le hs hb W
    simp only [Nat.cast_zero, zero_mul] at hlt
    linarith
  | succ rem ih =>
    intro K W hK hlt
    by_cases hgood :
        ∀ ℓ : Fin L,
          (∑ x : 𝔽₂ n, maxFourSq W (hs ℓ) x) / (Fintype.card (𝔽₂ n) : ℝ) < η ^ 2
    · exact ⟨W, hK.trans (iterIdx_ge (rem + 1) K), hgood⟩
    · push Not at hgood
      rcases hgood with ⟨ℓ₀, hℓ₀⟩
      rcases fourier_regularity_step hs W ℓ₀ hℓ₀ with ⟨W', _, hcard', henergy'⟩
      have hK' : Fintype.card (𝔽₂ n ⧸ W') ≤ K * 2 ^ K :=
        hcard'.trans (Nat.mul_le_mul hK (Nat.pow_le_pow_right (by norm_num) hK))
      have hlt' : (L : ℝ) - fourierEnergy hs W' < (rem : ℝ) * η ^ 2 := by
        push_cast at hlt
        linarith
      rcases ih (K * 2 ^ K) W' hK' hlt' with ⟨W'', hcard'', hgood''⟩
      have hidx_eq : iterIdx rem (K * 2 ^ K) = iterIdx (rem + 1) K := by
        clear * -
        induction rem with
        | zero => rfl
        | succ r ihr =>
          change iterIdx r (K * 2 ^ K) * 2 ^ iterIdx r (K * 2 ^ K) =
            iterIdx (r + 1) K * 2 ^ iterIdx (r + 1) K
          rw [ihr]
      rw [hidx_eq] at hcard''
      exact ⟨W'', hcard'', hgood''⟩

noncomputable def innerIdxBound (L : ℕ) (η : ℝ) : ℕ :=
  iterIdx (Nat.ceil ((L : ℝ) / η ^ 2) + 1) 1

lemma exists_fourier_regular_subspace {L : ℕ} (hs : Fin L → 𝔽₂ n → ℝ)
    (hb : ∀ ℓ x, 0 ≤ hs ℓ x ∧ hs ℓ x ≤ 1) {η : ℝ} (hη : 0 < η) :
    ∃ W : AddSubgroup (𝔽₂ n),
      Fintype.card (𝔽₂ n ⧸ W) ≤ innerIdxBound L η ∧
      ∀ ℓ : Fin L,
        (∑ x : 𝔽₂ n, maxFourSq W (hs ℓ) x) / (Fintype.card (𝔽₂ n) : ℝ) < η ^ 2 := by
  have htop : Fintype.card (𝔽₂ n ⧸ (⊤ : AddSubgroup (𝔽₂ n))) ≤ 1 := by
    have hmul := card_quot_mul_card_W (⊤ : AddSubgroup (𝔽₂ n))
    have hcardT : Fintype.card (⊤ : AddSubgroup (𝔽₂ n)) = Fintype.card (𝔽₂ n) := by
      refine Fintype.card_congr
        { toFun := fun x => x.1
          invFun := fun x => ⟨x, trivial⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hcardT] at hmul
    have hpos : 0 < Fintype.card (𝔽₂ n) := Fintype.card_pos
    have : Fintype.card (𝔽₂ n ⧸ (⊤ : AddSubgroup (𝔽₂ n))) = 1 := by nlinarith
    omega
  have hlt :
      (L : ℝ) - fourierEnergy hs (⊤ : AddSubgroup (𝔽₂ n)) <
        ((Nat.ceil ((L : ℝ) / η ^ 2) + 1 : ℕ) : ℝ) * η ^ 2 := by
    have hnn := fourierEnergy_nonneg hs (⊤ : AddSubgroup (𝔽₂ n))
    have hceil : (L : ℝ) / η ^ 2 ≤ (Nat.ceil ((L : ℝ) / η ^ 2) : ℝ) := Nat.le_ceil _
    have hη2 : 0 < η ^ 2 := sq_pos_of_pos hη
    have h1 : (L : ℝ) ≤ (Nat.ceil ((L : ℝ) / η ^ 2) : ℝ) * η ^ 2 := (div_le_iff₀ hη2).mp hceil
    push_cast
    linarith
  exact fourier_regularity_loop hs hb _ 1 ⊤ htop hlt

/- ## Section B3: Box norms on `W` and 3-function corner bound -/

noncomputable def box4 (W : AddSubgroup (𝔽₂ n)) (H : 𝔽₂ n × 𝔽₂ n → ℝ) : ℝ :=
  (∑ x : 𝔽₂ n, ∑ y : 𝔽₂ n, ∑ u : W, ∑ v : W,
      H (x, y) * H (x + u.1, y) * H (x, y + v.1) * H (x + u.1, y + v.1)) /
    ((Fintype.card (𝔽₂ n) : ℝ) ^ 2 * (Fintype.card W : ℝ) ^ 2)

def view12 (g : 𝔽₂ n × 𝔽₂ n → ℝ) : 𝔽₂ n × 𝔽₂ n → ℝ := fun p => g (p.1, p.2)
def view23 (g : 𝔽₂ n × 𝔽₂ n → ℝ) : 𝔽₂ n × 𝔽₂ n → ℝ := fun p => g (p.1 + p.2, p.1)
def view13 (g : 𝔽₂ n × 𝔽₂ n → ℝ) : 𝔽₂ n × 𝔽₂ n → ℝ := fun p => g (p.1, p.1 + p.2)

noncomputable def cornerAvg (W : AddSubgroup (𝔽₂ n))
    (g₀ g₁ g₂ : 𝔽₂ n × 𝔽₂ n → ℝ) : ℝ :=
  (∑ d : W, ∑ x : 𝔽₂ n, ∑ y : 𝔽₂ n,
      g₀ (x, y) * g₁ (x + d.1, y) * g₂ (x, y + d.1)) /
    ((Fintype.card W : ℝ) * (Fintype.card (𝔽₂ n) : ℝ) ^ 2)

lemma sum_sq_avg_le {α : Type*} [Fintype α] (f g : α → ℝ)
    (hg : ∀ a, |g a| ≤ 1) :
    ((∑ a : α, f a * g a) / (Fintype.card α : ℝ)) ^ 2 ≤
      (∑ a : α, (f a) ^ 2) / (Fintype.card α : ℝ) := by
  by_cases hne : Fintype.card α = 0
  · simp [hne]
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset α) f g
  have hgle : ∑ a : α, (g a) ^ 2 ≤ (Fintype.card α : ℝ) := by
    calc
      ∑ a : α, (g a) ^ 2 ≤ ∑ _a : α, (1 : ℝ) := by
        refine Finset.sum_le_sum fun a _ => ?_
        have ha := abs_le.mp (hg a)
        nlinarith
      _ = (Fintype.card α : ℝ) := by simp
  have h1 : (∑ a : α, f a * g a) ^ 2 ≤ (∑ a : α, (f a) ^ 2) * (Fintype.card α : ℝ) :=
    hcs.trans (mul_le_mul_of_nonneg_left hgle (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hpos) hpos]
  nlinarith

lemma cornerAvg_pow4_le_box4_view23 (W : AddSubgroup (𝔽₂ n))
    (g₀ g₁ g₂ : 𝔽₂ n × 𝔽₂ n → ℝ)
    (hb₀ : ∀ p, |g₀ p| ≤ 1) (hb₂ : ∀ p, |g₂ p| ≤ 1) :
    (cornerAvg W g₀ g₁ g₂) ^ 4 ≤ box4 W (view23 g₁) := by
  have hWpos : (0 : ℝ) < (Fintype.card W : ℝ) := card_W_pos W
  have hGpos : (0 : ℝ) < (Fintype.card (𝔽₂ n) : ℝ) := card_G_pos
  have hWne : (Fintype.card W : ℝ) ≠ 0 := ne_of_gt hWpos
  have hGne : (Fintype.card (𝔽₂ n) : ℝ) ≠ 0 := ne_of_gt hGpos
  -- Step 1: rewrite cornerAvg as average over (x, y) of g₀(x, y) * F(x, y)
  let F : 𝔽₂ n × 𝔽₂ n → ℝ := fun p =>
    (∑ d : W, g₁ (p.1 + d.1, p.2) * g₂ (p.1, p.2 + d.1)) / (Fintype.card W : ℝ)
  have hrew1 : cornerAvg W g₀ g₁ g₂ =
      (∑ p : 𝔽₂ n × 𝔽₂ n, F p * g₀ p) / (Fintype.card (𝔽₂ n × 𝔽₂ n) : ℝ) := by
    unfold cornerAvg
    rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← sq]
    dsimp only [F]
    simp_rw [div_mul_eq_mul_div, Finset.sum_mul, ← Finset.sum_div]
    rw [div_div, mul_comm ((Fintype.card W : ℝ)) ((Fintype.card (𝔽₂ n) : ℝ) ^ 2)]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    refine Finset.sum_congr rfl fun d _ => by ring
  -- Apply CS in (x, y)
  have hcs1 : (cornerAvg W g₀ g₁ g₂) ^ 2 ≤
      (∑ p : 𝔽₂ n × 𝔽₂ n, (F p) ^ 2) / (Fintype.card (𝔽₂ n × 𝔽₂ n) : ℝ) := by
    rw [hrew1]
    exact sum_sq_avg_le F g₀ hb₀
  -- Step 2: rewrite RHS of hcs1 as average over (h : W, x, y) of A(h, x, y) * φ(h, x, y)
  let φ : W × 𝔽₂ n × 𝔽₂ n → ℝ := fun t =>
    (∑ d₁ : W, g₂ (t.2.1 + d₁.1, t.2.2 + d₁.1) * g₂ (t.2.1 + d₁.1, t.2.2 + d₁.1 + t.1.1)) /
      (Fintype.card W : ℝ)
  let A : W × 𝔽₂ n × 𝔽₂ n → ℝ := fun t =>
    (∑ u : W, g₁ (t.2.1 + u.1, t.2.2 + u.1) * g₁ (t.2.1 + u.1 + t.1.1, t.2.2 + u.1)) /
      (Fintype.card W : ℝ)
  have hφ_bound : ∀ t, |φ t| ≤ 1 := by
    intro t
    dsimp only [φ]
    rw [abs_div, abs_of_pos hWpos, div_le_one hWpos]
    calc
      |∑ d₁ : W, g₂ (t.2.1 + d₁.1, t.2.2 + d₁.1) * g₂ (t.2.1 + d₁.1, t.2.2 + d₁.1 + t.1.1)|
        ≤ ∑ d₁ : W, |g₂ (t.2.1 + d₁.1, t.2.2 + d₁.1) * g₂ (t.2.1 + d₁.1, t.2.2 + d₁.1 + t.1.1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d₁ : W, (1 : ℝ) := by
          refine Finset.sum_le_sum fun d₁ _ => ?_
          rw [abs_mul]
          have h1 := hb₂ (t.2.1 + d₁.1, t.2.2 + d₁.1)
          have h2 := hb₂ (t.2.1 + d₁.1, t.2.2 + d₁.1 + t.1.1)
          nlinarith [abs_nonneg (g₂ (t.2.1 + d₁.1, t.2.2 + d₁.1)),
            abs_nonneg (g₂ (t.2.1 + d₁.1, t.2.2 + d₁.1 + t.1.1))]
      _ = (Fintype.card W : ℝ) := by simp
  have hφ_inv : ∀ (h : W) (x y : 𝔽₂ n) (u : W), φ (h, x + u.1, y + u.1) = φ (h, x, y) := by
    intro h x y u
    dsimp only [φ]
    congr 1
    let sh : W ≃ W :=
      { toFun := fun d₁ => d₁ + u
        invFun := fun d₁ => d₁ + u
        left_inv := fun d₁ => Subtype.ext (f2_add_cancel_right d₁.1 u.1)
        right_inv := fun d₁ => Subtype.ext (f2_add_cancel_right d₁.1 u.1) }
    rw [← Equiv.sum_comp sh (fun d₁ : W =>
      g₂ (x + d₁.1, y + d₁.1) * g₂ (x + d₁.1, y + d₁.1 + h.1))]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    change g₂ (x + u.1 + d₁.1, y + u.1 + d₁.1) * g₂ (x + u.1 + d₁.1, y + u.1 + d₁.1 + h.1) =
      g₂ (x + (d₁ + u).1, y + (d₁ + u).1) * g₂ (x + (d₁ + u).1, y + (d₁ + u).1 + h.1)
    simp only [AddSubgroup.coe_add]
    have ha1 : x + u.1 + d₁.1 = x + (d₁.1 + u.1) := by abel
    have ha2 : y + u.1 + d₁.1 = y + (d₁.1 + u.1) := by abel
    rw [ha1, ha2]
  have hrew2 :
      (∑ p : 𝔽₂ n × 𝔽₂ n, (F p) ^ 2) / (Fintype.card (𝔽₂ n × 𝔽₂ n) : ℝ) =
        (∑ t : W × 𝔽₂ n × 𝔽₂ n, A t * φ t) / (Fintype.card (W × 𝔽₂ n × 𝔽₂ n) : ℝ) := by
    have hlhs :
        ∑ p : 𝔽₂ n × 𝔽₂ n, (F p) ^ 2 =
          (∑ h : W, ∑ x : 𝔽₂ n, ∑ y : 𝔽₂ n,
              g₁ (x, y) * g₁ (x + h.1, y) * φ (h, x, y)) / (Fintype.card W : ℝ) := by
      have hexpF : ∀ p : 𝔽₂ n × 𝔽₂ n, (F p) ^ 2 =
          (∑ d₁ : W, ∑ h : W,
              g₁ (p.1 + d₁.1, p.2) * g₁ (p.1 + d₁.1 + h.1, p.2) *
              g₂ (p.1, p.2 + d₁.1) * g₂ (p.1, p.2 + d₁.1 + h.1)) / (Fintype.card W : ℝ) ^ 2 := by
        intro p
        dsimp only [F]
        rw [div_pow, sq, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun d₁ _ => ?_
        rw [Finset.mul_sum]
        let sh : W ≃ W :=
          { toFun := fun h => d₁ + h
            invFun := fun d₂ => d₁ + d₂
            left_inv := fun h => Subtype.ext (f2_add_cancel_left d₁.1 h.1)
            right_inv := fun d₂ => Subtype.ext (f2_add_cancel_left d₁.1 d₂.1) }
        rw [← Equiv.sum_comp sh (fun d₂ : W =>
          g₁ (p.1 + d₁.1, p.2) * g₂ (p.1, p.2 + d₁.1) *
            (g₁ (p.1 + d₂.1, p.2) * g₂ (p.1, p.2 + d₂.1)))]
        refine Finset.sum_congr rfl fun h _ => ?_
        change g₁ (p.1 + d₁.1, p.2) * g₂ (p.1, p.2 + d₁.1) *
            (g₁ (p.1 + (d₁ + h).1, p.2) * g₂ (p.1, p.2 + (d₁ + h).1)) =
          g₁ (p.1 + d₁.1, p.2) * g₁ (p.1 + d₁.1 + h.1, p.2) *
            g₂ (p.1, p.2 + d₁.1) * g₂ (p.1, p.2 + d₁.1 + h.1)
        simp only [AddSubgroup.coe_add, add_assoc]
        ring
      simp_rw [hexpF, ← Finset.sum_div, Fintype.sum_prod_type]
      -- Swap sums to put h outermost, then shift x ↦ x + d₁
      have hswap :
          (∑ x : 𝔽₂ n, ∑ y : 𝔽₂ n, ∑ d₁ : W, ∑ h : W,
              g₁ (x + d₁.1, y) * g₁ (x + d₁.1 + h.1, y) *
              g₂ (x, y + d₁.1) * g₂ (x, y + d₁.1 + h.1)) =
          ∑ h : W, ∑ d₁ : W, ∑ x : 𝔽₂ n, ∑ y : 𝔽₂ n,
              g₁ (x + d₁.1, y) * g₁ (x + d₁.1 + h.1, y) *
              g₂ (x, y + d₁.1) * g₂ (x, y + d₁.1 + h.1) := by
        calc
          ∑ x, ∑ y, ∑ d₁, ∑ h, _
            = ∑ x, ∑ d₁, ∑ y, ∑ h, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ d₁, ∑ x, ∑ y, ∑ h, _ := Finset.sum_comm
          _ = ∑ d₁, ∑ x, ∑ h, ∑ y, _ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ d₁, ∑ h, ∑ x, ∑ y, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ h, ∑ d₁, ∑ x, ∑ y, _ := Finset.sum_comm
      rw [hswap]
      have hshift_x : ∀ h d₁ : W,
          (∑ x : 𝔽₂ n, ∑ y : 𝔽₂ n,
              g₁ (x + d₁.1, y) * g₁ (x + d₁.1 + h.1, y) *
              g₂ (x, y + d₁.1) * g₂ (x, y + d₁.1 + h.1)) =
          ∑ x : 𝔽₂ n, ∑ y : 𝔽₂ n,
              g₁ (x, y) * g₁ (x + h.1, y) *
              g₂ (x + d₁.1, y + d₁.1) * g₂ (x + d₁.1, y + d₁.1 + h.1) := by
        intro h d₁
        let s : 𝔽₂ n ≃ 𝔽₂ n :=
          { toFun := fun x => x + d₁.1
            invFun := fun x => x + d₁.1
            left_inv := fun x => f2_add_cancel_right x d₁.1
            right_inv := fun x => f2_add_cancel_right x d₁.1 }
        rw [← Equiv.sum_comp s]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        change g₁ (x + d₁.1 + d₁.1, y) * g₁ (x + d₁.1 + d₁.1 + h.1, y) *
            g₂ (x + d₁.1, y + d₁.1) * g₂ (x + d₁.1, y + d₁.1 + h.1) = _
        rw [f2_add_cancel_right]
      simp_rw [hshift_x]
      have hrecombine : ∀ h : W,
          (∑ d₁ : W, ∑ x : 𝔽₂ n, ∑ y : 𝔽₂ n,
              g₁ (x, y) * g₁ (x + h.1, y) *
              g₂ (x + d₁.1, y + d₁.1) * g₂ (x + d₁.1, y + d₁.1 + h.1)) =
          (Fintype.card W : ℝ) * ∑ x : 𝔽₂ n, ∑ y : 𝔽₂ n,
              g₁ (x, y) * g₁ (x + h.1, y) * φ (h, x, y) := by
        intro h
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        dsimp only [φ]
        rw [mul_div_assoc', mul_div_cancel₀ _ hWne, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d₁ _ => by ring
      simp_rw [hrecombine, ← Finset.mul_sum]
      field_simp
    rw [hlhs]
    -- Now average over u ∈ W using hφ_inv
    have havg_u : ∀ h : W,
        (∑ x : 𝔽₂ n, ∑ y : 𝔽₂ n, g₁ (x, y) * g₁ (x + h.1, y) * φ (h, x, y)) =
          ∑ x : 𝔽₂ n, ∑ y : 𝔽₂ n, A (h, x, y) * φ (h, x, y) := by
      intro h
      have h1 : ∀ u : W,
          (∑ x : 𝔽₂ n, ∑ y : 𝔽₂ n, g₁ (x, y) * g₁ (x + h.1, y) * φ (h, x, y)) =
          ∑ x : 𝔽₂ n, ∑ y : 𝔽₂ n,
            g₁ (x + u.1, y + u.1) * g₁ (x + u.1 + h.1, y + u.1) * φ (h, x, y) := by
        intro u
        let sx : 𝔽₂ n ≃ 𝔽₂ n :=
          { toFun := fun x => x + u.1, invFun := fun x => x + u.1,
            left_inv := fun x => f2_add_cancel_right x u.1,
            right_inv := fun x => f2_add_cancel_right x u.1 }
        rw [← Equiv.sum_comp sx]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Equiv.sum_comp sx]
        refine Finset.sum_congr rfl fun y _ => ?_
        change g₁ (x + u.1, y + u.1) * g₁ (x + u.1 + h.1, y + u.1) * φ (h, x + u.1, y + u.1) = _
        rw [hφ_inv h x y u]
      have hsum_u :
          (Fintype.card W : ℝ) *
              (∑ x : 𝔽₂ n, ∑ y : 𝔽₂ n, g₁ (x, y) * g₁ (x + h.1, y) * φ (h, x, y)) =
          ∑ u : W, ∑ x : 𝔽₂ n, ∑ y : 𝔽₂ n,
            g₁ (x + u.1, y + u.1) * g₁ (x + u.1 + h.1, y + u.1) * φ (h, x, y) := by
        simp_rw [← h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hrhs_u :
          (∑ u : W, ∑ x : 𝔽₂ n, ∑ y : 𝔽₂ n,
            g₁ (x + u.1, y + u.1) * g₁ (x + u.1 + h.1, y + u.1) * φ (h, x, y)) =
          (Fintype.card W : ℝ) * ∑ x : 𝔽₂ n, ∑ y : 𝔽₂ n, A (h, x, y) * φ (h, x, y) := by
        calc
          ∑ u, ∑ x, ∑ y, _
            = ∑ x, ∑ u, ∑ y, _ := Finset.sum_comm
          _ = ∑ x, ∑ y, ∑ u, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = (Fintype.card W : ℝ) * ∑ x, ∑ y, A (h, x, y) * φ (h, x, y) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun y _ => ?_
                rw [← Finset.sum_mul]
                dsimp only [A]
                field_simp
      have heq : (Fintype.card W : ℝ) *
          (∑ x : 𝔽₂ n, ∑ y : 𝔽₂ n, g₁ (x, y) * g₁ (x + h.1, y) * φ (h, x, y)) =
          (Fintype.card W : ℝ) * ∑ x : 𝔽₂ n, ∑ y : 𝔽₂ n, A (h, x, y) * φ (h, x, y) :=
        hsum_u.trans hrhs_u
      exact mul_left_cancel₀ hWne heq
    simp_rw [havg_u]
    simp only [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, div_div]
  -- Step 3: square hcs1 and apply CS in (h, x, y)
  have hsq : (cornerAvg W g₀ g₁ g₂) ^ 4 ≤
      ((∑ t : W × 𝔽₂ n × 𝔽₂ n, A t * φ t) / (Fintype.card (W × 𝔽₂ n × 𝔽₂ n) : ℝ)) ^ 2 := by
    have hnn : 0 ≤ (cornerAvg W g₀ g₁ g₂) ^ 2 := sq_nonneg _
    rw [show (cornerAvg W g₀ g₁ g₂) ^ 4 = ((cornerAvg W g₀ g₁ g₂) ^ 2) ^ 2 by ring]
    rw [← hrew2]
    exact pow_le_pow_left₀ hnn hcs1 2
  have hcs2 :
      ((∑ t : W × 𝔽₂ n × 𝔽₂ n, A t * φ t) / (Fintype.card (W × 𝔽₂ n × 𝔽₂ n) : ℝ)) ^ 2 ≤
        (∑ t : W × 𝔽₂ n × 𝔽₂ n, (A t) ^ 2) / (Fintype.card (W × 𝔽₂ n × 𝔽₂ n) : ℝ) :=
    sum_sq_avg_le A φ hφ_bound
  -- Step 4: identify RHS of hcs2 with box4 W (view23 g₁)
  have hbox_eq :
      (∑ t : W × 𝔽₂ n × 𝔽₂ n, (A t) ^ 2) / (Fintype.card (W × 𝔽₂ n × 𝔽₂ n) : ℝ) =
        box4 W (view23 g₁) := by
    have hexpA : ∀ (h : W) (x y : 𝔽₂ n), (A (h, x, y)) ^ 2 =
        (∑ u₁ : W, ∑ u : W,
            g₁ (x + u₁.1, y + u₁.1) * g₁ (x + u₁.1 + h.1, y + u₁.1) *
            g₁ (x + u₁.1 + u.1, y + u₁.1 + u.1) * g₁ (x + u₁.1 + u.1 + h.1, y + u₁.1 + u.1)) /
          (Fintype.card W : ℝ) ^ 2 := by
      intro h x y
      dsimp only [A]
      rw [div_pow, sq, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun u₁ _ => ?_
      rw [Finset.mul_sum]
      let sh : W ≃ W :=
        { toFun := fun u => u₁ + u, invFun := fun u₂ => u₁ + u₂,
          left_inv := fun u => Subtype.ext (f2_add_cancel_left u₁.1 u.1),
          right_inv := fun u₂ => Subtype.ext (f2_add_cancel_left u₁.1 u₂.1) }
      rw [← Equiv.sum_comp sh]
      refine Finset.sum_congr rfl fun u _ => ?_
      change g₁ (x + u₁.1, y + u₁.1) * g₁ (x + u₁.1 + h.1, y + u₁.1) *
          (g₁ (x + (u₁ + u).1, y + (u₁ + u).1) * g₁ (x + (u₁ + u).1 + h.1, y + (u₁ + u).1)) = _
      simp only [AddSubgroup.coe_add, add_assoc]
      ring
    simp only [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, hexpA, ← Finset.sum_div]
    -- For each h, swap u₁ out and shift (x, y) ↦ (x + u₁, y + u₁)
    have hinner : ∀ h : W,
        (∑ x : 𝔽₂ n, ∑ y : 𝔽₂ n, ∑ u₁ : W, ∑ u : W,
            g₁ (x + u₁.1, y + u₁.1) * g₁ (x + u₁.1 + h.1, y + u₁.1) *
            g₁ (x + u₁.1 + u.1, y + u₁.1 + u.1) * g₁ (x + u₁.1 + u.1 + h.1, y + u₁.1 + u.1)) =
        (Fintype.card W : ℝ) * ∑ y : 𝔽₂ n, ∑ z : 𝔽₂ n, ∑ u : W,
            view23 g₁ (y, z) * view23 g₁ (y + u.1, z) *
            view23 g₁ (y, z + h.1) * view23 g₁ (y + u.1, z + h.1) := by
      intro h
      have hsw :
          (∑ x : 𝔽₂ n, ∑ y : 𝔽₂ n, ∑ u₁ : W, ∑ u : W,
              g₁ (x + u₁.1, y + u₁.1) * g₁ (x + u₁.1 + h.1, y + u₁.1) *
              g₁ (x + u₁.1 + u.1, y + u₁.1 + u.1) * g₁ (x + u₁.1 + u.1 + h.1, y + u₁.1 + u.1)) =
          ∑ u₁ : W, ∑ x : 𝔽₂ n, ∑ y : 𝔽₂ n, ∑ u : W,
              g₁ (x + u₁.1, y + u₁.1) * g₁ (x + u₁.1 + h.1, y + u₁.1) *
              g₁ (x + u₁.1 + u.1, y + u₁.1 + u.1) * g₁ (x + u₁.1 + u.1 + h.1, y + u₁.1 + u.1) := by
        calc
          ∑ x, ∑ y, ∑ u₁, ∑ u, _
            = ∑ x, ∑ u₁, ∑ y, ∑ u, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ u₁, ∑ x, ∑ y, ∑ u, _ := Finset.sum_comm
      rw [hsw]
      have hsh : ∀ u₁ : W,
          (∑ x : 𝔽₂ n, ∑ y : 𝔽₂ n, ∑ u : W,
              g₁ (x + u₁.1, y + u₁.1) * g₁ (x + u₁.1 + h.1, y + u₁.1) *
              g₁ (x + u₁.1 + u.1, y + u₁.1 + u.1) * g₁ (x + u₁.1 + u.1 + h.1, y + u₁.1 + u.1)) =
          ∑ y : 𝔽₂ n, ∑ z : 𝔽₂ n, ∑ u : W,
              view23 g₁ (y, z) * view23 g₁ (y + u.1, z) *
              view23 g₁ (y, z + h.1) * view23 g₁ (y + u.1, z + h.1) := by
        intro u₁
        let s : 𝔽₂ n ≃ 𝔽₂ n :=
          { toFun := fun a => a + u₁.1, invFun := fun a => a + u₁.1,
            left_inv := fun a => f2_add_cancel_right a u₁.1,
            right_inv := fun a => f2_add_cancel_right a u₁.1 }
        rw [← Equiv.sum_comp s]
        have hstep1 :
            (∑ x : 𝔽₂ n, ∑ y : 𝔽₂ n, ∑ u : W,
                g₁ (x + u₁.1 + u₁.1, y + u₁.1) * g₁ (x + u₁.1 + u₁.1 + h.1, y + u₁.1) *
                g₁ (x + u₁.1 + u₁.1 + u.1, y + u₁.1 + u.1) *
                g₁ (x + u₁.1 + u₁.1 + u.1 + h.1, y + u₁.1 + u.1)) =
            ∑ y : 𝔽₂ n, ∑ x : 𝔽₂ n, ∑ u : W,
                g₁ (x, y) * g₁ (x + h.1, y) *
                g₁ (x + u.1, y + u.1) * g₁ (x + u.1 + h.1, y + u.1) := by
          simp_rw [f2_add_cancel_right]
          have hsh_y : ∀ x : 𝔽₂ n,
              (∑ y : 𝔽₂ n, ∑ u : W,
                  g₁ (x, y + u₁.1) * g₁ (x + h.1, y + u₁.1) *
                  g₁ (x + u.1, y + u₁.1 + u.1) * g₁ (x + u.1 + h.1, y + u₁.1 + u.1)) =
              ∑ y : 𝔽₂ n, ∑ u : W,
                  g₁ (x, y) * g₁ (x + h.1, y) *
                  g₁ (x + u.1, y + u.1) * g₁ (x + u.1 + h.1, y + u.1) := by
            intro x
            rw [← Equiv.sum_comp s]
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun u _ => ?_
            change g₁ (x, y + u₁.1 + u₁.1) * g₁ (x + h.1, y + u₁.1 + u₁.1) *
                g₁ (x + u.1, y + u₁.1 + u₁.1 + u.1) * g₁ (x + u.1 + h.1, y + u₁.1 + u₁.1 + u.1) = _
            rw [f2_add_cancel_right]
          simp_rw [hsh_y]
          rw [Finset.sum_comm]
        change (∑ x : 𝔽₂ n, ∑ y : 𝔽₂ n, ∑ u : W,
            g₁ (x + u₁.1 + u₁.1, y + u₁.1) * g₁ (x + u₁.1 + u₁.1 + h.1, y + u₁.1) *
            g₁ (x + u₁.1 + u₁.1 + u.1, y + u₁.1 + u.1) *
            g₁ (x + u₁.1 + u₁.1 + u.1 + h.1, y + u₁.1 + u.1)) = _
        rw [hstep1]
        refine Finset.sum_congr rfl fun y _ => ?_
        let sz : 𝔽₂ n ≃ 𝔽₂ n :=
          { toFun := fun z => y + z, invFun := fun x => y + x,
            left_inv := fun z => f2_add_cancel_left y z,
            right_inv := fun x => f2_add_cancel_left y x }
        rw [← Equiv.sum_comp sz]
        refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ => ?_
        change g₁ (y + z, y) * g₁ (y + z + h.1, y) *
            g₁ (y + z + u.1, y + u.1) * g₁ (y + z + u.1 + h.1, y + u.1) =
          g₁ (y + z, y) * g₁ (y + u.1 + z, y + u.1) *
            g₁ (y + (z + h.1), y) * g₁ (y + u.1 + (z + h.1), y + u.1)
        have ha1 : y + z + h.1 = y + (z + h.1) := by abel
        have ha2 : y + z + u.1 = y + u.1 + z := by abel
        rw [ha1, ha2, add_assoc (y + u.1) z h.1]
        ring
      simp_rw [hsh, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp_rw [hinner, ← Finset.mul_sum]
    unfold box4
    have hsw_h :
        (∑ h : W, ∑ y : 𝔽₂ n, ∑ z : 𝔽₂ n, ∑ u : W,
            view23 g₁ (y, z) * view23 g₁ (y + u.1, z) *
            view23 g₁ (y, z + h.1) * view23 g₁ (y + u.1, z + h.1)) =
        ∑ y : 𝔽₂ n, ∑ z : 𝔽₂ n, ∑ u : W, ∑ h : W,
            view23 g₁ (y, z) * view23 g₁ (y + u.1, z) *
            view23 g₁ (y, z + h.1) * view23 g₁ (y + u.1, z + h.1) := by
      calc
        ∑ h, ∑ y, ∑ z, ∑ u, _
          = ∑ y, ∑ h, ∑ z, ∑ u, _ := Finset.sum_comm
        _ = ∑ y, ∑ z, ∑ h, ∑ u, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ y, ∑ z, ∑ u, ∑ h, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hsw_h]
    field_simp
  exact (hsq.trans hcs2).trans_eq hbox_eq

lemma cornerAvg_pow4_le_box4_view13 (W : AddSubgroup (𝔽₂ n))
    (g₀ g₁ g₂ : 𝔽₂ n × 𝔽₂ n → ℝ)
    (hb₀ : ∀ p, |g₀ p| ≤ 1) (hb₁ : ∀ p, |g₁ p| ≤ 1) :
    (cornerAvg W g₀ g₁ g₂) ^ 4 ≤ box4 W (view13 g₂) := by
  let sw : (𝔽₂ n × 𝔽₂ n → ℝ) → (𝔽₂ n × 𝔽₂ n → ℝ) := fun f p => f (p.2, p.1)
  have h1 : cornerAvg W g₀ g₁ g₂ = cornerAvg W (sw g₀) (sw g₂) (sw g₁) := by
    unfold cornerAvg
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    dsimp only [sw]; ring
  have h2 : box4 W (view23 (sw g₂)) = box4 W (view13 g₂) := rfl
  rw [h1, ← h2]
  exact cornerAvg_pow4_le_box4_view23 W (sw g₀) (sw g₂) (sw g₁)
    (fun p => hb₀ (p.2, p.1)) (fun p => hb₁ (p.2, p.1))

lemma cornerAvg_pow4_le_box4_view12 (W : AddSubgroup (𝔽₂ n))
    (g₀ g₁ g₂ : 𝔽₂ n × 𝔽₂ n → ℝ)
    (hb₁ : ∀ p, |g₁ p| ≤ 1) (hb₂ : ∀ p, |g₂ p| ≤ 1) :
    (cornerAvg W g₀ g₁ g₂) ^ 4 ≤ box4 W (view12 g₀) := by
  let sh : (𝔽₂ n × 𝔽₂ n → ℝ) → (𝔽₂ n × 𝔽₂ n → ℝ) := fun f p => f (p.1 + p.2, p.2)
  have h1 : cornerAvg W g₀ g₁ g₂ = cornerAvg W (sh g₁) (sh g₀) (sh g₂) := by
    unfold cornerAvg
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]
    have hinner : ∀ y : 𝔽₂ n,
        (∑ x : 𝔽₂ n, g₀ (x, y) * g₁ (x + d.1, y) * g₂ (x, y + d.1)) =
        ∑ x : 𝔽₂ n, sh g₁ (x, y) * sh g₀ (x + d.1, y) * sh g₂ (x, y + d.1) := by
      intro y
      let e : 𝔽₂ n ≃ 𝔽₂ n :=
        { toFun := fun x => x + d.1 + y, invFun := fun x => x + d.1 + y,
          left_inv := fun x => by
            dsimp only
            have : x + d.1 + y + d.1 + y = x + (d.1 + d.1) + (y + y) := by abel
            rw [this, f2_add_self, f2_add_self, add_zero, add_zero],
          right_inv := fun x => by
            dsimp only
            have : x + d.1 + y + d.1 + y = x + (d.1 + d.1) + (y + y) := by abel
            rw [this, f2_add_self, f2_add_self, add_zero, add_zero] }
      rw [← Equiv.sum_comp e (fun x => g₀ (x, y) * g₁ (x + d.1, y) * g₂ (x, y + d.1))]
      refine Finset.sum_congr rfl fun x _ => ?_
      change g₀ (x + d.1 + y, y) * g₁ (x + d.1 + y + d.1, y) * g₂ (x + d.1 + y, y + d.1) =
        g₁ (x + y, y) * g₀ (x + d.1 + y, y) * g₂ (x + (y + d.1), y + d.1)
      have ha1 : x + d.1 + y + d.1 = x + y := by
        have : x + d.1 + y + d.1 = x + y + (d.1 + d.1) := by abel
        rw [this, f2_add_self, add_zero]
      have ha2 : x + d.1 + y = x + (y + d.1) := by abel
      rw [ha1, ha2]
      ring
    simp_rw [hinner]
    rw [Finset.sum_comm]
  have h2 : box4 W (view23 (sh g₀)) = box4 W (view12 g₀) := by
    unfold box4
    refine congrArg (· / _) ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    change g₀ (y + x + y, y) * g₀ (y + v.1 + x + (y + v.1), y + v.1) *
        g₀ (y + (x + u.1) + y, y) * g₀ (y + v.1 + (x + u.1) + (y + v.1), y + v.1) =
      g₀ (x, y) * g₀ (x + u.1, y) * g₀ (x, y + v.1) * g₀ (x + u.1, y + v.1)
    have hsimp : ∀ a b : 𝔽₂ n, b + a + b = a := by
      intro a b
      have : b + a + b = a + (b + b) := by abel
      rw [this, f2_add_self, add_zero]
    rw [hsimp, hsimp, hsimp, hsimp]
    ring
  rw [h1, ← h2]
  exact cornerAvg_pow4_le_box4_view23 W (sh g₁) (sh g₀) (sh g₂)
    (fun p => hb₁ _) (fun p => hb₂ _)

/- ## Section B4: Conditional expectations on 3-partitions and box-norm increment -/

def jointMap {M : ℕ} (π₁ π₂ π₃ : 𝔽₂ n → Fin M) (p : 𝔽₂ n × 𝔽₂ n) :
    Fin M × Fin M × Fin M :=
  (π₁ p.1, π₂ p.2, π₃ (p.1 + p.2))

noncomputable def cellAvg {M : ℕ} (π₁ π₂ π₃ : 𝔽₂ n → Fin M)
    (f : 𝔽₂ n × 𝔽₂ n → ℝ) (t : Fin M × Fin M × Fin M) : ℝ :=
  let C := univ.filter fun p : 𝔽₂ n × 𝔽₂ n => jointMap π₁ π₂ π₃ p = t
  if C.card = 0 then 0 else (∑ p ∈ C, f p) / (C.card : ℝ)

noncomputable def condExp {M : ℕ} (π₁ π₂ π₃ : 𝔽₂ n → Fin M)
    (f : 𝔽₂ n × 𝔽₂ n → ℝ) (p : 𝔽₂ n × 𝔽₂ n) : ℝ :=
  cellAvg π₁ π₂ π₃ f (jointMap π₁ π₂ π₃ p)

noncomputable def partEnergy {M : ℕ} (π₁ π₂ π₃ : 𝔽₂ n → Fin M)
    (f : 𝔽₂ n × 𝔽₂ n → ℝ) : ℝ :=
  (∑ p : 𝔽₂ n × 𝔽₂ n, (condExp π₁ π₂ π₃ f p) ^ 2) / (Fintype.card (𝔽₂ n) : ℝ) ^ 2

lemma cellAvg_bounds {M : ℕ} (π₁ π₂ π₃ : 𝔽₂ n → Fin M) (f : 𝔽₂ n × 𝔽₂ n → ℝ)
    (hf : ∀ p, 0 ≤ f p ∧ f p ≤ 1) (t : Fin M × Fin M × Fin M) :
    0 ≤ cellAvg π₁ π₂ π₃ f t ∧ cellAvg π₁ π₂ π₃ f t ≤ 1 := by
  unfold cellAvg
  dsimp only
  split_ifs with h0
  · exact ⟨le_rfl, by norm_num⟩
  · have hpos : (0 : ℝ) < ((univ.filter fun p : 𝔽₂ n × 𝔽₂ n =>
        jointMap π₁ π₂ π₃ p = t).card : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    constructor
    · exact div_nonneg (Finset.sum_nonneg fun p _ => (hf p).1) (le_of_lt hpos)
    · rw [div_le_one hpos]
      calc
        ∑ p ∈ univ.filter fun p : 𝔽₂ n × 𝔽₂ n => jointMap π₁ π₂ π₃ p = t, f p
          ≤ ∑ _p ∈ univ.filter fun p : 𝔽₂ n × 𝔽₂ n => jointMap π₁ π₂ π₃ p = t, (1 : ℝ) :=
            Finset.sum_le_sum fun p _ => (hf p).2
        _ = ((univ.filter fun p : 𝔽₂ n × 𝔽₂ n => jointMap π₁ π₂ π₃ p = t).card : ℝ) := by simp

lemma condExp_bounds {M : ℕ} (π₁ π₂ π₃ : 𝔽₂ n → Fin M) (f : 𝔽₂ n × 𝔽₂ n → ℝ)
    (hf : ∀ p, 0 ≤ f p ∧ f p ≤ 1) (p : 𝔽₂ n × 𝔽₂ n) :
    0 ≤ condExp π₁ π₂ π₃ f p ∧ condExp π₁ π₂ π₃ f p ≤ 1 :=
  cellAvg_bounds π₁ π₂ π₃ f hf _

lemma partEnergy_le_one {M : ℕ} (π₁ π₂ π₃ : 𝔽₂ n → Fin M) (f : 𝔽₂ n × 𝔽₂ n → ℝ)
    (hf : ∀ p, 0 ≤ f p ∧ f p ≤ 1) : partEnergy π₁ π₂ π₃ f ≤ 1 := by
  unfold partEnergy
  rw [div_le_one (sq_pos_of_pos card_G_pos)]
  calc
    ∑ p : 𝔽₂ n × 𝔽₂ n, (condExp π₁ π₂ π₃ f p) ^ 2
      ≤ ∑ _p : 𝔽₂ n × 𝔽₂ n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun p _ => ?_
        have hb := condExp_bounds π₁ π₂ π₃ f hf p
        nlinarith
    _ = (Fintype.card (𝔽₂ n) : ℝ) ^ 2 := by
        simp [Fintype.card_prod, sq]

lemma partEnergy_nonneg {M : ℕ} (π₁ π₂ π₃ : 𝔽₂ n → Fin M) (f : 𝔽₂ n × 𝔽₂ n → ℝ) :
    0 ≤ partEnergy π₁ π₂ π₃ f :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

lemma sum_condExp_mul_factor {M : ℕ} (π₁ π₂ π₃ : 𝔽₂ n → Fin M)
    (f : 𝔽₂ n × 𝔽₂ n → ℝ) (ψ : Fin M × Fin M × Fin M → ℝ) :
    ∑ p : 𝔽₂ n × 𝔽₂ n, condExp π₁ π₂ π₃ f p * ψ (jointMap π₁ π₂ π₃ p) =
      ∑ p : 𝔽₂ n × 𝔽₂ n, f p * ψ (jointMap π₁ π₂ π₃ p) := by
  have hfib : ∀ g : 𝔽₂ n × 𝔽₂ n → ℝ,
      ∑ p : 𝔽₂ n × 𝔽₂ n, g p =
        ∑ t : Fin M × Fin M × Fin M,
          ∑ p ∈ univ.filter (fun p : 𝔽₂ n × 𝔽₂ n => jointMap π₁ π₂ π₃ p = t), g p := by
    intro g
    exact (Finset.sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) g).symm
  rw [hfib, hfib]
  refine Finset.sum_congr rfl fun t _ => ?_
  set C := univ.filter fun p : 𝔽₂ n × 𝔽₂ n => jointMap π₁ π₂ π₃ p = t
  by_cases h0 : C.card = 0
  · have hE : C = ∅ := Finset.card_eq_zero.mp h0
    simp [hE]
  · have hpos : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
    have hlhs :
        ∑ p ∈ C, condExp π₁ π₂ π₃ f p * ψ (jointMap π₁ π₂ π₃ p) =
          (C.card : ℝ) * (cellAvg π₁ π₂ π₃ f t * ψ t) := by
      have hconst : ∀ p ∈ C,
          condExp π₁ π₂ π₃ f p * ψ (jointMap π₁ π₂ π₃ p) = cellAvg π₁ π₂ π₃ f t * ψ t := by
        intro p hp
        have ht : jointMap π₁ π₂ π₃ p = t := (mem_filter.mp hp).2
        simp [condExp, ht]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hrhs :
        ∑ p ∈ C, f p * ψ (jointMap π₁ π₂ π₃ p) = (∑ p ∈ C, f p) * ψ t := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [(mem_filter.mp hp).2]
    rw [hlhs, hrhs]
    unfold cellAvg
    dsimp only
    change (C.card : ℝ) * ((if C.card = 0 then 0 else (∑ p ∈ C, f p) / (C.card : ℝ)) * ψ t) = _
    rw [if_neg h0]
    field_simp

lemma sum_condExp_eq {M : ℕ} (π₁ π₂ π₃ : 𝔽₂ n → Fin M) (f : 𝔽₂ n × 𝔽₂ n → ℝ) :
    ∑ p : 𝔽₂ n × 𝔽₂ n, condExp π₁ π₂ π₃ f p = ∑ p : 𝔽₂ n × 𝔽₂ n, f p := by
  have h := sum_condExp_mul_factor π₁ π₂ π₃ f (fun _ => (1 : ℝ))
  simpa using h

lemma partEnergy_increment_of_corr {M M' : ℕ}
    (π₁ π₂ π₃ : 𝔽₂ n → Fin M) (π₁' π₂' π₃' : 𝔽₂ n → Fin M')
    (href : ∃ proj : Fin M' × Fin M' × Fin M' → Fin M × Fin M × Fin M,
      ∀ p, jointMap π₁ π₂ π₃ p = proj (jointMap π₁' π₂' π₃' p))
    (f : 𝔽₂ n × 𝔽₂ n → ℝ)
    (ψ : Fin M' × Fin M' × Fin M' → ℝ)
    (hψ : ∀ t, |ψ t| ≤ 1) :
    ((∑ p : 𝔽₂ n × 𝔽₂ n, (f p - condExp π₁ π₂ π₃ f p) * ψ (jointMap π₁' π₂' π₃' p)) /
        (Fintype.card (𝔽₂ n) : ℝ) ^ 2) ^ 2 ≤
      partEnergy π₁' π₂' π₃' f - partEnergy π₁ π₂ π₃ f := by
  rcases href with ⟨proj, hproj⟩
  set N2 : ℝ := (Fintype.card (𝔽₂ n) : ℝ) ^ 2
  have hN2_pos : 0 < N2 := sq_pos_of_pos card_G_pos
  have hcard_prod : (Fintype.card (𝔽₂ n × 𝔽₂ n) : ℝ) = N2 := by
    simp [N2, Fintype.card_prod, sq]
  let d : 𝔽₂ n × 𝔽₂ n → ℝ := fun p => condExp π₁' π₂' π₃' f p - condExp π₁ π₂ π₃ f p
  have hcorr_eq :
      ∑ p : 𝔽₂ n × 𝔽₂ n, (f p - condExp π₁ π₂ π₃ f p) * ψ (jointMap π₁' π₂' π₃' p) =
        ∑ p : 𝔽₂ n × 𝔽₂ n, d p * ψ (jointMap π₁' π₂' π₃' p) := by
    have h1 := sum_condExp_mul_factor π₁' π₂' π₃' f ψ
    have h2 :
        ∑ p : 𝔽₂ n × 𝔽₂ n, (f p - condExp π₁ π₂ π₃ f p) * ψ (jointMap π₁' π₂' π₃' p) =
          (∑ p, f p * ψ (jointMap π₁' π₂' π₃' p)) -
          ∑ p, condExp π₁ π₂ π₃ f p * ψ (jointMap π₁' π₂' π₃' p) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    have h3 :
        ∑ p : 𝔽₂ n × 𝔽₂ n, d p * ψ (jointMap π₁' π₂' π₃' p) =
          (∑ p, condExp π₁' π₂' π₃' f p * ψ (jointMap π₁' π₂' π₃' p)) -
          ∑ p, condExp π₁ π₂ π₃ f p * ψ (jointMap π₁' π₂' π₃' p) := by
      dsimp only [d]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [h2, h3, h1]
  have hpyth :
      ∑ p : 𝔽₂ n × 𝔽₂ n, (d p) ^ 2 =
        (∑ p : 𝔽₂ n × 𝔽₂ n, (condExp π₁' π₂' π₃' f p) ^ 2) -
          ∑ p : 𝔽₂ n × 𝔽₂ n, (condExp π₁ π₂ π₃ f p) ^ 2 := by
    have hcross :
        ∑ p : 𝔽₂ n × 𝔽₂ n, condExp π₁' π₂' π₃' f p * condExp π₁ π₂ π₃ f p =
          ∑ p : 𝔽₂ n × 𝔽₂ n, (condExp π₁ π₂ π₃ f p) ^ 2 := by
      have h1 :
          ∑ p : 𝔽₂ n × 𝔽₂ n, condExp π₁' π₂' π₃' f p * condExp π₁ π₂ π₃ f p =
            ∑ p : 𝔽₂ n × 𝔽₂ n, f p * condExp π₁ π₂ π₃ f p := by
        have hfact := sum_condExp_mul_factor π₁' π₂' π₃' f (fun t' => cellAvg π₁ π₂ π₃ f (proj t'))
        have hl :
            ∑ p : 𝔽₂ n × 𝔽₂ n, condExp π₁' π₂' π₃' f p * condExp π₁ π₂ π₃ f p =
              ∑ p : 𝔽₂ n × 𝔽₂ n,
                condExp π₁' π₂' π₃' f p * cellAvg π₁ π₂ π₃ f (proj (jointMap π₁' π₂' π₃' p)) :=
          Finset.sum_congr rfl fun p _ => by simp [condExp, hproj p]
        have hr :
            ∑ p : 𝔽₂ n × 𝔽₂ n, f p * condExp π₁ π₂ π₃ f p =
              ∑ p : 𝔽₂ n × 𝔽₂ n, f p * cellAvg π₁ π₂ π₃ f (proj (jointMap π₁' π₂' π₃' p)) :=
          Finset.sum_congr rfl fun p _ => by simp [condExp, hproj p]
        rw [hl, hr, hfact]
      have h2 := sum_condExp_mul_factor π₁ π₂ π₃ f (fun t => cellAvg π₁ π₂ π₃ f t)
      rw [h1]
      dsimp only [condExp] at h2 ⊢
      rw [← h2]
      refine Finset.sum_congr rfl fun p _ => by ring
    have hexp :
        ∑ p : 𝔽₂ n × 𝔽₂ n, (d p) ^ 2 =
          (∑ p, (condExp π₁' π₂' π₃' f p) ^ 2) -
          2 * (∑ p, condExp π₁' π₂' π₃' f p * condExp π₁ π₂ π₃ f p) +
          ∑ p, (condExp π₁ π₂ π₃ f p) ^ 2 := by
      dsimp only [d]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hexp, hcross]
    ring
  rw [hcorr_eq]
  have hcs := sum_sq_avg_le d (fun p => ψ (jointMap π₁' π₂' π₃' p)) (fun p => hψ _)
  rw [hcard_prod] at hcs
  refine hcs.trans_eq ?_
  unfold partEnergy
  rw [hpyth, sub_div]

-- Discretizing [-1, 1] into 2*R + 1 buckets with error ≤ 1 / R
noncomputable def bucket (R : ℕ) (t : ℝ) : Fin (2 * R + 1) :=
  ⟨min (2 * R) (Nat.floor ((t + 1) * (R : ℝ))), by omega⟩

noncomputable def unbucket (R : ℕ) (k : Fin (2 * R + 1)) : ℝ :=
  (k.val : ℝ) / (R : ℝ) - 1

lemma unbucket_abs_le_one {R : ℕ} (hR : 0 < R) (k : Fin (2 * R + 1)) :
    |unbucket R k| ≤ 1 := by
  unfold unbucket
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hk_le : (k.val : ℝ) ≤ 2 * (R : ℝ) := by
    have : k.val ≤ 2 * R := by omega
    exact_mod_cast this
  rw [abs_le]
  constructor
  · have : 0 ≤ (k.val : ℝ) / (R : ℝ) := div_nonneg (Nat.cast_nonneg _) (le_of_lt hRpos)
    linarith
  · have : (k.val : ℝ) / (R : ℝ) ≤ 2 := (div_le_iff₀ hRpos).mpr (by linarith)
    linarith

lemma unbucket_bucket_err {R : ℕ} (hR : 0 < R) {t : ℝ} (ht : |t| ≤ 1) :
    |unbucket R (bucket R t) - t| ≤ 1 / (R : ℝ) := by
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  obtain ⟨ht1, ht2⟩ := abs_le.mp ht
  have hnn : 0 ≤ (t + 1) * (R : ℝ) := by nlinarith
  have hle2R : (t + 1) * (R : ℝ) ≤ (2 * R : ℕ) := by push_cast; nlinarith
  have hfl_le : Nat.floor ((t + 1) * (R : ℝ)) ≤ 2 * R := Nat.floor_le_of_le hle2R
  have hmin : min (2 * R) (Nat.floor ((t + 1) * (R : ℝ))) = Nat.floor ((t + 1) * (R : ℝ)) :=
    min_eq_right hfl_le
  unfold unbucket bucket
  dsimp only
  rw [hmin]
  have h1 : (Nat.floor ((t + 1) * (R : ℝ)) : ℝ) ≤ (t + 1) * (R : ℝ) := Nat.floor_le hnn
  have h2 : (t + 1) * (R : ℝ) < (Nat.floor ((t + 1) * (R : ℝ)) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hd1 : (Nat.floor ((t + 1) * (R : ℝ)) : ℝ) / (R : ℝ) ≤ t + 1 :=
    (div_le_iff₀ hRpos).mpr h1
  have hd2 : t + 1 - 1 / (R : ℝ) ≤ (Nat.floor ((t + 1) * (R : ℝ)) : ℝ) / (R : ℝ) := by
    rw [le_div_iff₀ hRpos]
    have : (t + 1 - 1 / (R : ℝ)) * (R : ℝ) = (t + 1) * (R : ℝ) - 1 := by field_simp
    linarith
  rw [abs_le]
  constructor <;> linarith

lemma box4_exists_discretized_corr (W : AddSubgroup (𝔽₂ n))
    (H : 𝔽₂ n × 𝔽₂ n → ℝ) (hH : ∀ p, |H p| ≤ 1)
    {ε : ℝ} (hε : 0 < ε) (hbox : ε ^ 4 ≤ box4 W H) :
    let K := Fintype.card (𝔽₂ n ⧸ W)
    let R := Nat.ceil (8 / ε ^ 4) + 1
    let Q := K * (2 * R + 1) ^ K
    ∃ (ρ₁ ρ₂ : 𝔽₂ n → Fin Q) (ψ : Fin Q → Fin Q → ℝ),
      (∀ a b, |ψ a b| ≤ 1) ∧
      (3 / 4) * ε ^ 4 ≤
        (∑ p : 𝔽₂ n × 𝔽₂ n, H p * ψ (ρ₁ p.1) (ρ₂ p.2)) / (Fintype.card (𝔽₂ n) : ℝ) ^ 2 := by
  intro K R Q
  have hWpos : (0 : ℝ) < (Fintype.card W : ℝ) := card_W_pos W
  have hGpos : (0 : ℝ) < (Fintype.card (𝔽₂ n) : ℝ) := card_G_pos
  have hKpos : 0 < K := Fintype.card_pos
  have hRpos : 0 < R := Nat.succ_pos _
  have hRge : 8 / ε ^ 4 ≤ (R : ℝ) := by
    have h1 : 8 / ε ^ 4 ≤ (Nat.ceil (8 / ε ^ 4) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (8 / ε ^ 4) : ℝ) ≤ (R : ℝ) := by exact_mod_cast Nat.le_succ _
    linarith
  have hinvR : 1 / (R : ℝ) ≤ ε ^ 4 / 8 := by
    have hRposR : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hRpos
    have hε4 : 0 < ε ^ 4 := by positivity
    rw [div_le_div_iff₀ hRposR (by norm_num : (0 : ℝ) < 8)]
    have h1 : 8 ≤ (R : ℝ) * ε ^ 4 := (div_le_iff₀ hε4).mp hRge
    linarith
  -- Step 1: Rewrite box4 W H using cosetEquiv W into average over coset pairs (C₁, C₂)
  have hcoset_box :
      box4 W H =
        (∑ C₁ : 𝔽₂ n ⧸ W, ∑ C₂ : 𝔽₂ n ⧸ W,
          (∑ u' : W, ∑ v' : W,
            (∑ u : W, ∑ v : W,
              H (C₁.out + u.1, C₂.out + v.1) *
              H (C₁.out + u'.1, C₂.out + v.1) *
              H (C₁.out + u.1, C₂.out + v'.1) *
              H (C₁.out + u'.1, C₂.out + v'.1)) / (Fintype.card W : ℝ) ^ 2) /
          (Fintype.card W : ℝ) ^ 2) / (K : ℝ) ^ 2 := by
    unfold box4
    have hcardG : (Fintype.card (𝔽₂ n) : ℝ) = (K : ℝ) * (Fintype.card W : ℝ) := by
      exact_mod_cast (card_quot_mul_card_W W).symm
    have hnum :
        (∑ x : 𝔽₂ n, ∑ y : 𝔽₂ n, ∑ u : W, ∑ v : W,
            H (x, y) * H (x + u.1, y) * H (x, y + v.1) * H (x + u.1, y + v.1)) =
        ∑ C₁ : 𝔽₂ n ⧸ W, ∑ C₂ : 𝔽₂ n ⧸ W, ∑ u' : W, ∑ v' : W, ∑ u : W, ∑ v : W,
            H (C₁.out + u.1, C₂.out + v.1) *
            H (C₁.out + u'.1, C₂.out + v.1) *
            H (C₁.out + u.1, C₂.out + v'.1) *
            H (C₁.out + u'.1, C₂.out + v'.1) := by
      rw [← Equiv.sum_comp (cosetEquiv W)]
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun C₁ _ => ?_
      have hinner : ∀ u : W,
          (∑ y : 𝔽₂ n, ∑ a : W, ∑ b : W,
              H (C₁.out + u.1, y) * H (C₁.out + u.1 + a.1, y) *
              H (C₁.out + u.1, y + b.1) * H (C₁.out + u.1 + a.1, y + b.1)) =
          ∑ C₂ : 𝔽₂ n ⧸ W, ∑ v : W, ∑ u' : W, ∑ v' : W,
              H (C₁.out + u.1, C₂.out + v.1) *
              H (C₁.out + u'.1, C₂.out + v.1) *
              H (C₁.out + u.1, C₂.out + v'.1) *
              H (C₁.out + u'.1, C₂.out + v'.1) := by
        intro u
        rw [← Equiv.sum_comp (cosetEquiv W)]
        simp_rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun C₂ _ => Finset.sum_congr rfl fun v _ => ?_
        let su : W ≃ W :=
          { toFun := fun u' => u + u', invFun := fun a => u + a,
            left_inv := fun u' => Subtype.ext (f2_add_cancel_left u.1 u'.1),
            right_inv := fun a => Subtype.ext (f2_add_cancel_left u.1 a.1) }
        let sv : W ≃ W :=
          { toFun := fun v' => v + v', invFun := fun b => v + b,
            left_inv := fun v' => Subtype.ext (f2_add_cancel_left v.1 v'.1),
            right_inv := fun b => Subtype.ext (f2_add_cancel_left v.1 b.1) }
        rw [← Equiv.sum_comp su]
        refine Finset.sum_congr rfl fun u' _ => ?_
        rw [← Equiv.sum_comp sv]
        refine Finset.sum_congr rfl fun v' _ => ?_
        change H (C₁.out + u.1, C₂.out + v.1) *
            H (C₁.out + u.1 + (u + u').1, C₂.out + v.1) *
            H (C₁.out + u.1, C₂.out + v.1 + (v + v').1) *
            H (C₁.out + u.1 + (u + u').1, C₂.out + v.1 + (v + v').1) = _
        simp only [AddSubgroup.coe_add]
        have ha : C₁.out + u.1 + (u.1 + u'.1) = C₁.out + u'.1 := by
          rw [add_assoc, f2_add_cancel_left]
        have hb : C₂.out + v.1 + (v.1 + v'.1) = C₂.out + v'.1 := by
          rw [add_assoc, f2_add_cancel_left]
        rw [ha, hb]
      change (∑ u : W, ∑ y : 𝔽₂ n, ∑ a : W, ∑ b : W,
          H (C₁.out + u.1, y) * H (C₁.out + u.1 + a.1, y) *
          H (C₁.out + u.1, y + b.1) * H (C₁.out + u.1 + a.1, y + b.1)) = _
      simp_rw [hinner]
      -- Swap u and C₂, then reorder (u, v, u', v') to (u', v', u, v)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun C₂ _ => ?_
      have hsw1 : ∀ u : W,
          (∑ v : W, ∑ u' : W, ∑ v' : W,
              H (C₁.out + u.1, C₂.out + v.1) * H (C₁.out + u'.1, C₂.out + v.1) *
              H (C₁.out + u.1, C₂.out + v'.1) * H (C₁.out + u'.1, C₂.out + v'.1)) =
          ∑ u' : W, ∑ v : W, ∑ v' : W,
              H (C₁.out + u.1, C₂.out + v.1) * H (C₁.out + u'.1, C₂.out + v.1) *
              H (C₁.out + u.1, C₂.out + v'.1) * H (C₁.out + u'.1, C₂.out + v'.1) :=
        fun _ => Finset.sum_comm
      simp_rw [hsw1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u' _ => ?_
      have hsw2 : ∀ u : W,
          (∑ v : W, ∑ v' : W,
              H (C₁.out + u.1, C₂.out + v.1) * H (C₁.out + u'.1, C₂.out + v.1) *
              H (C₁.out + u.1, C₂.out + v'.1) * H (C₁.out + u'.1, C₂.out + v'.1)) =
          ∑ v' : W, ∑ v : W,
              H (C₁.out + u.1, C₂.out + v.1) * H (C₁.out + u'.1, C₂.out + v.1) *
              H (C₁.out + u.1, C₂.out + v'.1) * H (C₁.out + u'.1, C₂.out + v'.1) :=
        fun _ => Finset.sum_comm
      simp_rw [hsw2]
      exact Finset.sum_comm
    rw [hnum, hcardG]
    simp_rw [← Finset.sum_div, div_div]
    congr 1
    ring
  -- Step 2: For each coset pair (C₁, C₂), pick (u*, v*) maximizing the inner average
  have hpick : ∀ C₁ C₂ : 𝔽₂ n ⧸ W,
      ∃ uv : W × W,
        (∑ u' : W, ∑ v' : W,
          (∑ u : W, ∑ v : W,
            H (C₁.out + u.1, C₂.out + v.1) * H (C₁.out + u'.1, C₂.out + v.1) *
            H (C₁.out + u.1, C₂.out + v'.1) * H (C₁.out + u'.1, C₂.out + v'.1)) /
          (Fintype.card W : ℝ) ^ 2) / (Fintype.card W : ℝ) ^ 2 ≤
        (∑ u : W, ∑ v : W,
          H (C₁.out + u.1, C₂.out + v.1) * H (C₁.out + uv.1.1, C₂.out + v.1) *
          H (C₁.out + u.1, C₂.out + uv.2.1) * H (C₁.out + uv.1.1, C₂.out + uv.2.1)) /
        (Fintype.card W : ℝ) ^ 2 := by
    intro C₁ C₂
    let F : W × W → ℝ := fun uv =>
      (∑ u : W, ∑ v : W,
        H (C₁.out + u.1, C₂.out + v.1) * H (C₁.out + uv.1.1, C₂.out + v.1) *
        H (C₁.out + u.1, C₂.out + uv.2.1) * H (C₁.out + uv.1.1, C₂.out + uv.2.1)) /
      (Fintype.card W : ℝ) ^ 2
    obtain ⟨uv, _, huv⟩ :=
      Finset.exists_max_image (univ : Finset (W × W)) F univ_nonempty
    refine ⟨uv, ?_⟩
    have hsum : ∑ u' : W, ∑ v' : W, F (u', v') ≤ (Fintype.card W : ℝ) ^ 2 * F uv := by
      calc
        ∑ u' : W, ∑ v' : W, F (u', v')
          = ∑ p : W × W, F p := (Fintype.sum_prod_type F).symm
        _ ≤ ∑ _p : W × W, F uv := Finset.sum_le_sum fun p _ => huv p (mem_univ p)
        _ = (Fintype.card W : ℝ) ^ 2 * F uv := by simp [Fintype.card_prod, sq]
    exact (div_le_iff₀ (sq_pos_of_pos hWpos)).mpr (by linarith)
  choose uvStar huvStar using hpick
  -- Define x*(C₁, C₂) and y*(C₁, C₂)
  let xStar : (𝔽₂ n ⧸ W) → (𝔽₂ n ⧸ W) → 𝔽₂ n := fun C₁ C₂ => C₁.out + (uvStar C₁ C₂).1.1
  let yStar : (𝔽₂ n ⧸ W) → (𝔽₂ n ⧸ W) → 𝔽₂ n := fun C₁ C₂ => C₂.out + (uvStar C₁ C₂).2.1
  -- Exact continuous product function h(x, y) = a(x, q y) * b(y, q x)
  let aFn : 𝔽₂ n → (𝔽₂ n ⧸ W) → ℝ := fun x C₂ => H (x, yStar (QuotientAddGroup.mk x) C₂)
  let bFn : 𝔽₂ n → (𝔽₂ n ⧸ W) → ℝ := fun y C₁ =>
    H (xStar C₁ (QuotientAddGroup.mk y), y) *
    H (xStar C₁ (QuotientAddGroup.mk y), yStar C₁ (QuotientAddGroup.mk y))
  have ha_abs : ∀ x C₂, |aFn x C₂| ≤ 1 := fun x C₂ => hH _
  have hb_abs : ∀ y C₁, |bFn y C₁| ≤ 1 := by
    intro y C₁
    dsimp only [bFn]
    rw [abs_mul]
    have h1 := hH (xStar C₁ (QuotientAddGroup.mk y), y)
    have h2 := hH (xStar C₁ (QuotientAddGroup.mk y), yStar C₁ (QuotientAddGroup.mk y))
    nlinarith [abs_nonneg (H (xStar C₁ (QuotientAddGroup.mk y), y)),
      abs_nonneg (H (xStar C₁ (QuotientAddGroup.mk y), yStar C₁ (QuotientAddGroup.mk y)))]
  have hcont_corr :
      ε ^ 4 ≤
        (∑ p : 𝔽₂ n × 𝔽₂ n,
          H p * (aFn p.1 (QuotientAddGroup.mk p.2) * bFn p.2 (QuotientAddGroup.mk p.1))) /
        (Fintype.card (𝔽₂ n) : ℝ) ^ 2 := by
    refine hbox.trans ?_
    rw [hcoset_box]
    have hcardG : (Fintype.card (𝔽₂ n) : ℝ) = (K : ℝ) * (Fintype.card W : ℝ) := by
      exact_mod_cast (card_quot_mul_card_W W).symm
    have hrhs_eq :
        (∑ p : 𝔽₂ n × 𝔽₂ n,
          H p * (aFn p.1 (QuotientAddGroup.mk p.2) * bFn p.2 (QuotientAddGroup.mk p.1))) /
        (Fintype.card (𝔽₂ n) : ℝ) ^ 2 =
        (∑ C₁ : 𝔽₂ n ⧸ W, ∑ C₂ : 𝔽₂ n ⧸ W,
          (∑ u : W, ∑ v : W,
            H (C₁.out + u.1, C₂.out + v.1) * H (C₁.out + (uvStar C₁ C₂).1.1, C₂.out + v.1) *
            H (C₁.out + u.1, C₂.out + (uvStar C₁ C₂).2.1) *
            H (C₁.out + (uvStar C₁ C₂).1.1, C₂.out + (uvStar C₁ C₂).2.1)) /
          (Fintype.card W : ℝ) ^ 2) / (K : ℝ) ^ 2 := by
      have hnum :
          ∑ p : 𝔽₂ n × 𝔽₂ n,
            H p * (aFn p.1 (QuotientAddGroup.mk p.2) * bFn p.2 (QuotientAddGroup.mk p.1)) =
          ∑ C₁ : 𝔽₂ n ⧸ W, ∑ C₂ : 𝔽₂ n ⧸ W, ∑ u : W, ∑ v : W,
            H (C₁.out + u.1, C₂.out + v.1) * H (C₁.out + (uvStar C₁ C₂).1.1, C₂.out + v.1) *
            H (C₁.out + u.1, C₂.out + (uvStar C₁ C₂).2.1) *
            H (C₁.out + (uvStar C₁ C₂).1.1, C₂.out + (uvStar C₁ C₂).2.1) := by
        rw [Fintype.sum_prod_type, ← Equiv.sum_comp (cosetEquiv W)]
        simp_rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun C₁ _ => ?_
        have hmk : ∀ (C : 𝔽₂ n ⧸ W) (w : W),
            (QuotientAddGroup.mk (C.out + w.1) : 𝔽₂ n ⧸ W) = C := by
          intro C w
          have h1 : (QuotientAddGroup.mk (C.out + w.1) : 𝔽₂ n ⧸ W) =
              QuotientAddGroup.mk C.out := by
            rw [qmk_eq_iff W]
            have : C.out + w.1 + C.out = w.1 := by
              rw [add_comm C.out w.1, add_assoc, f2_add_self, add_zero]
            rw [this]; exact w.2
          rw [h1, QuotientAddGroup.out_eq']
        have hinner : ∀ u : W,
            (∑ y : 𝔽₂ n,
              H (C₁.out + u.1, y) *
                (aFn (C₁.out + u.1) (QuotientAddGroup.mk y) *
                 bFn y (QuotientAddGroup.mk (C₁.out + u.1)))) =
            ∑ C₂ : 𝔽₂ n ⧸ W, ∑ v : W,
              H (C₁.out + u.1, C₂.out + v.1) * H (C₁.out + (uvStar C₁ C₂).1.1, C₂.out + v.1) *
              H (C₁.out + u.1, C₂.out + (uvStar C₁ C₂).2.1) *
              H (C₁.out + (uvStar C₁ C₂).1.1, C₂.out + (uvStar C₁ C₂).2.1) := by
          intro u
          rw [← Equiv.sum_comp (cosetEquiv W)]
          simp_rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun C₂ _ => Finset.sum_congr rfl fun v _ => ?_
          change H (C₁.out + u.1, C₂.out + v.1) *
              (aFn (C₁.out + u.1) (QuotientAddGroup.mk (C₂.out + v.1)) *
               bFn (C₂.out + v.1) (QuotientAddGroup.mk (C₁.out + u.1))) = _
          dsimp only [aFn, bFn, xStar, yStar]
          rw [hmk C₁ u, hmk C₂ v]
          ring
        change (∑ u : W, ∑ y : 𝔽₂ n,
            H (C₁.out + u.1, y) *
              (aFn (C₁.out + u.1) (QuotientAddGroup.mk y) *
               bFn y (QuotientAddGroup.mk (C₁.out + u.1)))) = _
        simp_rw [hinner]
        rw [Finset.sum_comm]
      rw [hnum, hcardG]
      simp_rw [← Finset.sum_div, div_div]
      congr 1
      ring
    rw [hrhs_eq]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    exact Finset.sum_le_sum fun C₁ _ => Finset.sum_le_sum fun C₂ _ => huvStar C₁ C₂
  -- Step 3: Discretize aFn and bFn via bucket/unbucket and encode into Fin Q
  let eQ : ((𝔽₂ n ⧸ W) × ((𝔽₂ n ⧸ W) → Fin (2 * R + 1))) ≃ Fin Q :=
    Fintype.equivFinOfCardEq (by simp [Q, K, Fintype.card_pi])
  let ρ₁ : 𝔽₂ n → Fin Q := fun x =>
    eQ (QuotientAddGroup.mk x, fun C₂ => bucket R (aFn x C₂))
  let ρ₂ : 𝔽₂ n → Fin Q := fun y =>
    eQ (QuotientAddGroup.mk y, fun C₁ => bucket R (bFn y C₁))
  let ψ : Fin Q → Fin Q → ℝ := fun q₁ q₂ =>
    let p₁ := eQ.symm q₁
    let p₂ := eQ.symm q₂
    unbucket R (p₁.2 p₂.1) * unbucket R (p₂.2 p₁.1)
  refine ⟨ρ₁, ρ₂, ψ, ?_, ?_⟩
  · intro q₁ q₂
    dsimp only [ψ]
    rw [abs_mul]
    have h1 := unbucket_abs_le_one hRpos ((eQ.symm q₁).2 (eQ.symm q₂).1)
    have h2 := unbucket_abs_le_one hRpos ((eQ.symm q₂).2 (eQ.symm q₁).1)
    nlinarith [abs_nonneg (unbucket R ((eQ.symm q₁).2 (eQ.symm q₂).1)),
      abs_nonneg (unbucket R ((eQ.symm q₂).2 (eQ.symm q₁).1))]
  · have hpt_err : ∀ p : 𝔽₂ n × 𝔽₂ n,
        |H p * ψ (ρ₁ p.1) (ρ₂ p.2) -
          H p * (aFn p.1 (QuotientAddGroup.mk p.2) * bFn p.2 (QuotientAddGroup.mk p.1))| ≤
          2 / (R : ℝ) := by
      intro p
      have hψ_eval :
          ψ (ρ₁ p.1) (ρ₂ p.2) =
            unbucket R (bucket R (aFn p.1 (QuotientAddGroup.mk p.2))) *
            unbucket R (bucket R (bFn p.2 (QuotientAddGroup.mk p.1))) := by
        simp [ψ, ρ₁, ρ₂]
      rw [hψ_eval, ← mul_sub, abs_mul]
      set a := aFn p.1 (QuotientAddGroup.mk p.2)
      set b := bFn p.2 (QuotientAddGroup.mk p.1)
      set a' := unbucket R (bucket R a)
      set b' := unbucket R (bucket R b)
      have ha' : |a'| ≤ 1 := unbucket_abs_le_one hRpos _
      have hb' : |b'| ≤ 1 := unbucket_abs_le_one hRpos _
      have hae : |a' - a| ≤ 1 / (R : ℝ) := unbucket_bucket_err hRpos (ha_abs _ _)
      have hbe : |b' - b| ≤ 1 / (R : ℝ) := unbucket_bucket_err hRpos (hb_abs _ _)
      have hprod : |a' * b' - a * b| ≤ 2 / (R : ℝ) := by
        calc
          |a' * b' - a * b| = |(a' - a) * b' + a * (b' - b)| := by ring_nf
          _ ≤ |(a' - a) * b'| + |a * (b' - b)| := abs_add_le _ _
          _ = |a' - a| * |b'| + |a| * |b' - b| := by rw [abs_mul, abs_mul]
          _ ≤ (1 / (R : ℝ)) * 1 + 1 * (1 / (R : ℝ)) := by
              have h1 : |a' - a| * |b'| ≤ (1 / (R : ℝ)) * 1 :=
                mul_le_mul hae hb' (abs_nonneg _) (by positivity)
              have h2 : |a| * |b' - b| ≤ 1 * (1 / (R : ℝ)) :=
                mul_le_mul (ha_abs _ _) hbe (abs_nonneg _) (by norm_num)
              linarith
          _ = 2 / (R : ℝ) := by ring
      have hHle := hH p
      have hprod_nn : 0 ≤ |a' * b' - a * b| := abs_nonneg _
      nlinarith [abs_nonneg (H p)]
    have hdiff :
        (∑ p : 𝔽₂ n × 𝔽₂ n,
            H p * (aFn p.1 (QuotientAddGroup.mk p.2) * bFn p.2 (QuotientAddGroup.mk p.1))) /
          (Fintype.card (𝔽₂ n) : ℝ) ^ 2 -
        (∑ p : 𝔽₂ n × 𝔽₂ n, H p * ψ (ρ₁ p.1) (ρ₂ p.2)) /
          (Fintype.card (𝔽₂ n) : ℝ) ^ 2 ≤ 2 / (R : ℝ) := by
      rw [← sub_div, ← Finset.sum_sub_distrib, div_le_iff₀ (sq_pos_of_pos hGpos)]
      calc
        ∑ p : 𝔽₂ n × 𝔽₂ n,
            (H p * (aFn p.1 (QuotientAddGroup.mk p.2) * bFn p.2 (QuotientAddGroup.mk p.1)) -
             H p * ψ (ρ₁ p.1) (ρ₂ p.2))
          ≤ ∑ _p : 𝔽₂ n × 𝔽₂ n, 2 / (R : ℝ) := by
            refine Finset.sum_le_sum fun p _ => ?_
            have h := (abs_le.mp (hpt_err p)).1
            linarith
        _ = (2 / (R : ℝ)) * (Fintype.card (𝔽₂ n) : ℝ) ^ 2 := by
            simp [Fintype.card_prod, sq, mul_comm]
    have h2R : 2 / (R : ℝ) ≤ ε ^ 4 / 4 := by
      have h1 : 1 / (R : ℝ) ≤ ε ^ 4 / 8 := hinvR
      rw [one_div] at h1
      rw [div_eq_mul_inv]
      linarith
    linarith

-- Pairing / padding maps for refining (π₁, π₂, π₃)
def refineMap {M Q : ℕ} (φ : 𝔽₂ n → Fin M) (ρ : 𝔽₂ n → Fin Q) (x : 𝔽₂ n) : Fin (M * Q) :=
  ⟨(φ x).val * Q + (ρ x).val, by
    have h1 : (φ x).val + 1 ≤ M := (φ x).isLt
    have h2 : (ρ x).val < Q := (ρ x).isLt
    nlinarith⟩

def padMap {M Q : ℕ} (hQ : 0 < Q) (φ : 𝔽₂ n → Fin M) (x : 𝔽₂ n) : Fin (M * Q) :=
  ⟨(φ x).val * Q, by
    have h1 : (φ x).val + 1 ≤ M := (φ x).isLt
    nlinarith⟩

def projFst {M Q : ℕ} (z : Fin (M * Q)) : Fin M :=
  ⟨z.val / Q, Nat.div_lt_of_lt_mul (mul_comm M Q ▸ z.isLt)⟩

def projSnd {M Q : ℕ} (hQ : 0 < Q) (z : Fin (M * Q)) : Fin Q :=
  ⟨z.val % Q, Nat.mod_lt _ hQ⟩

lemma projFst_refineMap {M Q : ℕ} (hQ : 0 < Q) (φ : 𝔽₂ n → Fin M) (ρ : 𝔽₂ n → Fin Q)
    (x : 𝔽₂ n) : projFst (refineMap φ ρ x) = φ x := by
  apply Fin.ext
  dsimp only [projFst, refineMap]
  rw [mul_comm _ Q, Nat.mul_add_div hQ, Nat.div_eq_of_lt (ρ x).isLt, add_zero]

lemma projSnd_refineMap {M Q : ℕ} (hQ : 0 < Q) (φ : 𝔽₂ n → Fin M) (ρ : 𝔽₂ n → Fin Q)
    (x : 𝔽₂ n) : projSnd hQ (refineMap φ ρ x) = ρ x := by
  apply Fin.ext
  dsimp only [projSnd, refineMap]
  rw [mul_comm _ Q, Nat.mul_add_mod, Nat.mod_eq_of_lt (ρ x).isLt]

lemma projFst_padMap {M Q : ℕ} (hQ : 0 < Q) (φ : 𝔽₂ n → Fin M) (x : 𝔽₂ n) :
    projFst (padMap hQ φ x) = φ x := by
  apply Fin.ext
  dsimp only [projFst, padMap]
  exact Nat.mul_div_cancel _ hQ

lemma outer_increment_of_box4 (W : AddSubgroup (𝔽₂ n)) {M : ℕ}
    (π₁ π₂ π₃ : 𝔽₂ n → Fin M) (f : 𝔽₂ n × 𝔽₂ n → ℝ) (hf : ∀ p, 0 ≤ f p ∧ f p ≤ 1)
    {ε : ℝ} (hε : 0 < ε)
    (hbig : ε ^ 4 ≤ box4 W (view12 (fun p => f p - condExp π₁ π₂ π₃ f p)) ∨
            ε ^ 4 ≤ box4 W (view23 (fun p => f p - condExp π₁ π₂ π₃ f p)) ∨
            ε ^ 4 ≤ box4 W (view13 (fun p => f p - condExp π₁ π₂ π₃ f p))) :
    let K := Fintype.card (𝔽₂ n ⧸ W)
    let R := Nat.ceil (8 / ε ^ 4) + 1
    let Q := K * (2 * R + 1) ^ K
    ∃ (π₁' π₂' π₃' : 𝔽₂ n → Fin (M * Q)),
      partEnergy π₁ π₂ π₃ f + ε ^ 8 / 2 ≤ partEnergy π₁' π₂' π₃' f := by
  intro K R Q
  let g : 𝔽₂ n × 𝔽₂ n → ℝ := fun p => f p - condExp π₁ π₂ π₃ f p
  have hg_abs : ∀ p, |g p| ≤ 1 := by
    intro p
    have h1 := hf p
    have h2 := condExp_bounds π₁ π₂ π₃ f hf p
    rw [abs_le]; constructor <;> dsimp only [g] <;> linarith
  have hQpos : 0 < Q := by
    have hK : 0 < K := Fintype.card_pos
    have hR : 0 < 2 * R + 1 := Nat.succ_pos _
    exact Nat.mul_pos hK (Nat.pow_pos hR)
  have h916 : ε ^ 8 / 2 ≤ ((3 / 4) * ε ^ 4) ^ 2 := by
    have : ((3 / 4) * ε ^ 4) ^ 2 = (9 / 16) * ε ^ 8 := by ring
    rw [this]
    have : 0 ≤ ε ^ 8 := by positivity
    linarith
  rcases hbig with h12 | h23 | h13
  · rcases box4_exists_discretized_corr W (view12 g) (fun p => hg_abs _) hε h12 with
      ⟨ρ₁, ρ₂, ψ, hψ, hcorr⟩
    let π₁' := refineMap π₁ ρ₁
    let π₂' := refineMap π₂ ρ₂
    let π₃' := padMap hQpos π₃
    refine ⟨π₁', π₂', π₃', ?_⟩
    have href : ∃ proj : Fin (M * Q) × Fin (M * Q) × Fin (M * Q) → Fin M × Fin M × Fin M,
        ∀ p, jointMap π₁ π₂ π₃ p = proj (jointMap π₁' π₂' π₃' p) := by
      refine ⟨fun t => (projFst t.1, projFst t.2.1, projFst t.2.2), fun p => ?_⟩
      simp [jointMap, π₁', π₂', π₃', projFst_refineMap hQpos, projFst_padMap]
    let ψ' : Fin (M * Q) × Fin (M * Q) × Fin (M * Q) → ℝ :=
      fun t => ψ (projSnd hQpos t.1) (projSnd hQpos t.2.1)
    have hinc := partEnergy_increment_of_corr π₁ π₂ π₃ π₁' π₂' π₃' href f ψ' (fun t => hψ _ _)
    have hsum_eq :
        ∑ p : 𝔽₂ n × 𝔽₂ n, (f p - condExp π₁ π₂ π₃ f p) * ψ' (jointMap π₁' π₂' π₃' p) =
          ∑ p : 𝔽₂ n × 𝔽₂ n, view12 g p * ψ (ρ₁ p.1) (ρ₂ p.2) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [ψ', jointMap, π₁', π₂', projSnd_refineMap, view12, g]
    rw [hsum_eq] at hinc
    have hsq : ((3 / 4) * ε ^ 4) ^ 2 ≤
        ((∑ p : 𝔽₂ n × 𝔽₂ n, view12 g p * ψ (ρ₁ p.1) (ρ₂ p.2)) /
          (Fintype.card (𝔽₂ n) : ℝ) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hcorr 2
    linarith
  · rcases box4_exists_discretized_corr W (view23 g) (fun p => hg_abs _) hε h23 with
      ⟨ρ₂, ρ₃, ψ, hψ, hcorr⟩
    let π₁' := padMap hQpos π₁
    let π₂' := refineMap π₂ ρ₂
    let π₃' := refineMap π₃ ρ₃
    refine ⟨π₁', π₂', π₃', ?_⟩
    have href : ∃ proj : Fin (M * Q) × Fin (M * Q) × Fin (M * Q) → Fin M × Fin M × Fin M,
        ∀ p, jointMap π₁ π₂ π₃ p = proj (jointMap π₁' π₂' π₃' p) := by
      refine ⟨fun t => (projFst t.1, projFst t.2.1, projFst t.2.2), fun p => ?_⟩
      simp [jointMap, π₁', π₂', π₃', projFst_refineMap hQpos, projFst_padMap]
    let ψ' : Fin (M * Q) × Fin (M * Q) × Fin (M * Q) → ℝ :=
      fun t => ψ (projSnd hQpos t.2.1) (projSnd hQpos t.2.2)
    have hinc := partEnergy_increment_of_corr π₁ π₂ π₃ π₁' π₂' π₃' href f ψ' (fun t => hψ _ _)
    let e23 : (𝔽₂ n × 𝔽₂ n) ≃ (𝔽₂ n × 𝔽₂ n) :=
      { toFun := fun p => (p.2, p.1 + p.2)
        invFun := fun q => (q.1 + q.2, q.1)
        left_inv := fun ⟨x, y⟩ => Prod.ext (by dsimp only; rw [add_comm x y, f2_add_cancel_left]) rfl
        right_inv := fun ⟨y, z⟩ => Prod.ext rfl (by dsimp only; rw [add_comm y z, f2_add_cancel_right]) }
    have hsum_eq :
        ∑ p : 𝔽₂ n × 𝔽₂ n, (f p - condExp π₁ π₂ π₃ f p) * ψ' (jointMap π₁' π₂' π₃' p) =
          ∑ q : 𝔽₂ n × 𝔽₂ n, view23 g q * ψ (ρ₂ q.1) (ρ₃ q.2) := by
      rw [← Equiv.sum_comp e23.symm]
      refine Finset.sum_congr rfl fun q _ => ?_
      change g (q.1 + q.2, q.1) *
          ψ (projSnd hQpos (π₂' q.1)) (projSnd hQpos (π₃' (q.1 + q.2 + q.1))) =
        g (q.1 + q.2, q.1) * ψ (ρ₂ q.1) (ρ₃ q.2)
      have ha : q.1 + q.2 + q.1 = q.2 := by rw [add_comm q.1 q.2, f2_add_cancel_right]
      rw [ha, projSnd_refineMap, projSnd_refineMap]
    rw [hsum_eq] at hinc
    have hsq : ((3 / 4) * ε ^ 4) ^ 2 ≤
        ((∑ q : 𝔽₂ n × 𝔽₂ n, view23 g q * ψ (ρ₂ q.1) (ρ₃ q.2)) /
          (Fintype.card (𝔽₂ n) : ℝ) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hcorr 2
    linarith
  · rcases box4_exists_discretized_corr W (view13 g) (fun p => hg_abs _) hε h13 with
      ⟨ρ₁, ρ₃, ψ, hψ, hcorr⟩
    let π₁' := refineMap π₁ ρ₁
    let π₂' := padMap hQpos π₂
    let π₃' := refineMap π₃ ρ₃
    refine ⟨π₁', π₂', π₃', ?_⟩
    have href : ∃ proj : Fin (M * Q) × Fin (M * Q) × Fin (M * Q) → Fin M × Fin M × Fin M,
        ∀ p, jointMap π₁ π₂ π₃ p = proj (jointMap π₁' π₂' π₃' p) := by
      refine ⟨fun t => (projFst t.1, projFst t.2.1, projFst t.2.2), fun p => ?_⟩
      simp [jointMap, π₁', π₂', π₃', projFst_refineMap hQpos, projFst_padMap]
    let ψ' : Fin (M * Q) × Fin (M * Q) × Fin (M * Q) → ℝ :=
      fun t => ψ (projSnd hQpos t.1) (projSnd hQpos t.2.2)
    have hinc := partEnergy_increment_of_corr π₁ π₂ π₃ π₁' π₂' π₃' href f ψ' (fun t => hψ _ _)
    let e13 : (𝔽₂ n × 𝔽₂ n) ≃ (𝔽₂ n × 𝔽₂ n) :=
      { toFun := fun p => (p.1, p.1 + p.2)
        invFun := fun q => (q.1, q.1 + q.2)
        left_inv := fun ⟨x, y⟩ => Prod.ext rfl (f2_add_cancel_left x y)
        right_inv := fun ⟨x, z⟩ => Prod.ext rfl (f2_add_cancel_left x z) }
    have hsum_eq :
        ∑ p : 𝔽₂ n × 𝔽₂ n, (f p - condExp π₁ π₂ π₃ f p) * ψ' (jointMap π₁' π₂' π₃' p) =
          ∑ q : 𝔽₂ n × 𝔽₂ n, view13 g q * ψ (ρ₁ q.1) (ρ₃ q.2) := by
      rw [← Equiv.sum_comp e13.symm]
      refine Finset.sum_congr rfl fun q _ => ?_
      change g (q.1, q.1 + q.2) *
          ψ (projSnd hQpos (π₁' q.1)) (projSnd hQpos (π₃' (q.1 + (q.1 + q.2)))) =
        g (q.1, q.1 + q.2) * ψ (ρ₁ q.1) (ρ₃ q.2)
      rw [f2_add_cancel_left, projSnd_refineMap, projSnd_refineMap]
    rw [hsum_eq] at hinc
    have hsq : ((3 / 4) * ε ^ 4) ^ 2 ≤
        ((∑ q : 𝔽₂ n × 𝔽₂ n, view13 g q * ψ (ρ₁ q.1) (ρ₃ q.2)) /
          (Fintype.card (𝔽₂ n) : ℝ) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hcorr 2
    linarith

/- ## Section B5: Outer regularity loop -/

noncomputable def etaOf (ε : ℝ) (M : ℕ) : ℝ :=
  ε ^ 2 / (100 * (max 1 M : ℝ) ^ 12)

lemma etaOf_pos {ε : ℝ} (hε : 0 < ε) (M : ℕ) : 0 < etaOf ε M := by
  unfold etaOf
  have hM : (0 : ℝ) < (max 1 M : ℝ) := by
    have : 1 ≤ max 1 M := le_max_left _ _
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one this
  positivity

noncomputable def stepK (ε : ℝ) (M : ℕ) : ℕ :=
  innerIdxBound (3 * M) (etaOf ε M)

noncomputable def stepM (ε : ℝ) (M : ℕ) : ℕ :=
  let K := stepK ε M
  let R := Nat.ceil (8 / ε ^ 4) + 1
  M * (K * (2 * R + 1) ^ K)

noncomputable def outerBoundK (ε : ℝ) : ℕ → ℕ → ℕ
  | 0, M => stepK ε M
  | rem + 1, M => max (stepK ε M) (outerBoundK ε rem (stepM ε M))

lemma etaOf_anti {ε : ℝ} {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) :
    etaOf ε M₂ ≤ etaOf ε M₁ := by
  unfold etaOf
  have h1 : (1 : ℝ) ≤ (max 1 M₁ : ℝ) := by exact_mod_cast le_max_left 1 M₁
  have h12 : (max 1 M₁ : ℝ) ≤ (max 1 M₂ : ℝ) := by exact_mod_cast max_le_max_left 1 h
  refine div_le_div_of_nonneg_left (sq_nonneg ε) (by positivity) ?_
  have hpow : (max 1 M₁ : ℝ) ^ 12 ≤ (max 1 M₂ : ℝ) ^ 12 :=
    pow_le_pow_left₀ (by linarith) h12 12
  linarith

lemma stepK_mono {ε : ℝ} (hε : 0 < ε) {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) :
    stepK ε M₁ ≤ stepK ε M₂ := by
  unfold stepK innerIdxBound
  have hη : etaOf ε M₂ ≤ etaOf ε M₁ := etaOf_anti h
  have hη2_pos : 0 < (etaOf ε M₂) ^ 2 := sq_pos_of_pos (etaOf_pos hε M₂)
  have hdiv : (3 * M₁ : ℝ) / (etaOf ε M₁) ^ 2 ≤ (3 * M₂ : ℝ) / (etaOf ε M₂) ^ 2 := by
    have hM12 : (3 * M₁ : ℝ) ≤ (3 * M₂ : ℝ) := by exact_mod_cast Nat.mul_le_mul_left 3 h
    have hsq : (etaOf ε M₂) ^ 2 ≤ (etaOf ε M₁) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt (etaOf_pos hε M₂)) hη 2
    exact div_le_div₀ (by positivity) hM12 hη2_pos hsq
  have hceil : Nat.ceil ((3 * M₁ : ℕ) / (etaOf ε M₁) ^ 2) ≤
      Nat.ceil ((3 * M₂ : ℕ) / (etaOf ε M₂) ^ 2) := by
    apply Nat.ceil_mono
    simpa [Nat.cast_mul] using hdiv
  have hsteps : ∀ a b : ℕ, a ≤ b → iterIdx a 1 ≤ iterIdx b 1 := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step m _ ih =>
      dsimp only [iterIdx]
      have h1 : 1 ≤ 2 ^ iterIdx m 1 := Nat.one_le_pow _ 2 (by norm_num)
      exact ih.trans (Nat.le_mul_of_pos_right _ h1)
  exact hsteps _ _ (Nat.add_le_add_right hceil 1)

lemma stepM_mono {ε : ℝ} (hε : 0 < ε) {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) :
    stepM ε M₁ ≤ stepM ε M₂ := by
  unfold stepM
  dsimp only
  have hK : stepK ε M₁ ≤ stepK ε M₂ := stepK_mono hε h
  have hpow : (2 * (Nat.ceil (8 / ε ^ 4) + 1) + 1) ^ stepK ε M₁ ≤
      (2 * (Nat.ceil (8 / ε ^ 4) + 1) + 1) ^ stepK ε M₂ :=
    Nat.pow_le_pow_right (by omega) hK
  exact Nat.mul_le_mul h (Nat.mul_le_mul hK hpow)

lemma outerBoundK_mono {ε : ℝ} (hε : 0 < ε) (rem : ℕ) {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) :
    outerBoundK ε rem M₁ ≤ outerBoundK ε rem M₂ := by
  induction rem generalizing M₁ M₂ with
  | zero => exact stepK_mono hε h
  | succ rem ih =>
    dsimp only [outerBoundK]
    exact max_le_max (stepK_mono hε h) (ih (stepM_mono hε h))

def partIndicator {M : ℕ} (φ : 𝔽₂ n → Fin M) (i : Fin M) (x : 𝔽₂ n) : ℝ :=
  if φ x = i then 1 else 0

lemma outer_regularity_loop (f : 𝔽₂ n × 𝔽₂ n → ℝ) (hf : ∀ p, 0 ≤ f p ∧ f p ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ (rem Mbound M : ℕ) (π₁ π₂ π₃ : 𝔽₂ n → Fin M),
      1 ≤ M → M ≤ Mbound →
      1 - partEnergy π₁ π₂ π₃ f < (rem : ℝ) * (ε ^ 8 / 2) →
      ∃ (M' : ℕ) (π₁' π₂' π₃' : 𝔽₂ n → Fin M') (W : AddSubgroup (𝔽₂ n)),
        1 ≤ M' ∧
        Fintype.card (𝔽₂ n ⧸ W) ≤ outerBoundK ε rem Mbound ∧
        box4 W (view12 (fun p => f p - condExp π₁' π₂' π₃' f p)) < ε ^ 4 ∧
        box4 W (view23 (fun p => f p - condExp π₁' π₂' π₃' f p)) < ε ^ 4 ∧
        box4 W (view13 (fun p => f p - condExp π₁' π₂' π₃' f p)) < ε ^ 4 ∧
        (∀ i : Fin M',
          (∑ x : 𝔽₂ n, maxFourSq W (partIndicator π₁' i) x) / (Fintype.card (𝔽₂ n) : ℝ) <
            (etaOf ε M') ^ 2) ∧
        (∀ j : Fin M',
          (∑ x : 𝔽₂ n, maxFourSq W (partIndicator π₂' j) x) / (Fintype.card (𝔽₂ n) : ℝ) <
            (etaOf ε M') ^ 2) ∧
        (∀ k : Fin M',
          (∑ x : 𝔽₂ n, maxFourSq W (partIndicator π₃' k) x) / (Fintype.card (𝔽₂ n) : ℝ) <
            (etaOf ε M') ^ 2) := by
  intro rem
  induction rem with
  | zero =>
    intro Mbound M π₁ π₂ π₃ _ _ hlt
    have hle := partEnergy_le_one π₁ π₂ π₃ f hf
    simp only [Nat.cast_zero, zero_mul] at hlt
    linarith
  | succ rem ih =>
    intro Mbound M π₁ π₂ π₃ hM1 hMle hlt
    -- Build the family of 3 * M indicator functions
    let e3M : Fin (3 * M) ≃ Fin 3 × Fin M :=
      Fintype.equivFinOfCardEq (by simp [Fintype.card_prod]) |>.symm
    let hs : Fin (3 * M) → 𝔽₂ n → ℝ := fun ℓ =>
      match (e3M ℓ).1 with
      | 0 => partIndicator π₁ (e3M ℓ).2
      | 1 => partIndicator π₂ (e3M ℓ).2
      | 2 => partIndicator π₃ (e3M ℓ).2
    have hhs_b : ∀ ℓ x, 0 ≤ hs ℓ x ∧ hs ℓ x ≤ 1 := by
      intro ℓ x
      dsimp only [hs]
      generalize (e3M ℓ).1 = c
      fin_cases c <;> simp [partIndicator] <;> split_ifs <;> norm_num
    rcases exists_fourier_regular_subspace hs hhs_b (etaOf_pos hε M) with ⟨W, hWidx, hWfour⟩
    have hfour1 : ∀ i : Fin M,
        (∑ x : 𝔽₂ n, maxFourSq W (partIndicator π₁ i) x) / (Fintype.card (𝔽₂ n) : ℝ) <
          (etaOf ε M) ^ 2 := by
      intro i
      have h := hWfour (e3M.symm (0, i))
      simpa [hs] using h
    have hfour2 : ∀ j : Fin M,
        (∑ x : 𝔽₂ n, maxFourSq W (partIndicator π₂ j) x) / (Fintype.card (𝔽₂ n) : ℝ) <
          (etaOf ε M) ^ 2 := by
      intro j
      have h := hWfour (e3M.symm (1, j))
      simpa [hs] using h
    have hfour3 : ∀ k : Fin M,
        (∑ x : 𝔽₂ n, maxFourSq W (partIndicator π₃ k) x) / (Fintype.card (𝔽₂ n) : ℝ) <
          (etaOf ε M) ^ 2 := by
      intro k
      have h := hWfour (e3M.symm (2, k))
      simpa [hs] using h
    by_cases hbox :
        box4 W (view12 (fun p => f p - condExp π₁ π₂ π₃ f p)) < ε ^ 4 ∧
        box4 W (view23 (fun p => f p - condExp π₁ π₂ π₃ f p)) < ε ^ 4 ∧
        box4 W (view13 (fun p => f p - condExp π₁ π₂ π₃ f p)) < ε ^ 4
    · refine ⟨M, π₁, π₂, π₃, W, hM1, ?_, hbox.1, hbox.2.1, hbox.2.2, hfour1, hfour2, hfour3⟩
      calc
        Fintype.card (𝔽₂ n ⧸ W) ≤ stepK ε M := hWidx
        _ ≤ stepK ε Mbound := stepK_mono hε hMle
        _ ≤ outerBoundK ε (rem + 1) Mbound := le_max_left _ _
    · have hbig :
          ε ^ 4 ≤ box4 W (view12 (fun p => f p - condExp π₁ π₂ π₃ f p)) ∨
          ε ^ 4 ≤ box4 W (view23 (fun p => f p - condExp π₁ π₂ π₃ f p)) ∨
          ε ^ 4 ≤ box4 W (view13 (fun p => f p - condExp π₁ π₂ π₃ f p)) := by
        push Not at hbox
        by_cases h1 : box4 W (view12 (fun p => f p - condExp π₁ π₂ π₃ f p)) < ε ^ 4
        · by_cases h2 : box4 W (view23 (fun p => f p - condExp π₁ π₂ π₃ f p)) < ε ^ 4
          · exact Or.inr (Or.inr (hbox h1 h2))
          · exact Or.inr (Or.inl (not_lt.mp h2))
        · exact Or.inl (not_lt.mp h1)
      let K := Fintype.card (𝔽₂ n ⧸ W)
      let R := Nat.ceil (8 / ε ^ 4) + 1
      let Q := K * (2 * R + 1) ^ K
      rcases outer_increment_of_box4 W π₁ π₂ π₃ f hf hε hbig with ⟨π₁', π₂', π₃', henergy'⟩
      change partEnergy π₁ π₂ π₃ f + ε ^ 8 / 2 ≤ partEnergy π₁' π₂' π₃' f at henergy'
      have hQpos : 1 ≤ Q := by
        have hK : 1 ≤ K := Fintype.card_pos
        have hR : 1 ≤ 2 * R + 1 := Nat.succ_le_succ (Nat.zero_le _)
        exact Nat.mul_le_mul hK (Nat.one_le_pow _ _ hR)
      have hMQ_ge1 : 1 ≤ M * Q := Nat.mul_le_mul hM1 hQpos
      have hMQ_le : M * Q ≤ stepM ε Mbound := by
        have hK_le : K ≤ stepK ε Mbound := hWidx.trans (stepK_mono hε hMle)
        have hQ_le : Q ≤ stepK ε Mbound * (2 * R + 1) ^ stepK ε Mbound :=
          Nat.mul_le_mul hK_le (Nat.pow_le_pow_right (by omega) hK_le)
        exact Nat.mul_le_mul hMle hQ_le
      have hlt' : 1 - partEnergy π₁' π₂' π₃' f < (rem : ℝ) * (ε ^ 8 / 2) := by
        push_cast at hlt
        linarith
      rcases ih (stepM ε Mbound) (M * Q) π₁' π₂' π₃' hMQ_ge1 hMQ_le hlt' with
        ⟨M', π₁'', π₂'', π₃'', W', hM'1, hW'idx, hb1, hb2, hb3, hf1, hf2, hf3⟩
      refine ⟨M', π₁'', π₂'', π₃'', W', hM'1, ?_, hb1, hb2, hb3, hf1, hf2, hf3⟩
      exact hW'idx.trans (le_max_right _ _)

noncomputable def finalIdxBound (ε : ℝ) : ℕ :=
  outerBoundK ε (Nat.ceil (2 / ε ^ 8) + 1) 1

lemma exists_regular_decomposition (f : 𝔽₂ n × 𝔽₂ n → ℝ) (hf : ∀ p, 0 ≤ f p ∧ f p ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (π₁ π₂ π₃ : 𝔽₂ n → Fin M) (W : AddSubgroup (𝔽₂ n)),
      1 ≤ M ∧
      Fintype.card (𝔽₂ n ⧸ W) ≤ finalIdxBound ε ∧
      box4 W (view12 (fun p => f p - condExp π₁ π₂ π₃ f p)) < ε ^ 4 ∧
      box4 W (view23 (fun p => f p - condExp π₁ π₂ π₃ f p)) < ε ^ 4 ∧
      box4 W (view13 (fun p => f p - condExp π₁ π₂ π₃ f p)) < ε ^ 4 ∧
      (∀ i : Fin M,
        (∑ x : 𝔽₂ n, maxFourSq W (partIndicator π₁ i) x) / (Fintype.card (𝔽₂ n) : ℝ) <
          (etaOf ε M) ^ 2) ∧
      (∀ j : Fin M,
        (∑ x : 𝔽₂ n, maxFourSq W (partIndicator π₂ j) x) / (Fintype.card (𝔽₂ n) : ℝ) <
          (etaOf ε M) ^ 2) ∧
      (∀ k : Fin M,
        (∑ x : 𝔽₂ n, maxFourSq W (partIndicator π₃ k) x) / (Fintype.card (𝔽₂ n) : ℝ) <
          (etaOf ε M) ^ 2) := by
  let π₀ : 𝔽₂ n → Fin 1 := fun _ => 0
  have hlt : 1 - partEnergy π₀ π₀ π₀ f <
      ((Nat.ceil (2 / ε ^ 8) + 1 : ℕ) : ℝ) * (ε ^ 8 / 2) := by
    have hnn := partEnergy_nonneg π₀ π₀ π₀ f
    have hceil : 2 / ε ^ 8 ≤ (Nat.ceil (2 / ε ^ 8) : ℝ) := Nat.le_ceil _
    have hε8 : 0 < ε ^ 8 := by positivity
    have h1 : 1 ≤ (Nat.ceil (2 / ε ^ 8) : ℝ) * (ε ^ 8 / 2) := by
      have := (div_le_iff₀ hε8).mp hceil
      linarith
    push_cast
    linarith
  exact outer_regularity_loop f hf hε _ 1 1 π₀ π₀ π₀ le_rfl le_rfl hlt

/- ## Section B6: Triforce lower bound, `U²(W)` 6-function bound, and `ValidExponent 4` -/

lemma triforce_lower_bound {M : ℕ} (μ₁ μ₂ μ₃ : Fin M → ℝ)
    (hμ₁_nn : ∀ i, 0 ≤ μ₁ i) (hμ₂_nn : ∀ j, 0 ≤ μ₂ j) (hμ₃_nn : ∀ k, 0 ≤ μ₃ k)
    (hμ₁_sum : ∑ i : Fin M, μ₁ i = 1) (hμ₂_sum : ∑ j : Fin M, μ₂ j = 1)
    (hμ₃_sum : ∑ k : Fin M, μ₃ k = 1)
    (c : Fin M → Fin M → Fin M → ℝ) (hc : ∀ i j k, 0 ≤ c i j k ∧ c i j k ≤ 1) :
    let α := ∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M, μ₁ i * μ₂ j * μ₃ k * c i j k
    α ^ 4 / 256 ≤
      ∑ i₁ : Fin M, ∑ i₂ : Fin M, ∑ j₁ : Fin M, ∑ j₂ : Fin M, ∑ k₁ : Fin M, ∑ k₂ : Fin M,
        μ₁ i₁ * μ₁ i₂ * μ₂ j₁ * μ₂ j₂ * μ₃ k₁ * μ₃ k₂ *
        c i₁ j₁ k₁ * c i₂ j₁ k₂ * c i₁ j₂ k₂ := by
  intro α
  let f₁₂ : Fin M → Fin M → ℝ := fun i j => ∑ k : Fin M, μ₃ k * c i j k
  let f₂₃ : Fin M → Fin M → ℝ := fun j k => ∑ i : Fin M, μ₁ i * c i j k
  let f₁₃ : Fin M → Fin M → ℝ := fun i k => ∑ j : Fin M, μ₂ j * c i j k
  have hf₁₂_nn : ∀ i j, 0 ≤ f₁₂ i j := fun i j =>
    Finset.sum_nonneg fun k _ => mul_nonneg (hμ₃_nn k) (hc i j k).1
  have hf₂₃_nn : ∀ j k, 0 ≤ f₂₃ j k := fun j k =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hμ₁_nn i) (hc i j k).1
  have hf₁₃_nn : ∀ i k, 0 ≤ f₁₃ i k := fun i k =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hμ₂_nn j) (hc i j k).1
  -- Rewrite the 6-fold sum as ∑ i₁ j₁ k₂, μ₁ i₁ * μ₂ j₁ * μ₃ k₂ * f₁₂ i₁ j₁ * f₂₃ j₁ k₂ * f₁₃ i₁ k₂
  have hrhs_eq :
      (∑ i₁ : Fin M, ∑ i₂ : Fin M, ∑ j₁ : Fin M, ∑ j₂ : Fin M, ∑ k₁ : Fin M, ∑ k₂ : Fin M,
        μ₁ i₁ * μ₁ i₂ * μ₂ j₁ * μ₂ j₂ * μ₃ k₁ * μ₃ k₂ *
        c i₁ j₁ k₁ * c i₂ j₁ k₂ * c i₁ j₂ k₂) =
      ∑ i₁ : Fin M, ∑ j₁ : Fin M, ∑ k₂ : Fin M,
        μ₁ i₁ * μ₂ j₁ * μ₃ k₂ * (f₁₂ i₁ j₁ * f₂₃ j₁ k₂ * f₁₃ i₁ k₂) := by
    have hfactor : ∀ i₁ j₁ k₂ : Fin M,
        μ₁ i₁ * μ₂ j₁ * μ₃ k₂ * (f₁₂ i₁ j₁ * f₂₃ j₁ k₂ * f₁₃ i₁ k₂) =
          ∑ i₂ : Fin M, ∑ j₂ : Fin M, ∑ k₁ : Fin M,
            μ₁ i₁ * μ₁ i₂ * μ₂ j₁ * μ₂ j₂ * μ₃ k₁ * μ₃ k₂ *
            c i₁ j₁ k₁ * c i₂ j₁ k₂ * c i₁ j₂ k₂ := by
      intro i₁ j₁ k₂
      dsimp only [f₁₂, f₂₃, f₁₃]
      symm
      calc
        ∑ i₂, ∑ j₂, ∑ k₁,
            μ₁ i₁ * μ₁ i₂ * μ₂ j₁ * μ₂ j₂ * μ₃ k₁ * μ₃ k₂ *
            c i₁ j₁ k₁ * c i₂ j₁ k₂ * c i₁ j₂ k₂
          = ∑ i₂, ∑ j₂,
              (μ₁ i₁ * μ₁ i₂ * μ₂ j₁ * μ₂ j₂ * μ₃ k₂ * c i₂ j₁ k₂ * c i₁ j₂ k₂) *
              (∑ k₁, μ₃ k₁ * c i₁ j₁ k₁) := by
            refine Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun j₂ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k₁ _ => by ring
        _ = ∑ i₂,
              (μ₁ i₁ * μ₁ i₂ * μ₂ j₁ * μ₃ k₂ * c i₂ j₁ k₂ * (∑ k₁, μ₃ k₁ * c i₁ j₁ k₁)) *
              (∑ j₂, μ₂ j₂ * c i₁ j₂ k₂) := by
            refine Finset.sum_congr rfl fun i₂ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j₂ _ => by ring
        _ = μ₁ i₁ * μ₂ j₁ * μ₃ k₂ *
              ((∑ k₁, μ₃ k₁ * c i₁ j₁ k₁) * (∑ i₂, μ₁ i₂ * c i₂ j₁ k₂) *
               (∑ j₂, μ₂ j₂ * c i₁ j₂ k₂)) := by
            rw [← Finset.sum_mul]
            have h1 :
                ∑ i₂ : Fin M,
                  μ₁ i₁ * μ₁ i₂ * μ₂ j₁ * μ₃ k₂ * c i₂ j₁ k₂ * (∑ k₁, μ₃ k₁ * c i₁ j₁ k₁) =
                μ₁ i₁ * μ₂ j₁ * μ₃ k₂ * (∑ k₁, μ₃ k₁ * c i₁ j₁ k₁) *
                  (∑ i₂ : Fin M, μ₁ i₂ * c i₂ j₁ k₂) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i₂ _ => by ring
            rw [h1]
            ring
    simp_rw [hfactor]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    calc
      ∑ i₂, ∑ j₁, ∑ j₂, ∑ k₁, ∑ k₂, _
        = ∑ j₁, ∑ i₂, ∑ j₂, ∑ k₁, ∑ k₂, _ := Finset.sum_comm
      _ = ∑ j₁, ∑ i₂, ∑ j₂, ∑ k₂, ∑ k₁, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ j₁, ∑ i₂, ∑ k₂, ∑ j₂, ∑ k₁, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ j₁, ∑ k₂, ∑ i₂, ∑ j₂, ∑ k₁, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hrhs_eq]
  -- 5-line deletion proof with threshold θ = α / 4
  have hα_nn : 0 ≤ α := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (mul_nonneg (hμ₁_nn i) (hμ₂_nn j)) (hμ₃_nn k)) (hc i j k).1
  set θ : ℝ := α / 4
  have hθ_nn : 0 ≤ θ := by positivity
  let good : Fin M → Fin M → Fin M → Prop :=
    fun i j k => θ ≤ f₁₂ i j ∧ θ ≤ f₂₃ j k ∧ θ ≤ f₁₃ i k
  have hpt : ∀ i j k : Fin M,
      c i j k ≤
        (if good i j k then (1 : ℝ) else 0) +
        (if f₁₂ i j < θ then c i j k else 0) +
        (if f₂₃ j k < θ then c i j k else 0) +
        (if f₁₃ i k < θ then c i j k else 0) := by
    intro i j k
    have hc0 := (hc i j k).1
    have hc1 := (hc i j k).2
    by_cases h1 : f₁₂ i j < θ
    · rw [if_pos h1]; split_ifs <;> linarith
    · by_cases h2 : f₂₃ j k < θ
      · rw [if_pos h2]; split_ifs <;> linarith
      · by_cases h3 : f₁₃ i k < θ
        · rw [if_pos h3]; split_ifs <;> linarith
        · have hg : good i j k := ⟨not_lt.mp h1, not_lt.mp h2, not_lt.mp h3⟩
          rw [if_pos hg, if_neg h1, if_neg h2, if_neg h3]
          linarith
  have hbad1 :
      ∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M,
        μ₁ i * μ₂ j * μ₃ k * (if f₁₂ i j < θ then c i j k else 0) ≤ θ := by
    have hrew : ∀ i j : Fin M,
        (∑ k : Fin M, μ₁ i * μ₂ j * μ₃ k * (if f₁₂ i j < θ then c i j k else 0)) ≤
          μ₁ i * μ₂ j * θ := by
      intro i j
      by_cases h : f₁₂ i j < θ
      · simp only [h, ↓reduceIte]
        have hfac : ∑ k : Fin M, μ₁ i * μ₂ j * μ₃ k * c i j k = μ₁ i * μ₂ j * f₁₂ i j := by
          dsimp only [f₁₂]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hfac]
        exact mul_le_mul_of_nonneg_left (le_of_lt h) (mul_nonneg (hμ₁_nn i) (hμ₂_nn j))
      · simp only [h, ↓reduceIte, mul_zero, Finset.sum_const_zero]
        exact mul_nonneg (mul_nonneg (hμ₁_nn i) (hμ₂_nn j)) hθ_nn
    calc
      ∑ i, ∑ j, ∑ k, μ₁ i * μ₂ j * μ₃ k * (if f₁₂ i j < θ then c i j k else 0)
        ≤ ∑ i, ∑ j, μ₁ i * μ₂ j * θ :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hrew i j
      _ = (∑ i, μ₁ i) * (∑ j, μ₂ j) * θ := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = θ := by rw [hμ₁_sum, hμ₂_sum, one_mul, one_mul]
  have hbad2 :
      ∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M,
        μ₁ i * μ₂ j * μ₃ k * (if f₂₃ j k < θ then c i j k else 0) ≤ θ := by
    have hsw :
        (∑ i, ∑ j, ∑ k, μ₁ i * μ₂ j * μ₃ k * (if f₂₃ j k < θ then c i j k else 0)) =
        ∑ j, ∑ k, ∑ i, μ₁ i * μ₂ j * μ₃ k * (if f₂₃ j k < θ then c i j k else 0) := by
      calc
        ∑ i, ∑ j, ∑ k, _ = ∑ j, ∑ i, ∑ k, _ := Finset.sum_comm
        _ = ∑ j, ∑ k, ∑ i, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hsw]
    have hrew : ∀ j k : Fin M,
        (∑ i : Fin M, μ₁ i * μ₂ j * μ₃ k * (if f₂₃ j k < θ then c i j k else 0)) ≤
          μ₂ j * μ₃ k * θ := by
      intro j k
      by_cases h : f₂₃ j k < θ
      · simp only [h, ↓reduceIte]
        have hfac : ∑ i : Fin M, μ₁ i * μ₂ j * μ₃ k * c i j k = μ₂ j * μ₃ k * f₂₃ j k := by
          dsimp only [f₂₃]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hfac]
        exact mul_le_mul_of_nonneg_left (le_of_lt h) (mul_nonneg (hμ₂_nn j) (hμ₃_nn k))
      · simp only [h, ↓reduceIte, mul_zero, Finset.sum_const_zero]
        exact mul_nonneg (mul_nonneg (hμ₂_nn j) (hμ₃_nn k)) hθ_nn
    calc
      ∑ j, ∑ k, ∑ i, μ₁ i * μ₂ j * μ₃ k * (if f₂₃ j k < θ then c i j k else 0)
        ≤ ∑ j, ∑ k, μ₂ j * μ₃ k * θ :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hrew j k
      _ = (∑ j, μ₂ j) * (∑ k, μ₃ k) * θ := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = θ := by rw [hμ₂_sum, hμ₃_sum, one_mul, one_mul]
  have hbad3 :
      ∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M,
        μ₁ i * μ₂ j * μ₃ k * (if f₁₃ i k < θ then c i j k else 0) ≤ θ := by
    have hsw :
        (∑ i, ∑ j, ∑ k, μ₁ i * μ₂ j * μ₃ k * (if f₁₃ i k < θ then c i j k else 0)) =
        ∑ i, ∑ k, ∑ j, μ₁ i * μ₂ j * μ₃ k * (if f₁₃ i k < θ then c i j k else 0) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hsw]
    have hrew : ∀ i k : Fin M,
        (∑ j : Fin M, μ₁ i * μ₂ j * μ₃ k * (if f₁₃ i k < θ then c i j k else 0)) ≤
          μ₁ i * μ₃ k * θ := by
      intro i k
      by_cases h : f₁₃ i k < θ
      · simp only [h, ↓reduceIte]
        have hfac : ∑ j : Fin M, μ₁ i * μ₂ j * μ₃ k * c i j k = μ₁ i * μ₃ k * f₁₃ i k := by
          dsimp only [f₁₃]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hfac]
        exact mul_le_mul_of_nonneg_left (le_of_lt h) (mul_nonneg (hμ₁_nn i) (hμ₃_nn k))
      · simp only [h, ↓reduceIte, mul_zero, Finset.sum_const_zero]
        exact mul_nonneg (mul_nonneg (hμ₁_nn i) (hμ₃_nn k)) hθ_nn
    calc
      ∑ i, ∑ k, ∑ j, μ₁ i * μ₂ j * μ₃ k * (if f₁₃ i k < θ then c i j k else 0)
        ≤ ∑ i, ∑ k, μ₁ i * μ₃ k * θ :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hrew i k
      _ = (∑ i, μ₁ i) * (∑ k, μ₃ k) * θ := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      _ = θ := by rw [hμ₁_sum, hμ₃_sum, one_mul, one_mul]
  have hgood_meas :
      θ ≤ ∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M,
        μ₁ i * μ₂ j * μ₃ k * (if good i j k then (1 : ℝ) else 0) := by
    have hsum_le :
        α ≤
          (∑ i, ∑ j, ∑ k, μ₁ i * μ₂ j * μ₃ k * (if good i j k then (1 : ℝ) else 0)) +
          (∑ i, ∑ j, ∑ k, μ₁ i * μ₂ j * μ₃ k * (if f₁₂ i j < θ then c i j k else 0)) +
          (∑ i, ∑ j, ∑ k, μ₁ i * μ₂ j * μ₃ k * (if f₂₃ j k < θ then c i j k else 0)) +
          (∑ i, ∑ j, ∑ k, μ₁ i * μ₂ j * μ₃ k * (if f₁₃ i k < θ then c i j k else 0)) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
      have hw : 0 ≤ μ₁ i * μ₂ j * μ₃ k :=
        mul_nonneg (mul_nonneg (hμ₁_nn i) (hμ₂_nn j)) (hμ₃_nn k)
      have hm := mul_le_mul_of_nonneg_left (hpt i j k) hw
      linarith
    dsimp only [θ] at hbad1 hbad2 hbad3 ⊢
    linarith
  calc
    α ^ 4 / 256 = θ * θ ^ 3 := by dsimp only [θ]; ring
    _ ≤ (∑ i, ∑ j, ∑ k, μ₁ i * μ₂ j * μ₃ k * (if good i j k then (1 : ℝ) else 0)) * θ ^ 3 :=
        mul_le_mul_of_nonneg_right hgood_meas (by positivity)
    _ = ∑ i, ∑ j, ∑ k, μ₁ i * μ₂ j * μ₃ k * ((if good i j k then (1 : ℝ) else 0) * θ ^ 3) := by
        simp_rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => by ring
    _ ≤ ∑ i, ∑ j, ∑ k, μ₁ i * μ₂ j * μ₃ k * (f₁₂ i j * f₂₃ j k * f₁₃ i k) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          Finset.sum_le_sum fun k _ => ?_
        have hw : 0 ≤ μ₁ i * μ₂ j * μ₃ k :=
          mul_nonneg (mul_nonneg (hμ₁_nn i) (hμ₂_nn j)) (hμ₃_nn k)
        refine mul_le_mul_of_nonneg_left ?_ hw
        by_cases hg : good i j k
        · rw [if_pos hg, one_mul]
          obtain ⟨h1, h2, h3⟩ := hg
          have h12 : θ * θ ≤ f₁₂ i j * f₂₃ j k := mul_le_mul h1 h2 hθ_nn (hf₁₂_nn i j)
          have h123 : θ * θ * θ ≤ f₁₂ i j * f₂₃ j k * f₁₃ i k :=
            mul_le_mul h12 h3 hθ_nn (mul_nonneg (hf₁₂_nn i j) (hf₂₃_nn j k))
          linarith [show θ ^ 3 = θ * θ * θ by ring]
        · rw [if_neg hg, zero_mul]
          exact mul_nonneg (mul_nonneg (hf₁₂_nn i j) (hf₂₃_nn j k)) (hf₁₃_nn i k)

lemma u2_six_step (W : AddSubgroup (𝔽₂ n)) (g : 𝔽₂ n → ℝ) (x : 𝔽₂ n)
    (F G : W × W → ℝ) (hF : ∀ p, |F p| ≤ 1) (hG : ∀ p, |G p| ≤ 1) :
    ((∑ p : W, ∑ q : W, ∑ r : W, g (x + (p.1 + q.1)) * F (p, r) * G (q, r)) /
        (Fintype.card W : ℝ) ^ 3) ^ 4 ≤
      (∑ p₁ : W, ∑ p₂ : W, ∑ q₁ : W, ∑ q₂ : W,
          g (x + (p₁.1 + q₁.1)) * g (x + (p₁.1 + q₂.1)) *
          g (x + (p₂.1 + q₁.1)) * g (x + (p₂.1 + q₂.1))) / (Fintype.card W : ℝ) ^ 4 := by
  have hWpos : (0 : ℝ) < (Fintype.card W : ℝ) := card_W_pos W
  have hWne : (Fintype.card W : ℝ) ≠ 0 := ne_of_gt hWpos
  let f₁ : W × W → ℝ := fun pr =>
    (∑ q : W, g (x + (pr.1.1 + q.1)) * G (q, pr.2)) / (Fintype.card W : ℝ)
  have hrew1 :
      (∑ p : W, ∑ q : W, ∑ r : W, g (x + (p.1 + q.1)) * F (p, r) * G (q, r)) /
          (Fintype.card W : ℝ) ^ 3 =
        (∑ pr : W × W, f₁ pr * F pr) / (Fintype.card (W × W) : ℝ) := by
    rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← sq]
    dsimp only [f₁]
    simp_rw [div_mul_eq_mul_div, Finset.sum_mul, ← Finset.sum_div, div_div]
    have hpow : (Fintype.card W : ℝ) * (Fintype.card W : ℝ) ^ 2 = (Fintype.card W : ℝ) ^ 3 := by
      ring
    rw [hpow]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ => by ring
  have hcs1 :
      ((∑ p : W, ∑ q : W, ∑ r : W, g (x + (p.1 + q.1)) * F (p, r) * G (q, r)) /
          (Fintype.card W : ℝ) ^ 3) ^ 2 ≤
        (∑ pr : W × W, (f₁ pr) ^ 2) / (Fintype.card (W × W) : ℝ) := by
    rw [hrew1]
    exact sum_sq_avg_le f₁ F hF
  let f₂ : W × W × W → ℝ := fun t =>
    (∑ p : W, g (x + (p.1 + t.1.1)) * g (x + (p.1 + t.2.1.1))) / (Fintype.card W : ℝ)
  let G₂ : W × W × W → ℝ := fun t => G (t.1, t.2.2) * G (t.2.1, t.2.2)
  have hG₂ : ∀ t, |G₂ t| ≤ 1 := by
    intro t
    dsimp only [G₂]
    rw [abs_mul]
    have h1 := hG (t.1, t.2.2)
    have h2 := hG (t.2.1, t.2.2)
    nlinarith [abs_nonneg (G (t.1, t.2.2)), abs_nonneg (G (t.2.1, t.2.2))]
  have hrew2 :
      (∑ pr : W × W, (f₁ pr) ^ 2) / (Fintype.card (W × W) : ℝ) =
        (∑ t : W × W × W, f₂ t * G₂ t) / (Fintype.card (W × W × W) : ℝ) := by
    have hexp : ∀ pr : W × W, (f₁ pr) ^ 2 =
        (∑ q₁ : W, ∑ q₂ : W,
            g (x + (pr.1.1 + q₁.1)) * g (x + (pr.1.1 + q₂.1)) *
            G (q₁, pr.2) * G (q₂, pr.2)) / (Fintype.card W : ℝ) ^ 2 := by
      intro pr
      dsimp only [f₁]
      rw [div_pow, sq, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun q₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q₂ _ => by ring
    simp_rw [Fintype.sum_prod_type, hexp, ← Finset.sum_div, div_div]
    simp only [Fintype.card_prod, Nat.cast_mul]
    dsimp only [f₂, G₂]
    simp_rw [div_mul_eq_mul_div, Finset.sum_mul, ← Finset.sum_div, div_div]
    have hnum :
        (∑ p : W, ∑ r : W, ∑ q₁ : W, ∑ q₂ : W,
            g (x + (p.1 + q₁.1)) * g (x + (p.1 + q₂.1)) * G (q₁, r) * G (q₂, r)) =
        ∑ q₁ : W, ∑ q₂ : W, ∑ r : W, ∑ p : W,
            g (x + (p.1 + q₁.1)) * g (x + (p.1 + q₂.1)) * (G (q₁, r) * G (q₂, r)) := by
      calc
        ∑ p, ∑ r, ∑ q₁, ∑ q₂, _
          = ∑ p, ∑ q₁, ∑ r, ∑ q₂, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ q₁, ∑ p, ∑ r, ∑ q₂, _ := Finset.sum_comm
        _ = ∑ q₁, ∑ p, ∑ q₂, ∑ r, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ q₁, ∑ q₂, ∑ p, ∑ r, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ q₁, ∑ q₂, ∑ r, ∑ p, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hnum]
    congr 1
    ring
  have hsq :
      ((∑ p : W, ∑ q : W, ∑ r : W, g (x + (p.1 + q.1)) * F (p, r) * G (q, r)) /
          (Fintype.card W : ℝ) ^ 3) ^ 4 ≤
        ((∑ t : W × W × W, f₂ t * G₂ t) / (Fintype.card (W × W × W) : ℝ)) ^ 2 := by
    have hpow4 : ∀ y : ℝ, y ^ 4 = (y ^ 2) ^ 2 := fun y => by ring
    rw [hpow4, ← hrew2]
    exact pow_le_pow_left₀ (sq_nonneg _) hcs1 2
  have hcs2 := sum_sq_avg_le f₂ G₂ hG₂
  refine (hsq.trans hcs2).trans_eq ?_
  have hexp2 : ∀ q₁ q₂ r : W, (f₂ (q₁, q₂, r)) ^ 2 =
      (∑ p₁ : W, ∑ p₂ : W,
          g (x + (p₁.1 + q₁.1)) * g (x + (p₁.1 + q₂.1)) *
          g (x + (p₂.1 + q₁.1)) * g (x + (p₂.1 + q₂.1))) / (Fintype.card W : ℝ) ^ 2 := by
    intro q₁ q₂ r
    dsimp only [f₂]
    rw [div_pow, sq, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₂ _ => by ring
  simp_rw [Fintype.sum_prod_type, hexp2, ← Finset.sum_div, div_div]
  simp only [Fintype.card_prod, Nat.cast_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hnum :
      (∑ q₁ : W, ∑ q₂ : W, (Fintype.card W : ℝ) * ∑ p₁ : W, ∑ p₂ : W,
          g (x + (p₁.1 + q₁.1)) * g (x + (p₁.1 + q₂.1)) *
          g (x + (p₂.1 + q₁.1)) * g (x + (p₂.1 + q₂.1))) =
      (Fintype.card W : ℝ) * ∑ p₁ : W, ∑ p₂ : W, ∑ q₁ : W, ∑ q₂ : W,
          g (x + (p₁.1 + q₁.1)) * g (x + (p₁.1 + q₂.1)) *
          g (x + (p₂.1 + q₁.1)) * g (x + (p₂.1 + q₂.1)) := by
    simp_rw [← Finset.mul_sum]
    refine congrArg ((Fintype.card W : ℝ) * ·) ?_
    have hsw1 : ∀ q₁ : W,
        (∑ q₂ : W, ∑ p₁ : W, ∑ p₂ : W,
            g (x + (p₁.1 + q₁.1)) * g (x + (p₁.1 + q₂.1)) *
            g (x + (p₂.1 + q₁.1)) * g (x + (p₂.1 + q₂.1))) =
        ∑ p₁ : W, ∑ q₂ : W, ∑ p₂ : W,
            g (x + (p₁.1 + q₁.1)) * g (x + (p₁.1 + q₂.1)) *
            g (x + (p₂.1 + q₁.1)) * g (x + (p₂.1 + q₂.1)) := fun _ => Finset.sum_comm
    simp_rw [hsw1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    have hsw2 : ∀ q₁ : W,
        (∑ q₂ : W, ∑ p₂ : W,
            g (x + (p₁.1 + q₁.1)) * g (x + (p₁.1 + q₂.1)) *
            g (x + (p₂.1 + q₁.1)) * g (x + (p₂.1 + q₂.1))) =
        ∑ p₂ : W, ∑ q₂ : W,
            g (x + (p₁.1 + q₁.1)) * g (x + (p₁.1 + q₂.1)) *
            g (x + (p₂.1 + q₁.1)) * g (x + (p₂.1 + q₂.1)) := fun _ => Finset.sum_comm
    simp_rw [hsw2]
    exact Finset.sum_comm
  rw [hnum]
  have hden : (Fintype.card W : ℝ) ^ 2 *
      ((Fintype.card W : ℝ) * ((Fintype.card W : ℝ) * (Fintype.card W : ℝ))) =
      (Fintype.card W : ℝ) * (Fintype.card W : ℝ) ^ 4 := by ring
  rw [hden, mul_div_mul_left _ _ hWne]

lemma u2_six_step_abs (W : AddSubgroup (𝔽₂ n)) (h : 𝔽₂ n → ℝ)
    (hb : ∀ y, 0 ≤ h y ∧ h y ≤ 1) (x : 𝔽₂ n)
    (F G : W × W → ℝ) (hF : ∀ p, |F p| ≤ 1) (hG : ∀ p, |G p| ≤ 1) :
    |(∑ p : W, ∑ q : W, ∑ r : W,
        (h (x + (p.1 + q.1)) - subAvg W h x) * F (p, r) * G (q, r)) /
        (Fintype.card W : ℝ) ^ 3| ≤
      Real.sqrt (Real.sqrt (maxFourSq W h x)) := by
  set X := (∑ p : W, ∑ q : W, ∑ r : W,
    (h (x + (p.1 + q.1)) - subAvg W h x) * F (p, r) * G (q, r)) / (Fintype.card W : ℝ) ^ 3
  have h4 : X ^ 4 ≤ maxFourSq W h x :=
    (u2_six_step W (fun y => h y - subAvg W h x) x F G hF hG).trans
      (u2_centered_bound W h hb x)
  have h2 : X ^ 2 ≤ Real.sqrt (maxFourSq W h x) := by
    rw [← Real.sqrt_sq (sq_nonneg X), show (X ^ 2) ^ 2 = X ^ 4 by ring]
    exact Real.sqrt_le_sqrt h4
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt h2

lemma u2_six_err (W : AddSubgroup (𝔽₂ n))
    (a₁ a₂ b₁ b₂ w₁ w₂ : 𝔽₂ n → ℝ)
    (ha₁ : ∀ y, 0 ≤ a₁ y ∧ a₁ y ≤ 1) (ha₂ : ∀ y, 0 ≤ a₂ y ∧ a₂ y ≤ 1)
    (hb₁ : ∀ y, 0 ≤ b₁ y ∧ b₁ y ≤ 1) (hb₂ : ∀ y, 0 ≤ b₂ y ∧ b₂ y ≤ 1)
    (hw₁ : ∀ y, 0 ≤ w₁ y ∧ w₁ y ≤ 1) (hw₂ : ∀ y, 0 ≤ w₂ y ∧ w₂ y ≤ 1)
    (a b : 𝔽₂ n) :
    |(∑ u : W, ∑ v : W, ∑ d : W,
        a₁ (a + u.1) * a₂ (a + (u.1 + d.1)) *
        b₁ (b + v.1) * b₂ (b + (v.1 + d.1)) *
        w₁ ((a + b) + (u.1 + v.1)) * w₂ ((a + b) + (u.1 + v.1 + d.1))) /
        (Fintype.card W : ℝ) ^ 3 -
      subAvg W a₁ a * subAvg W a₂ a * subAvg W b₁ b * subAvg W b₂ b *
        subAvg W w₁ (a + b) * subAvg W w₂ (a + b)| ≤
      Real.sqrt (Real.sqrt (maxFourSq W w₁ (a + b))) +
      Real.sqrt (Real.sqrt (maxFourSq W a₂ a)) +
      Real.sqrt (Real.sqrt (maxFourSq W b₂ b)) := by
  have hWpos : (0 : ℝ) < (Fintype.card W : ℝ) := card_W_pos W
  have hWne : (Fintype.card W : ℝ) ≠ 0 := ne_of_gt hWpos
  have havg_b : ∀ (h : 𝔽₂ n → ℝ) (x : 𝔽₂ n), (∀ y, 0 ≤ h y ∧ h y ≤ 1) → |subAvg W h x| ≤ 1 := by
    intro h x hh
    rw [abs_le]
    have h0 : 0 ≤ subAvg W h x :=
      div_nonneg (Finset.sum_nonneg fun w _ => (hh _).1) (le_of_lt hWpos)
    have h1 : subAvg W h x ≤ 1 := by
      unfold subAvg
      rw [div_le_one hWpos]
      calc
        ∑ w : W, h (x + w.1) ≤ ∑ _w : W, (1 : ℝ) := Finset.sum_le_sum fun w _ => (hh _).2
        _ = (Fintype.card W : ℝ) := by simp
    exact ⟨by linarith, h1⟩
  have habs_01 : ∀ (h : 𝔽₂ n → ℝ) (y : 𝔽₂ n), (∀ z, 0 ≤ h z ∧ h z ≤ 1) → |h y| ≤ 1 := by
    intro h y hh; rw [abs_le]; exact ⟨by linarith [(hh y).1], (hh y).2⟩
  -- Change variables (u, v, d) ↦ (p, q, r) = (u, v, u + v + d)
  have hchg :
      (∑ u : W, ∑ v : W, ∑ d : W,
          a₁ (a + u.1) * a₂ (a + (u.1 + d.1)) *
          b₁ (b + v.1) * b₂ (b + (v.1 + d.1)) *
          w₁ ((a + b) + (u.1 + v.1)) * w₂ ((a + b) + (u.1 + v.1 + d.1))) =
      ∑ p : W, ∑ q : W, ∑ r : W,
          a₁ (a + p.1) * b₁ (b + q.1) * w₂ ((a + b) + r.1) *
          w₁ ((a + b) + (p.1 + q.1)) * a₂ (a + (q.1 + r.1)) * b₂ (b + (p.1 + r.1)) := by
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    let sh : W ≃ W :=
      { toFun := fun r => p + q + r, invFun := fun d => p + q + d,
        left_inv := fun r => Subtype.ext (f2_add_cancel_left (p.1 + q.1) r.1),
        right_inv := fun d => Subtype.ext (f2_add_cancel_left (p.1 + q.1) d.1) }
    rw [← Equiv.sum_comp sh]
    refine Finset.sum_congr rfl fun r _ => ?_
    change a₁ (a + p.1) * a₂ (a + (p.1 + (p + q + r).1)) *
        b₁ (b + q.1) * b₂ (b + (q.1 + (p + q + r).1)) *
        w₁ ((a + b) + (p.1 + q.1)) * w₂ ((a + b) + (p.1 + q.1 + (p + q + r).1)) = _
    simp only [AddSubgroup.coe_add]
    have h1 : p.1 + (p.1 + q.1 + r.1) = q.1 + r.1 := by
      have : p.1 + (p.1 + q.1 + r.1) = (p.1 + p.1) + (q.1 + r.1) := by abel
      rw [this, f2_add_self, zero_add]
    have h2 : q.1 + (p.1 + q.1 + r.1) = p.1 + r.1 := by
      have : q.1 + (p.1 + q.1 + r.1) = (q.1 + q.1) + (p.1 + r.1) := by abel
      rw [this, f2_add_self, zero_add]
    have h3 : p.1 + q.1 + (p.1 + q.1 + r.1) = r.1 := f2_add_cancel_left (p.1 + q.1) r.1
    rw [h1, h2, h3]
    ring
  rw [hchg]
  set aBar1 := subAvg W a₁ a
  set aBar2 := subAvg W a₂ a
  set bBar1 := subAvg W b₁ b
  set bBar2 := subAvg W b₂ b
  set wBar1 := subAvg W w₁ (a + b)
  set wBar2 := subAvg W w₂ (a + b)
  -- Telescope 3 steps: replace w₁, then a₂, then b₂
  let S0 := (∑ p : W, ∑ q : W, ∑ r : W,
    a₁ (a + p.1) * b₁ (b + q.1) * w₂ ((a + b) + r.1) *
    w₁ ((a + b) + (p.1 + q.1)) * a₂ (a + (q.1 + r.1)) * b₂ (b + (p.1 + r.1))) /
    (Fintype.card W : ℝ) ^ 3
  let S1 := (∑ p : W, ∑ q : W, ∑ r : W,
    a₁ (a + p.1) * b₁ (b + q.1) * w₂ ((a + b) + r.1) *
    wBar1 * a₂ (a + (q.1 + r.1)) * b₂ (b + (p.1 + r.1))) / (Fintype.card W : ℝ) ^ 3
  let S2 := (∑ p : W, ∑ q : W, ∑ r : W,
    a₁ (a + p.1) * b₁ (b + q.1) * w₂ ((a + b) + r.1) *
    wBar1 * aBar2 * b₂ (b + (p.1 + r.1))) / (Fintype.card W : ℝ) ^ 3
  let S3 := (∑ p : W, ∑ q : W, ∑ r : W,
    a₁ (a + p.1) * b₁ (b + q.1) * w₂ ((a + b) + r.1) *
    wBar1 * aBar2 * bBar2) / (Fintype.card W : ℝ) ^ 3
  have hS3 : S3 = aBar1 * aBar2 * bBar1 * bBar2 * wBar1 * wBar2 := by
    dsimp only [S3]
    have hfac :
        (∑ p : W, ∑ q : W, ∑ r : W,
            a₁ (a + p.1) * b₁ (b + q.1) * w₂ ((a + b) + r.1) * wBar1 * aBar2 * bBar2) =
          (∑ p : W, a₁ (a + p.1)) * (∑ q : W, b₁ (b + q.1)) *
          (∑ r : W, w₂ ((a + b) + r.1)) * (wBar1 * aBar2 * bBar2) := by
      have hinner : ∀ p q : W,
          (∑ r : W, a₁ (a + p.1) * b₁ (b + q.1) * w₂ ((a + b) + r.1) * wBar1 * aBar2 * bBar2) =
          a₁ (a + p.1) * b₁ (b + q.1) * ((∑ r : W, w₂ ((a + b) + r.1)) * (wBar1 * aBar2 * bBar2)) := by
        intro p q
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
      simp_rw [hinner, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    rw [hfac]
    dsimp only [aBar1, bBar1, wBar2, subAvg]
    field_simp
  have hd1 : |S0 - S1| ≤ Real.sqrt (Real.sqrt (maxFourSq W w₁ (a + b))) := by
    have hrew : S0 - S1 =
        (∑ p : W, ∑ q : W, ∑ r : W,
            (w₁ ((a + b) + (p.1 + q.1)) - wBar1) *
            (a₁ (a + p.1) * w₂ ((a + b) + r.1) * b₂ (b + (p.1 + r.1))) *
            (b₁ (b + q.1) * a₂ (a + (q.1 + r.1)))) / (Fintype.card W : ℝ) ^ 3 := by
      dsimp only [S0, S1]
      rw [← sub_div, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hrew]
    refine u2_six_step_abs W w₁ hw₁ (a + b)
      (fun pr => a₁ (a + pr.1.1) * w₂ ((a + b) + pr.2.1) * b₂ (b + (pr.1.1 + pr.2.1)))
      (fun qr => b₁ (b + qr.1.1) * a₂ (a + (qr.1.1 + qr.2.1))) ?_ ?_
    · intro ⟨p, r⟩
      rw [abs_mul, abs_mul]
      have h1 := habs_01 a₁ (a + p.1) ha₁
      have h2 := habs_01 w₂ ((a + b) + r.1) hw₂
      have h3 := habs_01 b₂ (b + (p.1 + r.1)) hb₂
      have h12 : |a₁ (a + p.1)| * |w₂ ((a + b) + r.1)| ≤ 1 := by
        nlinarith [abs_nonneg (a₁ (a + p.1)), abs_nonneg (w₂ ((a + b) + r.1))]
      nlinarith [abs_nonneg (b₂ (b + (p.1 + r.1))),
        mul_nonneg (abs_nonneg (a₁ (a + p.1))) (abs_nonneg (w₂ ((a + b) + r.1)))]
    · intro ⟨q, r⟩
      rw [abs_mul]
      have h1 := habs_01 b₁ (b + q.1) hb₁
      have h2 := habs_01 a₂ (a + (q.1 + r.1)) ha₂
      nlinarith [abs_nonneg (b₁ (b + q.1)), abs_nonneg (a₂ (a + (q.1 + r.1)))]
  have hd2 : |S1 - S2| ≤ Real.sqrt (Real.sqrt (maxFourSq W a₂ a)) := by
    have hrew : S1 - S2 =
        (∑ q : W, ∑ r : W, ∑ p : W,
            (a₂ (a + (q.1 + r.1)) - aBar2) *
            (b₁ (b + q.1) * wBar1) *
            (w₂ ((a + b) + r.1) * a₁ (a + p.1) * b₂ (b + (p.1 + r.1)))) /
          (Fintype.card W : ℝ) ^ 3 := by
      dsimp only [S1, S2]
      rw [← sub_div, ← Finset.sum_sub_distrib]
      refine congrArg (· / _) ?_
      have hsub :
          (∑ p : W, ((∑ q : W, ∑ r : W,
              a₁ (a + p.1) * b₁ (b + q.1) * w₂ ((a + b) + r.1) *
              wBar1 * a₂ (a + (q.1 + r.1)) * b₂ (b + (p.1 + r.1))) -
            (∑ q : W, ∑ r : W,
              a₁ (a + p.1) * b₁ (b + q.1) * w₂ ((a + b) + r.1) *
              wBar1 * aBar2 * b₂ (b + (p.1 + r.1))))) =
          ∑ p : W, ∑ q : W, ∑ r : W,
            (a₂ (a + (q.1 + r.1)) - aBar2) * (b₁ (b + q.1) * wBar1) *
            (w₂ ((a + b) + r.1) * a₁ (a + p.1) * b₂ (b + (p.1 + r.1))) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [hsub, Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_comm
    rw [hrew]
    refine u2_six_step_abs W a₂ ha₂ a
      (fun qp => b₁ (b + qp.1.1) * wBar1)
      (fun rp => w₂ ((a + b) + rp.1.1) * a₁ (a + rp.2.1) * b₂ (b + (rp.2.1 + rp.1.1))) ?_ ?_
    · intro ⟨q, _⟩
      rw [abs_mul]
      have h1 := habs_01 b₁ (b + q.1) hb₁
      have h2 := havg_b w₁ (a + b) hw₁
      nlinarith [abs_nonneg (b₁ (b + q.1)), abs_nonneg wBar1]
    · intro ⟨r, p⟩
      rw [abs_mul, abs_mul]
      have h1 := habs_01 w₂ ((a + b) + r.1) hw₂
      have h2 := habs_01 a₁ (a + p.1) ha₁
      have h3 := habs_01 b₂ (b + (p.1 + r.1)) hb₂
      have h12 : |w₂ ((a + b) + r.1)| * |a₁ (a + p.1)| ≤ 1 := by
        nlinarith [abs_nonneg (w₂ ((a + b) + r.1)), abs_nonneg (a₁ (a + p.1))]
      nlinarith [abs_nonneg (b₂ (b + (p.1 + r.1))),
        mul_nonneg (abs_nonneg (w₂ ((a + b) + r.1))) (abs_nonneg (a₁ (a + p.1)))]
  have hd3 : |S2 - S3| ≤ Real.sqrt (Real.sqrt (maxFourSq W b₂ b)) := by
    have hrew : S2 - S3 =
        (∑ p : W, ∑ r : W, ∑ q : W,
            (b₂ (b + (p.1 + r.1)) - bBar2) *
            (a₁ (a + p.1) * b₁ (b + q.1)) *
            (w₂ ((a + b) + r.1) * wBar1 * aBar2)) / (Fintype.card W : ℝ) ^ 3 := by
      dsimp only [S2, S3]
      rw [← sub_div, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [hrew]
    refine u2_six_step_abs W b₂ hb₂ b
      (fun pq => a₁ (a + pq.1.1) * b₁ (b + pq.2.1))
      (fun rq => w₂ ((a + b) + rq.1.1) * wBar1 * aBar2) ?_ ?_
    · intro ⟨p, q⟩
      rw [abs_mul]
      have h1 := habs_01 a₁ (a + p.1) ha₁
      have h2 := habs_01 b₁ (b + q.1) hb₁
      nlinarith [abs_nonneg (a₁ (a + p.1)), abs_nonneg (b₁ (b + q.1))]
    · intro ⟨r, _⟩
      rw [abs_mul, abs_mul]
      have h1 := habs_01 w₂ ((a + b) + r.1) hw₂
      have h2 := havg_b w₁ (a + b) hw₁
      have h3 := havg_b a₂ a ha₂
      have h12 : |w₂ ((a + b) + r.1)| * |wBar1| ≤ 1 := by
        nlinarith [abs_nonneg (w₂ ((a + b) + r.1)), abs_nonneg wBar1]
      nlinarith [abs_nonneg aBar2, mul_nonneg (abs_nonneg (w₂ ((a + b) + r.1))) (abs_nonneg wBar1)]
  change |S0 - aBar1 * aBar2 * bBar1 * bBar2 * wBar1 * wBar2| ≤ _
  rw [← hS3]
  calc
    |S0 - S3| = |(S0 - S1) + (S1 - S2) + (S2 - S3)| := by ring_nf
    _ ≤ |(S0 - S1) + (S1 - S2)| + |S2 - S3| := abs_add_le _ _
    _ ≤ |S0 - S1| + |S1 - S2| + |S2 - S3| := by linarith [abs_add_le (S0 - S1) (S1 - S2)]
    _ ≤ _ := by linarith

lemma jensen_pow4 {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    ((∑ a : α, f a) / (Fintype.card α : ℝ)) ^ 4 ≤
      (∑ a : α, (f a) ^ 4) / (Fintype.card α : ℝ) := by
  have h1 : ((∑ a : α, f a) / (Fintype.card α : ℝ)) ^ 2 ≤
      (∑ a : α, (f a) ^ 2) / (Fintype.card α : ℝ) := by
    have := sum_sq_avg_le f (fun _ => (1 : ℝ)) (fun _ => by norm_num)
    simpa using this
  have h2 : ((∑ a : α, (f a) ^ 2) / (Fintype.card α : ℝ)) ^ 2 ≤
      (∑ a : α, ((f a) ^ 2) ^ 2) / (Fintype.card α : ℝ) := by
    have := sum_sq_avg_le (fun a => (f a) ^ 2) (fun _ => (1 : ℝ)) (fun _ => by norm_num)
    simpa using this
  have hsq : ((∑ a : α, f a) / (Fintype.card α : ℝ)) ^ 4 ≤
      ((∑ a : α, (f a) ^ 2) / (Fintype.card α : ℝ)) ^ 2 := by
    have hpow4 : ∀ y : ℝ, y ^ 4 = (y ^ 2) ^ 2 := fun y => by ring
    rw [hpow4]
    exact pow_le_pow_left₀ (sq_nonneg _) h1 2
  refine (hsq.trans h2).trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun a _ => by ring

lemma avg_sqrt_le {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) (hf : ∀ a, 0 ≤ f a)
    {B : ℝ} (hle : (∑ a : α, f a) / (Fintype.card α : ℝ) ≤ B) :
    (∑ a : α, Real.sqrt (f a)) / (Fintype.card α : ℝ) ≤ Real.sqrt B := by
  have hcs : ((∑ a : α, Real.sqrt (f a)) / (Fintype.card α : ℝ)) ^ 2 ≤
      (∑ a : α, (Real.sqrt (f a)) ^ 2) / (Fintype.card α : ℝ) := by
    have := sum_sq_avg_le (fun a => Real.sqrt (f a)) (fun _ => (1 : ℝ)) (fun _ => by norm_num)
    simpa using this
  have hsq_eq : (∑ a : α, (Real.sqrt (f a)) ^ 2) = ∑ a : α, f a :=
    Finset.sum_congr rfl fun a _ => Real.sq_sqrt (hf a)
  rw [hsq_eq] at hcs
  have hnn : 0 ≤ (∑ a : α, Real.sqrt (f a)) / (Fintype.card α : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun a _ => Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  rw [← Real.sqrt_sq hnn]
  exact Real.sqrt_le_sqrt (hcs.trans hle)

lemma subAvg_partIndicator_nonneg (W : AddSubgroup (𝔽₂ n)) {M : ℕ}
    (φ : 𝔽₂ n → Fin M) (x : 𝔽₂ n) (i : Fin M) :
    0 ≤ subAvg W (partIndicator φ i) x :=
  div_nonneg (Finset.sum_nonneg fun _ _ => by unfold partIndicator; split_ifs <;> norm_num)
    (le_of_lt (card_W_pos W))

lemma subAvg_partIndicator_sum (W : AddSubgroup (𝔽₂ n)) {M : ℕ}
    (φ : 𝔽₂ n → Fin M) (x : 𝔽₂ n) :
    ∑ i : Fin M, subAvg W (partIndicator φ i) x = 1 := by
  unfold subAvg
  rw [← Finset.sum_div, Finset.sum_comm]
  have h1 : ∀ w : W, ∑ i : Fin M, partIndicator φ i (x + w.1) = 1 := by
    intro w
    unfold partIndicator
    rw [Finset.sum_eq_single (φ (x + w.1))]
    · simp
    · intro i _ hne; simp [hne.symm]
    · intro h; exact absurd (mem_univ _) h
  simp [h1, ne_of_gt (card_W_pos W)]

lemma condExp_expand {M : ℕ} (π₁ π₂ π₃ : 𝔽₂ n → Fin M) (f : 𝔽₂ n × 𝔽₂ n → ℝ) (x y : 𝔽₂ n) :
    condExp π₁ π₂ π₃ f (x, y) = ∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M,
      cellAvg π₁ π₂ π₃ f (i, j, k) * partIndicator π₁ i x * partIndicator π₂ j y *
        partIndicator π₃ k (x + y) := by
  rw [Finset.sum_eq_single (π₁ x)]
  · rw [Finset.sum_eq_single (π₂ y)]
    · rw [Finset.sum_eq_single (π₃ (x + y))]
      · simp [condExp, jointMap, partIndicator]
      · intro k _ hne; simp [partIndicator, hne.symm]
      · intro h; exact absurd (mem_univ _) h
    · intro j _ hne
      refine Finset.sum_eq_zero fun k _ => by simp [partIndicator, hne.symm]
    · intro h; exact absurd (mem_univ _) h
  · intro i _ hne
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => by
      simp [partIndicator, hne.symm]
  · intro h; exact absurd (mem_univ _) h

noncomputable def alphaBlock (W : AddSubgroup (𝔽₂ n)) {M : ℕ}
    (π₁ π₂ π₃ : 𝔽₂ n → Fin M) (f : 𝔽₂ n × 𝔽₂ n → ℝ) (ab : 𝔽₂ n × 𝔽₂ n) : ℝ :=
  ∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M,
    subAvg W (partIndicator π₁ i) ab.1 *
    subAvg W (partIndicator π₂ j) ab.2 *
    subAvg W (partIndicator π₃ k) (ab.1 + ab.2) *
    cellAvg π₁ π₂ π₃ f (i, j, k)

lemma cornerAvg_box_err (W : AddSubgroup (𝔽₂ n)) {M : ℕ}
    (π₁ π₂ π₃ : 𝔽₂ n → Fin M) (f : 𝔽₂ n × 𝔽₂ n → ℝ)
    (hf : ∀ p, 0 ≤ f p ∧ f p ≤ 1) {ε : ℝ} (hε_pos : 0 < ε)
    (hbox12 : box4 W (view12 (fun p => f p - condExp π₁ π₂ π₃ f p)) < ε ^ 4)
    (hbox23 : box4 W (view23 (fun p => f p - condExp π₁ π₂ π₃ f p)) < ε ^ 4)
    (hbox13 : box4 W (view13 (fun p => f p - condExp π₁ π₂ π₃ f p)) < ε ^ 4) :
    |cornerAvg W f f f -
      cornerAvg W (condExp π₁ π₂ π₃ f) (condExp π₁ π₂ π₃ f) (condExp π₁ π₂ π₃ f)| ≤ 3 * ε := by
  let fStr := condExp π₁ π₂ π₃ f
  let g : 𝔽₂ n × 𝔽₂ n → ℝ := fun p => f p - fStr p
  have hfStr_b : ∀ p, 0 ≤ fStr p ∧ fStr p ≤ 1 := condExp_bounds π₁ π₂ π₃ f hf
  have hf_abs : ∀ p, |f p| ≤ 1 := fun p => abs_le.mpr ⟨by linarith [(hf p).1], (hf p).2⟩
  have hfStr_abs : ∀ p, |fStr p| ≤ 1 := fun p =>
    abs_le.mpr ⟨by linarith [(hfStr_b p).1], (hfStr_b p).2⟩
  have ht1 : |cornerAvg W g f f| ≤ ε := by
    have h4 := (cornerAvg_pow4_le_box4_view12 W g f f hf_abs hf_abs).trans (le_of_lt hbox12)
    have habs4 : |cornerAvg W g f f| ^ 4 ≤ ε ^ 4 := by
      rwa [show |cornerAvg W g f f| ^ 4 = (cornerAvg W g f f) ^ 4 by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
    exact le_of_pow_le_pow_left₀ (by norm_num) (le_of_lt hε_pos) habs4
  have ht2 : |cornerAvg W fStr g f| ≤ ε := by
    have h4 := (cornerAvg_pow4_le_box4_view23 W fStr g f hfStr_abs hf_abs).trans (le_of_lt hbox23)
    have habs4 : |cornerAvg W fStr g f| ^ 4 ≤ ε ^ 4 := by
      rwa [show |cornerAvg W fStr g f| ^ 4 = (cornerAvg W fStr g f) ^ 4 by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
    exact le_of_pow_le_pow_left₀ (by norm_num) (le_of_lt hε_pos) habs4
  have ht3 : |cornerAvg W fStr fStr g| ≤ ε := by
    have h4 := (cornerAvg_pow4_le_box4_view13 W fStr fStr g hfStr_abs hfStr_abs).trans (le_of_lt hbox13)
    have habs4 : |cornerAvg W fStr fStr g| ^ 4 ≤ ε ^ 4 := by
      rwa [show |cornerAvg W fStr fStr g| ^ 4 = (cornerAvg W fStr fStr g) ^ 4 by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
    exact le_of_pow_le_pow_left₀ (by norm_num) (le_of_lt hε_pos) habs4
  have htele :
      cornerAvg W f f f - cornerAvg W fStr fStr fStr =
        cornerAvg W g f f + cornerAvg W fStr g f + cornerAvg W fStr fStr g := by
    unfold cornerAvg
    rw [← add_div, ← add_div, ← sub_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => by dsimp only [g]; ring
  rw [htele]
  calc
    |cornerAvg W g f f + cornerAvg W fStr g f + cornerAvg W fStr fStr g|
      ≤ |cornerAvg W g f f + cornerAvg W fStr g f| + |cornerAvg W fStr fStr g| := abs_add_le _ _
    _ ≤ |cornerAvg W g f f| + |cornerAvg W fStr g f| + |cornerAvg W fStr fStr g| := by
        linarith [abs_add_le (cornerAvg W g f f) (cornerAvg W fStr g f)]
    _ ≤ 3 * ε := by linarith

lemma alphaBlock_avg_ge (W : AddSubgroup (𝔽₂ n)) {M : ℕ}
    (π₁ π₂ π₃ : 𝔽₂ n → Fin M) (f : 𝔽₂ n × 𝔽₂ n → ℝ)
    (hf : ∀ p, 0 ≤ f p ∧ f p ≤ 1) {α η : ℝ} (hη_pos : 0 < η)
    (hdens : α ≤ (∑ p : 𝔽₂ n × 𝔽₂ n, f p) / (Fintype.card (𝔽₂ n) : ℝ) ^ 2)
    (hfour3 : ∀ k : Fin M,
      (∑ x : 𝔽₂ n, maxFourSq W (partIndicator π₃ k) x) / (Fintype.card (𝔽₂ n) : ℝ) < η ^ 2) :
    α - (M : ℝ) ^ 3 * η ≤
      (∑ ab : 𝔽₂ n × 𝔽₂ n, alphaBlock W π₁ π₂ π₃ f ab) / (Fintype.card (𝔽₂ n) : ℝ) ^ 2 := by
  let fStr := condExp π₁ π₂ π₃ f
  let c : Fin M → Fin M → Fin M → ℝ := fun i j k => cellAvg π₁ π₂ π₃ f (i, j, k)
  have hc_b : ∀ i j k, 0 ≤ c i j k ∧ c i j k ≤ 1 := fun i j k => cellAvg_bounds π₁ π₂ π₃ f hf _
  have hfStr_avg :
      (∑ p : 𝔽₂ n × 𝔽₂ n, fStr p) / (Fintype.card (𝔽₂ n) : ℝ) ^ 2 =
        (∑ ab : 𝔽₂ n × 𝔽₂ n,
          (∑ u : W, ∑ v : W, fStr (ab.1 + u.1, ab.2 + v.1)) / (Fintype.card W : ℝ) ^ 2) /
        (Fintype.card (𝔽₂ n) : ℝ) ^ 2 := by
    congr 1
    simp_rw [← Finset.sum_div]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hsh : ∀ u v : W,
        (∑ a : 𝔽₂ n, ∑ b : 𝔽₂ n, fStr (a + u.1, b + v.1)) =
          ∑ a : 𝔽₂ n, ∑ b : 𝔽₂ n, fStr (a, b) := by
      intro u v
      let su : 𝔽₂ n ≃ 𝔽₂ n :=
        { toFun := fun a => a + u.1, invFun := fun a => a + u.1,
          left_inv := fun a => f2_add_cancel_right a u.1,
          right_inv := fun a => f2_add_cancel_right a u.1 }
      let sv : 𝔽₂ n ≃ 𝔽₂ n :=
        { toFun := fun b => b + v.1, invFun := fun b => b + v.1,
          left_inv := fun b => f2_add_cancel_right b v.1,
          right_inv := fun b => f2_add_cancel_right b v.1 }
      rw [← Equiv.sum_comp su]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Equiv.sum_comp sv]
      refine Finset.sum_congr rfl fun b _ => ?_
      change fStr (a + u.1 + u.1, b + v.1 + v.1) = fStr (a, b)
      rw [f2_add_cancel_right, f2_add_cancel_right]
    have hsw :
        (∑ a : 𝔽₂ n, ∑ b : 𝔽₂ n, ∑ u : W, ∑ v : W, fStr (a + u.1, b + v.1)) =
        ∑ u : W, ∑ v : W, ∑ a : 𝔽₂ n, ∑ b : 𝔽₂ n, fStr (a + u.1, b + v.1) := by
      calc
        ∑ a, ∑ b, ∑ u, ∑ v, _
          = ∑ a, ∑ u, ∑ b, ∑ v, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ u, ∑ a, ∑ b, ∑ v, _ := Finset.sum_comm
        _ = ∑ u, ∑ a, ∑ v, ∑ b, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ u, ∑ v, ∑ a, ∑ b, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hsw]
    simp_rw [hsh, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [ne_of_gt (card_W_pos W)]
  have hpt_dens : ∀ a b : 𝔽₂ n,
      |(∑ u : W, ∑ v : W, fStr (a + u.1, b + v.1)) / (Fintype.card W : ℝ) ^ 2 -
        alphaBlock W π₁ π₂ π₃ f (a, b)| ≤
        ∑ _i : Fin M, ∑ _j : Fin M, ∑ k : Fin M,
          Real.sqrt (maxFourSq W (partIndicator π₃ k) (a + b)) := by
    intro a b
    have h1 :
        (∑ u : W, ∑ v : W, fStr (a + u.1, b + v.1)) / (Fintype.card W : ℝ) ^ 2 =
        ∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M,
          c i j k * ((∑ u : W, ∑ v : W,
            partIndicator π₁ i (a + u.1) * partIndicator π₂ j (b + v.1) *
            partIndicator π₃ k ((a + b) + (u.1 + v.1))) / (Fintype.card W : ℝ) ^ 2) := by
      dsimp only [fStr, c]
      simp_rw [condExp_expand]
      have hadd : ∀ u v : W, (a + u.1) + (b + v.1) = (a + b) + (u.1 + v.1) := fun u v => by abel
      simp_rw [hadd]
      simp_rw [mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
      refine congrArg (· / _) ?_
      have h1' : ∀ u v : W,
          (∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M,
              cellAvg π₁ π₂ π₃ f (i, j, k) * partIndicator π₁ i (a + u.1) *
                partIndicator π₂ j (b + v.1) * partIndicator π₃ k ((a + b) + (u.1 + v.1))) =
          ∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M,
              cellAvg π₁ π₂ π₃ f (i, j, k) * (partIndicator π₁ i (a + u.1) *
                partIndicator π₂ j (b + v.1) * partIndicator π₃ k ((a + b) + (u.1 + v.1))) :=
        fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [h1']
      have hsw_v : ∀ u : W,
          (∑ v : W, ∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M,
              cellAvg π₁ π₂ π₃ f (i, j, k) * (partIndicator π₁ i (a + u.1) *
                partIndicator π₂ j (b + v.1) * partIndicator π₃ k ((a + b) + (u.1 + v.1)))) =
          ∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M, ∑ v : W,
              cellAvg π₁ π₂ π₃ f (i, j, k) * (partIndicator π₁ i (a + u.1) *
                partIndicator π₂ j (b + v.1) * partIndicator π₃ k ((a + b) + (u.1 + v.1))) := by
        intro u
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
      simp_rw [hsw_v]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
    rw [h1]
    dsimp only [alphaBlock]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    have hfac :
        c i j k * ((∑ u : W, ∑ v : W,
          partIndicator π₁ i (a + u.1) * partIndicator π₂ j (b + v.1) *
          partIndicator π₃ k ((a + b) + (u.1 + v.1))) / (Fintype.card W : ℝ) ^ 2) -
        subAvg W (partIndicator π₁ i) a * subAvg W (partIndicator π₂ j) b *
          subAvg W (partIndicator π₃ k) (a + b) * c i j k =
        c i j k * ((∑ u : W, ∑ v : W,
          partIndicator π₁ i (a + u.1) * partIndicator π₂ j (b + v.1) *
          partIndicator π₃ k ((a + b) + (u.1 + v.1))) / (Fintype.card W : ℝ) ^ 2 -
          subAvg W (partIndicator π₁ i) a * subAvg W (partIndicator π₂ j) b *
            subAvg W (partIndicator π₃ k) (a + b)) := by ring
    rw [hfac, abs_mul]
    have hc_abs : |c i j k| ≤ 1 := abs_le.mpr ⟨by linarith [(hc_b i j k).1], (hc_b i j k).2⟩
    have herr := conv3_subFour_err W (partIndicator π₁ i) (partIndicator π₂ j)
      (partIndicator π₃ k)
      (fun y => by unfold partIndicator; split_ifs <;> norm_num)
      (fun y => by unfold partIndicator; split_ifs <;> norm_num) a b
    have herr_nn : 0 ≤ Real.sqrt (maxFourSq W (partIndicator π₃ k) (a + b)) := Real.sqrt_nonneg _
    nlinarith only [hc_abs, herr, herr_nn, abs_nonneg (c i j k), abs_nonneg ((∑ u : W, ∑ v : W,
      partIndicator π₁ i (a + u.1) * partIndicator π₂ j (b + v.1) *
      partIndicator π₃ k ((a + b) + (u.1 + v.1))) / (Fintype.card W : ℝ) ^ 2 -
      subAvg W (partIndicator π₁ i) a * subAvg W (partIndicator π₂ j) b *
        subAvg W (partIndicator π₃ k) (a + b))]
  have havg_err3 : ∀ k : Fin M,
      (∑ a : 𝔽₂ n, ∑ b : 𝔽₂ n, Real.sqrt (maxFourSq W (partIndicator π₃ k) (a + b))) /
        (Fintype.card (𝔽₂ n) : ℝ) ^ 2 ≤ η := by
    intro k
    have hsh : ∀ a : 𝔽₂ n,
        (∑ b : 𝔽₂ n, Real.sqrt (maxFourSq W (partIndicator π₃ k) (a + b))) =
          ∑ s : 𝔽₂ n, Real.sqrt (maxFourSq W (partIndicator π₃ k) s) := by
      intro a
      let sa : 𝔽₂ n ≃ 𝔽₂ n :=
        { toFun := fun b => a + b, invFun := fun s => a + s,
          left_inv := fun b => f2_add_cancel_left a b,
          right_inv := fun s => f2_add_cancel_left a s }
      exact Equiv.sum_comp sa (fun s => Real.sqrt (maxFourSq W (partIndicator π₃ k) s))
    simp_rw [hsh, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [sq, mul_div_mul_left _ _ (ne_of_gt card_G_pos)]
    have hsq := avg_sqrt_le (fun s => maxFourSq W (partIndicator π₃ k) s)
      (fun s => maxFourSq_nonneg W _ s) (le_of_lt (hfour3 k))
    rwa [Real.sqrt_sq (le_of_lt hη_pos)] at hsq
  have hdiff_dens :
      (∑ p : 𝔽₂ n × 𝔽₂ n, fStr p) / (Fintype.card (𝔽₂ n) : ℝ) ^ 2 -
        (∑ ab : 𝔽₂ n × 𝔽₂ n, alphaBlock W π₁ π₂ π₃ f ab) / (Fintype.card (𝔽₂ n) : ℝ) ^ 2 ≤
        (M : ℝ) ^ 3 * η := by
    rw [hfStr_avg, ← sub_div, ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
    calc
      (∑ a : 𝔽₂ n, ∑ b : 𝔽₂ n,
          ((∑ u : W, ∑ v : W, fStr (a + u.1, b + v.1)) / (Fintype.card W : ℝ) ^ 2 -
            alphaBlock W π₁ π₂ π₃ f (a, b))) / (Fintype.card (𝔽₂ n) : ℝ) ^ 2
        ≤ (∑ a : 𝔽₂ n, ∑ b : 𝔽₂ n, ∑ _i : Fin M, ∑ _j : Fin M, ∑ k : Fin M,
            Real.sqrt (maxFourSq W (partIndicator π₃ k) (a + b))) /
          (Fintype.card (𝔽₂ n) : ℝ) ^ 2 := by
          refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
          exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
            (abs_le.mp (hpt_dens a b)).2
      _ = ∑ _i : Fin M, ∑ _j : Fin M, ∑ k : Fin M,
            (∑ a : 𝔽₂ n, ∑ b : 𝔽₂ n, Real.sqrt (maxFourSq W (partIndicator π₃ k) (a + b))) /
              (Fintype.card (𝔽₂ n) : ℝ) ^ 2 := by
          simp_rw [Finset.sum_div]
          calc
            ∑ a, ∑ b, ∑ i, ∑ j, ∑ k,
                Real.sqrt (maxFourSq W (partIndicator π₃ k) (a + b)) /
                  (Fintype.card (𝔽₂ n) : ℝ) ^ 2
              = ∑ a, ∑ i, ∑ b, ∑ j, ∑ k, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ i, ∑ a, ∑ b, ∑ j, ∑ k, _ := Finset.sum_comm
            _ = ∑ i, ∑ a, ∑ j, ∑ b, ∑ k, _ :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ i, ∑ j, ∑ a, ∑ b, ∑ k, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ i, ∑ j, ∑ a, ∑ k, ∑ b, _ :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ i, ∑ j, ∑ k, ∑ a, ∑ b, _ :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ ≤ ∑ _i : Fin M, ∑ _j : Fin M, ∑ _k : Fin M, η :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun k _ =>
            havg_err3 k
      _ = (M : ℝ) ^ 3 * η := by
          simp [pow_succ]; ring
  have hsum_eq : ∑ p : 𝔽₂ n × 𝔽₂ n, fStr p = ∑ p : 𝔽₂ n × 𝔽₂ n, f p := sum_condExp_eq π₁ π₂ π₃ f
  rw [hsum_eq] at hdiff_dens
  linarith only [hdens, hdiff_dens]

lemma blockCorner_ge_triforce (W : AddSubgroup (𝔽₂ n)) {M : ℕ}
    (π₁ π₂ π₃ : 𝔽₂ n → Fin M) (f : 𝔽₂ n × 𝔽₂ n → ℝ)
    (hf : ∀ p, 0 ≤ f p ∧ f p ≤ 1) (a b : 𝔽₂ n) :
    (alphaBlock W π₁ π₂ π₃ f (a, b)) ^ 4 / 256 -
      (∑ _i₁ : Fin M, ∑ i₂ : Fin M, ∑ _j₁ : Fin M, ∑ j₂ : Fin M, ∑ k₁ : Fin M, ∑ _k₂ : Fin M,
        (Real.sqrt (Real.sqrt (maxFourSq W (partIndicator π₃ k₁) (a + b))) +
         Real.sqrt (Real.sqrt (maxFourSq W (partIndicator π₁ i₂) a)) +
         Real.sqrt (Real.sqrt (maxFourSq W (partIndicator π₂ j₂) b)))) ≤
      (∑ u : W, ∑ v : W, ∑ d : W,
        condExp π₁ π₂ π₃ f (a + u.1, b + v.1) *
        condExp π₁ π₂ π₃ f (a + (u.1 + d.1), b + v.1) *
        condExp π₁ π₂ π₃ f (a + u.1, b + (v.1 + d.1))) / (Fintype.card W : ℝ) ^ 3 := by
  let fStr := condExp π₁ π₂ π₃ f
  let c : Fin M → Fin M → Fin M → ℝ := fun i j k => cellAvg π₁ π₂ π₃ f (i, j, k)
  have hc_b : ∀ i j k, 0 ≤ c i j k ∧ c i j k ≤ 1 := fun i j k => cellAvg_bounds π₁ π₂ π₃ f hf _
  let p₁ : 𝔽₂ n → Fin M → ℝ := fun x i => subAvg W (partIndicator π₁ i) x
  let p₂ : 𝔽₂ n → Fin M → ℝ := fun y j => subAvg W (partIndicator π₂ j) y
  let p₃ : 𝔽₂ n → Fin M → ℝ := fun s k => subAvg W (partIndicator π₃ k) s
  have htrif := triforce_lower_bound (p₁ a) (p₂ b) (p₃ (a + b))
    (subAvg_partIndicator_nonneg W π₁ a) (subAvg_partIndicator_nonneg W π₂ b)
    (subAvg_partIndicator_nonneg W π₃ (a + b))
    (subAvg_partIndicator_sum W π₁ a) (subAvg_partIndicator_sum W π₂ b)
    (subAvg_partIndicator_sum W π₃ (a + b)) c hc_b
  have hexp3 :
      ∀ u v d : W,
        fStr (a + u.1, b + v.1) *
        fStr (a + (u.1 + d.1), b + v.1) *
        fStr (a + u.1, b + (v.1 + d.1)) =
        ∑ i₁ : Fin M, ∑ i₂ : Fin M, ∑ j₁ : Fin M, ∑ j₂ : Fin M, ∑ k₁ : Fin M, ∑ k₂ : Fin M,
          c i₁ j₁ k₁ * c i₂ j₁ k₂ * c i₁ j₂ k₂ *
          (partIndicator π₁ i₁ (a + u.1) * partIndicator π₁ i₂ (a + (u.1 + d.1)) *
           partIndicator π₂ j₁ (b + v.1) * partIndicator π₂ j₂ (b + (v.1 + d.1)) *
           partIndicator π₃ k₁ ((a + b) + (u.1 + v.1)) *
           partIndicator π₃ k₂ ((a + b) + (u.1 + v.1 + d.1))) := by
    intro u v d
    let i₁₀ := π₁ (a + u.1)
    let i₂₀ := π₁ (a + (u.1 + d.1))
    let j₁₀ := π₂ (b + v.1)
    let j₂₀ := π₂ (b + (v.1 + d.1))
    let k₁₀ := π₃ ((a + b) + (u.1 + v.1))
    let k₂₀ := π₃ ((a + b) + (u.1 + v.1 + d.1))
    have hs1 : (a + u.1) + (b + v.1) = (a + b) + (u.1 + v.1) := by abel
    have hs2 : (a + (u.1 + d.1)) + (b + v.1) = (a + b) + (u.1 + v.1 + d.1) := by abel
    have hs3 : (a + u.1) + (b + (v.1 + d.1)) = (a + b) + (u.1 + v.1 + d.1) := by abel
    symm
    rw [Finset.sum_eq_single i₁₀]
    · rw [Finset.sum_eq_single i₂₀]
      · rw [Finset.sum_eq_single j₁₀]
        · rw [Finset.sum_eq_single j₂₀]
          · rw [Finset.sum_eq_single k₁₀]
            · rw [Finset.sum_eq_single k₂₀]
              · simp [fStr, condExp, jointMap, c, partIndicator, i₁₀, i₂₀, j₁₀, j₂₀, k₁₀, k₂₀,
                  hs1, hs2, hs3]
              · intro k₂ _ hne; simp [partIndicator, k₂₀, hne.symm]
              · intro h; exact absurd (mem_univ _) h
            · intro k₁ _ hne; refine Finset.sum_eq_zero fun _ _ => by
                simp [partIndicator, k₁₀, hne.symm]
            · intro h; exact absurd (mem_univ _) h
          · intro j₂ _ hne; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
              simp [partIndicator, j₂₀, hne.symm]
          · intro h; exact absurd (mem_univ _) h
        · intro j₁ _ hne; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => by simp [partIndicator, j₁₀, hne.symm]
        · intro h; exact absurd (mem_univ _) h
      · intro i₂ _ hne; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          simp [partIndicator, i₂₀, hne.symm]
      · intro h; exact absurd (mem_univ _) h
    · intro i₁ _ hne; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by simp [partIndicator, i₁₀, hne.symm]
    · intro h; exact absurd (mem_univ _) h
  have hswap6 :
      (∑ u : W, ∑ v : W, ∑ d : W,
        fStr (a + u.1, b + v.1) * fStr (a + (u.1 + d.1), b + v.1) *
        fStr (a + u.1, b + (v.1 + d.1))) / (Fintype.card W : ℝ) ^ 3 =
      ∑ i₁ : Fin M, ∑ i₂ : Fin M, ∑ j₁ : Fin M, ∑ j₂ : Fin M, ∑ k₁ : Fin M, ∑ k₂ : Fin M,
        c i₁ j₁ k₁ * c i₂ j₁ k₂ * c i₁ j₂ k₂ *
        ((∑ u : W, ∑ v : W, ∑ d : W,
          partIndicator π₁ i₁ (a + u.1) * partIndicator π₁ i₂ (a + (u.1 + d.1)) *
          partIndicator π₂ j₁ (b + v.1) * partIndicator π₂ j₂ (b + (v.1 + d.1)) *
          partIndicator π₃ k₁ ((a + b) + (u.1 + v.1)) *
          partIndicator π₃ k₂ ((a + b) + (u.1 + v.1 + d.1))) / (Fintype.card W : ℝ) ^ 3) := by
    simp_rw [hexp3]
    let F6 : (W × W × W) → (Fin M × Fin M × Fin M × Fin M × Fin M × Fin M) → ℝ :=
      fun uvd t =>
        c t.1 t.2.2.1 t.2.2.2.2.1 * c t.2.1 t.2.2.1 t.2.2.2.2.2 * c t.1 t.2.2.2.1 t.2.2.2.2.2 *
        (partIndicator π₁ t.1 (a + uvd.1.1) * partIndicator π₁ t.2.1 (a + (uvd.1.1 + uvd.2.2.1)) *
         partIndicator π₂ t.2.2.1 (b + uvd.2.1.1) * partIndicator π₂ t.2.2.2.1 (b + (uvd.2.1.1 + uvd.2.2.1)) *
         partIndicator π₃ t.2.2.2.2.1 ((a + b) + (uvd.1.1 + uvd.2.1.1)) *
         partIndicator π₃ t.2.2.2.2.2 ((a + b) + (uvd.1.1 + uvd.2.1.1 + uvd.2.2.1)))
    have hl :
        (∑ u : W, ∑ v : W, ∑ d : W,
          ∑ i₁ : Fin M, ∑ i₂ : Fin M, ∑ j₁ : Fin M, ∑ j₂ : Fin M, ∑ k₁ : Fin M, ∑ k₂ : Fin M,
            c i₁ j₁ k₁ * c i₂ j₁ k₂ * c i₁ j₂ k₂ *
            (partIndicator π₁ i₁ (a + u.1) * partIndicator π₁ i₂ (a + (u.1 + d.1)) *
             partIndicator π₂ j₁ (b + v.1) * partIndicator π₂ j₂ (b + (v.1 + d.1)) *
             partIndicator π₃ k₁ ((a + b) + (u.1 + v.1)) *
             partIndicator π₃ k₂ ((a + b) + (u.1 + v.1 + d.1)))) =
        ∑ uvd : W × W × W, ∑ t : Fin M × Fin M × Fin M × Fin M × Fin M × Fin M, F6 uvd t := by
      simp_rw [Fintype.sum_prod_type]
      rfl
    have hr :
        (∑ i₁ : Fin M, ∑ i₂ : Fin M, ∑ j₁ : Fin M, ∑ j₂ : Fin M, ∑ k₁ : Fin M, ∑ k₂ : Fin M,
          c i₁ j₁ k₁ * c i₂ j₁ k₂ * c i₁ j₂ k₂ *
          ((∑ u : W, ∑ v : W, ∑ d : W,
            partIndicator π₁ i₁ (a + u.1) * partIndicator π₁ i₂ (a + (u.1 + d.1)) *
            partIndicator π₂ j₁ (b + v.1) * partIndicator π₂ j₂ (b + (v.1 + d.1)) *
            partIndicator π₃ k₁ ((a + b) + (u.1 + v.1)) *
            partIndicator π₃ k₂ ((a + b) + (u.1 + v.1 + d.1))) / (Fintype.card W : ℝ) ^ 3)) =
        (∑ t : Fin M × Fin M × Fin M × Fin M × Fin M × Fin M, ∑ uvd : W × W × W, F6 uvd t) /
          (Fintype.card W : ℝ) ^ 3 := by
      have hterm_r : ∀ i₁ i₂ j₁ j₂ k₁ k₂ : Fin M,
          c i₁ j₁ k₁ * c i₂ j₁ k₂ * c i₁ j₂ k₂ *
          ((∑ u : W, ∑ v : W, ∑ d : W,
            partIndicator π₁ i₁ (a + u.1) * partIndicator π₁ i₂ (a + (u.1 + d.1)) *
            partIndicator π₂ j₁ (b + v.1) * partIndicator π₂ j₂ (b + (v.1 + d.1)) *
            partIndicator π₃ k₁ ((a + b) + (u.1 + v.1)) *
            partIndicator π₃ k₂ ((a + b) + (u.1 + v.1 + d.1))) / (Fintype.card W : ℝ) ^ 3) =
          (∑ uvd : W × W × W, F6 uvd (i₁, i₂, j₁, j₂, k₁, k₂)) / (Fintype.card W : ℝ) ^ 3 := by
        intro i₁ i₂ j₁ j₂ k₁ k₂
        rw [mul_div_assoc']
        refine congrArg (· / _) ?_
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum]
      simp_rw [hterm_r, ← Finset.sum_div]
      refine congrArg (· / _) ?_
      symm
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
    rw [hl, hr, Finset.sum_comm]
  change (alphaBlock W π₁ π₂ π₃ f (a, b)) ^ 4 / 256 - _ ≤
    (∑ u : W, ∑ v : W, ∑ d : W,
      fStr (a + u.1, b + v.1) * fStr (a + (u.1 + d.1), b + v.1) *
      fStr (a + u.1, b + (v.1 + d.1))) / (Fintype.card W : ℝ) ^ 3
  rw [hswap6]
  have hterm_diff :
      ∀ i₁ i₂ j₁ j₂ k₁ k₂ : Fin M,
        p₁ a i₁ * p₁ a i₂ * p₂ b j₁ * p₂ b j₂ * p₃ (a + b) k₁ * p₃ (a + b) k₂ *
          c i₁ j₁ k₁ * c i₂ j₁ k₂ * c i₁ j₂ k₂ -
        c i₁ j₁ k₁ * c i₂ j₁ k₂ * c i₁ j₂ k₂ *
          ((∑ u : W, ∑ v : W, ∑ d : W,
            partIndicator π₁ i₁ (a + u.1) * partIndicator π₁ i₂ (a + (u.1 + d.1)) *
            partIndicator π₂ j₁ (b + v.1) * partIndicator π₂ j₂ (b + (v.1 + d.1)) *
            partIndicator π₃ k₁ ((a + b) + (u.1 + v.1)) *
            partIndicator π₃ k₂ ((a + b) + (u.1 + v.1 + d.1))) / (Fintype.card W : ℝ) ^ 3) ≤
        Real.sqrt (Real.sqrt (maxFourSq W (partIndicator π₃ k₁) (a + b))) +
        Real.sqrt (Real.sqrt (maxFourSq W (partIndicator π₁ i₂) a)) +
        Real.sqrt (Real.sqrt (maxFourSq W (partIndicator π₂ j₂) b)) := by
    intro i₁ i₂ j₁ j₂ k₁ k₂
    have hc3_nn : 0 ≤ c i₁ j₁ k₁ * c i₂ j₁ k₂ * c i₁ j₂ k₂ :=
      mul_nonneg (mul_nonneg (hc_b i₁ j₁ k₁).1 (hc_b i₂ j₁ k₂).1) (hc_b i₁ j₂ k₂).1
    have hc3_le1 : c i₁ j₁ k₁ * c i₂ j₁ k₂ * c i₁ j₂ k₂ ≤ 1 := by
      have h12 : c i₁ j₁ k₁ * c i₂ j₁ k₂ ≤ 1 :=
        mul_le_one₀ (hc_b i₁ j₁ k₁).2 (hc_b i₂ j₁ k₂).1 (hc_b i₂ j₁ k₂).2
      exact mul_le_one₀ h12 (hc_b i₁ j₂ k₂).1 (hc_b i₁ j₂ k₂).2
    have hind_b : ∀ (φ : 𝔽₂ n → Fin M) (i : Fin M) (y : 𝔽₂ n),
        0 ≤ partIndicator φ i y ∧ partIndicator φ i y ≤ 1 := by
      intro φ i y; unfold partIndicator; split_ifs <;> norm_num
    have herr := u2_six_err W (partIndicator π₁ i₁) (partIndicator π₁ i₂)
      (partIndicator π₂ j₁) (partIndicator π₂ j₂)
      (partIndicator π₃ k₁) (partIndicator π₃ k₂)
      (hind_b π₁ i₁) (hind_b π₁ i₂) (hind_b π₂ j₁) (hind_b π₂ j₂)
      (hind_b π₃ k₁) (hind_b π₃ k₂) a b
    have hsub_le :
        p₁ a i₁ * p₁ a i₂ * p₂ b j₁ * p₂ b j₂ * p₃ (a + b) k₁ * p₃ (a + b) k₂ -
        (∑ u : W, ∑ v : W, ∑ d : W,
          partIndicator π₁ i₁ (a + u.1) * partIndicator π₁ i₂ (a + (u.1 + d.1)) *
          partIndicator π₂ j₁ (b + v.1) * partIndicator π₂ j₂ (b + (v.1 + d.1)) *
          partIndicator π₃ k₁ ((a + b) + (u.1 + v.1)) *
          partIndicator π₃ k₂ ((a + b) + (u.1 + v.1 + d.1))) / (Fintype.card W : ℝ) ^ 3 ≤
        Real.sqrt (Real.sqrt (maxFourSq W (partIndicator π₃ k₁) (a + b))) +
        Real.sqrt (Real.sqrt (maxFourSq W (partIndicator π₁ i₂) a)) +
        Real.sqrt (Real.sqrt (maxFourSq W (partIndicator π₂ j₂) b)) := by
      have h := (abs_le.mp herr).1
      dsimp only [p₁, p₂, p₃]
      linarith only [h]
    have hRnn : 0 ≤ Real.sqrt (Real.sqrt (maxFourSq W (partIndicator π₃ k₁) (a + b))) +
        Real.sqrt (Real.sqrt (maxFourSq W (partIndicator π₁ i₂) a)) +
        Real.sqrt (Real.sqrt (maxFourSq W (partIndicator π₂ j₂) b)) := by positivity
    have hfac :
        p₁ a i₁ * p₁ a i₂ * p₂ b j₁ * p₂ b j₂ * p₃ (a + b) k₁ * p₃ (a + b) k₂ *
          c i₁ j₁ k₁ * c i₂ j₁ k₂ * c i₁ j₂ k₂ -
        c i₁ j₁ k₁ * c i₂ j₁ k₂ * c i₁ j₂ k₂ *
          ((∑ u : W, ∑ v : W, ∑ d : W,
            partIndicator π₁ i₁ (a + u.1) * partIndicator π₁ i₂ (a + (u.1 + d.1)) *
            partIndicator π₂ j₁ (b + v.1) * partIndicator π₂ j₂ (b + (v.1 + d.1)) *
            partIndicator π₃ k₁ ((a + b) + (u.1 + v.1)) *
            partIndicator π₃ k₂ ((a + b) + (u.1 + v.1 + d.1))) / (Fintype.card W : ℝ) ^ 3) =
        (c i₁ j₁ k₁ * c i₂ j₁ k₂ * c i₁ j₂ k₂) *
        (p₁ a i₁ * p₁ a i₂ * p₂ b j₁ * p₂ b j₂ * p₃ (a + b) k₁ * p₃ (a + b) k₂ -
          (∑ u : W, ∑ v : W, ∑ d : W,
            partIndicator π₁ i₁ (a + u.1) * partIndicator π₁ i₂ (a + (u.1 + d.1)) *
            partIndicator π₂ j₁ (b + v.1) * partIndicator π₂ j₂ (b + (v.1 + d.1)) *
            partIndicator π₃ k₁ ((a + b) + (u.1 + v.1)) *
            partIndicator π₃ k₂ ((a + b) + (u.1 + v.1 + d.1))) / (Fintype.card W : ℝ) ^ 3) := by
      ring
    rw [hfac]
    nlinarith only [hc3_nn, hc3_le1, hsub_le, hRnn]
  have hsum_diff :
      (∑ i₁, ∑ i₂, ∑ j₁, ∑ j₂, ∑ k₁, ∑ k₂,
        p₁ a i₁ * p₁ a i₂ * p₂ b j₁ * p₂ b j₂ * p₃ (a + b) k₁ * p₃ (a + b) k₂ *
          c i₁ j₁ k₁ * c i₂ j₁ k₂ * c i₁ j₂ k₂) -
      (∑ i₁, ∑ i₂, ∑ j₁, ∑ j₂, ∑ k₁, ∑ k₂,
        c i₁ j₁ k₁ * c i₂ j₁ k₂ * c i₁ j₂ k₂ *
          ((∑ u : W, ∑ v : W, ∑ d : W,
            partIndicator π₁ i₁ (a + u.1) * partIndicator π₁ i₂ (a + (u.1 + d.1)) *
            partIndicator π₂ j₁ (b + v.1) * partIndicator π₂ j₂ (b + (v.1 + d.1)) *
            partIndicator π₃ k₁ ((a + b) + (u.1 + v.1)) *
            partIndicator π₃ k₂ ((a + b) + (u.1 + v.1 + d.1))) / (Fintype.card W : ℝ) ^ 3)) ≤
      ∑ _i₁ : Fin M, ∑ i₂ : Fin M, ∑ _j₁ : Fin M, ∑ j₂ : Fin M, ∑ k₁ : Fin M, ∑ _k₂ : Fin M,
        (Real.sqrt (Real.sqrt (maxFourSq W (partIndicator π₃ k₁) (a + b))) +
         Real.sqrt (Real.sqrt (maxFourSq W (partIndicator π₁ i₂) a)) +
         Real.sqrt (Real.sqrt (maxFourSq W (partIndicator π₂ j₂) b))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i₁ _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i₂ _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j₁ _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j₂ _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k₁ _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k₂ _ => hterm_diff i₁ i₂ j₁ j₂ k₁ k₂
  dsimp only [alphaBlock]
  linarith only [htrif, hsum_diff]

lemma cornerAvg_condExp_ge (W : AddSubgroup (𝔽₂ n)) {M : ℕ}
    (π₁ π₂ π₃ : 𝔽₂ n → Fin M) (f : 𝔽₂ n × 𝔽₂ n → ℝ)
    (hf : ∀ p, 0 ≤ f p ∧ f p ≤ 1) {α η : ℝ} (hη_pos : 0 < η)
    (hnonneg : 0 ≤ α - (M : ℝ) ^ 3 * η)
    (hαBlock_avg : α - (M : ℝ) ^ 3 * η ≤
      (∑ ab : 𝔽₂ n × 𝔽₂ n, alphaBlock W π₁ π₂ π₃ f ab) / (Fintype.card (𝔽₂ n) : ℝ) ^ 2)
    (hfour1 : ∀ i : Fin M,
      (∑ x : 𝔽₂ n, maxFourSq W (partIndicator π₁ i) x) / (Fintype.card (𝔽₂ n) : ℝ) < η ^ 2)
    (hfour2 : ∀ j : Fin M,
      (∑ x : 𝔽₂ n, maxFourSq W (partIndicator π₂ j) x) / (Fintype.card (𝔽₂ n) : ℝ) < η ^ 2)
    (hfour3 : ∀ k : Fin M,
      (∑ x : 𝔽₂ n, maxFourSq W (partIndicator π₃ k) x) / (Fintype.card (𝔽₂ n) : ℝ) < η ^ 2) :
    (α - (M : ℝ) ^ 3 * η) ^ 4 / 256 - 3 * (M : ℝ) ^ 6 * Real.sqrt η ≤
      cornerAvg W (condExp π₁ π₂ π₃ f) (condExp π₁ π₂ π₃ f) (condExp π₁ π₂ π₃ f) := by
  let fStr := condExp π₁ π₂ π₃ f
  let err6 : 𝔽₂ n → 𝔽₂ n → ℝ := fun a b =>
    ∑ _i₁ : Fin M, ∑ i₂ : Fin M, ∑ _j₁ : Fin M, ∑ j₂ : Fin M, ∑ k₁ : Fin M, ∑ _k₂ : Fin M,
      (Real.sqrt (Real.sqrt (maxFourSq W (partIndicator π₃ k₁) (a + b))) +
       Real.sqrt (Real.sqrt (maxFourSq W (partIndicator π₁ i₂) a)) +
       Real.sqrt (Real.sqrt (maxFourSq W (partIndicator π₂ j₂) b)))
  have hrew_c :
      cornerAvg W fStr fStr fStr =
        (∑ ab : 𝔽₂ n × 𝔽₂ n,
          (∑ u : W, ∑ v : W, ∑ d : W,
            fStr (ab.1 + u.1, ab.2 + v.1) *
            fStr (ab.1 + (u.1 + d.1), ab.2 + v.1) *
            fStr (ab.1 + u.1, ab.2 + (v.1 + d.1))) / (Fintype.card W : ℝ) ^ 3) /
        (Fintype.card (𝔽₂ n) : ℝ) ^ 2 := by
    unfold cornerAvg
    simp_rw [← Finset.sum_div, Fintype.sum_prod_type]
    have hsh : ∀ u v : W,
        (∑ a : 𝔽₂ n, ∑ b : 𝔽₂ n, ∑ d : W,
            fStr (a + u.1, b + v.1) * fStr (a + (u.1 + d.1), b + v.1) *
            fStr (a + u.1, b + (v.1 + d.1))) =
        ∑ d : W, ∑ x : 𝔽₂ n, ∑ y : 𝔽₂ n,
            fStr (x, y) * fStr (x + d.1, y) * fStr (x, y + d.1) := by
      intro u v
      let su : 𝔽₂ n ≃ 𝔽₂ n :=
        { toFun := fun a => a + u.1, invFun := fun a => a + u.1,
          left_inv := fun a => f2_add_cancel_right a u.1,
          right_inv := fun a => f2_add_cancel_right a u.1 }
      let sv : 𝔽₂ n ≃ 𝔽₂ n :=
        { toFun := fun b => b + v.1, invFun := fun b => b + v.1,
          left_inv := fun b => f2_add_cancel_right b v.1,
          right_inv := fun b => f2_add_cancel_right b v.1 }
      rw [← Equiv.sum_comp su]
      have h1 :
          (∑ a : 𝔽₂ n, ∑ b : 𝔽₂ n, ∑ d : W,
              fStr (a + u.1 + u.1, b + v.1) * fStr (a + u.1 + (u.1 + d.1), b + v.1) *
              fStr (a + u.1 + u.1, b + (v.1 + d.1))) =
          ∑ x : 𝔽₂ n, ∑ y : 𝔽₂ n, ∑ d : W,
              fStr (x, y) * fStr (x + d.1, y) * fStr (x, y + d.1) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Equiv.sum_comp sv]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
        change fStr (a + u.1 + u.1, b + v.1 + v.1) *
            fStr (a + u.1 + (u.1 + d.1), b + v.1 + v.1) *
            fStr (a + u.1 + u.1, b + v.1 + (v.1 + d.1)) = _
        have ha1 : a + u.1 + (u.1 + d.1) = a + d.1 := by rw [add_assoc, f2_add_cancel_left]
        have hb1 : b + v.1 + (v.1 + d.1) = b + d.1 := by rw [add_assoc, f2_add_cancel_left]
        rw [f2_add_cancel_right, f2_add_cancel_right, ha1, hb1]
      change (∑ a : 𝔽₂ n, ∑ b : 𝔽₂ n, ∑ d : W,
          fStr (a + u.1 + u.1, b + v.1) * fStr (a + u.1 + (u.1 + d.1), b + v.1) *
          fStr (a + u.1 + u.1, b + (v.1 + d.1))) = _
      rw [h1]
      calc
        ∑ x, ∑ y, ∑ d, _ = ∑ x, ∑ d, ∑ y, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ d, ∑ x, ∑ y, _ := Finset.sum_comm
    have hsw :
        (∑ a : 𝔽₂ n, ∑ b : 𝔽₂ n, ∑ u : W, ∑ v : W, ∑ d : W,
            fStr (a + u.1, b + v.1) * fStr (a + (u.1 + d.1), b + v.1) *
            fStr (a + u.1, b + (v.1 + d.1))) =
        ∑ u : W, ∑ v : W, ∑ a : 𝔽₂ n, ∑ b : 𝔽₂ n, ∑ d : W,
            fStr (a + u.1, b + v.1) * fStr (a + (u.1 + d.1), b + v.1) *
            fStr (a + u.1, b + (v.1 + d.1)) := by
      calc
        ∑ a, ∑ b, ∑ u, ∑ v, ∑ d, _
          = ∑ a, ∑ u, ∑ b, ∑ v, ∑ d, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ u, ∑ a, ∑ b, ∑ v, ∑ d, _ := Finset.sum_comm
        _ = ∑ u, ∑ a, ∑ v, ∑ b, ∑ d, _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ u, ∑ v, ∑ a, ∑ b, ∑ d, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hsw]
    simp_rw [hsh, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [ne_of_gt (card_W_pos W), ne_of_gt card_G_pos]
  have herr6_avg :
      (∑ ab : 𝔽₂ n × 𝔽₂ n, err6 ab.1 ab.2) / (Fintype.card (𝔽₂ n) : ℝ) ^ 2 ≤
        3 * (M : ℝ) ^ 6 * Real.sqrt η := by
    have hsqrt4 : ∀ (h : 𝔽₂ n → ℝ),
        (∑ x : 𝔽₂ n, maxFourSq W h x) / (Fintype.card (𝔽₂ n) : ℝ) < η ^ 2 →
        (∑ x : 𝔽₂ n, Real.sqrt (Real.sqrt (maxFourSq W h x))) / (Fintype.card (𝔽₂ n) : ℝ) ≤
          Real.sqrt η := by
      intro h hlt
      have h1 := avg_sqrt_le (fun x => maxFourSq W h x) (fun x => maxFourSq_nonneg W h x)
        (le_of_lt hlt)
      rw [Real.sqrt_sq (le_of_lt hη_pos)] at h1
      exact avg_sqrt_le (fun x => Real.sqrt (maxFourSq W h x)) (fun _ => Real.sqrt_nonneg _) h1
    have hterm_ab : ∀ (i₂ j₂ k₁ : Fin M),
        (∑ ab : 𝔽₂ n × 𝔽₂ n,
          (Real.sqrt (Real.sqrt (maxFourSq W (partIndicator π₃ k₁) (ab.1 + ab.2))) +
           Real.sqrt (Real.sqrt (maxFourSq W (partIndicator π₁ i₂) ab.1)) +
           Real.sqrt (Real.sqrt (maxFourSq W (partIndicator π₂ j₂) ab.2)))) /
        (Fintype.card (𝔽₂ n) : ℝ) ^ 2 ≤ 3 * Real.sqrt η := by
      intro i₂ j₂ k₁
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, add_div, add_div]
      have h1 :
          (∑ ab : 𝔽₂ n × 𝔽₂ n,
            Real.sqrt (Real.sqrt (maxFourSq W (partIndicator π₃ k₁) (ab.1 + ab.2)))) /
          (Fintype.card (𝔽₂ n) : ℝ) ^ 2 ≤ Real.sqrt η := by
        rw [Fintype.sum_prod_type]
        have hsh : ∀ a : 𝔽₂ n,
            (∑ b : 𝔽₂ n, Real.sqrt (Real.sqrt (maxFourSq W (partIndicator π₃ k₁) (a + b)))) =
              ∑ s : 𝔽₂ n, Real.sqrt (Real.sqrt (maxFourSq W (partIndicator π₃ k₁) s)) := by
          intro a
          let sa : 𝔽₂ n ≃ 𝔽₂ n :=
            { toFun := fun b => a + b, invFun := fun s => a + s,
              left_inv := fun b => f2_add_cancel_left a b,
              right_inv := fun s => f2_add_cancel_left a s }
          exact Equiv.sum_comp sa (fun s => Real.sqrt (Real.sqrt (maxFourSq W (partIndicator π₃ k₁) s)))
        simp_rw [hsh, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [sq, mul_div_mul_left _ _ (ne_of_gt card_G_pos)]
        exact hsqrt4 _ (hfour3 k₁)
      have h2 :
          (∑ ab : 𝔽₂ n × 𝔽₂ n,
            Real.sqrt (Real.sqrt (maxFourSq W (partIndicator π₁ i₂) ab.1))) /
          (Fintype.card (𝔽₂ n) : ℝ) ^ 2 ≤ Real.sqrt η := by
        rw [Fintype.sum_prod_type]
        simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
        rw [sq, mul_div_mul_left _ _ (ne_of_gt card_G_pos)]
        exact hsqrt4 _ (hfour1 i₂)
      have h3 :
          (∑ ab : 𝔽₂ n × 𝔽₂ n,
            Real.sqrt (Real.sqrt (maxFourSq W (partIndicator π₂ j₂) ab.2))) /
          (Fintype.card (𝔽₂ n) : ℝ) ^ 2 ≤ Real.sqrt η := by
        rw [Fintype.sum_prod_type]
        simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [sq, mul_div_mul_left _ _ (ne_of_gt card_G_pos)]
        exact hsqrt4 _ (hfour2 j₂)
      linarith only [h1, h2, h3]
    let E6 : (𝔽₂ n × 𝔽₂ n) → (Fin M × Fin M × Fin M × Fin M × Fin M × Fin M) → ℝ :=
      fun ab t =>
        Real.sqrt (Real.sqrt (maxFourSq W (partIndicator π₃ t.2.2.2.2.1) (ab.1 + ab.2))) +
        Real.sqrt (Real.sqrt (maxFourSq W (partIndicator π₁ t.2.1) ab.1)) +
        Real.sqrt (Real.sqrt (maxFourSq W (partIndicator π₂ t.2.2.2.1) ab.2))
    have hsw :
        (∑ ab : 𝔽₂ n × 𝔽₂ n, err6 ab.1 ab.2) / (Fintype.card (𝔽₂ n) : ℝ) ^ 2 =
        ∑ t : Fin M × Fin M × Fin M × Fin M × Fin M × Fin M,
          (∑ ab : 𝔽₂ n × 𝔽₂ n, E6 ab t) / (Fintype.card (𝔽₂ n) : ℝ) ^ 2 := by
      rw [← Finset.sum_div]
      refine congrArg (· / _) ?_
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ab _ => ?_
      dsimp only [err6, E6]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
    rw [hsw]
    calc
      ∑ t : Fin M × Fin M × Fin M × Fin M × Fin M × Fin M,
          (∑ ab : 𝔽₂ n × 𝔽₂ n, E6 ab t) / (Fintype.card (𝔽₂ n) : ℝ) ^ 2
        ≤ ∑ _t : Fin M × Fin M × Fin M × Fin M × Fin M × Fin M, 3 * Real.sqrt η :=
          Finset.sum_le_sum fun t _ => hterm_ab t.2.1 t.2.2.2.1 t.2.2.2.2.1
      _ = 3 * (M : ℝ) ^ 6 * Real.sqrt η := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul]
          ring
  have hjensen :
      (α - (M : ℝ) ^ 3 * η) ^ 4 ≤
        (∑ ab : 𝔽₂ n × 𝔽₂ n, (alphaBlock W π₁ π₂ π₃ f ab) ^ 4) /
          (Fintype.card (𝔽₂ n) : ℝ) ^ 2 := by
    have hpow : (α - (M : ℝ) ^ 3 * η) ^ 4 ≤
        ((∑ ab : 𝔽₂ n × 𝔽₂ n, alphaBlock W π₁ π₂ π₃ f ab) /
          (Fintype.card (𝔽₂ n) : ℝ) ^ 2) ^ 4 :=
      pow_le_pow_left₀ hnonneg hαBlock_avg 4
    have hj := jensen_pow4 (alphaBlock W π₁ π₂ π₃ f)
    rw [Fintype.card_prod, Nat.cast_mul, ← sq] at hj
    exact hpow.trans hj
  change _ ≤ cornerAvg W fStr fStr fStr
  rw [hrew_c]
  have havg_block :
      (∑ ab : 𝔽₂ n × 𝔽₂ n, ((alphaBlock W π₁ π₂ π₃ f ab) ^ 4 / 256 - err6 ab.1 ab.2)) /
        (Fintype.card (𝔽₂ n) : ℝ) ^ 2 ≤
      (∑ ab : 𝔽₂ n × 𝔽₂ n,
        (∑ u : W, ∑ v : W, ∑ d : W,
          fStr (ab.1 + u.1, ab.2 + v.1) *
          fStr (ab.1 + (u.1 + d.1), ab.2 + v.1) *
          fStr (ab.1 + u.1, ab.2 + (v.1 + d.1))) / (Fintype.card W : ℝ) ^ 3) /
      (Fintype.card (𝔽₂ n) : ℝ) ^ 2 := by
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    exact Finset.sum_le_sum fun ab _ => blockCorner_ge_triforce W π₁ π₂ π₃ f hf ab.1 ab.2
  have hsplit_avg :
      (∑ ab : 𝔽₂ n × 𝔽₂ n, ((alphaBlock W π₁ π₂ π₃ f ab) ^ 4 / 256 - err6 ab.1 ab.2)) /
        (Fintype.card (𝔽₂ n) : ℝ) ^ 2 =
      ((∑ ab : 𝔽₂ n × 𝔽₂ n, (alphaBlock W π₁ π₂ π₃ f ab) ^ 4) / (Fintype.card (𝔽₂ n) : ℝ) ^ 2) /
        256 -
      (∑ ab : 𝔽₂ n × 𝔽₂ n, err6 ab.1 ab.2) / (Fintype.card (𝔽₂ n) : ℝ) ^ 2 := by
    rw [Finset.sum_sub_distrib, sub_div, ← Finset.sum_div, div_right_comm]
  rw [hsplit_avg] at havg_block
  linarith only [havg_block, hjensen, herr6_avg]

lemma cornerAvg_ge_alpha4_over_512 (f : 𝔽₂ n × 𝔽₂ n → ℝ)
    (hf : ∀ p, 0 ≤ f p ∧ f p ≤ 1) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hdens : α ≤ (∑ p : 𝔽₂ n × 𝔽₂ n, f p) / (Fintype.card (𝔽₂ n) : ℝ) ^ 2) :
    let ε := α ^ 4 / 10000
    ∃ W : AddSubgroup (𝔽₂ n),
      Fintype.card (𝔽₂ n ⧸ W) ≤ finalIdxBound ε ∧
      α ^ 4 / 512 ≤ cornerAvg W f f f := by
  intro ε
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 := by
    have : α ^ 4 < 1 := pow_lt_one₀ (le_of_lt hα0) hα1 (by norm_num)
    dsimp only [ε]; linarith
  rcases exists_regular_decomposition f hf hε_pos with
    ⟨M, π₁, π₂, π₃, W, hM1, hWidx, hbox12, hbox23, hbox13, hfour1, hfour2, hfour3⟩
  refine ⟨W, hWidx, ?_⟩
  have hbox_err := cornerAvg_box_err W π₁ π₂ π₃ f hf hε_pos hbox12 hbox23 hbox13
  set η : ℝ := etaOf ε M
  have hη_pos : 0 < η := etaOf_pos hε_pos M
  have hM_eq : (max 1 M : ℝ) = (M : ℝ) := by exact_mod_cast max_eq_right hM1
  have hη_sqrt : Real.sqrt η = ε / (10 * (M : ℝ) ^ 6) := by
    have hη_eq : η = (ε / (10 * (M : ℝ) ^ 6)) ^ 2 := by
      dsimp only [η, etaOf]; rw [hM_eq]; ring
    rw [hη_eq, Real.sqrt_sq (by positivity)]
  have hM3η : (M : ℝ) ^ 3 * η ≤ ε / 100 := by
    have hM1R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    have hM9 : (1 : ℝ) ≤ (M : ℝ) ^ 9 := one_le_pow₀ hM1R
    have hη_eq : η = ε ^ 2 / (100 * (M : ℝ) ^ 12) := by dsimp only [η, etaOf]; rw [hM_eq]
    rw [hη_eq]
    have h1 : (M : ℝ) ^ 3 * (ε ^ 2 / (100 * (M : ℝ) ^ 12)) = ε ^ 2 / (100 * (M : ℝ) ^ 9) := by
      have hMne : (M : ℝ) ≠ 0 := by linarith
      field_simp
    rw [h1]
    have h2 : ε ^ 2 ≤ ε := by nlinarith only [hε_pos, hε_le]
    have h3 : ε ^ 2 / (100 * (M : ℝ) ^ 9) ≤ ε / (100 * 1) :=
      div_le_div₀ (by positivity) h2 (by norm_num) (by linarith)
    linarith
  have hαBlock_avg := alphaBlock_avg_ge W π₁ π₂ π₃ f hf hη_pos hdens hfour3
  have h1 : (9 / 10) * α ≤ α - (M : ℝ) ^ 3 * η := by
    have hε_le_α : ε ≤ α := by
      have h3 : α ^ 3 ≤ 1 := le_of_lt (pow_lt_one₀ (le_of_lt hα0) hα1 (by norm_num))
      dsimp only [ε]
      have : α ^ 4 = α * α ^ 3 := by ring
      nlinarith only [hα0, h3, this]
    linarith only [hM3η, hε_le_α, hα0]
  have hnonneg : 0 ≤ α - (M : ℝ) ^ 3 * η := by linarith only [h1, hα0]
  have hcorner_str :=
    cornerAvg_condExp_ge W π₁ π₂ π₃ f hf hη_pos hnonneg hαBlock_avg hfour1 hfour2 hfour3
  have h2 : ((9 / 10) * α) ^ 4 ≤ (α - (M : ℝ) ^ 3 * η) ^ 4 :=
    pow_le_pow_left₀ (by positivity) h1 4
  have h3 : 3 * (M : ℝ) ^ 6 * Real.sqrt η = (3 / 10) * ε := by
    rw [hη_sqrt]
    have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have h4 : α ^ 4 / 512 ≤ ((9 / 10) * α) ^ 4 / 256 - (3 / 10) * ε - 3 * ε := by
    have h94 : ((9 / 10 : ℝ) * α) ^ 4 = (6561 / 10000) * α ^ 4 := by ring
    rw [h94]
    dsimp only [ε]
    have : 0 ≤ α ^ 4 := by positivity
    linarith only [this]
  have h5 := (abs_le.mp hbox_err).1
  linarith only [h2, h3, h4, h5, hcorner_str]

end SubspaceFourier

/- ## Section B7: `ValidExponent 4` and final assembly (`Green19.C = 4`) -/

section FinalAssembly

open scoped Classical

lemma validExponent_four : ValidExponent 4 := by
  refine ⟨1 / 1024, by norm_num, ?_⟩
  intro α hα0 hα1
  let ε : ℝ := α ^ 4 / 10000
  let B : ℕ := finalIdxBound ε
  let M₀ : ℕ := max 2 (Nat.ceil (1024 / α ^ 4) + 1)
  rw [Filter.eventually_atTop]
  refine ⟨B * M₀, ?_⟩
  intro n hn A N hA
  have hN_pos : 0 < N := by
    dsimp only [N]
    rw [f2_card]
    positivity
  let f : 𝔽₂ n × 𝔽₂ n → ℝ := fun p => if p ∈ A then 1 else 0
  have hf : ∀ p, 0 ≤ f p ∧ f p ≤ 1 := fun p => by
    dsimp only [f]; split_ifs <;> norm_num
  have hsum_f : ∑ p : 𝔽₂ n × 𝔽₂ n, f p = (A.card : ℝ) := by
    simp only [f, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hdens : α ≤ (∑ p : 𝔽₂ n × 𝔽₂ n, f p) / (Fintype.card (𝔽₂ n) : ℝ) ^ 2 := by
    rw [hsum_f, le_div_iff₀ (sq_pos_of_pos hN_pos)]
    exact hA
  rcases cornerAvg_ge_alpha4_over_512 f hf hα0 hα1 hdens with ⟨W, hWidx, hcorner⟩
  have hB_pos : 0 < B := by
    have hq_pos : 0 < Fintype.card (𝔽₂ n ⧸ W) := Fintype.card_pos
    exact lt_of_lt_of_le hq_pos hWidx
  have hBM_le : B * M₀ ≤ Fintype.card (𝔽₂ n) := by
    rw [f2_card]
    exact le_trans hn (le_of_lt Nat.lt_two_pow_self)
  have hW_ge_M0 : M₀ ≤ Fintype.card W := by
    have hmul : Fintype.card (𝔽₂ n ⧸ W) * Fintype.card W = Fintype.card (𝔽₂ n) :=
      card_quot_mul_card_W W
    have h1 : B * M₀ ≤ B * Fintype.card W := by
      calc
        B * M₀ ≤ Fintype.card (𝔽₂ n) := hBM_le
        _ = Fintype.card (𝔽₂ n ⧸ W) * Fintype.card W := hmul.symm
        _ ≤ B * Fintype.card W := Nat.mul_le_mul_right _ hWidx
    exact Nat.le_of_mul_le_mul_left h1 hB_pos
  have hW_ge2 : 2 ≤ Fintype.card W := le_trans (le_max_left _ _) hW_ge_M0
  have hW_ge_ceil : 1024 / α ^ 4 ≤ (Fintype.card W : ℝ) := by
    have h1 : Nat.ceil (1024 / α ^ 4) ≤ Fintype.card W := by
      have h2 : Nat.ceil (1024 / α ^ 4) + 1 ≤ M₀ := le_max_right _ _
      omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hW_pos : (0 : ℝ) < (Fintype.card W : ℝ) := card_W_pos W
  have h1_le : (1 : ℝ) ≤ (Fintype.card W : ℝ) * (α ^ 4 / 1024) := by
    have hα4_pos : 0 < α ^ 4 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hW_ge_ceil (le_of_lt hα4_pos)
    have hdiv : 1024 / α ^ 4 * α ^ 4 = 1024 := div_mul_cancel₀ _ (ne_of_gt hα4_pos)
    linarith only [hmul, hdiv]
  have hS_eq : ∀ d : W,
      ∑ x : 𝔽₂ n, ∑ y : 𝔽₂ n, f (x, y) * f (x + d.1, y) * f (x, y + d.1) =
        ((S d.1 A).card : ℝ) := by
    intro d
    rw [← Fintype.sum_prod_type']
    have hpt : ∀ p : 𝔽₂ n × 𝔽₂ n,
        f (p.1, p.2) * f (p.1 + d.1, p.2) * f (p.1, p.2 + d.1) =
          if p ∈ S d.1 A then (1 : ℝ) else 0 := by
      intro p
      dsimp only [f]
      simp only [S, Green19.IsCorner]
      by_cases h1 : (p.1, p.2) ∈ A <;>
        by_cases h2 : (p.1 + d.1, p.2) ∈ A <;>
        by_cases h3 : (p.1, p.2 + d.1) ∈ A <;>
        simp [h1, h2, h3]
    simp_rw [hpt, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hsum_S :
      (α ^ 4 / 512) * ((Fintype.card W : ℝ) * N ^ 2) ≤ ∑ d : W, ((S d.1 A).card : ℝ) := by
    unfold cornerAvg at hcorner
    simp_rw [hS_eq] at hcorner
    have hden_pos : (0 : ℝ) < (Fintype.card W : ℝ) * N ^ 2 := mul_pos hW_pos (sq_pos_of_pos hN_pos)
    exact (le_div_iff₀ hden_pos).mp hcorner
  let Wnz : Finset W := univ.erase (0 : W)
  have hWnz_sum :
      ((S (0 : W).1 A).card : ℝ) + ∑ d ∈ Wnz, ((S d.1 A).card : ℝ) =
        ∑ d : W, ((S d.1 A).card : ℝ) :=
    Finset.add_sum_erase univ (fun d : W => ((S d.1 A).card : ℝ)) (mem_univ (0 : W))
  have hS0_le : ((S (0 : W).1 A).card : ℝ) ≤ N ^ 2 := by
    have hcard : (S (0 : W).1 A).card ≤ Fintype.card (𝔽₂ n) ^ 2 := by
      calc
        (S (0 : W).1 A).card ≤ Fintype.card (𝔽₂ n × 𝔽₂ n) := Finset.card_le_univ _
        _ = Fintype.card (𝔽₂ n) ^ 2 := by rw [Fintype.card_prod, sq]
    dsimp only [N]
    exact_mod_cast hcard
  have hWnz_card : Wnz.card = Fintype.card W - 1 := by
    dsimp only [Wnz]
    rw [Finset.card_erase_of_mem (mem_univ (0 : W)), Finset.card_univ]
  have hWnz_ne : Wnz.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have : Wnz.card = 0 := by simp [hemp]
    omega
  have hWnz_le : (Wnz.card : ℝ) ≤ (Fintype.card W : ℝ) := by
    exact_mod_cast (by omega : Wnz.card ≤ Fintype.card W)
  have hN2_nn : 0 ≤ N ^ 2 := sq_nonneg N
  have hWnz_lower :
      ∑ _d ∈ Wnz, ((1 / 1024 : ℝ) * α ^ 4 * N ^ 2) ≤ ∑ d ∈ Wnz, ((S d.1 A).card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have h1 : (1 : ℝ) * N ^ 2 ≤ ((Fintype.card W : ℝ) * (α ^ 4 / 1024)) * N ^ 2 :=
      mul_le_mul_of_nonneg_right h1_le hN2_nn
    have h2 : (Wnz.card : ℝ) * ((1 / 1024 : ℝ) * α ^ 4 * N ^ 2) ≤
        (Fintype.card W : ℝ) * ((1 / 1024 : ℝ) * α ^ 4 * N ^ 2) :=
      mul_le_mul_of_nonneg_right hWnz_le (by positivity)
    have hring1 : (α ^ 4 / 512) * ((Fintype.card W : ℝ) * N ^ 2) =
        2 * ((Fintype.card W : ℝ) * ((1 / 1024 : ℝ) * α ^ 4 * N ^ 2)) := by ring
    have hring2 : ((Fintype.card W : ℝ) * (α ^ 4 / 1024)) * N ^ 2 =
        (Fintype.card W : ℝ) * ((1 / 1024 : ℝ) * α ^ 4 * N ^ 2) := by ring
    linarith only [hsum_S, hWnz_sum, hS0_le, h1, h2, hring1, hring2]
  have hex : ∃ d ∈ Wnz, (1 / 1024 : ℝ) * α ^ 4 * N ^ 2 ≤ ((S d.1 A).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hlt := Finset.sum_lt_sum_of_nonempty hWnz_ne hall
    linarith only [hWnz_lower, hlt]
  rcases hex with ⟨d, hd_mem, hd_ge⟩
  have hd_ne : d.1 ≠ 0 := by
    intro h0
    have hd0 : d = 0 := Subtype.ext h0
    exact (Finset.mem_erase.mp hd_mem).1 hd0
  refine ⟨d.1, hd_ne, ?_⟩
  have hpow : α ^ (4 : ℝ) = α ^ (4 : ℕ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hpow]
  exact hd_ge

lemma green_19_proof : Green19.C = 4 := by
  unfold Green19.C
  apply le_antisymm
  · refine csInf_le ⟨4, ?_⟩ validExponent_four
    intro c hc
    by_contra hlt
    exact not_validExponent_of_lt_four (not_le.mp hlt) hc
  · refine le_csInf ⟨4, validExponent_four⟩ ?_
    intro c hc
    by_contra hlt
    exact not_validExponent_of_lt_four (not_le.mp hlt) hc

end FinalAssembly

end Green19Proof

theorem OMA.solution : type_of% @Green19.green_19 :=
  Green19Proof.green_19_proof
