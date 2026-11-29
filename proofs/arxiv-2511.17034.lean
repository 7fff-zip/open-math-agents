import OMAStatements.S_arxiv_2511_17034
import Mathlib

/-!
# Type C rectangular Hall-Littlewood affine dual Jacobi-Trudi identities

Proves both rectangular Type C affine dual Jacobi-Trudi identities
(`s = 0` with half-period `k + 1` and `s = t` with parity-restricted
half-period `k`) over rational functions `Coeff n` by decomposing the
signed-variable Hall-Littlewood sum via rational-function partial
fractions, determinant expansion, involution cancellation on bad index
tuples, and signed row-reversal / parity halving.
-/

namespace OMA_2511_17034

open OMA.S_arxiv_2511_17034

section Helpers

lemma mvPoly_eval_ne_zero {n : ℕ} (p : MvPolynomial (Option (Fin n)) ℚ)
    (f : Option (Fin n) → ℚ) (hf : MvPolynomial.eval f p ≠ 0) :
    algebraMap (MvPolynomial (Option (Fin n)) ℚ) (Coeff n) p ≠ 0 := by
  intro h
  have hp : p = 0 := (FaithfulSMul.algebraMap_injective
    (MvPolynomial (Option (Fin n)) ℚ) (Coeff n)) (by simpa using h)
  rw [hp, map_zero] at hf
  exact hf rfl

lemma var_ne_zero {n : ℕ} (j : Option (Fin n)) : variableAt j ≠ 0 := by
  apply mvPoly_eval_ne_zero (MvPolynomial.X j) (fun _ => 2)
  simp

lemma x_ne_zero {n : ℕ} (i : Fin n) : variableAt (some i) ≠ 0 := var_ne_zero (some i)

lemma y_ne_zero {n : ℕ} (b : Bool) (i : Fin n) :
    (if b then (variableAt (some i))⁻¹ else variableAt (some i)) ≠ 0 := by
  cases b
  · simpa using x_ne_zero i
  · simpa using inv_ne_zero (x_ne_zero i)

lemma t_ne_zero {n : ℕ} : variableAt (none : Option (Fin n)) ≠ 0 := var_ne_zero none

lemma one_sub_x_sq_ne_zero {n : ℕ} (i : Fin n) :
    1 - (variableAt (some i)) ^ 2 ≠ 0 := by
  have h : algebraMap (MvPolynomial (Option (Fin n)) ℚ) (Coeff n)
      (1 - (MvPolynomial.X (some i)) ^ 2) = 1 - (variableAt (some i)) ^ 2 := by
    simp [variableAt]
  rw [← h]
  apply mvPoly_eval_ne_zero _ (fun _ => 2)
  norm_num

lemma one_sub_y_sq_ne_zero {n : ℕ} (b : Bool) (i : Fin n) :
    1 - (if b then (variableAt (some i))⁻¹ else variableAt (some i)) ^ 2 ≠ 0 := by
  cases b
  · simpa using one_sub_x_sq_ne_zero i
  · simp only [↓reduceIte]
    have hx := x_ne_zero i
    have hsq := one_sub_x_sq_ne_zero i
    have heq : 1 - (variableAt (some i))⁻¹ ^ 2 =
        -(1 - (variableAt (some i)) ^ 2) / (variableAt (some i)) ^ 2 := by
      field_simp [hx]
      ring
    rw [heq]
    exact div_ne_zero (neg_ne_zero.mpr hsq) (pow_ne_zero 2 hx)

lemma x_sub_x_ne_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    variableAt (some i) - variableAt (some j) ≠ 0 := by
  have h : algebraMap (MvPolynomial (Option (Fin n)) ℚ) (Coeff n)
      (MvPolynomial.X (some i) - MvPolynomial.X (some j)) =
      variableAt (some i) - variableAt (some j) := by
    simp [variableAt]
  rw [← h]
  apply mvPoly_eval_ne_zero _ (fun k => match k with | none => 2 | some m => (m.val : ℚ) + 2)
  simp only [map_sub, MvPolynomial.eval_X]
  intro heq
  have : i.val = j.val := by
    have : (i.val : ℚ) = (j.val : ℚ) := by linarith
    exact Nat.cast_injective this
  exact hij (Fin.ext this)

lemma one_sub_x_mul_x_ne_zero {n : ℕ} (i j : Fin n) :
    1 - variableAt (some i) * variableAt (some j) ≠ 0 := by
  have h : algebraMap (MvPolynomial (Option (Fin n)) ℚ) (Coeff n)
      (1 - MvPolynomial.X (some i) * MvPolynomial.X (some j)) =
      1 - variableAt (some i) * variableAt (some j) := by
    simp [variableAt]
  rw [← h]
  apply mvPoly_eval_ne_zero _ (fun _ => 2)
  norm_num

lemma one_sub_y_mul_y_ne_zero {n : ℕ} (bi bj : Bool) {i j : Fin n} (hij : i ≠ j) :
    1 - (if bi then (variableAt (some i))⁻¹ else variableAt (some i)) *
        (if bj then (variableAt (some j))⁻¹ else variableAt (some j)) ≠ 0 := by
  have hxi := x_ne_zero i
  have hxj := x_ne_zero j
  have hsub := x_sub_x_ne_zero hij
  have hsub' : variableAt (some j) - variableAt (some i) ≠ 0 := by
    intro h; apply hsub; linear_combination -h
  have hprod := one_sub_x_mul_x_ne_zero i j
  cases bi <;> cases bj <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact hprod
  · have : 1 - variableAt (some i) * (variableAt (some j))⁻¹ =
        (variableAt (some j) - variableAt (some i)) / variableAt (some j) := by
      field_simp [hxj]
    rw [this]; exact div_ne_zero hsub' hxj
  · have : 1 - (variableAt (some i))⁻¹ * variableAt (some j) =
        (variableAt (some i) - variableAt (some j)) / variableAt (some i) := by
      field_simp [hxi]
    rw [this]; exact div_ne_zero hsub hxi
  · have : 1 - (variableAt (some i))⁻¹ * (variableAt (some j))⁻¹ =
        -(1 - variableAt (some i) * variableAt (some j)) / (variableAt (some i) * variableAt (some j)) := by
      field_simp [hxi, hxj]; ring
    rw [this]; exact div_ne_zero (neg_ne_zero.mpr hprod) (mul_ne_zero hxi hxj)

lemma y_sub_y_ne_zero {n : ℕ} (bi bj : Bool) {i j : Fin n} (hij : i ≠ j) :
    (if bi then (variableAt (some i))⁻¹ else variableAt (some i)) -
        (if bj then (variableAt (some j))⁻¹ else variableAt (some j)) ≠ 0 := by
  have hxi := x_ne_zero i
  have hxj := x_ne_zero j
  have hsub := x_sub_x_ne_zero hij
  have hprod := one_sub_x_mul_x_ne_zero i j
  cases bi <;> cases bj <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact hsub
  · have : variableAt (some i) - (variableAt (some j))⁻¹ =
        -(1 - variableAt (some i) * variableAt (some j)) / variableAt (some j) := by
      field_simp [hxj]; ring
    rw [this]; exact div_ne_zero (neg_ne_zero.mpr hprod) hxj
  · have : (variableAt (some i))⁻¹ - variableAt (some j) =
        (1 - variableAt (some i) * variableAt (some j)) / variableAt (some i) := by
      field_simp [hxi]
    rw [this]; exact div_ne_zero hprod hxi
  · have : (variableAt (some i))⁻¹ - (variableAt (some j))⁻¹ =
        -(variableAt (some i) - variableAt (some j)) / (variableAt (some i) * variableAt (some j)) := by
      field_simp [hxi, hxj]; ring
    rw [this]; exact div_ne_zero (neg_ne_zero.mpr hsub) (mul_ne_zero hxi hxj)

lemma x_mul_zpow {F : Type*} [Field F] {x : F} (hx : x ≠ 0) (m : ℤ) :
    x * x ^ m = x ^ (m + 1) := by
  rw [mul_comm, zpow_add_one₀ hx]

lemma x_inv_mul_zpow {F : Type*} [Field F] {x : F} (hx : x ≠ 0) (m : ℤ) :
    x⁻¹ * x ^ m = x ^ (m - 1) := by
  rw [mul_comm, zpow_sub_one₀ hx]

noncomputable def eta {n : ℕ} (x : Fin n → Coeff n) (i : Fin n) (m : ℤ) : Coeff n :=
  x i ^ m - (x i)⁻¹ ^ m

lemma eta_neg {n : ℕ} (x : Fin n → Coeff n) (i : Fin n) (m : ℤ) :
    eta x i (-m) = - eta x i m := by
  simp only [eta, zpow_neg, ← inv_zpow, inv_inv]
  ring

@[simp]
lemma eta_zero {n : ℕ} (x : Fin n → Coeff n) (i : Fin n) : eta x i 0 = 0 := by
  simp [eta]

lemma prod_pair_mul {M : Type*} [CommMonoid M] {n : ℕ} (f : Fin n → M) :
    ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (f i * f j) =
      ∏ i : Fin n, f i ^ (n - 1) := by
  have h1 : ∀ i : Fin n,
      (∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), f i * f j) =
        f i ^ ((Finset.univ.filter (fun j : Fin n => i < j)).card) *
          ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), f j := fun i => by
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  simp_rw [h1, Finset.prod_mul_distrib]
  have hswap : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), f j) =
      ∏ j : Fin n, f j ^ ((Finset.univ.filter (fun i : Fin n => i < j)).card) := by
    have hfilt : ∀ i : Fin n,
        (∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), f j) =
        ∏ j : Fin n, if i < j then f j else 1 := fun i => by rw [Finset.prod_filter]
    simp_rw [hfilt]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Finset.prod_filter, Finset.prod_const]
  rw [hswap, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hcnt : (Finset.univ.filter (fun j : Fin n => i < j)).card +
      (Finset.univ.filter (fun k : Fin n => k < i)).card = n - 1 := by
    have hunion : Finset.univ.filter (fun j : Fin n => i < j) ∪
        Finset.univ.filter (fun k : Fin n => k < i) = Finset.univ.erase i := by
      ext k
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase]
      exact ⟨fun h => ⟨h.elim (fun h1 => (ne_of_lt h1).symm) ne_of_lt, trivial⟩,
        fun h => (lt_or_gt_of_ne h.1).symm⟩
    have hdisj : Disjoint (Finset.univ.filter (fun j : Fin n => i < j))
        (Finset.univ.filter (fun k : Fin n => k < i)) := by
      rw [Finset.disjoint_filter]
      intro k _ h1 h2; omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_fin]
  rw [← pow_add, hcnt]

end Helpers

section Inversions

def invCount {m : ℕ} (f : Fin m → ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1 < p.2 ∧ f p.2 < f p.1).card

private lemma swap_adj_lt {m : ℕ} {i : ℕ} (hi : i + 1 < m) (u v : Fin m)
    (huv : u < v) (hne : ¬ (u = ⟨i, by omega⟩ ∧ v = ⟨i + 1, hi⟩)) :
    Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ u < Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ v := by
  let a : Fin m := ⟨i, by omega⟩
  let b : Fin m := ⟨i + 1, hi⟩
  have hval : ∀ x : Fin m, (Equiv.swap a b x).val =
      if x.val = i then i + 1 else if x.val = i + 1 then i else x.val := by
    intro x
    by_cases hx1 : x.val = i
    · have hxa : x = a := Fin.ext hx1
      subst hxa; simp [a, b]
    · by_cases hx2 : x.val = i + 1
      · have hxb : x = b := Fin.ext hx2
        subst hxb; simp [Equiv.swap_apply_right, a, b, hx1]
      · have hxa : x ≠ a := fun h => hx1 (congrArg Fin.val h)
        have hxb : x ≠ b := fun h => hx2 (congrArg Fin.val h)
        simp [Equiv.swap_apply_of_ne_of_ne hxa hxb, hx1, hx2]
  change (Equiv.swap a b u).val < (Equiv.swap a b v).val
  rw [hval u, hval v]
  have huv' : u.val < v.val := huv
  have hne' : ¬ (u.val = i ∧ v.val = i + 1) := fun h => hne ⟨Fin.ext h.1, Fin.ext h.2⟩
  by_cases hu1 : u.val = i
  · have hu2 : u.val ≠ i + 1 := by omega
    by_cases hv1 : v.val = i
    · omega
    · by_cases hv2 : v.val = i + 1
      · exact absurd (hne ⟨Fin.ext hu1, Fin.ext hv2⟩) (by simp)
      · rw [if_pos hu1, if_neg hv1, if_neg hv2]; omega
  · by_cases hu2 : u.val = i + 1
    · by_cases hv1 : v.val = i
      · omega
      · by_cases hv2 : v.val = i + 1
        · omega
        · rw [if_neg hu1, if_pos hu2, if_neg hv1, if_neg hv2]; omega
    · by_cases hv1 : v.val = i
      · rw [if_neg hu1, if_neg hu2, if_pos hv1]; omega
      · by_cases hv2 : v.val = i + 1
        · rw [if_neg hu1, if_neg hu2, if_neg hv1, if_pos hv2]; omega
        · rw [if_neg hu1, if_neg hu2, if_neg hv1, if_neg hv2]; omega

lemma invCount_swap_adj {m : ℕ} (f : Fin m → ℕ) {i : ℕ} (hi : i + 1 < m)
    (hgt : f ⟨i + 1, hi⟩ < f ⟨i, by omega⟩) :
    invCount (fun k => f (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ k)) + 1 = invCount f := by
  let a : Fin m := ⟨i, by omega⟩
  let b : Fin m := ⟨i + 1, hi⟩
  let s : Equiv.Perm (Fin m) := Equiv.swap a b
  let S1 := (Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1 < p.2 ∧ f (s p.2) < f (s p.1)
  let S2 := (Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1 < p.2 ∧ f p.2 < f p.1
  change S1.card + 1 = S2.card
  let phi : Fin m × Fin m → Fin m × Fin m := fun p => (s p.1, s p.2)
  have hphi_inj : Function.Injective phi := fun p q h =>
    Prod.ext (s.injective (Prod.ext_iff.mp h).1) (s.injective (Prod.ext_iff.mp h).2)
  have hss : ∀ x, s (s x) = x := by
    intro x
    by_cases hxa : x = a
    · subst hxa; simp [s]
    · by_cases hxb : x = b
      · subst hxb; simp [s]
      · simp [s, Equiv.swap_apply_of_ne_of_ne hxa hxb]
  have hbij : Finset.image phi S1 = S2.erase (a, b) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, Prod.ext_iff, S1, S2, phi]
    constructor
    · rintro ⟨⟨p1, p2⟩, ⟨hp, hfp⟩, hsp1, hsp2⟩
      have hne : ¬ (u = a ∧ v = b) := by
        rintro ⟨rfl, rfl⟩
        have hp1 : p1 = b := by
          have := congrArg s hsp1
          simpa [s, hss p1] using this
        have hp2 : p2 = a := by
          have := congrArg s hsp2
          simpa [s, hss p2] using this
        have hlt : p1.val < p2.val := hp
        rw [hp1, hp2] at hlt
        have ha' : a.val = i := rfl
        have hb' : b.val = i + 1 := rfl
        omega
      refine ⟨fun h => hne (Prod.ext_iff.mp h), ?_, by rw [← hsp1, ← hsp2]; exact hfp⟩
      rw [← hsp1, ← hsp2]
      refine swap_adj_lt hi p1 p2 hp ?_
      rintro ⟨hp1, hp2⟩
      have hbad : f a < f b := by
        simpa [s, hp1, hp2, a, b] using hfp
      exact absurd hbad (not_lt_of_gt hgt)
    · rintro ⟨hne, huv, hfuv⟩
      refine ⟨(s u, s v), ⟨swap_adj_lt hi u v huv (fun h => hne (Prod.ext h.1 h.2)),
        by simp [s, hss, hfuv]⟩, hss u, hss v⟩
  have hab : (a, b) ∈ S2 := by
    simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by simp [a, b, Fin.lt_def], hgt⟩
  rw [← Finset.card_image_of_injective S1 hphi_inj, hbij, Finset.card_erase_of_mem hab]
  have hpos : 0 < S2.card := Finset.card_pos.mpr ⟨(a, b), hab⟩
  omega

lemma strictMono_fin_perm_eq_id {m : ℕ} (σ : Equiv.Perm (Fin m)) (hmono : StrictMono σ) :
    σ = 1 := by
  have hle : ∀ i : Fin m, i.val ≤ (σ i).val := by
    intro i
    induction hi : i.val using Nat.strong_induction_on generalizing i with
    | h k ih =>
      rcases k with _ | k'
      · omega
      · have hk' : k' < m := by omega
        have hlt := hmono (by simp [Fin.lt_def]; omega : (⟨k', hk'⟩ : Fin m) < i)
        have hih := ih k' (by omega) ⟨k', hk'⟩ rfl
        change (σ ⟨k', hk'⟩).val < (σ i).val at hlt
        omega
  have hsum : ∑ i : Fin m, i.val = ∑ i : Fin m, (σ i).val :=
    (Fintype.sum_bijective σ σ.bijective _ _ fun _ => rfl).symm
  have heq : ∀ i ∈ Finset.univ, i.val = (σ i).val :=
    (Finset.sum_eq_sum_iff_of_le (fun i _ => hle i)).mp hsum
  ext i
  exact (heq i (Finset.mem_univ i)).symm

lemma perm_sign_eq_neg_one_pow_invCount {m : ℕ} :
    ∀ (k : ℕ) (σ : Equiv.Perm (Fin m)), invCount (fun i => (σ i).val) = k →
      (Equiv.Perm.sign σ : ℤ) = (-1 : ℤ) ^ k
  | 0, σ, hk => by
    have hmono : StrictMono σ := by
      intro a b hab
      by_contra hle
      have hlt : (σ b).val < (σ a).val := by
        have : σ a ≠ σ b := fun heq => absurd (σ.injective heq) (ne_of_lt hab)
        exact lt_of_le_of_ne (not_lt.mp hle) (Fin.val_ne_of_ne this.symm)
      have hmem : (a, b) ∈ (Finset.univ : Finset (Fin m × Fin m)).filter
          fun p => p.1 < p.2 ∧ (σ p.2).val < (σ p.1).val := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hab, hlt⟩
      have : 0 < invCount (fun i => (σ i).val) := Finset.card_pos.mpr ⟨(a, b), hmem⟩
      omega
    rw [strictMono_fin_perm_eq_id σ hmono]
    simp
  | k + 1, σ, hk => by
    have hex : ∃ i : ℕ, ∃ hi : i + 1 < m, (σ ⟨i + 1, hi⟩).val < (σ ⟨i, by omega⟩).val := by
      by_contra hno
      push Not at hno
      have hmono : StrictMono σ := by
        intro a b hab
        have hle : (σ a).val ≤ (σ b).val := by
          have : ∀ d (ha : a.val + d < m), (σ a).val ≤ (σ ⟨a.val + d, ha⟩).val := by
            intro d
            induction d with
            | zero => intro ha; simp
            | succ d ih =>
              intro ha
              have ha' : a.val + d < m := by omega
              exact (ih ha').trans (hno (a.val + d) ha)
          have hb : a.val + (b.val - a.val) < m := by
            have : a.val < b.val := hab
            omega
          have heq : (⟨a.val + (b.val - a.val), hb⟩ : Fin m) = b := by
            ext; change a.val + (b.val - a.val) = b.val; have : a.val < b.val := hab; omega
          simpa [heq] using this (b.val - a.val) hb
        exact lt_of_le_of_ne hle (fun heq => ne_of_lt hab (σ.injective heq))
      rw [strictMono_fin_perm_eq_id σ hmono] at hk
      have h0 : invCount (fun i : Fin m => ((1 : Equiv.Perm (Fin m)) i).val) = 0 := by
        rw [invCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p _
        simp only [Equiv.Perm.coe_one, id_eq, not_and, not_lt]
        intro h1
        exact le_of_lt h1
      omega
    rcases hex with ⟨i, hi, hgt⟩
    let a : Fin m := ⟨i, by omega⟩
    let b : Fin m := ⟨i + 1, hi⟩
    let τ := σ * Equiv.swap a b
    have hinv : invCount (fun j => (τ j).val) = k := by
      have h1 := invCount_swap_adj (fun j => (σ j).val) hi hgt
      have : (fun j => (τ j).val) = fun j => (σ (Equiv.swap a b j)).val := rfl
      rw [← this] at h1
      omega
    have ih := perm_sign_eq_neg_one_pow_invCount k τ hinv
    have hsig : Equiv.Perm.sign σ = - Equiv.Perm.sign τ := by
      have hne : a ≠ b := by simp [a, b, Fin.ext_iff]
      simp [τ, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hne]
    rw [hsig, Units.val_neg, ih, pow_succ']
    ring

lemma sign_finRev (n : ℕ) :
    (Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) = (-1 : ℤ) ^ (n * (n - 1) / 2) := by
  have h := perm_sign_eq_neg_one_pow_invCount _ (Fin.revPerm (n := n)) rfl
  rw [h]
  congr 1
  have hfilter : (Finset.univ : Finset (Fin n × Fin n)).filter
      (fun p => p.1 < p.2 ∧ (Fin.revPerm p.2).val < (Fin.revPerm p.1).val) =
      (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.revPerm_apply, Fin.val_rev]
    constructor
    · intro h; exact h.1
    · intro hij; exact ⟨hij, by omega⟩
  rw [invCount, hfilter]
  have hsum : ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)).card =
      ∑ j : Fin n, j.val := by
    have hcard_eq : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).card =
        ∑ j : Fin n, (Finset.univ.filter (fun i : Fin n => i < j)).card := by
      let S := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)
      have hpart : S.card = ∑ j : Fin n, (S.filter (fun p => p.2 = j)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext ⟨i, j⟩; simp [S]
        · intro j1 _ j2 _ hne
          exact Finset.disjoint_left.mpr fun p h1 h2 => by
            simp only [Finset.mem_filter] at h1 h2
            exact hne (h1.2.symm.trans h2.2)
      rw [hpart]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro ⟨i, j'⟩ hp
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp.2 ▸ hp.1
      · intro ⟨i1, j1⟩ h1 ⟨i2, j2⟩ h2 hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at h1 h2
        ext
        · exact congrArg Fin.val hi
        · exact congrArg Fin.val (h1.2.trans h2.2.symm)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨(i, j), by simp [S, hi], rfl⟩
    rw [hcard_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (Finset.univ.filter (fun i : Fin n => i < j)).card =
        (Finset.univ : Finset (Fin j.val)).card := by
      refine Finset.card_bij
          (fun (i : Fin n) hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin j.val))
          ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i1 _ i2 _ h; exact Fin.ext (Fin.mk.inj h)
      · intro ⟨k, hk⟩ _
        exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
    rw [hj, Finset.card_fin]
  rw [hsum, Fin.sum_univ_eq_sum_range (fun x : ℕ => x), Finset.sum_range_id]

end Inversions

section VandermondePoly

open Polynomial

lemma det_poly_eval_eq_vandermonde {R : Type*} [CommRing R] {n : ℕ}
    (P : Fin n → Polynomial R) (hdeg : ∀ j, (P j).natDegree ≤ j.val) (v : Fin n → R) :
    (Matrix.of fun i j : Fin n => (P j).eval (v i)).det =
      (∏ j : Fin n, (P j).coeff j.val) * (Matrix.vandermonde v).det := by
  let T : Matrix (Fin n) (Fin n) R := Matrix.of fun r j => (P j).coeff r.val
  have hmul : (Matrix.of fun i j : Fin n => (P j).eval (v i)) = Matrix.vandermonde v * T := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.vandermonde_apply, T]
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_of_le_of_lt (hdeg j) j.isLt)]
    rw [← Fin.sum_univ_eq_sum_range (fun r => (P j).coeff r * v i ^ r)]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  have hT : T.IsUpperTriangular := by
    intro r j hr
    simp only [T, Matrix.of_apply]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg j) hr)
  rw [hmul, Matrix.det_mul, Matrix.det_of_isUpperTriangular hT, mul_comm]
  congr 1

noncomputable def chebU {R : Type*} [CommRing R] : ℕ → Polynomial R
  | 0 => 1
  | 1 => X
  | m + 2 => X * chebU (m + 1) - chebU m

lemma chebU_natDegree_le {R : Type*} [CommRing R] :
    ∀ m : ℕ, (chebU (R := R) m).natDegree ≤ m
  | 0 => by simp [chebU]
  | 1 => by simp [chebU]; exact natDegree_X_le
  | m + 2 => by
    rw [chebU]
    have h1 := natDegree_mul_le (p := (X : Polynomial R)) (q := chebU (R := R) (m + 1))
    have h2 := chebU_natDegree_le (R := R) (m + 1)
    have h3 := chebU_natDegree_le (R := R) m
    have hX : (X : Polynomial R).natDegree ≤ 1 := natDegree_X_le
    exact (natDegree_sub_le _ _).trans (max_le (h1.trans (by omega)) (by omega))

lemma chebU_coeff_self {R : Type*} [CommRing R] :
    ∀ m : ℕ, (chebU (R := R) m).coeff m = 1
  | 0 => by simp [chebU]
  | 1 => by simp [chebU]
  | m + 2 => by
    rw [chebU, coeff_sub, coeff_X_mul]
    have hm : (chebU (R := R) m).coeff (m + 2) = 0 :=
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (chebU_natDegree_le (R := R) m) (by omega))
    rw [hm, sub_zero]
    exact chebU_coeff_self (R := R) (m + 1)

lemma chebU_eval_eta {F : Type*} [Field F] (x : F) (hx : x ≠ 0) :
    ∀ m : ℕ, (chebU (R := F) m).eval (x + x⁻¹) * (x - x⁻¹) =
      x ^ ((m : ℤ) + 1) - x⁻¹ ^ ((m : ℤ) + 1)
  | 0 => by simp [chebU]
  | 1 => by
    simp only [chebU, eval_X]
    have h : (x + x⁻¹) * (x - x⁻¹) = x ^ 2 - (x⁻¹) ^ 2 := by ring
    rw [h]
    norm_cast
  | m + 2 => by
    rw [chebU, eval_sub, eval_mul, eval_X, sub_mul, mul_assoc]
    rw [chebU_eval_eta x hx (m + 1), chebU_eval_eta x hx m]
    have ha : ∀ a : ℤ, (x + x⁻¹) * (x ^ a - x⁻¹ ^ a) - (x ^ (a - 1) - x⁻¹ ^ (a - 1)) =
        x ^ (a + 1) - x⁻¹ ^ (a + 1) := by
      intro a
      have hx' : x⁻¹ ≠ 0 := inv_ne_zero hx
      rw [zpow_add₀ hx, zpow_add₀ hx', zpow_sub_one₀ hx, zpow_sub_one₀ hx']
      simp only [zpow_one, inv_inv]
      ring
    have := ha ((m : ℤ) + 2)
    push_cast at this ⊢
    convert this using 2 <;> ring_nf

noncomputable def polyD {R : Type*} [CommRing R] (t : R) : ℕ → Polynomial R
  | 0 => C 2
  | 1 => X
  | m + 2 => X * polyD t (m + 1) - C t * polyD t m

lemma polyD_natDegree_le {R : Type*} [CommRing R] (t : R) :
    ∀ m : ℕ, (polyD t m).natDegree ≤ m
  | 0 => by simp [polyD]
  | 1 => by simp [polyD]; exact natDegree_X_le
  | m + 2 => by
    rw [polyD]
    have h1 := natDegree_mul_le (p := (X : Polynomial R)) (q := polyD t (m + 1))
    have h2 := polyD_natDegree_le t (m + 1)
    have h3 := natDegree_C_mul_le t (polyD t m)
    have h4 := polyD_natDegree_le t m
    have hX : (X : Polynomial R).natDegree ≤ 1 := natDegree_X_le
    exact (natDegree_sub_le _ _).trans (max_le (h1.trans (by omega)) (h3.trans (by omega)))

lemma polyD_coeff_self {R : Type*} [CommRing R] (t : R) :
    ∀ m : ℕ, (polyD t m).coeff m = if m = 0 then 2 else 1
  | 0 => by simp [polyD]
  | 1 => by simp [polyD]
  | m + 2 => by
    rw [polyD, coeff_sub, coeff_X_mul, coeff_C_mul]
    have hm : (polyD t m).coeff (m + 2) = 0 :=
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (polyD_natDegree_le t m) (by omega))
    rw [hm, mul_zero, sub_zero]
    have := polyD_coeff_self t (m + 1)
    simpa using this

lemma polyD_eval {F : Type*} [Field F] (t x : F) (hx : x ≠ 0) :
    ∀ m : ℕ, (polyD t m).eval (t * x + x⁻¹) = t ^ m * x ^ m + x⁻¹ ^ m
  | 0 => by simp [polyD]; norm_num
  | 1 => by simp [polyD]
  | m + 2 => by
    rw [polyD, eval_sub, eval_mul, eval_mul, eval_X, eval_C]
    rw [polyD_eval t x hx (m + 1), polyD_eval t x hx m]
    have h1 : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
    calc (t * x + x⁻¹) * (t ^ (m + 1) * x ^ (m + 1) + x⁻¹ ^ (m + 1)) - t * (t ^ m * x ^ m + x⁻¹ ^ m)
      _ = t ^ (m + 2) * x ^ (m + 2) + t ^ (m + 1) * x ^ m * (x * x⁻¹)
          + t * x⁻¹ ^ m * (x * x⁻¹) + x⁻¹ ^ (m + 2) - t ^ (m + 1) * x ^ m - t * x⁻¹ ^ m := by ring
      _ = t ^ (m + 2) * x ^ (m + 2) + x⁻¹ ^ (m + 2) := by rw [h1]; ring

lemma prod_inv_pair_pow {F : Type*} [Field F] {n : ℕ} (x : Fin n → F) (hx : ∀ i, x i ≠ 0) :
    ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (x i)⁻¹ * (x j)⁻¹ =
      ∏ i : Fin n, (x i) ^ (-((n : ℤ) - 1)) := by
  rw [prod_pair_mul (fun i => (x i)⁻¹)]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    rw [inv_pow, ← zpow_natCast, ← zpow_neg]

lemma prod_vandermonde_diff_D {F : Type*} [Field F] {n : ℕ} (t : F)
    (x : Fin n → F) (hx : ∀ i, x i ≠ 0) :
    (Matrix.vandermonde fun i : Fin n => t * x i + (x i)⁻¹).det =
      (∏ i : Fin n, x i ^ (-((n : ℤ) - 1))) *
        ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          (1 - t * x i * x j) * (x i - x j) := by
  rw [Matrix.det_vandermonde]
  have hfilt : ∀ i : Fin n,
      (∏ j ∈ Finset.Ioi i, ((t * x j + (x j)⁻¹) - (t * x i + (x i)⁻¹))) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        ((x i)⁻¹ * (x j)⁻¹) * ((1 - t * x i * x j) * (x i - x j)) := by
    intro i
    have hset : Finset.Ioi i = Finset.univ.filter (fun j : Fin n => i < j) := by
      ext j; simp
    rw [hset]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hxi := hx i
    have hxj := hx j
    field_simp [hxi, hxj]
    ring
  simp_rw [hfilt]
  rw [Finset.prod_congr rfl (fun i _ => Finset.prod_mul_distrib)]
  rw [Finset.prod_mul_distrib, prod_inv_pair_pow x hx]

lemma weylD_det {F : Type*} [Field F] {n : ℕ} (hn : 0 < n) (t : F)
    (x : Fin n → F) (hx : ∀ i, x i ≠ 0) :
    (Matrix.of fun i j : Fin n => t ^ j.val * x i ^ j.val + (x i)⁻¹ ^ j.val).det =
      2 * (∏ i : Fin n, x i ^ (-((n : ℤ) - 1))) *
        ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          (1 - t * x i * x j) * (x i - x j) := by
  have hev : (Matrix.of fun i j : Fin n => t ^ j.val * x i ^ j.val + (x i)⁻¹ ^ j.val) =
      Matrix.of fun i j : Fin n => (polyD t j.val).eval (t * x i + (x i)⁻¹) := by
    ext i j
    exact (polyD_eval t (x i) (hx i) j.val).symm
  rw [hev, det_poly_eval_eq_vandermonde (fun j : Fin n => polyD t j.val)
    (fun j => polyD_natDegree_le t j.val)]
  have hcoeff : (∏ j : Fin n, (polyD t j.val).coeff j.val) = 2 := by
    have h : ∀ j : Fin n, (polyD t j.val).coeff j.val = if j = ⟨0, hn⟩ then 2 else 1 := by
      intro j
      rw [polyD_coeff_self t j.val]
      simp [Fin.ext_iff]
    simp_rw [h]
    simp
  rw [hcoeff, prod_vandermonde_diff_D t x hx]
  ring

end VandermondePoly

section WeylCAndHL

open Polynomial

lemma weylC_det {n : ℕ} (hn : 0 < n) (x : Fin n → Coeff n) (hx : ∀ i, x i ≠ 0) :
    (Matrix.of fun i j : Fin n => eta x i ((n : ℤ) - (j.val : ℤ))).det =
      (-1 : Coeff n) ^ (n * (n - 1) / 2) *
        (∏ i : Fin n, x i ^ (-((n : ℤ) - 1)) * eta x i 1) *
        ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          (1 - x i * x j) * (x i - x j) := by
  let A : Matrix (Fin n) (Fin n) (Coeff n) :=
    Matrix.of fun i j : Fin n => eta x i ((j.val : ℤ) + 1)
  have hrev : (Matrix.of fun i j : Fin n => eta x i ((n : ℤ) - (j.val : ℤ))) =
      A.submatrix id Fin.revPerm := by
    ext i j
    simp only [A, Matrix.submatrix_apply, Matrix.of_apply, id_eq, Fin.revPerm_apply, Fin.val_rev]
    congr 1
    omega
  rw [hrev]
  have hperm : (A.submatrix id (Fin.revPerm (n := n))).det =
      (Equiv.Perm.sign (Fin.revPerm (n := n)) : Coeff n) * A.det := by
    rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute, Matrix.det_transpose]
  have hsig := congrArg (Int.cast (R := Coeff n)) (sign_finRev n)
  push_cast at hsig
  rw [hperm, hsig]
  have hA : A = Matrix.of fun i j : Fin n =>
      eta x i 1 * (chebU (R := Coeff n) j.val).eval (x i + (x i)⁻¹) := by
    ext i j
    simp only [A, Matrix.of_apply]
    have he := (chebU_eval_eta (x i) (hx i) j.val).symm
    have heta1 : eta x i 1 = x i - (x i)⁻¹ := by simp [eta]
    rw [mul_comm, ← heta1] at he
    exact he
  rw [hA]
  have hmul_col : (Matrix.of fun i j : Fin n =>
        eta x i 1 * (chebU (R := Coeff n) j.val).eval (x i + (x i)⁻¹)).det =
      (∏ i : Fin n, eta x i 1) *
        (Matrix.of fun i j : Fin n => (chebU (R := Coeff n) j.val).eval (x i + (x i)⁻¹)).det := by
    simpa using Matrix.det_mul_column (fun i => eta x i 1)
      (Matrix.of fun i j : Fin n => (chebU (R := Coeff n) j.val).eval (x i + (x i)⁻¹))
  rw [hmul_col, det_poly_eval_eq_vandermonde (fun j : Fin n => chebU (R := Coeff n) j.val)
    (fun j => chebU_natDegree_le j.val)]
  have hcoeff1 : (∏ j : Fin n, (chebU (R := Coeff n) j.val).coeff j.val) = 1 := by
    simp_rw [chebU_coeff_self]
    simp
  have hvand : (Matrix.vandermonde fun i : Fin n => x i + (x i)⁻¹).det =
      (∏ i : Fin n, x i ^ (-((n : ℤ) - 1))) *
        ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          (1 - x i * x j) * (x i - x j) := by
    simpa using prod_vandermonde_diff_D (1 : Coeff n) x hx
  rw [hcoeff1, one_mul, hvand]
  have hcomm : (∏ i : Fin n, eta x i 1) * (∏ i : Fin n, x i ^ (-((n : ℤ) - 1))) =
      ∏ i : Fin n, x i ^ (-((n : ℤ) - 1)) * eta x i 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => mul_comm _ _
  calc (-1 : Coeff n) ^ (n * (n - 1) / 2) *
        ((∏ i : Fin n, eta x i 1) *
          ((∏ i : Fin n, x i ^ (-((n : ℤ) - 1))) *
            ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
              (1 - x i * x j) * (x i - x j)))
    _ = (-1 : Coeff n) ^ (n * (n - 1) / 2) *
          (((∏ i : Fin n, eta x i 1) * (∏ i : Fin n, x i ^ (-((n : ℤ) - 1)))) *
            ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
              (1 - x i * x j) * (x i - x j)) := by ring
    _ = (-1 : Coeff n) ^ (n * (n - 1) / 2) * (∏ i : Fin n, x i ^ (-((n : ℤ) - 1)) * eta x i 1) *
          ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
            (1 - x i * x j) * (x i - x j) := by rw [hcomm, mul_assoc]

lemma weylC_det_ne_zero {n : ℕ} (hn : 0 < n) :
    (Matrix.of fun i j : Fin n =>
      eta (fun i => variableAt (some i)) i ((n : ℤ) - (j.val : ℤ))).det ≠ 0 := by
  rw [weylC_det hn _ x_ne_zero]
  apply mul_ne_zero
  · apply mul_ne_zero
    · exact pow_ne_zero _ (by norm_num)
    · rw [Finset.prod_ne_zero_iff]
      intro i _
      apply mul_ne_zero (zpow_ne_zero _ (x_ne_zero i))
      have hx := x_ne_zero i
      have hsq := one_sub_x_sq_ne_zero i
      have heta : eta (fun i => variableAt (some i)) i 1 =
          -(1 - variableAt (some i) ^ 2) / variableAt (some i) := by
        simp only [eta, zpow_one]
        field_simp [hx]
        ring
      rw [heta]
      exact div_ne_zero (neg_ne_zero.mpr hsq) hx
  · rw [Finset.prod_ne_zero_iff]
    intro i _
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact mul_ne_zero (one_sub_x_mul_x_ne_zero i j) (x_sub_x_ne_zero (ne_of_lt hj))

lemma det_sum_row_bool {R : Type*} [CommRing R] {n : ℕ} (A B : Fin n → Fin n → R) :
    (Matrix.of fun i j => A i j + B i j).det =
      ∑ ε : Fin n → Bool, (Matrix.of fun i j => if ε i then B i j else A i j).det := by
  have h1 : ∀ M : Matrix (Fin n) (Fin n) R,
      M.det = ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) • ∏ i, M i (σ i) := by
    intro M
    rw [← Matrix.det_transpose, Matrix.det_apply]
    rfl
  rw [h1]
  have hprod : ∀ σ : Equiv.Perm (Fin n),
      ∏ i : Fin n, (A i (σ i) + B i (σ i)) =
        ∑ ε : Fin n → Bool, ∏ i : Fin n, if ε i then B i (σ i) else A i (σ i) := by
    intro σ
    have heq : (fun i : Fin n => A i (σ i) + B i (σ i)) =
        fun i : Fin n => ∑ b : Bool, if b then B i (σ i) else A i (σ i) := by
      ext i; simp [add_comm]
    rw [heq, Fintype.prod_sum]
  simp_rw [Matrix.of_apply, hprod, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [h1]
  rfl

lemma hlC_pair_ratio {n : ℕ} (ε : Fin n → Bool) :
    let x : Fin n → Coeff n := fun i => variableAt (some i)
    let y : Fin n → Coeff n := fun i => if ε i then (x i)⁻¹ else x i
    (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        (1 - y i * y j) * (y i - y j)) =
      (∏ i : Fin n, if ε i then (x i) ^ (-2 * ((n : ℤ) - 1)) else 1) *
        ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          (1 - x i * x j) * (x i - x j) := by
  intro x y
  have hpair : ∀ i j : Fin n, i ≠ j →
      (1 - y i * y j) * (y i - y j) =
        ((if ε i then (x i) ^ (-2 : ℤ) else 1) * (if ε j then (x j) ^ (-2 : ℤ) else 1)) *
          ((1 - x i * x j) * (x i - x j)) := by
    intro i j _
    have hxi : x i ≠ 0 := x_ne_zero i
    have hxj : x j ≠ 0 := x_ne_zero j
    cases hbi : ε i <;> cases hbj : ε j <;> simp only [y, hbi, hbj, Bool.false_eq_true, ↓reduceIte]
    · ring
    · field_simp [hxj]; ring
    · field_simp [hxi]
    · field_simp [hxi, hxj]; ring
  have hprod : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        (1 - y i * y j) * (y i - y j)) =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        ((if ε i then (x i) ^ (-2 : ℤ) else 1) * (if ε j then (x j) ^ (-2 : ℤ) else 1)) *
          ((1 - x i * x j) * (x i - x j)) := by
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact hpair i j (ne_of_lt hj)
  rw [hprod]
  rw [Finset.prod_congr rfl (fun i _ => Finset.prod_mul_distrib)]
  rw [Finset.prod_mul_distrib, prod_pair_mul (fun i => if ε i then (x i) ^ (-2 : ℤ) else 1)]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  cases hbi : ε i <;> simp only [Bool.false_eq_true, ↓reduceIte, one_pow]
  rw [← zpow_natCast, ← zpow_mul]
  congr 1
  cases n
  · exact Fin.elim0 i
  · omega

lemma hlC_det_general {n : ℕ} (hn : 0 < n) (k : ℕ) (hk : 0 < k) (s : Coeff n) :
    let x : Fin n → Coeff n := fun i => variableAt (some i)
    let t : Coeff n := variableAt none
    let A : Fin n → Fin n → Coeff n := fun i j =>
      (s * x i - (x i)⁻¹) * (t ^ j.val * x i ^ ((j.val : ℤ) - (k : ℤ)) + x i ^ (-(j.val : ℤ) - (k : ℤ)))
    let B : Fin n → Fin n → Coeff n := fun i j =>
      (x i - s * (x i)⁻¹) * (t ^ j.val * x i ^ ((k : ℤ) - (j.val : ℤ)) + x i ^ ((j.val : ℤ) + (k : ℤ)))
    hallLittlewoodC t s x k =
      ((Matrix.of fun i j : Fin n => eta x i ((n : ℤ) - (j.val : ℤ))).det)⁻¹ *
        (-1 : Coeff n) ^ (n * (n - 1) / 2) * (2 : Coeff n)⁻¹ *
        (Matrix.of fun i j : Fin n => A i j + B i j).det := by
  intro x t A B
  have hkn : k ≠ 0 := Nat.ne_of_gt hk
  rw [hallLittlewoodC, if_neg hkn, det_sum_row_bool A B]
  let P : Coeff n := ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
    (1 - x i * x j) * (x i - x j)
  let W : Coeff n := (Matrix.of fun i j : Fin n => eta x i ((n : ℤ) - (j.val : ℤ))).det
  have hP_ne : P ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact mul_ne_zero (one_sub_x_mul_x_ne_zero i j) (x_sub_x_ne_zero (ne_of_lt hj))
  have hW : W = (-1 : Coeff n) ^ (n * (n - 1) / 2) *
      (∏ i : Fin n, x i ^ (-((n : ℤ) - 1)) * eta x i 1) * P := weylC_det hn x x_ne_zero
  have heta_ne : ∀ i : Fin n, eta x i 1 ≠ 0 := by
    intro i
    have hxi := x_ne_zero i
    have hsq := one_sub_x_sq_ne_zero i
    have : eta x i 1 = -(1 - x i ^ 2) / x i := by
      simp only [eta, zpow_one]; field_simp [hxi]; ring
    rw [this]; exact div_ne_zero (neg_ne_zero.mpr hsq) hxi
  have hterm : ∀ ε : Fin n → Bool,
      let y : Fin n → Coeff n := fun i => if ε i then (x i)⁻¹ else x i
      (∏ i, y i ^ (-(k : ℤ)) * ((1 - s * y i ^ 2) / (1 - y i ^ 2))) *
        (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          (1 - t * y i * y j) / (1 - y i * y j)) =
      W⁻¹ * (-1 : Coeff n) ^ (n * (n - 1) / 2) * (2 : Coeff n)⁻¹ *
        (Matrix.of fun i j : Fin n => if ε i then B i j else A i j).det := by
    intro ε y
    have hy_ne : ∀ i, y i ≠ 0 := fun i => y_ne_zero (ε i) i
    have hpair_prod :
        (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          (1 - t * y i * y j) / (1 - y i * y j)) =
        (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          (1 - t * y i * y j) * (y i - y j)) /
        (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          (1 - y i * y j) * (y i - y j)) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hne1 : 1 - y i * y j ≠ 0 := one_sub_y_mul_y_ne_zero (ε i) (ε j) (ne_of_lt hj)
      have hne2 : y i - y j ≠ 0 := y_sub_y_ne_zero (ε i) (ε j) (ne_of_lt hj)
      field_simp [hne1, hne2]
    rw [hpair_prod]
    have hD := weylD_det hn t y hy_ne
    have hnum_D : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          (1 - t * y i * y j) * (y i - y j)) =
        (2 : Coeff n)⁻¹ * (∏ i : Fin n, y i ^ ((n : ℤ) - 1)) *
          (Matrix.of fun i j : Fin n => t ^ j.val * y i ^ j.val + (y i)⁻¹ ^ j.val).det := by
      have hprod_ne : (∏ i : Fin n, y i ^ (-((n : ℤ) - 1))) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]; intro i _; exact zpow_ne_zero _ (hy_ne i)
      have hinv_eq : (∏ i : Fin n, y i ^ ((n : ℤ) - 1)) =
          (∏ i : Fin n, y i ^ (-((n : ℤ) - 1)))⁻¹ := by
        rw [← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← zpow_neg, neg_neg]
      rw [hinv_eq, hD]
      field_simp [hprod_ne]
    rw [hnum_D, hlC_pair_ratio ε, ← mul_div_assoc]
    let c : Fin n → Coeff n := fun i =>
      eta x i 1 * (x i) ^ (-((n : ℤ) - 1)) *
        (y i ^ (-(k : ℤ)) * ((1 - s * y i ^ 2) / (1 - y i ^ 2)) *
          y i ^ ((n : ℤ) - 1) * (if ε i then (x i) ^ (2 * ((n : ℤ) - 1)) else 1))
    have hcoeff_prod :
        (∏ i, y i ^ (-(k : ℤ)) * ((1 - s * y i ^ 2) / (1 - y i ^ 2))) *
          ((2 : Coeff n)⁻¹ * (∏ i : Fin n, y i ^ ((n : ℤ) - 1)) *
            (Matrix.of fun i j : Fin n => t ^ j.val * y i ^ j.val + (y i)⁻¹ ^ j.val).det) /
          ((∏ i : Fin n, if ε i then (x i) ^ (-2 * ((n : ℤ) - 1)) else 1) * P) =
        W⁻¹ * (-1 : Coeff n) ^ (n * (n - 1) / 2) * (2 : Coeff n)⁻¹ *
          ((∏ i : Fin n, c i) *
            (Matrix.of fun i j : Fin n => t ^ j.val * y i ^ j.val + (y i)⁻¹ ^ j.val).det) := by
      have h1 : W⁻¹ * (-1 : Coeff n) ^ (n * (n - 1) / 2) =
          ((∏ i : Fin n, x i ^ (-((n : ℤ) - 1)) * eta x i 1) * P)⁻¹ := by
        rw [hW]
        have hsign_sq : ((-1 : Coeff n) ^ (n * (n - 1) / 2)) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have hsign_ne : (-1 : Coeff n) ^ (n * (n - 1) / 2) ≠ 0 := pow_ne_zero _ (by norm_num)
        have hprod_ne : (∏ i : Fin n, x i ^ (-((n : ℤ) - 1)) * eta x i 1) ≠ 0 := by
          rw [Finset.prod_ne_zero_iff]; intro i _
          exact mul_ne_zero (zpow_ne_zero _ (x_ne_zero i)) (heta_ne i)
        field_simp [hsign_ne, hprod_ne, hP_ne]
      rw [h1]
      have hneg_inv : (∏ i : Fin n, if ε i then (x i) ^ (-2 * ((n : ℤ) - 1)) else 1)⁻¹ =
          ∏ i : Fin n, if ε i then (x i) ^ (2 * ((n : ℤ) - 1)) else 1 := by
        rw [← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        cases ε i <;> simp [← zpow_neg]
      have hc_eq : (∏ i : Fin n, c i) =
          (∏ i : Fin n, eta x i 1 * (x i) ^ (-((n : ℤ) - 1))) *
            (∏ i : Fin n, y i ^ (-(k : ℤ)) * ((1 - s * y i ^ 2) / (1 - y i ^ 2))) *
            (∏ i : Fin n, y i ^ ((n : ℤ) - 1)) *
            (∏ i : Fin n, if ε i then (x i) ^ (2 * ((n : ℤ) - 1)) else 1) := by
        simp only [c, Finset.prod_mul_distrib]
        ring
      rw [hc_eq]
      have hx_ne : (∏ i : Fin n, x i ^ (-((n : ℤ) - 1)) * eta x i 1) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]; intro i _
        exact mul_ne_zero (zpow_ne_zero _ (x_ne_zero i)) (heta_ne i)
      have hcomm : (∏ i : Fin n, eta x i 1 * (x i) ^ (-((n : ℤ) - 1))) =
          ∏ i : Fin n, x i ^ (-((n : ℤ) - 1)) * eta x i 1 :=
        Finset.prod_congr rfl fun i _ => mul_comm _ _
      rw [div_eq_mul_inv, mul_inv, hneg_inv, hcomm]
      have hxprod_inv : ((∏ i : Fin n, x i ^ (-((n : ℤ) - 1)) * eta x i 1) * P)⁻¹ *
          ((∏ i : Fin n, x i ^ (-((n : ℤ) - 1)) * eta x i 1)) = P⁻¹ := by
        field_simp [hx_ne, hP_ne]
      calc (∏ i, y i ^ (-(k : ℤ)) * ((1 - s * y i ^ 2) / (1 - y i ^ 2))) *
            ((2 : Coeff n)⁻¹ * (∏ i, y i ^ ((n : ℤ) - 1)) *
              (Matrix.of fun i j : Fin n => t ^ j.val * y i ^ j.val + (y i)⁻¹ ^ j.val).det) *
            ((∏ i, if ε i then (x i) ^ (2 * ((n : ℤ) - 1)) else 1) * P⁻¹)
        _ = P⁻¹ * (2 : Coeff n)⁻¹ *
            ((∏ i, y i ^ (-(k : ℤ)) * ((1 - s * y i ^ 2) / (1 - y i ^ 2))) *
              (∏ i, y i ^ ((n : ℤ) - 1)) *
              (∏ i, if ε i then (x i) ^ (2 * ((n : ℤ) - 1)) else 1) *
              (Matrix.of fun i j : Fin n => t ^ j.val * y i ^ j.val + (y i)⁻¹ ^ j.val).det) := by ring
        _ = ((∏ i, x i ^ (-((n : ℤ) - 1)) * eta x i 1) * P)⁻¹ *
            (∏ i, x i ^ (-((n : ℤ) - 1)) * eta x i 1) * (2 : Coeff n)⁻¹ *
            ((∏ i, y i ^ (-(k : ℤ)) * ((1 - s * y i ^ 2) / (1 - y i ^ 2))) *
              (∏ i, y i ^ ((n : ℤ) - 1)) *
              (∏ i, if ε i then (x i) ^ (2 * ((n : ℤ) - 1)) else 1) *
              (Matrix.of fun i j : Fin n => t ^ j.val * y i ^ j.val + (y i)⁻¹ ^ j.val).det) := by
            rw [hxprod_inv]
        _ = ((∏ i, x i ^ (-((n : ℤ) - 1)) * eta x i 1) * P)⁻¹ * (2 : Coeff n)⁻¹ *
            ((∏ i, x i ^ (-((n : ℤ) - 1)) * eta x i 1) *
              (∏ i, y i ^ (-(k : ℤ)) * ((1 - s * y i ^ 2) / (1 - y i ^ 2))) *
              (∏ i, y i ^ ((n : ℤ) - 1)) *
              (∏ i, if ε i then (x i) ^ (2 * ((n : ℤ) - 1)) else 1) *
              (Matrix.of fun i j : Fin n => t ^ j.val * y i ^ j.val + (y i)⁻¹ ^ j.val).det) := by ring
    change _ = W⁻¹ * (-1 : Coeff n) ^ (n * (n - 1) / 2) * (2 : Coeff n)⁻¹ * _
    rw [hcoeff_prod]
    congr 1
    rw [← Matrix.det_mul_column c
      (Matrix.of fun i j : Fin n => t ^ j.val * y i ^ j.val + (y i)⁻¹ ^ j.val)]
    congr 1
    ext i j
    simp only [Matrix.of_apply, c, y]
    have hxi := x_ne_zero i
    have hsq := one_sub_x_sq_ne_zero i
    cases hbi : ε i <;> simp only [hbi, Bool.false_eq_true, ↓reduceIte]
    · have hpow1 : x i ^ (-((n : ℤ) - 1)) * x i ^ ((n : ℤ) - 1) = 1 := by
        rw [← zpow_add₀ hxi]; simp
      have heta1 : eta x i 1 / (1 - x i ^ 2) = -(x i)⁻¹ := by
        rw [div_eq_iff hsq]
        simp only [eta, zpow_one]; field_simp [hxi]; ring
      have hc_simp : eta x i 1 * x i ^ (-((n : ℤ) - 1)) *
          (x i ^ (-(k : ℤ)) * ((1 - s * x i ^ 2) / (1 - x i ^ 2)) * x i ^ ((n : ℤ) - 1) * 1) =
          (s * x i - (x i)⁻¹) * x i ^ (-(k : ℤ)) := by
        calc eta x i 1 * x i ^ (-((n : ℤ) - 1)) *
              (x i ^ (-(k : ℤ)) * ((1 - s * x i ^ 2) / (1 - x i ^ 2)) * x i ^ ((n : ℤ) - 1) * 1)
          _ = (eta x i 1 / (1 - x i ^ 2)) * (x i ^ (-((n : ℤ) - 1)) * x i ^ ((n : ℤ) - 1)) *
              (1 - s * x i ^ 2) * x i ^ (-(k : ℤ)) := by ring
          _ = -(x i)⁻¹ * 1 * (1 - s * x i ^ 2) * x i ^ (-(k : ℤ)) := by rw [heta1, hpow1]
          _ = (s * x i - (x i)⁻¹) * x i ^ (-(k : ℤ)) := by field_simp [hxi]; ring
      rw [hc_simp]
      simp only [A]
      rw [mul_assoc, mul_add]
      congr 1
      have hj1 : x i ^ (-(k : ℤ)) * (t ^ j.val * x i ^ j.val) =
          t ^ j.val * x i ^ ((j.val : ℤ) - (k : ℤ)) := by
        rw [← zpow_natCast (x i) j.val]
        calc x i ^ (-(k : ℤ)) * (t ^ j.val * x i ^ (j.val : ℤ))
          _ = t ^ j.val * (x i ^ (j.val : ℤ) * x i ^ (-(k : ℤ))) := by ring
          _ = t ^ j.val * x i ^ ((j.val : ℤ) - (k : ℤ)) := by
              rw [← zpow_add₀ hxi, ← sub_eq_add_neg]
      have hj2 : x i ^ (-(k : ℤ)) * (x i)⁻¹ ^ j.val = x i ^ (-(j.val : ℤ) - (k : ℤ)) := by
        rw [← zpow_natCast ((x i)⁻¹) j.val, inv_zpow, ← zpow_neg, ← zpow_add₀ hxi]
        congr 1; ring
      rw [hj1, hj2]
    · have hpow1 : x i ^ (-((n : ℤ) - 1)) * (x i)⁻¹ ^ ((n : ℤ) - 1) * x i ^ (2 * ((n : ℤ) - 1)) = 1 := by
        rw [inv_zpow, ← zpow_neg, ← zpow_add₀ hxi, ← zpow_add₀ hxi]
        have : -((n : ℤ) - 1) + -((n : ℤ) - 1) + 2 * ((n : ℤ) - 1) = 0 := by ring
        rw [this, zpow_zero]
      have hsq' : 1 - (x i)⁻¹ ^ 2 ≠ 0 := by
        simpa using one_sub_y_sq_ne_zero true i
      have heta1 : eta x i 1 / (1 - (x i)⁻¹ ^ 2) = x i := by
        rw [div_eq_iff hsq']
        simp only [eta, zpow_one]
        have h1 : x i * (x i)⁻¹ ^ 2 = (x i)⁻¹ := by
          rw [sq, ← mul_assoc, mul_inv_cancel₀ hxi, one_mul]
        calc x i - (x i)⁻¹ = x i - x i * (x i)⁻¹ ^ 2 := by rw [h1]
          _ = x i * (1 - (x i)⁻¹ ^ 2) := by ring
      have hc_simp : eta x i 1 * x i ^ (-((n : ℤ) - 1)) *
          ((x i)⁻¹ ^ (-(k : ℤ)) * ((1 - s * (x i)⁻¹ ^ 2) / (1 - (x i)⁻¹ ^ 2)) *
            (x i)⁻¹ ^ ((n : ℤ) - 1) * x i ^ (2 * ((n : ℤ) - 1))) =
          (x i - s * (x i)⁻¹) * x i ^ (k : ℤ) := by
        calc eta x i 1 * x i ^ (-((n : ℤ) - 1)) *
              ((x i)⁻¹ ^ (-(k : ℤ)) * ((1 - s * (x i)⁻¹ ^ 2) / (1 - (x i)⁻¹ ^ 2)) *
                (x i)⁻¹ ^ ((n : ℤ) - 1) * x i ^ (2 * ((n : ℤ) - 1)))
          _ = (eta x i 1 / (1 - (x i)⁻¹ ^ 2)) *
              (x i ^ (-((n : ℤ) - 1)) * (x i)⁻¹ ^ ((n : ℤ) - 1) * x i ^ (2 * ((n : ℤ) - 1))) *
              (1 - s * (x i)⁻¹ ^ 2) * (x i)⁻¹ ^ (-(k : ℤ)) := by ring
          _ = x i * 1 * (1 - s * (x i)⁻¹ ^ 2) * x i ^ (k : ℤ) := by
              rw [heta1, hpow1, inv_zpow, ← zpow_neg, neg_neg]
          _ = (x i - s * (x i)⁻¹) * x i ^ (k : ℤ) := by
              have hinv : x i * (x i)⁻¹ ^ 2 = (x i)⁻¹ := by
                rw [sq, ← mul_assoc, mul_inv_cancel₀ hxi, one_mul]
              calc x i * 1 * (1 - s * (x i)⁻¹ ^ 2) * x i ^ (k : ℤ)
                _ = (x i - s * (x i * (x i)⁻¹ ^ 2)) * x i ^ (k : ℤ) := by ring
                _ = (x i - s * (x i)⁻¹) * x i ^ (k : ℤ) := by rw [hinv]
      rw [hc_simp]
      simp only [B]
      rw [mul_assoc, mul_add]
      congr 1
      have hj1 : x i ^ (k : ℤ) * (t ^ j.val * (x i)⁻¹ ^ j.val) =
          t ^ j.val * x i ^ ((k : ℤ) - (j.val : ℤ)) := by
        rw [← zpow_natCast ((x i)⁻¹) j.val, inv_zpow, ← zpow_neg]
        calc x i ^ (k : ℤ) * (t ^ j.val * x i ^ (-(j.val : ℤ)))
          _ = t ^ j.val * (x i ^ (k : ℤ) * x i ^ (-(j.val : ℤ))) := by ring
          _ = t ^ j.val * x i ^ ((k : ℤ) - (j.val : ℤ)) := by
              rw [← zpow_add₀ hxi, ← sub_eq_add_neg]
      have hj2 : x i ^ (k : ℤ) * ((x i)⁻¹)⁻¹ ^ j.val = x i ^ ((j.val : ℤ) + (k : ℤ)) := by
        rw [inv_inv, ← zpow_natCast (x i) j.val, ← zpow_add₀ hxi]
        congr 1; ring
      rw [hj1, hj2]
  simp_rw [hterm, ← Finset.mul_sum]
  rfl

lemma hlC_zero_det {n : ℕ} (hn : 0 < n) (k : ℕ) (hk : 0 < k) :
    let x : Fin n → Coeff n := fun i => variableAt (some i)
    let t : Coeff n := variableAt none
    hallLittlewoodC t 0 x k =
      ((Matrix.of fun i j : Fin n => eta x i ((n : ℤ) - (j.val : ℤ))).det)⁻¹ *
        (-1 : Coeff n) ^ (n * (n - 1) / 2) *
        (Matrix.of fun i j : Fin n =>
          if j.val = 0 then eta x i ((k : ℤ) + 1)
          else eta x i ((k : ℤ) + 1 + j.val) + t ^ j.val * eta x i ((k : ℤ) + 1 - j.val)).det := by
  intro x t
  rw [hlC_det_general hn k hk 0]
  let M : Matrix (Fin n) (Fin n) (Coeff n) := Matrix.of fun i j =>
    if j.val = 0 then eta x i ((k : ℤ) + 1)
    else eta x i ((k : ℤ) + 1 + j.val) + t ^ j.val * eta x i ((k : ℤ) + 1 - j.val)
  let c0 : Fin n → Coeff n := fun j => if j.val = 0 then 2 else 1
  have hcol : (Matrix.of fun i j : Fin n =>
      ((0 : Coeff n) * x i - (x i)⁻¹) * (t ^ j.val * x i ^ ((j.val : ℤ) - (k : ℤ)) + x i ^ (-(j.val : ℤ) - (k : ℤ))) +
      (x i - 0 * (x i)⁻¹) * (t ^ j.val * x i ^ ((k : ℤ) - (j.val : ℤ)) + x i ^ ((j.val : ℤ) + (k : ℤ)))) =
      Matrix.of fun i j : Fin n => c0 j * M i j := by
    ext i j
    simp only [Matrix.of_apply, zero_mul, zero_sub, sub_zero, M, c0]
    have hxi := x_ne_zero i
    by_cases hj : j.val = 0
    · simp only [hj, ↓reduceIte, Nat.cast_zero, pow_zero, one_mul, zero_sub, sub_zero, zero_add, eta]
      have hx_eq1 : -(x i)⁻¹ * x i ^ (-(k : ℤ)) = -x i ^ (-((k : ℤ) + 1)) := by
        rw [neg_mul, x_inv_mul_zpow hxi]; congr 2; ring
      have hx_eq2 : x i * x i ^ (k : ℤ) = x i ^ ((k : ℤ) + 1) := x_mul_zpow hxi k
      have hx_eq3 : (x i)⁻¹ ^ ((k : ℤ) + 1) = x i ^ (-((k : ℤ) + 1)) := by
        rw [inv_zpow, ← zpow_neg]
      have hx_eq4 : -(x i)⁻¹ * x i ^ (-(0 : ℤ) - (k : ℤ)) = -x i ^ (-((k : ℤ) + 1)) := by
        rw [neg_zero, zero_sub]; exact hx_eq1
      rw [mul_add, mul_add, hx_eq1, hx_eq4, hx_eq2, hx_eq3]; ring
    · simp only [hj, ↓reduceIte, eta, inv_zpow, ← zpow_neg]
      rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc]
      have h1 : -(x i)⁻¹ * t ^ j.val = t ^ j.val * (-(x i)⁻¹) := by ring
      rw [h1, mul_assoc (t ^ j.val), neg_mul, neg_mul, x_inv_mul_zpow hxi, x_inv_mul_zpow hxi]
      have h2 : x i * t ^ j.val = t ^ j.val * x i := by ring
      rw [h2, mul_assoc (t ^ j.val), x_mul_zpow hxi, x_mul_zpow hxi]
      have e5 : -((k : ℤ) + 1 + j.val) = -(j.val : ℤ) - k - 1 := by ring
      have e6 : -((k : ℤ) + 1 - j.val) = (j.val : ℤ) - k - 1 := by ring
      have d2 : (k : ℤ) - j.val + 1 = k + 1 - j.val := by ring
      have d3 : (j.val : ℤ) + k + 1 = k + 1 + j.val := by ring
      simp_rw [e5, e6, d2, d3]; ring
  rw [hcol, Matrix.det_mul_row c0 M]
  have hc0 : (∏ j : Fin n, c0 j) = 2 := by
    have : ∀ j : Fin n, c0 j = if j = ⟨0, hn⟩ then 2 else 1 := fun j => by
      simp [c0, Fin.ext_iff]
    simp_rw [this]
    simp
  rw [hc0]
  have h2 : (2 : Coeff n) ≠ 0 := by norm_num
  dsimp [M]
  field_simp [h2]
  ring

lemma hlC_t_det {n : ℕ} (hn : 0 < n) (k : ℕ) (hk : 0 < k) :
    let x : Fin n → Coeff n := fun i => variableAt (some i)
    let t : Coeff n := variableAt none
    hallLittlewoodC t t x k =
      ((Matrix.of fun i j : Fin n => eta x i ((n : ℤ) - (j.val : ℤ))).det)⁻¹ *
        (-1 : Coeff n) ^ (n * (n - 1) / 2) *
        (Matrix.of fun i j : Fin n =>
          eta x i ((k : ℤ) + (j.val : ℤ) + 1) - t ^ (j.val + 1) * eta x i ((k : ℤ) - ((j.val : ℤ) + 1))).det := by
  intro x t
  rw [hlC_det_general hn k hk t]
  let C : Matrix (Fin n) (Fin n) (Coeff n) := Matrix.of fun i j =>
    eta x i ((k : ℤ) + (j.val : ℤ) + 1) - t ^ (j.val + 1) * eta x i ((k : ℤ) - ((j.val : ℤ) + 1))
  let T : Matrix (Fin n) (Fin n) (Coeff n) := Matrix.of fun r j =>
    if r = j then (if j.val = 0 then 2 else 1) else if r.val + 2 = j.val then -t else 0
  have hmul : (Matrix.of fun i j : Fin n =>
      (t * x i - (x i)⁻¹) * (t ^ j.val * x i ^ ((j.val : ℤ) - (k : ℤ)) + x i ^ (-(j.val : ℤ) - (k : ℤ))) +
      (x i - t * (x i)⁻¹) * (t ^ j.val * x i ^ ((k : ℤ) - (j.val : ℤ)) + x i ^ ((j.val : ℤ) + (k : ℤ)))) =
      C * T := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, C, T]
    have hxi := x_ne_zero i
    have hsum : (∑ r : Fin n, (eta x i ((k : ℤ) + (r.val : ℤ) + 1) -
          t ^ (r.val + 1) * eta x i ((k : ℤ) - ((r.val : ℤ) + 1))) *
          (if r = j then (if j.val = 0 then 2 else 1) else if r.val + 2 = j.val then -t else 0)) =
        (if j.val = 0 then 2 * (eta x i ((k : ℤ) + 1) - t * eta x i ((k : ℤ) - 1))
         else if j.val = 1 then eta x i ((k : ℤ) + 2) - t ^ 2 * eta x i ((k : ℤ) - 2)
         else (eta x i ((k : ℤ) + (j.val : ℤ) + 1) - t ^ (j.val + 1) * eta x i ((k : ℤ) - ((j.val : ℤ) + 1))) -
           t * (eta x i ((k : ℤ) + (j.val : ℤ) - 1) - t ^ (j.val - 1) * eta x i ((k : ℤ) - ((j.val : ℤ) - 1)))) := by
      have hterm_j : ∀ r : Fin n,
          (eta x i ((k : ℤ) + (r.val : ℤ) + 1) -
            t ^ (r.val + 1) * eta x i ((k : ℤ) - ((r.val : ℤ) + 1))) *
            (if r = j then (if j.val = 0 then 2 else 1) else if r.val + 2 = j.val then -t else 0) =
          (if r = j then (if j.val = 0 then 2 else 1) *
            (eta x i ((k : ℤ) + (j.val : ℤ) + 1) - t ^ (j.val + 1) * eta x i ((k : ℤ) - ((j.val : ℤ) + 1))) else 0) +
          (if r.val + 2 = j.val then (-t) *
            (eta x i ((k : ℤ) + (r.val : ℤ) + 1) - t ^ (r.val + 1) * eta x i ((k : ℤ) - ((r.val : ℤ) + 1))) else 0) := by
        intro r
        by_cases h1 : r = j
        · subst h1
          have hne : r.val + 2 ≠ r.val := by omega
          simp only [↓reduceIte, hne]
          split_ifs <;> ring
        · by_cases h2 : r.val + 2 = j.val <;> simp [h1, h2, mul_comm]
      simp only [hterm_j, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases hj0 : j.val = 0
      · simp only [hj0, ↓reduceIte, Nat.cast_zero, add_zero, zero_add, pow_one, sub_zero]
        have hrem : (∑ r : Fin n, if r.val + 2 = 0 then (-t) *
            (eta x i ((k : ℤ) + (r.val : ℤ) + 1) - t ^ (r.val + 1) * eta x i ((k : ℤ) - ((r.val : ℤ) + 1))) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro r _; simp
        rw [hrem, add_zero]
      · simp only [hj0, ↓reduceIte]
        by_cases hj1 : j.val = 1
        · simp only [hj1, ↓reduceIte, Nat.cast_one, one_mul]
          have hrem : (∑ r : Fin n, if r.val + 2 = 1 then (-t) *
              (eta x i ((k : ℤ) + (r.val : ℤ) + 1) - t ^ (r.val + 1) * eta x i ((k : ℤ) - ((r.val : ℤ) + 1))) else 0) = 0 := by
            apply Finset.sum_eq_zero; intro r _; split_ifs with h; omega; rfl
          rw [hrem, add_zero]
          ring_nf
        · simp only [hj1, ↓reduceIte, one_mul]
          have hjm2 : j.val - 2 < n := by omega
          let r0 : Fin n := ⟨j.val - 2, hjm2⟩
          have hr0 : ∀ r : Fin n, (r.val + 2 = j.val ↔ r = r0) := fun r => by
            simp [r0, Fin.ext_iff]; omega
          have hrem : (∑ r : Fin n, if r.val + 2 = j.val then (-t) *
              (eta x i ((k : ℤ) + (r.val : ℤ) + 1) - t ^ (r.val + 1) * eta x i ((k : ℤ) - ((r.val : ℤ) + 1))) else 0) =
              (-t) * (eta x i ((k : ℤ) + (j.val : ℤ) - 1) - t ^ (j.val - 1) * eta x i ((k : ℤ) - ((j.val : ℤ) - 1))) := by
            simp only [hr0, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            have h1 : (k : ℤ) + (r0.val : ℤ) + 1 = k + (j.val : ℤ) - 1 := by
              have : (r0.val : ℤ) = (j.val : ℤ) - 2 := by simp [r0]; omega
              omega
            have h2 : r0.val + 1 = j.val - 1 := by simp [r0]; omega
            have h3 : (k : ℤ) - ((r0.val : ℤ) + 1) = k - ((j.val : ℤ) - 1) := by
              have : (r0.val : ℤ) = (j.val : ℤ) - 2 := by simp [r0]; omega
              omega
            rw [h1, h2, h3]
          rw [hrem]; ring
    rw [hsum]
    have h_expand : (t * x i - (x i)⁻¹) * (t ^ j.val * x i ^ ((j.val : ℤ) - (k : ℤ)) + x i ^ (-(j.val : ℤ) - (k : ℤ))) +
        (x i - t * (x i)⁻¹) * (t ^ j.val * x i ^ ((k : ℤ) - (j.val : ℤ)) + x i ^ ((j.val : ℤ) + (k : ℤ))) =
        eta x i ((k : ℤ) + (j.val : ℤ) + 1) - t ^ (j.val + 1) * eta x i ((k : ℤ) - ((j.val : ℤ) + 1)) -
          t * eta x i ((k : ℤ) + (j.val : ℤ) - 1) + t ^ j.val * eta x i ((k : ℤ) - ((j.val : ℤ) - 1)) := by
      simp only [eta, inv_zpow, ← zpow_neg]
      have m1 : x i * x i ^ ((j.val : ℤ) - k) = x i ^ ((j.val : ℤ) - k + 1) := x_mul_zpow hxi _
      have m2 : x i * x i ^ (-(j.val : ℤ) - k) = x i ^ (-(j.val : ℤ) - k + 1) := x_mul_zpow hxi _
      have m3 : x i * x i ^ ((k : ℤ) - j.val) = x i ^ ((k : ℤ) - j.val + 1) := x_mul_zpow hxi _
      have m4 : x i * x i ^ ((j.val : ℤ) + k) = x i ^ ((j.val : ℤ) + k + 1) := x_mul_zpow hxi _
      have n1 : (x i)⁻¹ * x i ^ ((j.val : ℤ) - k) = x i ^ ((j.val : ℤ) - k - 1) := x_inv_mul_zpow hxi _
      have n2 : (x i)⁻¹ * x i ^ (-(j.val : ℤ) - k) = x i ^ (-(j.val : ℤ) - k - 1) := x_inv_mul_zpow hxi _
      have n3 : (x i)⁻¹ * x i ^ ((k : ℤ) - j.val) = x i ^ ((k : ℤ) - j.val - 1) := x_inv_mul_zpow hxi _
      have n4 : (x i)⁻¹ * x i ^ ((j.val : ℤ) + k) = x i ^ ((j.val : ℤ) + k - 1) := x_inv_mul_zpow hxi _
      have e1 : -((k : ℤ) + j.val + 1) = -(j.val : ℤ) - k - 1 := by ring
      have e2 : -((k : ℤ) - (j.val + 1)) = (j.val : ℤ) - k + 1 := by ring
      have e3 : -((k : ℤ) + j.val - 1) = -(j.val : ℤ) - k + 1 := by ring
      have e4 : -((k : ℤ) - (j.val - 1)) = (j.val : ℤ) - k - 1 := by ring
      have e5 : (j.val : ℤ) + k + 1 = k + j.val + 1 := by ring
      have e6 : (k : ℤ) - j.val + 1 = k - (j.val - 1) := by ring
      have e7 : (j.val : ℤ) + k - 1 = k + j.val - 1 := by ring
      have e8 : (k : ℤ) - j.val - 1 = k - (j.val + 1) := by ring
      calc (t * x i - (x i)⁻¹) * (t ^ j.val * x i ^ ((j.val : ℤ) - k) + x i ^ (-(j.val : ℤ) - k)) +
            (x i - t * (x i)⁻¹) * (t ^ j.val * x i ^ ((k : ℤ) - j.val) + x i ^ ((j.val : ℤ) + k))
        _ = (x i * x i ^ ((j.val : ℤ) + k) - (x i)⁻¹ * x i ^ (-(j.val : ℤ) - k)) -
            t ^ (j.val + 1) * ((x i)⁻¹ * x i ^ ((k : ℤ) - j.val) - x i * x i ^ ((j.val : ℤ) - k)) -
            t * ((x i)⁻¹ * x i ^ ((j.val : ℤ) + k) - x i * x i ^ (-(j.val : ℤ) - k)) +
            t ^ j.val * (x i * x i ^ ((k : ℤ) - j.val) - (x i)⁻¹ * x i ^ ((j.val : ℤ) - k)) := by
            rw [pow_succ]; ring
        _ = (x i ^ ((k : ℤ) + (j.val : ℤ) + 1) - x i ^ (-((k : ℤ) + (j.val : ℤ) + 1))) -
            t ^ (j.val + 1) * (x i ^ ((k : ℤ) - ((j.val : ℤ) + 1)) - x i ^ (-((k : ℤ) - ((j.val : ℤ) + 1)))) -
            t * (x i ^ ((k : ℤ) + (j.val : ℤ) - 1) - x i ^ (-((k : ℤ) + (j.val : ℤ) - 1))) +
            t ^ j.val * (x i ^ ((k : ℤ) - ((j.val : ℤ) - 1)) - x i ^ (-((k : ℤ) - ((j.val : ℤ) - 1)))) := by
            rw [m1, m2, m3, m4, n1, n2, n3, n4, e1, e2, e3, e4, e5, e6, e7, e8]
        _ = _ := rfl
    rw [h_expand]
    by_cases hj0 : j.val = 0
    · simp only [hj0, ↓reduceIte, Nat.cast_zero, add_zero, pow_zero, one_mul, zero_sub, sub_neg_eq_add]
      ring
    · simp only [hj0, ↓reduceIte]
      by_cases hj1 : j.val = 1
      · simp only [hj1, ↓reduceIte, Nat.cast_one, pow_one, add_sub_cancel_right, sub_self]
        have h1 : (k : ℤ) + 1 + 1 = k + 2 := by ring
        have h2 : (k : ℤ) - (1 + 1) = k - 2 := by ring
        have h4 : (k : ℤ) - 0 = k := by ring
        rw [h1, h2, h4]; ring_nf
      · simp only [hj1, ↓reduceIte]
        have hp : t * t ^ (j.val - 1) = t ^ j.val := by
          have : j.val = (j.val - 1) + 1 := by omega
          conv_rhs => rw [this, pow_succ']
        ring_nf at *
        linear_combination (eta x i (1 + (k : ℤ) - (j.val : ℤ))) * hp.symm
  have hT_upper : T.IsUpperTriangular := by
    intro r j hr
    simp only [T, Matrix.of_apply]
    have hne : r ≠ j := ne_of_gt hr
    have hne2 : r.val + 2 ≠ j.val := by
      have : j.val < r.val := hr
      omega
    simp [hne, hne2]
  have hT_det : T.det = 2 := by
    rw [Matrix.det_of_isUpperTriangular hT_upper]
    have hdiag : ∀ j : Fin n, T j j = if j = ⟨0, hn⟩ then 2 else 1 := fun j => by
      simp [T, Fin.ext_iff]
    simp_rw [hdiag]
    simp
  rw [hmul, Matrix.det_mul, hT_det]
  have h2 : (2 : Coeff n) ≠ 0 := by norm_num
  dsimp [C]
  field_simp [h2]
  ring

end WeylCAndHL

section OrthoAndPowery

lemma elementary_eq_zero_of_lt {n : ℕ} (x : Fin n → Coeff n) {r : ℤ} (hr : r < 0) :
    elementary x r = 0 := by
  simp [elementary, hr]

lemma elementary_eq_zero_of_gt {n : ℕ} (x : Fin n → Coeff n) {r : ℤ} (hr : 2 * (n : ℤ) < r) :
    elementary x r = 0 := by
  rw [elementary]
  split_ifs with h
  · rfl
  · apply Finset.sum_eq_zero
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    exfalso
    have hcard : S.card ≤ Fintype.card (Fin n × Bool) := Finset.card_le_univ S
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hcard
    omega

lemma elementary_symm_nat {n : ℕ} (x : Fin n → Coeff n) (hx : ∀ i, x i ≠ 0) (r : ℕ) (hr : r ≤ 2 * n) :
    elementary x ((2 * n - r : ℕ) : ℤ) = elementary x (r : ℤ) := by
  have h1 : ¬ ((2 * n - r : ℕ) : ℤ) < 0 := by omega
  have h2 : ¬ (r : ℤ) < 0 := by omega
  simp only [elementary, h1, h2, ↓reduceIte, Int.toNat_natCast]
  let f : Fin n × Bool → Coeff n := fun a => if a.2 then (x a.1)⁻¹ else x a.1
  have h_all : ∏ a : Fin n × Bool, f a = 1 := by
    rw [Fintype.prod_prod_type]
    apply Finset.prod_eq_one
    intro i _
    rw [Fintype.prod_bool]
    simp only [f, ↓reduceIte, Bool.false_eq_true]
    exact inv_mul_cancel₀ (hx i)
  have hf_ne : ∀ a, f a ≠ 0 := fun ⟨i, b⟩ => by
    cases b <;> simp [f, hx i]
  let flip : Fin n × Bool ≃ Fin n × Bool :=
    ⟨fun a => (a.1, !a.2), fun a => (a.1, !a.2), fun ⟨i, b⟩ => by cases b <;> rfl, fun ⟨i, b⟩ => by cases b <;> rfl⟩
  have hff : ∀ a : Fin n × Bool, flip (flip a) = a := fun ⟨i, b⟩ => by cases b <;> rfl
  let φ : Finset (Fin n × Bool) → Finset (Fin n × Bool) := fun S => (Finset.univ \ S).map flip.toEmbedding
  have hmem_φ : ∀ S a, a ∈ φ S ↔ flip a ∉ S := by
    intro S a
    simp only [φ, Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hxS, rfl⟩
      simpa [hff x] using hxS
    · intro ha
      exact ⟨flip a, ha, hff a⟩
  have hφ_inv : ∀ S, φ (φ S) = S := fun S => by
    ext a
    rw [hmem_φ, hmem_φ, hff a, not_not]
  refine Finset.sum_nbij' φ φ ?_ ?_ (fun S _ => hφ_inv S) (fun S _ => hφ_inv S) ?_
  · intro S hS
    simp only [Finset.mem_powersetCard] at hS ⊢
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_map, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hS.2]
    omega
  · intro S hS
    simp only [Finset.mem_powersetCard] at hS ⊢
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_map, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hS.2]
    omega
  · intro S _
    have hinv : ∀ a, f (flip a) = (f a)⁻¹ := by
      rintro ⟨i, b⟩; cases b <;> simp [f, flip]
    have hdisj : Disjoint S (Finset.univ \ S) :=
      Finset.disjoint_left.mpr fun a ha1 ha2 => (Finset.mem_sdiff.mp ha2).2 ha1
    have hunion : S ∪ (Finset.univ \ S) = Finset.univ := by
      ext a; simp
    have hmul : (∏ a ∈ S, f a) * (∏ a ∈ Finset.univ \ S, f a) = 1 := by
      rw [← Finset.prod_union hdisj, hunion, h_all]
    calc ∏ a ∈ S, f a
      _ = (∏ a ∈ Finset.univ \ S, f a)⁻¹ := eq_inv_of_mul_eq_one_left hmul
      _ = ∏ a ∈ Finset.univ \ S, (f a)⁻¹ := by rw [Finset.prod_inv_distrib]
      _ = ∏ a ∈ Finset.univ \ S, f (flip a) := Finset.prod_congr rfl fun a _ => (hinv a).symm
      _ = ∏ a ∈ φ S, f a := by simp only [φ, Finset.prod_map]; rfl

lemma elementary_symm {n : ℕ} (x : Fin n → Coeff n) (hx : ∀ i, x i ≠ 0) (r : ℤ) :
    elementary x ((n : ℤ) + r) = elementary x ((n : ℤ) - r) := by
  by_cases h1 : (n : ℤ) + r < 0
  · have h2 : 2 * (n : ℤ) < (n : ℤ) - r := by omega
    rw [elementary_eq_zero_of_lt x h1, elementary_eq_zero_of_gt x h2]
  · by_cases h2 : (n : ℤ) - r < 0
    · have h1' : 2 * (n : ℤ) < (n : ℤ) + r := by omega
      rw [elementary_eq_zero_of_gt x h1', elementary_eq_zero_of_lt x h2]
    · have hle : ((n : ℤ) - r).toNat ≤ 2 * n := by omega
      have hsymm := elementary_symm_nat x hx ((n : ℤ) - r).toNat hle
      have heq1 : ((2 * n - ((n : ℤ) - r).toNat : ℕ) : ℤ) = (n : ℤ) + r := by omega
      have heq2 : ((((n : ℤ) - r).toNat : ℕ) : ℤ) = (n : ℤ) - r := by omega
      rw [heq1, heq2] at hsymm
      exact hsymm

noncomputable def elemPoly (n : ℕ) (x : Fin n → Coeff n) : Polynomial (Coeff n) :=
  ∏ a : Fin n × Bool, (1 + Polynomial.C (if a.2 then (x a.1)⁻¹ else x a.1) * Polynomial.X)

lemma elemPoly_natDegree_le (n : ℕ) (x : Fin n → Coeff n) :
    (elemPoly n x).natDegree ≤ 2 * n := by
  let g : Fin n × Bool → Polynomial (Coeff n) := fun a =>
    1 + Polynomial.C (if a.2 then (x a.1)⁻¹ else x a.1) * Polynomial.X
  change (∏ a : Fin n × Bool, g a).natDegree ≤ 2 * n
  have h1 : (∏ a : Fin n × Bool, g a).natDegree ≤ ∑ a : Fin n × Bool, (g a).natDegree :=
    Polynomial.natDegree_prod_le Finset.univ g
  have h2 : ∀ a : Fin n × Bool, (g a).natDegree ≤ 1 := fun a =>
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  have h3 : (∑ a : Fin n × Bool, (g a).natDegree) ≤ ∑ _a : Fin n × Bool, 1 :=
    Finset.sum_le_sum fun a _ => h2 a
  have h4 : (∑ _a : Fin n × Bool, (1 : ℕ)) = 2 * n := by
    simp [Fintype.card_prod]; ring
  omega

lemma elemPoly_coeff (n : ℕ) (x : Fin n → Coeff n) (r : ℕ) :
    (elemPoly n x).coeff r = elementary x (r : ℤ) := by
  rw [elemPoly, Finset.prod_one_add, Polynomial.finsetSum_coeff]
  have hnot : ¬ (r : ℤ) < 0 := by omega
  simp only [elementary, hnot, ↓reduceIte, Int.toNat_natCast]
  have hterm : ∀ S : Finset (Fin n × Bool),
      (∏ a ∈ S, Polynomial.C (if a.2 then (x a.1)⁻¹ else x a.1) * Polynomial.X).coeff r =
      if S.card = r then ∏ a ∈ S, (if a.2 then (x a.1)⁻¹ else x a.1) else 0 := by
    intro S
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod Polynomial.C,
      Polynomial.coeff_C_mul_X_pow]
    simp only [eq_comm]
  simp_rw [hterm, ← Finset.sum_filter, Finset.powersetCard_eq_filter]

lemma elemPoly_eval_neg_x (n : ℕ) (x : Fin n → Coeff n) (hx : ∀ i, x i ≠ 0) (i : Fin n) :
    (elemPoly n x).eval (-(x i)) = 0 ∧ (elemPoly n x).eval (-(x i)⁻¹) = 0 := by
  have hev : ∀ z : Coeff n, (elemPoly n x).eval z =
      ∏ a : Fin n × Bool, (1 + (if a.2 then (x a.1)⁻¹ else x a.1) * z) := by
    intro z
    rw [elemPoly, Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    simp
  rw [hev, hev]
  constructor
  · apply Finset.prod_eq_zero (Finset.mem_univ (i, true))
    simp [inv_mul_cancel₀ (hx i)]
  · apply Finset.prod_eq_zero (Finset.mem_univ (i, false))
    simp [mul_inv_cancel₀ (hx i)]

lemma ortho_row_sum {n : ℕ} (k : ℕ) (i : Fin n) (c : ℕ) (hc : 1 ≤ c) (hck : c ≤ k) :
    let x : Fin n → Coeff n := fun j => variableAt (some j)
    ∑ w : Fin (n + k), (-1 : Coeff n) ^ (w.val + 1) * eta x i ((w.val : ℤ) + 1) *
      (elementary x ((n : ℤ) - ((w.val : ℤ) + 1) + (c : ℤ)) -
        elementary x ((n : ℤ) - ((w.val : ℤ) + 1) - (c : ℤ))) = 0 := by
  intro x
  have hxi := x_ne_zero i
  obtain ⟨hev1, hev2⟩ := elemPoly_eval_neg_x n x x_ne_zero i
  have hsum_eval : ∀ z : Coeff n,
      (elemPoly n x).eval z = ∑ r ∈ Finset.range (2 * n + 1), elementary x (r : ℤ) * z ^ r := by
    intro z
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (elemPoly_natDegree_le n x))]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [elemPoly_coeff]
  have hev1' := hsum_eval (-(x i))
  have hev2' := hsum_eval (-(x i)⁻¹)
  rw [hev1] at hev1'
  rw [hev2] at hev2'
  have hdiff : ∑ r ∈ Finset.range (2 * n + 1),
      (-1 : Coeff n) ^ r * elementary x (r : ℤ) * eta x i ((n : ℤ) - (r : ℤ) - (c : ℤ)) = 0 := by
    have h1 := congrArg (x i ^ ((n : ℤ) - (c : ℤ)) * ·) hev2'
    have h2 := congrArg ((x i)⁻¹ ^ ((n : ℤ) - (c : ℤ)) * ·) hev1'
    simp only [mul_zero] at h1 h2
    have hA : ∑ r ∈ Finset.range (2 * n + 1),
        (x i ^ ((n : ℤ) - (c : ℤ)) * (elementary x (r : ℤ) * (-(x i)⁻¹) ^ r) -
          (x i)⁻¹ ^ ((n : ℤ) - (c : ℤ)) * (elementary x (r : ℤ) * (-(x i)) ^ r)) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← h1, ← h2, sub_self]
    rw [← hA]
    refine Finset.sum_congr rfl fun r _ => ?_
    have np1 : (-(x i)⁻¹) ^ r = (-1 : Coeff n) ^ r * (x i)⁻¹ ^ r := neg_pow _ _
    have np2 : (-x i) ^ r = (-1 : Coeff n) ^ r * x i ^ r := neg_pow _ _
    have e1 : x i ^ ((n : ℤ) - (c : ℤ)) * ((x i)⁻¹ ^ r) = x i ^ ((n : ℤ) - (r : ℤ) - (c : ℤ)) := by
      rw [inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hxi]; congr 1; ring
    have e2 : (x i)⁻¹ ^ ((n : ℤ) - (c : ℤ)) * (x i ^ r) = (x i)⁻¹ ^ ((n : ℤ) - (r : ℤ) - (c : ℤ)) := by
      have hxi' : (x i)⁻¹ ≠ 0 := inv_ne_zero hxi
      rw [← zpow_natCast, show x i ^ (r : ℤ) = (x i)⁻¹ ^ (-(r : ℤ)) from by rw [inv_zpow, ← zpow_neg, neg_neg],
        ← zpow_add₀ hxi']; congr 1; ring
    rw [eta]
    calc (-1 : Coeff n) ^ r * elementary x (r : ℤ) *
          (x i ^ ((n : ℤ) - (r : ℤ) - (c : ℤ)) - (x i)⁻¹ ^ ((n : ℤ) - (r : ℤ) - (c : ℤ)))
      _ = (-1 : Coeff n) ^ r * elementary x (r : ℤ) *
            (x i ^ ((n : ℤ) - (c : ℤ)) * (x i)⁻¹ ^ r - (x i)⁻¹ ^ ((n : ℤ) - (c : ℤ)) * x i ^ r) := by
          rw [e1, e2]
      _ = x i ^ ((n : ℤ) - (c : ℤ)) * (elementary x (r : ℤ) * ((-1 : Coeff n) ^ r * (x i)⁻¹ ^ r)) -
            (x i)⁻¹ ^ ((n : ℤ) - (c : ℤ)) * (elementary x (r : ℤ) * ((-1 : Coeff n) ^ r * x i ^ r)) := by ring
      _ = x i ^ ((n : ℤ) - (c : ℤ)) * (elementary x (r : ℤ) * (-(x i)⁻¹) ^ r) -
            (x i)⁻¹ ^ ((n : ℤ) - (c : ℤ)) * (elementary x (r : ℤ) * (-x i) ^ r) := by
          rw [← np1, ← np2]
  let sgnInt : ℤ → Coeff n := fun u => if Even u then 1 else -1
  have hsgn_neg : ∀ u : ℤ, sgnInt (-u) = sgnInt u := fun u => by simp [sgnInt, even_neg]
  have hsgn_nat : ∀ a : ℕ, sgnInt (a : ℤ) = (-1 : Coeff n) ^ a := by
    intro a
    simp only [sgnInt, Int.even_coe_nat]
    by_cases ha : Even a
    · simp [ha]
    · simp [ha, Odd.neg_one_pow (Nat.not_even_iff_odd.mp ha)]
  have hsgn_add : ∀ u v : ℤ, sgnInt (u + v) = sgnInt u * sgnInt v := by
    intro u v
    simp only [sgnInt, Int.even_add]
    by_cases hu : Even u <;> by_cases hv : Even v <;> simp [hu, hv]
  have hsgn_sub : ∀ u v : ℤ, sgnInt (u - v) = sgnInt u * sgnInt v := by
    intro u v
    rw [sub_eq_add_neg, hsgn_add, hsgn_neg]
  let N : ℕ := n + k
  let filt : Finset ℤ := (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter
    fun u => 0 ≤ (n : ℤ) - (c : ℤ) - u ∧ (n : ℤ) - (c : ℤ) - u ≤ 2 * (n : ℤ)
  have hfilt : ∑ u ∈ filt, sgnInt u * elementary x ((n : ℤ) - (c : ℤ) - u) * eta x i u = 0 := by
    have hbij : ∑ r ∈ Finset.range (2 * n + 1),
          sgnInt ((n : ℤ) - (c : ℤ) - (r : ℤ)) * elementary x (r : ℤ) * eta x i ((n : ℤ) - (r : ℤ) - (c : ℤ)) =
        ∑ u ∈ filt, sgnInt u * elementary x ((n : ℤ) - (c : ℤ) - u) * eta x i u := by
      refine Finset.sum_nbij' (fun r => (n : ℤ) - (c : ℤ) - (r : ℤ))
        (fun u => ((n : ℤ) - (c : ℤ) - u).toNat) ?_ ?_ ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_range] at hr
        simp only [filt, Finset.mem_filter, Finset.mem_Icc]
        omega
      · intro u hu
        simp only [filt, Finset.mem_filter, Finset.mem_Icc] at hu
        rw [Finset.mem_range]
        omega
      · intro r _
        omega
      · intro u hu
        simp only [filt, Finset.mem_filter, Finset.mem_Icc] at hu
        omega
      · intro r _
        have heq1 : (n : ℤ) - (c : ℤ) - ((n : ℤ) - (c : ℤ) - (r : ℤ)) = r := by ring
        have heq2 : (n : ℤ) - (r : ℤ) - (c : ℤ) = (n : ℤ) - (c : ℤ) - (r : ℤ) := by ring
        rw [heq1, heq2]
    rw [← hbij]
    have hfact : ∑ r ∈ Finset.range (2 * n + 1),
        sgnInt ((n : ℤ) - (c : ℤ) - (r : ℤ)) * elementary x (r : ℤ) * eta x i ((n : ℤ) - (r : ℤ) - (c : ℤ)) =
        sgnInt ((n : ℤ) - (c : ℤ)) * ∑ r ∈ Finset.range (2 * n + 1),
          (-1 : Coeff n) ^ r * elementary x (r : ℤ) * eta x i ((n : ℤ) - (r : ℤ) - (c : ℤ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hsgn_sub, hsgn_nat]
      ring
    rw [hfact, hdiff, mul_zero]
  have hIcc : ∑ u ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      sgnInt u * elementary x ((n : ℤ) - (c : ℤ) - u) * eta x i u = 0 := by
    rw [← hfilt]
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro u hu hnot
    simp only [Finset.mem_filter, hu, true_and] at hnot
    have hzero : elementary x ((n : ℤ) - (c : ℤ) - u) = 0 := by
      by_cases hlt : (n : ℤ) - (c : ℤ) - u < 0
      · exact elementary_eq_zero_of_lt x hlt
      · have hgt : 2 * (n : ℤ) < (n : ℤ) - (c : ℤ) - u := by omega
        exact elementary_eq_zero_of_gt x hgt
    rw [hzero, mul_zero, zero_mul]
  have hsplit_pos : ∑ u ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        sgnInt u * elementary x ((n : ℤ) - (c : ℤ) - u) * eta x i u =
      ∑ w ∈ Finset.Icc (1 : ℤ) (N : ℤ), sgnInt w * eta x i w *
        (elementary x ((n : ℤ) - w - (c : ℤ)) - elementary x ((n : ℤ) - w + (c : ℤ))) := by
    have hsub : Finset.Icc (-(N : ℤ)) (N : ℤ) =
        insert 0 (Finset.Icc (1 : ℤ) (N : ℤ) ∪ Finset.Icc (-(N : ℤ)) (-1)) := by
      ext u
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]
      omega
    have hdisj0 : (0 : ℤ) ∉ Finset.Icc (1 : ℤ) (N : ℤ) ∪ Finset.Icc (-(N : ℤ)) (-1) := by
      simp
    have hdisj12 : Disjoint (Finset.Icc (1 : ℤ) (N : ℤ)) (Finset.Icc (-(N : ℤ)) (-1)) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [Finset.mem_Icc] at hu1 hu2
      omega
    rw [hsub, Finset.sum_insert hdisj0, Finset.sum_union hdisj12]
    have h0 : sgnInt 0 * elementary x ((n : ℤ) - (c : ℤ) - 0) * eta x i 0 = 0 := by simp
    rw [h0, zero_add]
    have hneg_sum : ∑ u ∈ Finset.Icc (-(N : ℤ)) (-1),
          sgnInt u * elementary x ((n : ℤ) - (c : ℤ) - u) * eta x i u =
        ∑ w ∈ Finset.Icc (1 : ℤ) (N : ℤ),
          (- sgnInt w * eta x i w * elementary x ((n : ℤ) - w + (c : ℤ))) := by
      refine Finset.sum_nbij' (fun u => -u) (fun w => -w) ?_ ?_ ?_ ?_ ?_
      · intro u hu; simp only [Finset.mem_Icc] at hu ⊢; omega
      · intro w hw; simp only [Finset.mem_Icc] at hw ⊢; omega
      · intro u _; omega
      · intro w _; omega
      · intro u _
        have hpos_eq : u = -(-u) := by ring
        rw [hpos_eq]
        rw [hsgn_neg (-u), eta_neg x i (-u), sub_neg_eq_add]
        have helem : elementary x ((n : ℤ) - (c : ℤ) + (-u)) =
            elementary x ((n : ℤ) - (-u) + (c : ℤ)) := by
          have := elementary_symm x x_ne_zero ((-u) - (c : ℤ))
          convert this using 2 <;> ring
        rw [← hpos_eq, helem]
        ring
    rw [hneg_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    have : (n : ℤ) - (c : ℤ) - w = (n : ℤ) - w - (c : ℤ) := by ring
    rw [this]; ring
  rw [hsplit_pos] at hIcc
  have hfin : ∑ w : Fin (n + k), (-1 : Coeff n) ^ (w.val + 1) * eta x i ((w.val : ℤ) + 1) *
        (elementary x ((n : ℤ) - ((w.val : ℤ) + 1) + (c : ℤ)) -
          elementary x ((n : ℤ) - ((w.val : ℤ) + 1) - (c : ℤ))) =
      - ∑ w ∈ Finset.Icc (1 : ℤ) (N : ℤ), sgnInt w * eta x i w *
          (elementary x ((n : ℤ) - w - (c : ℤ)) - elementary x ((n : ℤ) - w + (c : ℤ))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij (fun w : Fin (n + k) => ((w.val : ℤ) + 1)) ?_ ?_ ?_ ?_
    · intro w _
      simp only [Finset.mem_Icc, N]
      omega
    · intro w1 _ w2 _ heq
      exact Fin.ext (Int.ofNat.inj (add_right_cancel heq))
    · intro u hu
      simp only [Finset.mem_coe, Finset.mem_Icc, N] at hu
      have hu1 : (u - 1).toNat < n + k := by omega
      refine ⟨⟨(u - 1).toNat, hu1⟩, Finset.mem_univ _, ?_⟩
      change (((u - 1).toNat : ℤ) + 1) = u
      omega
    · intro w _
      have hsgn : sgnInt ((w.val : ℤ) + 1) = (-1 : Coeff n) ^ (w.val + 1) := by
        simpa [Nat.cast_add, Nat.cast_one] using hsgn_nat (w.val + 1)
      rw [hsgn]; ring
  rw [hfin, hIcc, neg_zero]

lemma invCount_w_z {n k : ℕ} (w : Fin n ↪o Fin (n + k))
    (z : Fin k → Fin (n + k)) (hz : Function.Injective z) (hw_ne_z : ∀ i r, w i ≠ z r) :
    let σ_fun : Fin n ⊕ Fin k → Fin (n + k) := fun q => match q with | Sum.inl i => w i | Sum.inr r => z r
    have hσ_inj : Function.Injective σ_fun := by
      intro q1 q2 h
      rcases q1 with i1 | r1 <;> rcases q2 with i2 | r2
      · exact congrArg Sum.inl (w.injective h)
      · exact absurd h (hw_ne_z i1 r2)
      · exact absurd h.symm (hw_ne_z i2 r1)
      · exact congrArg Sum.inr (hz h)
    have hσ_bij : Function.Bijective σ_fun :=
      (Fintype.bijective_iff_injective_and_card σ_fun).mpr ⟨hσ_inj, by simp⟩
    let π : Equiv.Perm (Fin (n + k)) := finSumFinEquiv.symm.trans (Equiv.ofBijective σ_fun hσ_bij)
    k * (k - 1) / 2 + invCount (fun a => (π a).val) =
      invCount (fun r => (z r).val) + ∑ r : Fin k, (n + k - 1 - (z r).val) := by
  intro σ_fun hσ_inj hσ_bij π
  let N := n + k
  let e : Fin n ⊕ Fin k ≃ Fin N := finSumFinEquiv
  let σ_Z : Fin n ⊕ Fin k ≃ Fin N := Equiv.ofBijective σ_fun hσ_bij
  let S_all := (Finset.univ : Finset (Fin N × Fin N)).filter
    fun p => p.1 < p.2 ∧ (π p.2).val < (π p.1).val
  let S_sum := (Finset.univ : Finset ((Fin n ⊕ Fin k) × (Fin n ⊕ Fin k))).filter
    fun q => e q.1 < e q.2 ∧ (π (e q.2)).val < (π (e q.1)).val
  have hcard_S : S_all.card = S_sum.card := by
    refine (Finset.card_nbij (fun q => (e q.1, e q.2)) ?_ ?_ ?_).symm
    · intro q hq
      simp only [S_sum, S_all, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact hq
    · intro q1 _ q2 _ heq
      ext <;> [exact e.injective (congrArg Prod.fst heq); exact e.injective (congrArg Prod.snd heq)]
    · intro p hp
      simp only [S_all, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨(e.symm p.1, e.symm p.2), ?_, by simp⟩
      simp only [S_sum, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.apply_symm_apply]
      exact hp
  have hel : ∀ i : Fin n, (e (Sum.inl i)).val = i.val := fun i => by
    dsimp only [e, N]; rw [finSumFinEquiv_apply_left]; rfl
  have her : ∀ r : Fin k, (e (Sum.inr r)).val = n + r.val := fun r => by
    dsimp only [e, N]; rw [finSumFinEquiv_apply_right]; rfl
  have hsplit_S : S_sum.card =
      ((Finset.univ : Finset (Fin k × Fin k)).filter
        fun p => p.1 < p.2 ∧ (z p.2).val < (z p.1).val).card +
      ((Finset.univ : Finset (Fin n × Fin k)).filter
        fun p => (z p.2).val < (w p.1).val).card := by
    let f_zz := (Finset.univ : Finset (Fin k × Fin k)).filter
      fun p => p.1 < p.2 ∧ (z p.2).val < (z p.1).val
    let f_wz := (Finset.univ : Finset (Fin n × Fin k)).filter
      fun p => (z p.2).val < (w p.1).val
    let A1 := f_zz.image (fun p : Fin k × Fin k => ((Sum.inr p.1 : Fin n ⊕ Fin k), (Sum.inr p.2 : Fin n ⊕ Fin k)))
    let A2 := f_wz.image (fun p : Fin n × Fin k => ((Sum.inl p.1 : Fin n ⊕ Fin k), (Sum.inr p.2 : Fin n ⊕ Fin k)))
    have hS_union : S_sum = A1 ∪ A2 := by
      ext ⟨q1, q2⟩
      simp only [S_sum, A1, A2, f_zz, f_wz, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and]
      rcases q1 with i1 | r1 <;> rcases q2 with i2 | r2
      · constructor
        · rintro ⟨hlt1, hlt2⟩
          have hi : i1 < i2 := by
            rw [Fin.lt_def, hel, hel] at hlt1
            exact Fin.lt_def.mpr hlt1
          have hw : w i1 < w i2 := w.strictMono hi
          have hπ1 : π (e (Sum.inl i1)) = w i1 := by simp [π, σ_fun, e]
          have hπ2 : π (e (Sum.inl i2)) = w i2 := by simp [π, σ_fun, e]
          rw [hπ1, hπ2] at hlt2
          exact absurd (lt_trans hw hlt2) (lt_irrefl _)
        · rintro (⟨p, _, hp⟩ | ⟨p, _, hp⟩) <;> cases hp
      · have he_lt : e (Sum.inl i1) < e (Sum.inr r2) := by
          rw [Fin.lt_def, hel, her]
          omega
        have hπ1 : π (e (Sum.inl i1)) = w i1 := by simp [π, σ_fun, e]
        have hπ2 : π (e (Sum.inr r2)) = z r2 := by simp [π, σ_fun, e]
        rw [hπ1, hπ2]
        constructor
        · intro ⟨_, hlt⟩; exact Or.inr ⟨(i1, r2), hlt, rfl⟩
        · rintro (⟨p, _, hp⟩ | ⟨p, hp, hpeq⟩)
          · cases hp
          · cases hpeq; exact ⟨he_lt, hp⟩
      · constructor
        · rintro ⟨hlt1, _⟩
          exfalso
          rw [Fin.lt_def, hel, her] at hlt1
          omega
        · rintro (⟨p, _, hp⟩ | ⟨p, _, hp⟩) <;> cases hp
      · have he_lt : e (Sum.inr r1) < e (Sum.inr r2) ↔ r1 < r2 := by
          rw [Fin.lt_def, Fin.lt_def, her, her]
          omega
        have hπ1 : π (e (Sum.inr r1)) = z r1 := by simp [π, σ_fun, e]
        have hπ2 : π (e (Sum.inr r2)) = z r2 := by simp [π, σ_fun, e]
        rw [he_lt, hπ1, hπ2]
        constructor
        · intro h; exact Or.inl ⟨(r1, r2), h, rfl⟩
        · rintro (⟨p, hp, hpeq⟩ | ⟨p, _, hp⟩)
          · cases hpeq; exact hp
          · cases hp
    have hdisj : Disjoint A1 A2 := by
      rw [Finset.disjoint_left]
      rintro ⟨q1, q2⟩ h1 h2
      simp only [A1, A2, Finset.mem_image] at h1 h2
      rcases h1 with ⟨_, _, h1e⟩
      rcases h2 with ⟨_, _, h2e⟩
      rw [← h1e] at h2e
      exact absurd (congrArg Prod.fst h2e) (by simp)
    have hA1 : Function.Injective (fun p : Fin k × Fin k => ((Sum.inr p.1 : Fin n ⊕ Fin k), (Sum.inr p.2 : Fin n ⊕ Fin k))) :=
      fun _ _ h => Prod.ext (Sum.inr.inj (congrArg Prod.fst h)) (Sum.inr.inj (congrArg Prod.snd h))
    have hA2 : Function.Injective (fun p : Fin n × Fin k => ((Sum.inl p.1 : Fin n ⊕ Fin k), (Sum.inr p.2 : Fin n ⊕ Fin k))) :=
      fun _ _ h => Prod.ext (Sum.inl.inj (congrArg Prod.fst h)) (Sum.inr.inj (congrArg Prod.snd h))
    rw [hS_union, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hA1,
      Finset.card_image_of_injective _ hA2]
  have hsplit_wz : ((Finset.univ : Finset (Fin n × Fin k)).filter fun p => (z p.2).val < (w p.1).val).card +
      ((Finset.univ : Finset (Fin k × Fin k)).filter fun p => (z p.1).val < (z p.2).val).card =
      ∑ r : Fin k, (n + k - 1 - (z r).val) := by
    have hLHS1 : ((Finset.univ : Finset (Fin n × Fin k)).filter fun p => (z p.2).val < (w p.1).val).card =
        ∑ r : Fin k, ((Finset.univ : Finset (Fin n)).filter fun i => (z r).val < (w i).val).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
      simp_rw [← Finset.card_filter]
    have hLHS2 : ((Finset.univ : Finset (Fin k × Fin k)).filter fun p => (z p.1).val < (z p.2).val).card =
        ∑ r : Fin k, ((Finset.univ : Finset (Fin k)).filter fun s => (z r).val < (z s).val).card := by
      simp_rw [Finset.card_filter]
      exact Fintype.sum_prod_type _
    rw [hLHS1, hLHS2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    let Igt := (Finset.univ : Finset (Fin N)).filter fun v => (z r).val < v.val
    have hIgt_card : Igt.card = n + k - 1 - (z r).val := by
      rw [← Finset.card_range (n + k - 1 - (z r).val)]
      refine Finset.card_nbij (fun v : Fin N => v.val - ((z r).val + 1)) ?_ ?_ ?_
      · intro v hv
        simp only [Igt, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        dsimp only
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
      · intro v1 hv1 v2 hv2 heq
        simp only [Igt, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
        dsimp only at heq
        exact Fin.ext (by omega)
      · intro d hd
        rw [Finset.mem_coe, Finset.mem_range] at hd
        refine ⟨⟨(z r).val + 1 + d, by omega⟩, ?_, by dsimp only; omega⟩
        simp only [Igt, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    rw [← hIgt_card]
    let Iw := ((Finset.univ : Finset (Fin n)).filter fun i => (z r).val < (w i).val).image w
    let Iz := ((Finset.univ : Finset (Fin k)).filter fun s => (z r).val < (z s).val).image z
    have hIgt_eq : Igt = Iw ∪ Iz := by
      ext v
      simp only [Igt, Iw, Iz, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · intro hv
        obtain ⟨q, hq⟩ := σ_Z.surjective v
        rcases q with i | s
        · have hwi : w i = v := by simpa [σ_Z, σ_fun] using hq
          exact Or.inl ⟨i, by rw [hwi]; exact hv, hwi⟩
        · have hzs : z s = v := by simpa [σ_Z, σ_fun] using hq
          exact Or.inr ⟨s, by rw [hzs]; exact hv, hzs⟩
      · rintro (⟨i, hi, rfl⟩ | ⟨s, hs, rfl⟩) <;> assumption
    have hdisj : Disjoint Iw Iz := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      simp only [Iw, Iz, Finset.mem_image] at h1 h2
      rcases h1 with ⟨i, _, hi⟩
      rcases h2 with ⟨s, _, hs⟩
      exact hw_ne_z i s (hi.trans hs.symm)
    rw [hIgt_eq, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ w.injective,
      Finset.card_image_of_injective _ hz]
  have hzlt_half : 2 * ((Finset.univ : Finset (Fin k × Fin k)).filter fun p => (z p.1).val < (z p.2).val).card =
      k * (k - 1) := by
    let P1 := (Finset.univ : Finset (Fin k × Fin k)).filter fun p => (z p.1).val < (z p.2).val
    let P2 := (Finset.univ : Finset (Fin k × Fin k)).filter fun p => (z p.2).val < (z p.1).val
    let Pne := (Finset.univ : Finset (Fin k × Fin k)).filter fun p => p.1 ≠ p.2
    have hP12 : P1.card = P2.card := by
      refine Finset.card_nbij (fun p : Fin k × Fin k => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [P1, P2, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
      · intro p1 _ p2 _ heq
        exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
      · intro p hp
        simp only [P2, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨(p.2, p.1), by simp only [P1, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; exact hp, rfl⟩
    have hPne_eq : Pne = P1 ∪ P2 := by
      ext ⟨a, b⟩
      simp only [Pne, P1, P2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hab
        have hne : (z a).val ≠ (z b).val := fun h => hab (hz (Fin.ext h))
        exact lt_or_gt_of_ne hne
      · rintro (h | h) heq <;> subst heq <;> exact lt_irrefl _ h
    have hPdisj : Disjoint P1 P2 := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [P1, P2, Finset.mem_filter] at h1 h2
      exact lt_asymm h1.2 h2.2
    have hPne_card : Pne.card = k * (k - 1) := by
      have hdiag : (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 = p.2) =
          (Finset.univ : Finset (Fin k)).image (fun r => (r, r)) := by
        ext ⟨a, b⟩; simp [eq_comm]
      have hpart : Pne ∪ (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 = p.2) = Finset.univ := by
        ext ⟨a, b⟩
        simp only [Pne, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_of_true (ne_or_eq a b) trivial
      have hd : Disjoint Pne ((Finset.univ : Finset (Fin k × Fin k)).filter fun p => p.1 = p.2) := by
        rw [Finset.disjoint_left]; intro p h1 h2; simp only [Pne, Finset.mem_filter] at h1 h2; exact h1.2 h2.2
      have hsum : Pne.card + ((Finset.univ : Finset (Fin k × Fin k)).filter fun p => p.1 = p.2).card = k * k := by
        rw [← Finset.card_union_of_disjoint hd, hpart, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      rw [hdiag, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h), Finset.card_univ,
        Fintype.card_fin] at hsum
      rw [Nat.mul_sub_left_distrib, mul_one]
      omega
    calc 2 * P1.card = P1.card + P1.card := two_mul _
      _ = P1.card + P2.card := by rw [hP12]
      _ = (P1 ∪ P2).card := (Finset.card_union_of_disjoint hPdisj).symm
      _ = Pne.card := by rw [hPne_eq]
      _ = k * (k - 1) := hPne_card
  have hzlt_div : ((Finset.univ : Finset (Fin k × Fin k)).filter fun p => (z p.1).val < (z p.2).val).card =
      k * (k - 1) / 2 := by
    rw [← hzlt_half, Nat.mul_div_right _ (by omega)]
  have hinv_pi : invCount (fun a => (π a).val) = S_all.card := rfl
  have hinv_z : invCount (fun r => (z r).val) =
      ((Finset.univ : Finset (Fin k × Fin k)).filter fun p => p.1 < p.2 ∧ (z p.2).val < (z p.1).val).card := rfl
  rw [← hzlt_div, hinv_pi, hcard_S, hsplit_S, hinv_z]
  calc ((Finset.univ : Finset (Fin k × Fin k)).filter fun p => (z p.1).val < (z p.2).val).card +
        (invCount (fun r => (z r).val) +
          ((Finset.univ : Finset (Fin n × Fin k)).filter fun p => (z p.2).val < (w p.1).val).card)
    _ = invCount (fun r => (z r).val) +
          (((Finset.univ : Finset (Fin n × Fin k)).filter fun p => (z p.2).val < (w p.1).val).card +
            ((Finset.univ : Finset (Fin k × Fin k)).filter fun p => (z p.1).val < (z p.2).val).card) := by
        rw [hinv_z]; ring
    _ = invCount (fun r => (z r).val) + ∑ r : Fin k, (n + k - 1 - (z r).val) := by
        rw [hsplit_wz]

lemma invCount_blockSwap (a b : ℕ) :
    let castEquiv : Fin (b + a) ≃ Fin (a + b) :=
      ⟨Fin.cast (add_comm b a), Fin.cast (add_comm a b), fun _ => Fin.ext rfl, fun _ => Fin.ext rfl⟩
    let e1 : Fin b ⊕ Fin a ≃ Fin (a + b) := finSumFinEquiv.trans castEquiv
    let e2 : Fin a ⊕ Fin b ≃ Fin (a + b) := finSumFinEquiv
    let ψ : Equiv.Perm (Fin (a + b)) := e2.symm.trans ((Equiv.sumComm (Fin a) (Fin b)).trans e1)
    invCount (fun x => (ψ x).val) = a * b := by
  intro castEquiv e1 e2 ψ
  have hel1 : ∀ j : Fin b, (e1 (Sum.inl j)).val = j.val := fun j => by
    dsimp only [e1, castEquiv]; rw [Equiv.trans_apply, finSumFinEquiv_apply_left]; rfl
  have her1 : ∀ i : Fin a, (e1 (Sum.inr i)).val = b + i.val := fun i => by
    dsimp only [e1, castEquiv]; rw [Equiv.trans_apply, finSumFinEquiv_apply_right]; rfl
  have hel2 : ∀ i : Fin a, (e2 (Sum.inl i)).val = i.val := fun i => by
    dsimp only [e2]; rw [finSumFinEquiv_apply_left]; rfl
  have her2 : ∀ j : Fin b, (e2 (Sum.inr j)).val = a + j.val := fun j => by
    dsimp only [e2]; rw [finSumFinEquiv_apply_right]; rfl
  let S_all := (Finset.univ : Finset (Fin (a + b) × Fin (a + b))).filter
    fun p => p.1 < p.2 ∧ (ψ p.2).val < (ψ p.1).val
  have hinv : invCount (fun x => (ψ x).val) = S_all.card := rfl
  rw [hinv]
  have hbij : S_all = (Finset.univ : Finset (Fin a × Fin b)).image
      (fun q => (e2 (Sum.inl q.1), e2 (Sum.inr q.2))) := by
    ext ⟨x, y⟩
    simp only [S_all, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hlt1, hlt2⟩
      rcases hx : e2.symm x with i1 | j1 <;> rcases hy : e2.symm y with i2 | j2
      · have hx' : x = e2 (Sum.inl i1) := e2.symm_apply_eq.mp hx
        have hy' : y = e2 (Sum.inl i2) := e2.symm_apply_eq.mp hy
        have h1 : i1.val < i2.val := by rw [Fin.lt_def, hx', hy', hel2, hel2] at hlt1; exact hlt1
        have hψx : (ψ x).val = b + i1.val := by simp [ψ, hx', her1]
        have hψy : (ψ y).val = b + i2.val := by simp [ψ, hy', her1]
        omega
      · have hx' : x = e2 (Sum.inl i1) := e2.symm_apply_eq.mp hx
        have hy' : y = e2 (Sum.inr j2) := e2.symm_apply_eq.mp hy
        exact ⟨(i1, j2), by rw [hx', hy']⟩
      · have hx' : x = e2 (Sum.inr j1) := e2.symm_apply_eq.mp hx
        have hy' : y = e2 (Sum.inl i2) := e2.symm_apply_eq.mp hy
        exfalso
        rw [Fin.lt_def, hx', hy', her2, hel2] at hlt1
        omega
      · have hx' : x = e2 (Sum.inr j1) := e2.symm_apply_eq.mp hx
        have hy' : y = e2 (Sum.inr j2) := e2.symm_apply_eq.mp hy
        have h1 : j1.val < j2.val := by rw [Fin.lt_def, hx', hy', her2, her2] at hlt1; omega
        have hψx : (ψ x).val = j1.val := by simp [ψ, hx', hel1]
        have hψy : (ψ y).val = j2.val := by simp [ψ, hy', hel1]
        omega
    · rintro ⟨⟨i, j⟩, heq⟩
      have hx : x = e2 (Sum.inl i) := (congrArg Prod.fst heq).symm
      have hy : y = e2 (Sum.inr j) := (congrArg Prod.snd heq).symm
      rw [hx, hy]
      refine ⟨?_, ?_⟩
      · rw [Fin.lt_def, hel2, her2]; omega
      · have hψ1 : (ψ (e2 (Sum.inl i))).val = b + i.val := by simp [ψ, her1]
        have hψ2 : (ψ (e2 (Sum.inr j))).val = j.val := by simp [ψ, hel1]
        rw [hψ1, hψ2]; omega
  rw [hbij, Finset.card_image_of_injective]
  · simp
  · intro q1 q2 h
    exact Prod.ext (Sum.inl.inj (e2.injective (congrArg Prod.fst h)))
      (Sum.inr.inj (e2.injective (congrArg Prod.snd h)))

lemma sign_conj_sumCongr {a b : ℕ} (τ : Equiv.Perm (Fin b)) (e : Fin a ⊕ Fin b ≃ Fin (a + b)) :
    (Equiv.Perm.sign (e.symm.trans ((Equiv.sumCongr (Equiv.refl (Fin a)) τ).trans e)) : ℤ) =
      (Equiv.Perm.sign τ : ℤ) := by
  let P : Equiv.Perm (Fin a ⊕ Fin b) := Equiv.sumCongr (Equiv.refl (Fin a)) τ
  let Q : Equiv.Perm (Fin (a + b)) := e.symm.trans (P.trans e)
  let I : Matrix (Fin (a + b)) (Fin (a + b)) ℤ := 1
  have h1 : (I.submatrix id Q).det = (Equiv.Perm.sign Q : ℤ) := by
    rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute, Matrix.det_transpose,
      Matrix.det_one, mul_one]; rfl
  have h2 : (I.submatrix id Q).submatrix e e =
      Matrix.fromBlocks (1 : Matrix (Fin a) (Fin a) ℤ) (0 : Matrix (Fin a) (Fin b) ℤ)
        (0 : Matrix (Fin b) (Fin a) ℤ) ((1 : Matrix (Fin b) (Fin b) ℤ).submatrix id τ) := by
    ext p q
    simp only [I, Matrix.submatrix_apply, Matrix.one_apply, id_eq, Q, P, Equiv.trans_apply,
      Equiv.symm_apply_apply]
    rcases p with i | r <;> rcases q with j | s
    · simp [Equiv.sumCongr_apply, Matrix.fromBlocks_apply₁₁, Matrix.one_apply, e.injective.eq_iff]
    · simp [Equiv.sumCongr_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, e.injective.eq_iff]
    · simp [Equiv.sumCongr_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, e.injective.eq_iff]
    · simp [Equiv.sumCongr_apply, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, e.injective.eq_iff]
  have h3 : ((1 : Matrix (Fin b) (Fin b) ℤ).submatrix id τ).det = (Equiv.Perm.sign τ : ℤ) := by
    rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute, Matrix.det_transpose,
      Matrix.det_one, mul_one]; rfl
  rw [← h1, ← Matrix.det_submatrix_equiv_self e (I.submatrix id Q), h2,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, h3]

lemma orth_comp_minor {n k : ℕ} (hn : 0 < n) (z : Fin k → Fin (n + k)) (hz : Function.Injective z) :
    let x : Fin n → Coeff n := fun j => variableAt (some j)
    let Wset : Finset (Fin (n + k)) := Finset.univ \ Finset.univ.image z
    have hW_card : Wset.card = n := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Finset.card_image_of_injective _ hz,
        Finset.card_fin, Fintype.card_fin]
      omega
    let w : Fin n ↪o Fin (n + k) := Wset.orderEmbOfFin hW_card
    (Matrix.of fun r c : Fin k =>
      elementary x ((n : ℤ) - ((z r).val + 1) + (c.val + 1)) -
        elementary x ((n : ℤ) - ((z r).val + 1) - (c.val + 1))).det =
    (-1 : Coeff n) ^ (n * (n - 1) / 2 + invCount (fun r => (z r).val)) *
      (Matrix.of fun i j : Fin n => eta x i ((w j).val + 1)).det /
      (Matrix.of fun i j : Fin n => eta x i ((n : ℤ) - j.val)).det := by
  intro x Wset hW_card w
  let N := n + k
  let B : Matrix (Fin n) (Fin N) (Coeff n) := Matrix.of fun i j => eta x i ((j.val : ℤ) + 1)
  let A : Matrix (Fin N) (Fin k) (Coeff n) := Matrix.of fun j c =>
    (-1 : Coeff n) ^ (j.val + 1) *
      (elementary x ((n : ℤ) - ((j.val : ℤ) + 1) + (c.val + 1)) -
        elementary x ((n : ℤ) - ((j.val : ℤ) + 1) - (c.val + 1)))
  have hBA : B * A = 0 := by
    ext i c
    rw [Matrix.mul_apply, Matrix.zero_apply]
    have hcongr : ∑ j : Fin N, B i j * A j c =
        ∑ j : Fin N, (-1 : Coeff n) ^ (j.val + 1) * eta x i ((j.val : ℤ) + 1) *
          (elementary x ((n : ℤ) - ((j.val : ℤ) + 1) + (c.val + 1)) -
            elementary x ((n : ℤ) - ((j.val : ℤ) + 1) - (c.val + 1))) :=
      Finset.sum_congr rfl fun j _ => by dsimp only [B, A, Matrix.of_apply]; ring
    rw [hcongr]
    exact ortho_row_sum k i (c.val + 1) (by omega) c.isLt
  let C : Matrix (Fin k) (Fin N) (Coeff n) := Matrix.of fun r j =>
    if j.val = n + r.val then 1 else 0
  let E_W : Matrix (Fin N) (Fin n) (Coeff n) := Matrix.of fun j i =>
    if j = w i then 1 else 0
  let e : Fin n ⊕ Fin k ≃ Fin N := finSumFinEquiv
  let U0 : Matrix (Fin n ⊕ Fin k) (Fin N) (Coeff n) := Matrix.of fun p j =>
    match p with | Sum.inl i => B i j | Sum.inr r => C r j
  let V0 : Matrix (Fin N) (Fin n ⊕ Fin k) (Coeff n) := Matrix.of fun j q =>
    match q with | Sum.inl i => E_W j i | Sum.inr c => A j c
  let U : Matrix (Fin N) (Fin N) (Coeff n) := U0.submatrix e.symm id
  let V : Matrix (Fin N) (Fin N) (Coeff n) := V0.submatrix id e.symm
  -- 1. Compute (U * V).det via U0 * V0
  have hUV_eq : U * V = ((Matrix.fromBlocks (Matrix.of fun i j : Fin n => eta x i ((w j).val + 1))
      (0 : Matrix (Fin n) (Fin k) (Coeff n)) (C * E_W) (C * A)).submatrix e.symm e.symm) := by
    ext a b
    simp only [U, V, Matrix.submatrix_apply, Matrix.mul_apply]
    have hsum : ∑ j : Fin N, U0 (e.symm a) j * V0 j (e.symm b) =
        (Matrix.fromBlocks (Matrix.of fun i j : Fin n => eta x i ((w j).val + 1))
          (0 : Matrix (Fin n) (Fin k) (Coeff n)) (C * E_W) (C * A)) (e.symm a) (e.symm b) := by
      rcases e.symm a with i | r <;> rcases e.symm b with j' | c
      · simp only [U0, V0, Matrix.of_apply, Matrix.fromBlocks_apply₁₁, E_W, B]
        rw [Finset.sum_eq_single (w j')]
        · simp
        · intro x _ hx; simp [hx]
        · intro hx; exact absurd (Finset.mem_univ _) hx
      · simp only [U0, V0, Matrix.of_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        have := congrFun (congrFun hBA i) c
        simpa [Matrix.mul_apply, Matrix.zero_apply] using this
      · simp only [U0, V0, Matrix.of_apply, Matrix.fromBlocks_apply₂₁, Matrix.mul_apply]
      · simp only [U0, V0, Matrix.of_apply, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply]
    exact hsum
  have hdet_CA : (C * A).det = ∏ r : Fin k, (-1 : Coeff n) ^ (n + r.val + 1) := by
    have hCA_upper : (C * A).IsUpperTriangular := by
      intro r c hrc
      simp only [Matrix.mul_apply, C, A, Matrix.of_apply]
      have hrc' : c.val < r.val := hrc
      let j0 : Fin N := ⟨n + r.val, by omega⟩
      rw [Finset.sum_eq_single j0]
      · simp only [j0, ↓reduceIte, one_mul]
        have h1 : (n : ℤ) - ((n + r.val : ℕ) + 1 : ℤ) + (c.val + 1 : ℤ) < 0 := by omega
        have h2 : (n : ℤ) - ((n + r.val : ℕ) + 1 : ℤ) - (c.val + 1 : ℤ) < 0 := by omega
        rw [elementary_eq_zero_of_lt x h1, elementary_eq_zero_of_lt x h2, sub_self, mul_zero]
      · intro j _ hj
        have hne : j.val ≠ n + r.val := fun h => hj (Fin.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Matrix.det_of_isUpperTriangular hCA_upper]
    refine Finset.prod_congr rfl fun r _ => ?_
    simp only [Matrix.mul_apply, C, A, Matrix.of_apply]
    let j0 : Fin N := ⟨n + r.val, by omega⟩
    rw [Finset.sum_eq_single j0]
    · simp only [j0, ↓reduceIte, one_mul]
      have h1 : (n : ℤ) - ((n + r.val : ℕ) + 1 : ℤ) + (r.val + 1 : ℤ) = 0 := by omega
      have h2 : (n : ℤ) - ((n + r.val : ℕ) + 1 : ℤ) - (r.val + 1 : ℤ) < 0 := by omega
      rw [h1, elementary_eq_zero_of_lt x h2]
      have h0 : elementary x 0 = 1 := by simp [elementary]
      rw [h0]; ring
    · intro j _ hj
      have hne : j.val ≠ n + r.val := fun h => hj (Fin.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hUV_det : (U * V).det = (Matrix.of fun i j : Fin n => eta x i ((w j).val + 1)).det *
      ∏ r : Fin k, (-1 : Coeff n) ^ (n + r.val + 1) := by
    rw [hUV_eq, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂, hdet_CA]
  -- 2. Compute U.det
  have hU_det : U.det = (Matrix.of fun i j : Fin n => eta x i ((j.val : ℤ) + 1)).det := by
    have hU_eq : U.submatrix e e = Matrix.fromBlocks
        (Matrix.of fun i j : Fin n => eta x i ((j.val : ℤ) + 1))
        (Matrix.of fun (i : Fin n) (c : Fin k) => B i (e (Sum.inr c)))
        (0 : Matrix (Fin k) (Fin n) (Coeff n)) (1 : Matrix (Fin k) (Fin k) (Coeff n)) := by
      ext p q
      simp only [U, Matrix.submatrix_apply, Equiv.symm_apply_apply, id_eq]
      have hel : ∀ j : Fin n, (e (Sum.inl j)).val = j.val := fun j => by
        dsimp only [e, N]; rw [finSumFinEquiv_apply_left]; rfl
      have her : ∀ r : Fin k, (e (Sum.inr r)).val = n + r.val := fun r => by
        dsimp only [e, N]; rw [finSumFinEquiv_apply_right]; rfl
      rcases p with i | r <;> rcases q with j | c
      · simp only [U0, B, Matrix.of_apply, Matrix.fromBlocks_apply₁₁, hel]
      · simp [U0, B]
      · simp only [U0, C, Matrix.of_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, hel]
        rw [if_neg (by omega)]
      · simp only [U0, C, Matrix.of_apply, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, her]
        by_cases hrc : r = c
        · subst hrc; simp
        · have hne : c.val ≠ r.val := fun h => hrc (Fin.ext h).symm
          simp [hne, hrc]
    rw [← Matrix.det_submatrix_equiv_self e U, hU_eq, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  -- 3. Compute V.det via σ_Z : Fin n ⊕ Fin k ≃ Fin N
  have hw_mem : ∀ i, w i ∈ Wset := fun i => Finset.orderEmbOfFin_mem Wset hW_card i
  have hw_ne_z : ∀ i r, w i ≠ z r := fun i r h => by
    have hm := hw_mem i
    rw [h] at hm
    simp only [Wset, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and] at hm
    exact hm ⟨r, rfl⟩
  let σ_fun : Fin n ⊕ Fin k → Fin N := fun q => match q with | Sum.inl i => w i | Sum.inr r => z r
  have hσ_inj : Function.Injective σ_fun := by
    intro q1 q2 h
    rcases q1 with i1 | r1 <;> rcases q2 with i2 | r2
    · exact congrArg Sum.inl (w.injective h)
    · exact absurd h (hw_ne_z i1 r2)
    · exact absurd h.symm (hw_ne_z i2 r1)
    · exact congrArg Sum.inr (hz h)
  have hσ_bij : Function.Bijective σ_fun :=
    (Fintype.bijective_iff_injective_and_card σ_fun).mpr ⟨hσ_inj, by simp [N]⟩
  let σ_Z : Fin n ⊕ Fin k ≃ Fin N := Equiv.ofBijective σ_fun hσ_bij
  let π : Equiv.Perm (Fin N) := e.symm.trans σ_Z
  have hV_perm : V.submatrix π id = (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) (Coeff n))
      (Matrix.of fun i c => A (w i) c) (0 : Matrix (Fin k) (Fin n) (Coeff n))
      (Matrix.of fun r c => A (z r) c)).submatrix e.symm e.symm := by
    ext a b
    simp only [V, Matrix.submatrix_apply, π, Equiv.trans_apply, Equiv.apply_symm_apply, id_eq]
    rcases ha : e.symm a with i | r <;> rcases hb : e.symm b with j | c
    · simp [V0, E_W, σ_Z, σ_fun, w.injective.eq_iff, Matrix.one_apply]
    · simp [V0, σ_Z, σ_fun]
    · simp [V0, E_W, σ_Z, σ_fun, (hw_ne_z j r).symm]
    · simp [V0, σ_Z, σ_fun]
  have hAz_det : (Matrix.of fun r c : Fin k => A (z r) c).det =
      (∏ r : Fin k, (-1 : Coeff n) ^ ((z r).val + 1)) *
        (Matrix.of fun r c : Fin k =>
          elementary x ((n : ℤ) - ((z r).val + 1) + (c.val + 1)) -
            elementary x ((n : ℤ) - ((z r).val + 1) - (c.val + 1))).det := by
    simpa [A] using Matrix.det_mul_column (fun r : Fin k => (-1 : Coeff n) ^ ((z r).val + 1))
      (Matrix.of fun r c : Fin k =>
        elementary x ((n : ℤ) - ((z r).val + 1) + (c.val + 1)) -
          elementary x ((n : ℤ) - ((z r).val + 1) - (c.val + 1)))
  have hV_det : V.det = (Equiv.Perm.sign π : Coeff n) * (Matrix.of fun r c : Fin k => A (z r) c).det := by
    have hp := Matrix.det_permute π V
    rw [hV_perm, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul] at hp
    have hsq : (Equiv.Perm.sign π : Coeff n) * (Equiv.Perm.sign π : Coeff n) = 1 := by
      have hu : Equiv.Perm.sign π * Equiv.Perm.sign π = 1 := Int.units_mul_self _
      have hi : (Equiv.Perm.sign π : ℤ) * (Equiv.Perm.sign π : ℤ) = 1 := by
        rw [← Units.val_mul, hu]; rfl
      rw [← Int.cast_mul, hi, Int.cast_one]
    calc V.det = ((Equiv.Perm.sign π : Coeff n) * (Equiv.Perm.sign π : Coeff n)) * V.det := by rw [hsq, one_mul]
      _ = (Equiv.Perm.sign π : Coeff n) * ((Equiv.Perm.sign π : Coeff n) * V.det) := by ring
      _ = _ := by rw [← hp]
  -- 4. Compute invCount π = invCount z + ∑ r, (n + k - 1 - (z r).val) - k * (k - 1) / 2
  have hsum_k_half : k * (k - 1) / 2 + invCount (fun a => (π a).val) =
      invCount (fun r => (z r).val) + ∑ r : Fin k, (n + k - 1 - (z r).val) :=
    invCount_w_z w z hz hw_ne_z
  -- 5. Combine U.det * V.det = (U * V).det and cancel signs + weylC
  have hB0_det : (Matrix.of fun i j : Fin n => eta x i ((j.val : ℤ) + 1)).det =
      (-1 : Coeff n) ^ (n * (n - 1) / 2) *
        (Matrix.of fun i j : Fin n => eta x i ((n : ℤ) - (j.val : ℤ))).det := by
    let M0 : Matrix (Fin n) (Fin n) (Coeff n) := Matrix.of fun i j => eta x i ((j.val : ℤ) + 1)
    have hsub : M0.submatrix id (Fin.revPerm (n := n)) =
        Matrix.of fun i j : Fin n => eta x i ((n : ℤ) - (j.val : ℤ)) := by
      ext i j
      simp only [M0, Matrix.submatrix_apply, Matrix.of_apply, id_eq, Fin.revPerm_apply, Fin.val_rev]
      have hle : j.val + 1 ≤ n := j.isLt
      congr 1
      rw [Nat.cast_sub hle]
      push_cast
      ring
    have hperm : (M0.submatrix id (Fin.revPerm (n := n))).det =
        (Equiv.Perm.sign (Fin.revPerm (n := n)) : Coeff n) * M0.det := by
      rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute, Matrix.det_transpose]
    have hsig : (Equiv.Perm.sign (Fin.revPerm (n := n)) : Coeff n) = (-1 : Coeff n) ^ (n * (n - 1) / 2) := by
      have hs := congrArg (Int.cast (R := Coeff n)) (sign_finRev n)
      simpa using hs
    rw [← hsub, hperm, hsig]
    have hsq : (-1 : Coeff n) ^ (n * (n - 1) / 2) * (-1 : Coeff n) ^ (n * (n - 1) / 2) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc M0.det = ((-1 : Coeff n) ^ (n * (n - 1) / 2) * (-1 : Coeff n) ^ (n * (n - 1) / 2)) * M0.det := by
          rw [hsq, one_mul]
      _ = (-1 : Coeff n) ^ (n * (n - 1) / 2) * ((-1 : Coeff n) ^ (n * (n - 1) / 2) * M0.det) := by ring
  have hpi_sign : (Equiv.Perm.sign π : Coeff n) = (-1 : Coeff n) ^ invCount (fun a => (π a).val) := by
    have hs := congrArg (Int.cast (R := Coeff n)) (perm_sign_eq_neg_one_pow_invCount _ π rfl)
    simpa using hs
  have hmul_det : U.det * V.det = (U * V).det := (Matrix.det_mul U V).symm
  rw [hU_det, hB0_det, hV_det, hAz_det, hpi_sign, hUV_det] at hmul_det
  have hprod_sign_eq :
      (-1 : Coeff n) ^ invCount (fun a => (π a).val) *
        (∏ r : Fin k, (-1 : Coeff n) ^ ((z r).val + 1)) *
        (∏ r : Fin k, (-1 : Coeff n) ^ (n + r.val + 1)) =
      (-1 : Coeff n) ^ invCount (fun r => (z r).val) := by
    rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, ← pow_add, ← pow_add]
    have hsum_r_half : 2 * (∑ r : Fin k, r.val) = k * (k - 1) := by
      have hrev : ∑ r : Fin k, r.val = ∑ r : Fin k, (Fin.rev r).val :=
        (Equiv.sum_comp (Fin.revPerm (n := k)) (fun r : Fin k => r.val)).symm
      calc 2 * (∑ r : Fin k, r.val)
        _ = (∑ r : Fin k, r.val) + ∑ r : Fin k, (Fin.rev r).val := by rw [← hrev, two_mul]
        _ = ∑ r : Fin k, (r.val + (Fin.rev r).val) := (Finset.sum_add_distrib).symm
        _ = ∑ _r : Fin k, (k - 1) := Finset.sum_congr rfl fun r _ => by
              rw [Fin.val_rev]; have := r.isLt; omega
        _ = k * (k - 1) := by simp
    have hsum_r_eq : ∑ r : Fin k, r.val = k * (k - 1) / 2 := by
      rw [← hsum_r_half, Nat.mul_div_right _ (by omega)]
    have hsum_pair : ∑ r : Fin k, (n + k - 1 - (z r).val) + ∑ r : Fin k, ((z r).val + 1) =
        k * n + k * k := by
      rw [← Finset.sum_add_distrib]
      calc ∑ r : Fin k, (n + k - 1 - (z r).val + ((z r).val + 1))
        _ = ∑ _r : Fin k, (n + k) := Finset.sum_congr rfl fun r _ => by
              have hlt := (z r).isLt; omega
        _ = k * (n + k) := by simp
        _ = k * n + k * k := by ring
    have hsum_nr : ∑ r : Fin k, (n + r.val + 1) = k * n + k * (k - 1) / 2 + k := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, hsum_r_eq]
      ring
    have heven : ∃ q : ℕ,
        invCount (fun a => (π a).val) + (∑ r : Fin k, ((z r).val + 1)) + ∑ r : Fin k, (n + r.val + 1) =
        invCount (fun r => (z r).val) + 2 * q := by
      have hk2 : ∃ qk : ℕ, k * k + k = 2 * qk := by
        rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨m * (2 * m + 1), by ring⟩
        · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
      rcases hk2 with ⟨qk, hqk⟩
      refine ⟨k * n + qk, ?_⟩
      omega
    rcases heven with ⟨q, hq⟩
    rw [hq, pow_add, pow_mul]
    norm_num
  have hD_ne : (Matrix.of fun i j : Fin n => eta x i ((n : ℤ) - (j.val : ℤ))).det ≠ 0 :=
    weylC_det_ne_zero hn
  have hR_sq : (∏ r : Fin k, (-1 : Coeff n) ^ (n + r.val + 1)) *
      (∏ r : Fin k, (-1 : Coeff n) ^ (n + r.val + 1)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun r _ => ?_
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hN_sq : (-1 : Coeff n) ^ (n * (n - 1) / 2) * (-1 : Coeff n) ^ (n * (n - 1) / 2) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  let Mz := Matrix.of fun r c : Fin k =>
    elementary x ((n : ℤ) - ((z r).val + 1) + (c.val + 1)) -
      elementary x ((n : ℤ) - ((z r).val + 1) - (c.val + 1))
  change ((-1 : Coeff n) ^ (n * (n - 1) / 2) *
      (Matrix.of fun i j : Fin n => eta x i ((n : ℤ) - (j.val : ℤ))).det) *
      ((-1 : Coeff n) ^ invCount (fun a => (π a).val) *
        ((∏ r : Fin k, (-1 : Coeff n) ^ ((z r).val + 1)) * Mz.det)) =
      (Matrix.of fun i j : Fin n => eta x i ((w j).val + 1)).det *
        ∏ r : Fin k, (-1 : Coeff n) ^ (n + r.val + 1) at hmul_det
  have hmul2 := congrArg (· * ((-1 : Coeff n) ^ (n * (n - 1) / 2) *
      ∏ r : Fin k, (-1 : Coeff n) ^ (n + r.val + 1))) hmul_det
  have hstep : (-1 : Coeff n) ^ invCount (fun r => (z r).val) * Mz.det *
      (Matrix.of fun i j : Fin n => eta x i ((n : ℤ) - (j.val : ℤ))).det =
      (-1 : Coeff n) ^ (n * (n - 1) / 2) *
        (Matrix.of fun i j : Fin n => eta x i ((w j).val + 1)).det := by
    calc (-1 : Coeff n) ^ invCount (fun r => (z r).val) * Mz.det *
          (Matrix.of fun i j : Fin n => eta x i ((n : ℤ) - (j.val : ℤ))).det
      _ = ((-1 : Coeff n) ^ (n * (n - 1) / 2) * (-1 : Coeff n) ^ (n * (n - 1) / 2)) *
            (((-1 : Coeff n) ^ invCount (fun a => (π a).val) *
              (∏ r : Fin k, (-1 : Coeff n) ^ ((z r).val + 1)) *
              (∏ r : Fin k, (-1 : Coeff n) ^ (n + r.val + 1))) *
              Mz.det * (Matrix.of fun i j : Fin n => eta x i ((n : ℤ) - (j.val : ℤ))).det) := by
            rw [hN_sq, one_mul, hprod_sign_eq]
      _ = (((-1 : Coeff n) ^ (n * (n - 1) / 2) *
              (Matrix.of fun i j : Fin n => eta x i ((n : ℤ) - (j.val : ℤ))).det) *
              ((-1 : Coeff n) ^ invCount (fun a => (π a).val) *
                ((∏ r : Fin k, (-1 : Coeff n) ^ ((z r).val + 1)) * Mz.det))) *
            ((-1 : Coeff n) ^ (n * (n - 1) / 2) *
              ∏ r : Fin k, (-1 : Coeff n) ^ (n + r.val + 1)) := by ring
      _ = ((Matrix.of fun i j : Fin n => eta x i ((w j).val + 1)).det *
              ∏ r : Fin k, (-1 : Coeff n) ^ (n + r.val + 1)) *
            ((-1 : Coeff n) ^ (n * (n - 1) / 2) *
              ∏ r : Fin k, (-1 : Coeff n) ^ (n + r.val + 1)) := hmul2
      _ = (-1 : Coeff n) ^ (n * (n - 1) / 2) *
            (Matrix.of fun i j : Fin n => eta x i ((w j).val + 1)).det *
            ((∏ r : Fin k, (-1 : Coeff n) ^ (n + r.val + 1)) *
              ∏ r : Fin k, (-1 : Coeff n) ^ (n + r.val + 1)) := by ring
      _ = (-1 : Coeff n) ^ (n * (n - 1) / 2) *
            (Matrix.of fun i j : Fin n => eta x i ((w j).val + 1)).det := by rw [hR_sq, mul_one]
  have hz_sq : (-1 : Coeff n) ^ invCount (fun r => (z r).val) *
      (-1 : Coeff n) ^ invCount (fun r => (z r).val) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hfin : Mz.det * (Matrix.of fun i j : Fin n => eta x i ((n : ℤ) - (j.val : ℤ))).det =
      (-1 : Coeff n) ^ (n * (n - 1) / 2 + invCount (fun r => (z r).val)) *
        (Matrix.of fun i j : Fin n => eta x i ((w j).val + 1)).det := by
    calc Mz.det * (Matrix.of fun i j : Fin n => eta x i ((n : ℤ) - (j.val : ℤ))).det
      _ = ((-1 : Coeff n) ^ invCount (fun r => (z r).val) *
            (-1 : Coeff n) ^ invCount (fun r => (z r).val)) *
            (Mz.det * (Matrix.of fun i j : Fin n => eta x i ((n : ℤ) - (j.val : ℤ))).det) := by
          rw [hz_sq, one_mul]
      _ = (-1 : Coeff n) ^ invCount (fun r => (z r).val) *
            ((-1 : Coeff n) ^ invCount (fun r => (z r).val) * Mz.det *
              (Matrix.of fun i j : Fin n => eta x i ((n : ℤ) - (j.val : ℤ))).det) := by ring
      _ = (-1 : Coeff n) ^ invCount (fun r => (z r).val) *
            ((-1 : Coeff n) ^ (n * (n - 1) / 2) *
              (Matrix.of fun i j : Fin n => eta x i ((w j).val + 1)).det) := by rw [hstep]
      _ = (-1 : Coeff n) ^ (n * (n - 1) / 2 + invCount (fun r => (z r).val)) *
            (Matrix.of fun i j : Fin n => eta x i ((w j).val + 1)).det := by
          rw [pow_add]; ring
  exact eq_div_of_mul_eq hD_ne hfin

lemma lem_powery {n k : ℕ} (t : Coeff n) (ht : t ≠ 0) (R : Finset (Fin k → ℤ))
    (hR : ∀ (σ : Equiv.Perm (Fin k)) (y : Fin k → ℤ), y ∈ R → (fun j => y (σ j)) ∈ R)
    (F : Fin k → Fin k → ℤ → Coeff n) :
    ∑ y ∈ R, (Matrix.of fun i j : Fin k => t ^ ((j.val + 1 : ℤ) * y i) * F i j (y i)).det =
      ∑ y ∈ R, t ^ (∑ j : Fin k, (j.val + 1 : ℤ) * y j) *
        (Matrix.of fun i j : Fin k => F i j (y j)).det := by
  have h1 : ∀ y : Fin k → ℤ,
      (Matrix.of fun i j : Fin k => t ^ ((j.val + 1 : ℤ) * y i) * F i j (y i)).det =
      ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) •
        (∏ j : Fin k, t ^ ((j.val + 1 : ℤ) * y (σ j)) * F (σ j) j (y (σ j))) := by
    intro y
    rw [Matrix.det_apply]
    rfl
  simp_rw [h1]
  rw [Finset.sum_comm]
  have hperm_inner : ∀ σ : Equiv.Perm (Fin k),
      ∑ y ∈ R, (Equiv.Perm.sign σ : ℤ) •
        (∏ j : Fin k, t ^ ((j.val + 1 : ℤ) * y (σ j)) * F (σ j) j (y (σ j))) =
      ∑ y ∈ R, (Equiv.Perm.sign σ : ℤ) •
        ((∏ j : Fin k, t ^ ((j.val + 1 : ℤ) * y j)) * (∏ j : Fin k, F (σ j) j (y j))) := by
    intro σ
    refine Finset.sum_nbij (fun y => fun j => y (σ j)) ?_ ?_ ?_ ?_
    · intro y hy; exact hR σ y hy
    · intro y1 _ y2 _ heq
      ext j
      have := congrFun heq (σ.symm j)
      simpa using this
    · intro z hz
      refine ⟨fun j => z (σ.symm j), ?_, ?_⟩
      · simpa using hR σ.symm z hz
      · ext j; simp
    · intro y _
      simp only [Finset.prod_mul_distrib]
  simp_rw [hperm_inner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hprod_t : ∏ j : Fin k, t ^ ((j.val + 1 : ℤ) * y j) =
      t ^ (∑ j : Fin k, (j.val + 1 : ℤ) * y j) := by
    clear h1 hperm_inner
    induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← zpow_add₀ ht]
  rw [← hprod_t, Matrix.det_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Matrix.of_apply, Units.smul_def, zsmul_eq_mul]
  ring

end OrthoAndPowery

section NoodleDoodle

def vPlus (K0 j : ℕ) : ℕ := K0 + (j + 1)

def vMinus (K0 j : ℕ) : ℕ := Int.natAbs ((K0 : ℤ) - ((j : ℤ) + 1))

def sgnMinus {R : Type*} [Ring R] (K0 j : ℕ) : R := if j + 1 ≤ K0 then 1 else -1

lemma eta_K0_sub {n : ℕ} (x : Fin n → Coeff n) (i : Fin n) (K0 j : ℕ) :
    eta x i ((K0 : ℤ) - ((j : ℤ) + 1)) =
      (sgnMinus (R := Coeff n) K0 j) * eta x i (vMinus K0 j : ℤ) := by
  by_cases h : j + 1 ≤ K0
  · have he : ((vMinus K0 j : ℕ) : ℤ) = (K0 : ℤ) - ((j : ℤ) + 1) := by
      simp [vMinus]; omega
    simp [sgnMinus, h, he]
  · have he : -((vMinus K0 j : ℕ) : ℤ) = (K0 : ℤ) - ((j : ℤ) + 1) := by
      rw [vMinus, Int.ofNat_natAbs_of_nonpos (by omega)]; ring
    rw [← he, eta_neg]
    simp [sgnMinus, h]

lemma vMinus_eq_if (K0 j : ℕ) : vMinus K0 j = if j + 1 ≤ K0 then K0 - (j + 1) else j + 1 - K0 := by
  by_cases h : j + 1 ≤ K0
  · rw [vMinus, show (K0 : ℤ) - ((j : ℤ) + 1) = ((K0 - (j + 1) : ℕ) : ℤ) by omega, Int.natAbs_natCast, if_pos h]
  · rw [vMinus, show (K0 : ℤ) - ((j : ℤ) + 1) = -((j + 1 - K0 : ℕ) : ℤ) by omega, Int.natAbs_neg, Int.natAbs_natCast, if_neg h]

lemma vMinus_lt_vPlus {K0 : ℕ} (hK0 : 0 < K0) (j : ℕ) : vMinus K0 j < vPlus K0 j := by
  rw [vMinus_eq_if, vPlus]
  split_ifs <;> omega

def edgeTarget (K0 m : ℕ) (choice : Fin m → Bool) (j : Fin m) : Fin (K0 + m + 1) :=
  ⟨if choice j then vMinus K0 j.val else vPlus K0 j.val, by
    split_ifs
    · rw [vMinus_eq_if]; split_ifs <;> (have := j.isLt; omega)
    · simp only [vPlus]; have := j.isLt; omega⟩

lemma det_noodle_expand {n K0 m : ℕ} (eSum : Fin (n - m) ⊕ Fin m ≃ Fin n)
    (x : Fin n → Coeff n) (M : Fin n → Fin (n - m) → Coeff n) (w : Fin m → Coeff n) :
    ((Matrix.of fun (i : Fin n) (q : Fin (n - m) ⊕ Fin m) =>
      match q with
      | Sum.inl c => M i c
      | Sum.inr j => eta x i ((K0 : ℤ) + (j.val : ℤ) + 1) +
          w j * eta x i ((K0 : ℤ) - ((j.val : ℤ) + 1))).submatrix id eSum.symm).det =
    ∑ choice ∈ (Finset.univ : Finset (Fin m → Bool)).filter
        (fun choice => Function.Injective (edgeTarget K0 m choice)),
      (∏ j : Fin m, if choice j then sgnMinus (R := Coeff n) K0 j.val * w j else 1) *
        ((Matrix.of fun (i : Fin n) (q : Fin (n - m) ⊕ Fin m) =>
          match q with
          | Sum.inl c => M i c
          | Sum.inr j => eta x i ((edgeTarget K0 m choice j).val : ℤ)).submatrix id eSum.symm).det := by
  have hrow_sum : ∀ (i : Fin n) (q : Fin (n - m) ⊕ Fin m),
      (match q with
      | Sum.inl c => M i c
      | Sum.inr j => eta x i ((K0 : ℤ) + (j.val : ℤ) + 1) +
          w j * eta x i ((K0 : ℤ) - ((j.val : ℤ) + 1))) =
      ∑ b : Bool, match q with
        | Sum.inl c => if b then 0 else M i c
        | Sum.inr j => if b then (sgnMinus (R := Coeff n) K0 j.val * w j) * eta x i (vMinus K0 j.val : ℤ)
            else eta x i (vPlus K0 j.val : ℤ) := by
    intro i q
    rcases q with c | j
    · simp
    · dsimp only
      rw [Fintype.sum_bool, eta_K0_sub x i K0 j.val, vPlus]
      have : (K0 : ℤ) + (j.val : ℤ) + 1 = ((K0 + (j.val + 1) : ℕ) : ℤ) := by omega
      rw [this]; simp; ring
  let NMat := Matrix.of fun (i : Fin n) (q : Fin (n - m) ⊕ Fin m) =>
    match q with
    | Sum.inl c => M i c
    | Sum.inr j => eta x i ((K0 : ℤ) + (j.val : ℤ) + 1) +
        w j * eta x i ((K0 : ℤ) - ((j.val : ℤ) + 1))
  let FMat (b : Fin m → Bool) : Matrix (Fin n) (Fin (n - m) ⊕ Fin m) (Coeff n) :=
    Matrix.of fun i q => match q with
      | Sum.inl c => M i c
      | Sum.inr j => if b j then (sgnMinus (R := Coeff n) K0 j.val * w j) * eta x i (vMinus K0 j.val : ℤ)
          else eta x i (vPlus K0 j.val : ℤ)
  have hexp_all : (NMat.submatrix id eSum.symm).det =
      ∑ b : Fin m → Bool, ((FMat b).submatrix id eSum.symm).det := by
    have hdet_eq : ∀ A : Matrix (Fin n) (Fin n) (Coeff n),
        A.det = ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ k : Fin n, A (σ k) k := by
      intro A; rw [Matrix.det_apply]
    rw [hdet_eq]
    have hprod_expand : ∀ σ : Equiv.Perm (Fin n),
        ∏ k : Fin n, (NMat.submatrix id eSum.symm) (σ k) k =
        ∑ b : Fin m → Bool, ∏ k : Fin n, ((FMat b).submatrix id eSum.symm) (σ k) k := by
      intro σ
      have hterm : (fun k : Fin n => (NMat.submatrix id eSum.symm) (σ k) k) =
          fun k : Fin n => ∑ b : Bool, match eSum.symm k with
            | Sum.inl c => if b then 0 else M (σ k) c
            | Sum.inr j => if b then (sgnMinus (R := Coeff n) K0 j.val * w j) * eta x (σ k) (vMinus K0 j.val : ℤ)
                else eta x (σ k) (vPlus K0 j.val : ℤ) := by
        ext k
        simp only [NMat, Matrix.submatrix_apply, Matrix.of_apply, id_eq]
        exact hrow_sum (σ k) (eSum.symm k)
      rw [hterm, Fintype.prod_sum]
      let good (f : Fin n → Bool) : Prop := ∀ c : Fin (n - m), f (eSum (Sum.inl c)) = false
      have hsub_zero : ∀ f : Fin n → Bool, ¬ good f →
          (∏ k : Fin n, match eSum.symm k with
            | Sum.inl c => if f k then 0 else M (σ k) c
            | Sum.inr j => if f k then (sgnMinus (R := Coeff n) K0 j.val * w j) * eta x (σ k) (vMinus K0 j.val : ℤ)
                else eta x (σ k) (vPlus K0 j.val : ℤ)) = 0 := by
        intro f hf
        simp only [good, not_forall] at hf
        rcases hf with ⟨c, hc⟩
        have htrue : f (eSum (Sum.inl c)) = true := Bool.eq_true_of_not_eq_false hc
        refine Finset.prod_eq_zero (Finset.mem_univ (eSum (Sum.inl c))) ?_
        simp [htrue]
      have hfilt : (∑ f : Fin n → Bool, ∏ k : Fin n, match eSum.symm k with
            | Sum.inl c => if f k then 0 else M (σ k) c
            | Sum.inr j => if f k then (sgnMinus (R := Coeff n) K0 j.val * w j) * eta x (σ k) (vMinus K0 j.val : ℤ)
                else eta x (σ k) (vPlus K0 j.val : ℤ)) =
          ∑ f ∈ (Finset.univ : Finset (Fin n → Bool)).filter good,
            ∏ k : Fin n, match eSum.symm k with
              | Sum.inl c => if f k then 0 else M (σ k) c
              | Sum.inr j => if f k then (sgnMinus (R := Coeff n) K0 j.val * w j) * eta x (σ k) (vMinus K0 j.val : ℤ)
                  else eta x (σ k) (vPlus K0 j.val : ℤ) := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
        intro f _ hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
        exact hsub_zero f hf
      rw [hfilt]
      refine Finset.sum_nbij'
        (fun (f : Fin n → Bool) (j : Fin m) => f (eSum (Sum.inr j)))
        (fun (b : Fin m → Bool) (k : Fin n) => match eSum.symm k with | Sum.inl _ => false | Sum.inr j => b j)
        ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro b _
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, good]
        intro c; simp
      · intro f hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, good] at hf
        ext k
        rcases hk : eSum.symm k with c | j
        · have hk' : k = eSum (Sum.inl c) := eSum.symm_apply_eq.mp hk
          simp [hk', hf c]
        · have hk' : k = eSum (Sum.inr j) := eSum.symm_apply_eq.mp hk
          simp [hk']
      · intro b _
        ext j; simp
      · intro f hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, good] at hf
        refine Finset.prod_congr rfl fun k _ => ?_
        simp only [FMat, Matrix.submatrix_apply, Matrix.of_apply, id_eq]
        rcases hk : eSum.symm k with c | j
        · have hk' : k = eSum (Sum.inl c) := eSum.symm_apply_eq.mp hk
          simp [hk', hf c]
        · have hk' : k = eSum (Sum.inr j) := eSum.symm_apply_eq.mp hk
          simp [hk']
    simp_rw [hprod_expand, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hdet_eq]
  have hcol_pull : ∀ b : Fin m → Bool,
      ((FMat b).submatrix id eSum.symm).det =
      (∏ j : Fin m, if b j then sgnMinus (R := Coeff n) K0 j.val * w j else 1) *
        ((Matrix.of fun (i : Fin n) (q : Fin (n - m) ⊕ Fin m) =>
          match q with
          | Sum.inl c => M i c
          | Sum.inr j => eta x i ((edgeTarget K0 m b j).val : ℤ)).submatrix id eSum.symm).det := by
    intro b
    let d : Fin n → Coeff n := fun k => match eSum.symm k with
      | Sum.inl _ => 1
      | Sum.inr j => if b j then sgnMinus (R := Coeff n) K0 j.val * w j else 1
    let GMat : Matrix (Fin n) (Fin n) (Coeff n) := Matrix.of fun i k =>
      match eSum.symm k with
      | Sum.inl c => M i c
      | Sum.inr j => eta x i ((edgeTarget K0 m b j).val : ℤ)
    have hF_eq : (FMat b).submatrix id eSum.symm = Matrix.of fun i k => GMat i k * d k := by
      ext i k
      simp only [FMat, GMat, d, Matrix.submatrix_apply, Matrix.of_apply, id_eq]
      rcases eSum.symm k with c | j
      · ring
      · by_cases hb : b j <;> (simp [hb, edgeTarget]; try ring)
    have hprod_d : ∏ k : Fin n, d k = ∏ j : Fin m, if b j then sgnMinus (R := Coeff n) K0 j.val * w j else 1 := by
      rw [← Equiv.prod_comp eSum, Fintype.prod_sum_type]
      have h1 : ∏ c : Fin (n - m), d (eSum (Sum.inl c)) = 1 :=
        Finset.prod_eq_one fun c _ => by simp [d]
      rw [h1, one_mul]
      refine Finset.prod_congr rfl fun j _ => by simp [d]
    have hdet_mul : (Matrix.of fun i k => GMat i k * d k).det = (∏ k : Fin n, d k) * GMat.det := by
      rw [← Matrix.det_transpose]
      have ht : Matrix.transpose (Matrix.of fun i k => GMat i k * d k) =
          Matrix.of fun k i => d k * Matrix.transpose GMat k i := by
        ext k i; simp [mul_comm]
      rw [ht, Matrix.det_mul_column, Matrix.det_transpose]
    rw [hF_eq, hdet_mul, hprod_d]
    rfl
  calc (NMat.submatrix id eSum.symm).det
    _ = ∑ b : Fin m → Bool, ((FMat b).submatrix id eSum.symm).det := hexp_all
    _ = ∑ b : Fin m → Bool,
          (∏ j : Fin m, if b j then sgnMinus (R := Coeff n) K0 j.val * w j else 1) *
            ((Matrix.of fun (i : Fin n) (q : Fin (n - m) ⊕ Fin m) =>
              match q with
              | Sum.inl c => M i c
              | Sum.inr j => eta x i ((edgeTarget K0 m b j).val : ℤ)).submatrix id eSum.symm).det :=
        Finset.sum_congr rfl fun b _ => hcol_pull b
    _ = _ := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
        intro b _ hnot
        have hnot' : ¬ Function.Injective (edgeTarget K0 m b) :=
          fun hi => hnot (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
        rw [Function.Injective] at hnot'
        push Not at hnot'
        rcases hnot' with ⟨j1, j2, heq, hne⟩
        have hcol_zero : ((Matrix.of fun (i : Fin n) (q : Fin (n - m) ⊕ Fin m) =>
            match q with
            | Sum.inl c => M i c
            | Sum.inr j => eta x i ((edgeTarget K0 m b j).val : ℤ)).submatrix id eSum.symm).det = 0 := by
          refine Matrix.det_zero_of_column_eq (i := eSum (Sum.inr j1)) (j := eSum (Sum.inr j2))
            (fun h => hne (Sum.inr.inj (eSum.injective h))) ?_
          intro i
          simp only [Matrix.submatrix_apply, Matrix.of_apply, id_eq, eSum.symm_apply_apply]
          rw [heq]
        rw [hcol_zero, mul_zero]

def rootVal (K0 : ℕ) (c : Fin (K0 + 1)) (y : ℤ) : ℤ :=
  if 0 ≤ y then (2 * (K0 : ℤ)) * y + (c.val : ℤ) else (2 * (K0 : ℤ)) * (-y) - (c.val : ℤ)

def admissible (K0 m : ℕ) (y : Fin (K0 + 1) → ℤ) : Prop :=
  0 ≤ y ⟨0, by omega⟩ ∧ 0 ≤ y ⟨K0, by omega⟩ ∧
    ∀ c : Fin (K0 + 1), 0 ≤ rootVal K0 c (y c) ∧ rootVal K0 c (y c) ≤ (K0 : ℤ) + (m : ℤ)

def coord (K0 : ℕ) (hK0 : 0 < K0) (v : ℕ) : Fin (K0 + 1) × ℤ :=
  let q := v / (2 * K0)
  let rem := v % (2 * K0)
  if h : rem ≤ K0 then (⟨rem, by omega⟩, (q : ℤ))
  else (⟨2 * K0 - rem, by have := Nat.mod_lt v (show 0 < 2 * K0 by omega); omega⟩, -((q : ℤ) + 1))

lemma rootVal_coord (K0 : ℕ) (hK0 : 0 < K0) (v : ℕ) :
    rootVal K0 (coord K0 hK0 v).1 (coord K0 hK0 v).2 = (v : ℤ) := by
  have hdiv : (2 * K0) * (v / (2 * K0)) + v % (2 * K0) = v := Nat.div_add_mod v (2 * K0)
  have hdivZ : (2 * (K0 : ℤ)) * ((v / (2 * K0) : ℕ) : ℤ) + ((v % (2 * K0) : ℕ) : ℤ) = (v : ℤ) := by
    have h := congrArg (Nat.cast (R := ℤ)) hdiv
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at h
    exact h
  have hlt : v % (2 * K0) < 2 * K0 := Nat.mod_lt v (by omega)
  dsimp only [coord]
  split_ifs with h
  · have hy : 0 ≤ ((v / (2 * K0) : ℕ) : ℤ) := Int.natCast_nonneg _
    simp only [rootVal, hy, ↓reduceIte]
    exact hdivZ
  · have hq_nn : (0 : ℤ) ≤ ((v / (2 * K0) : ℕ) : ℤ) := Int.natCast_nonneg _
    have hy : ¬ 0 ≤ -(((v / (2 * K0) : ℕ) : ℤ) + 1) := by omega
    simp only [rootVal, hy, ↓reduceIte]
    change (2 * (K0 : ℤ)) * (-(-(((v / (2 * K0) : ℕ) : ℤ) + 1))) - ((2 * K0 - v % (2 * K0) : ℕ) : ℤ) = (v : ℤ)
    rw [Nat.cast_sub (le_of_lt hlt), Nat.cast_mul, Nat.cast_ofNat]
    linear_combination hdivZ

lemma coord_rootVal (K0 : ℕ) (hK0 : 0 < K0) (c : Fin (K0 + 1)) (y : ℤ)
    (hc : c.val = 0 ∨ c.val = K0 → 0 ≤ y) :
    0 ≤ rootVal K0 c y ∧ coord K0 hK0 (rootVal K0 c y).toNat = (c, y) := by
  by_cases hy : 0 ≤ y
  · have hrv : rootVal K0 c y = 2 * (K0 : ℤ) * y + (c.val : ℤ) := by simp [rootVal, hy]
    have hmul_nn : 0 ≤ 2 * (K0 : ℤ) * y := mul_nonneg (by positivity) hy
    have hnn : 0 ≤ rootVal K0 c y := by rw [hrv]; omega
    let q : ℕ := y.toNat
    have hq : (q : ℤ) = y := Int.toNat_of_nonneg hy
    have hrv_nat : rootVal K0 c y = ((2 * K0 * q + c.val : ℕ) : ℤ) := by
      rw [hrv, ← hq]; push_cast; ring
    have hv : (rootVal K0 c y).toNat = 2 * K0 * q + c.val := by
      rw [hrv_nat, Int.toNat_natCast]
    have hclt : c.val < 2 * K0 := by have := c.isLt; omega
    have hdiv : (2 * K0 * q + c.val) / (2 * K0) = q := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hclt, add_zero]
    have hmod : (2 * K0 * q + c.val) % (2 * K0) = c.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hclt]
    have hle : c.val ≤ K0 := by have := c.isLt; omega
    refine ⟨hnn, ?_⟩
    simp only [coord, hv, hdiv, hmod, hle, ↓reduceDIte]
    ext <;> [rfl; exact hq]
  · have hc1 : 1 ≤ c.val := by by_contra h0; exact hy (hc (Or.inl (by omega)))
    have hc2 : c.val < K0 := by by_contra hK; have := c.isLt; exact hy (hc (Or.inr (by omega)))
    have hrv : rootVal K0 c y = 2 * (K0 : ℤ) * (-y) - (c.val : ℤ) := by simp [rootVal, hy]
    let q : ℕ := (-y - 1).toNat
    have hq : -((q : ℤ) + 1) = y := by omega
    have hmy : -y = (q : ℤ) + 1 := by omega
    have hrv_nat : rootVal K0 c y = ((2 * K0 * q + (2 * K0 - c.val) : ℕ) : ℤ) := by
      rw [hrv, hmy, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)]
      push_cast; ring
    have hnn : 0 ≤ rootVal K0 c y := by rw [hrv_nat]; exact Int.natCast_nonneg _
    have hv : (rootVal K0 c y).toNat = 2 * K0 * q + (2 * K0 - c.val) := by
      rw [hrv_nat, Int.toNat_natCast]
    have hrlt : 2 * K0 - c.val < 2 * K0 := by omega
    have hdiv : (2 * K0 * q + (2 * K0 - c.val)) / (2 * K0) = q := by
      rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrlt, add_zero]
    have hmod : (2 * K0 * q + (2 * K0 - c.val)) % (2 * K0) = 2 * K0 - c.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrlt]
    have hnot : ¬ (2 * K0 - c.val ≤ K0) := by omega
    refine ⟨hnn, ?_⟩
    simp only [coord, hv, hdiv, hmod, hnot, ↓reduceDIte]
    ext
    · simp only; omega
    · exact hq

lemma coord_vPlus_and_vMinus (K0 : ℕ) (hK0 : 0 < K0) (j : ℕ) :
    let p := coord K0 hK0 (vPlus K0 j)
    p.2 ≠ 0 ∧ (p.1.val = 0 ∨ p.1.val = K0 → 0 < p.2) ∧
      (vMinus K0 j : ℤ) = rootVal K0 p.1 (if 0 < p.2 then p.2 - 1 else p.2 + 1) := by
  dsimp only
  have hrc := rootVal_coord K0 hK0 (vPlus K0 j)
  set c := (coord K0 hK0 (vPlus K0 j)).1
  set s := (coord K0 hK0 (vPlus K0 j)).2
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0] at hrc
    simp only [rootVal, le_refl, ↓reduceIte, mul_zero, zero_add, vPlus] at hrc
    have := c.isLt
    omega
  have hboundary : c.val = 0 ∨ c.val = K0 → 0 < s := by
    intro hb
    dsimp only [c, s, coord] at hb ⊢
    split_ifs at hb ⊢ with h
    · have h0 : (vPlus K0 j) / (2 * K0) ≠ 0 := by
        intro hq
        have hdiv := Nat.div_add_mod (vPlus K0 j) (2 * K0)
        rw [hq, mul_zero, zero_add] at hdiv
        simp only at hb
        have hvp : vPlus K0 j = K0 + (j + 1) := rfl
        omega
      exact Int.natCast_pos.mpr (Nat.pos_of_ne_zero h0)
    · exfalso
      have hlt : (vPlus K0 j) % (2 * K0) < 2 * K0 := Nat.mod_lt _ (by omega)
      simp only at hb
      omega
  refine ⟨hs0, hboundary, ?_⟩
  have hc_nn : (0 : ℤ) ≤ c.val := Int.natCast_nonneg _
  by_cases hspos : 0 < s
  · simp only [hspos, ↓reduceIte]
    have hr1 : rootVal K0 c s = 2 * (K0 : ℤ) * s + (c.val : ℤ) := by simp [rootVal, le_of_lt hspos]
    have hr2 : rootVal K0 c (s - 1) = 2 * (K0 : ℤ) * (s - 1) + (c.val : ℤ) := by
      simp [rootVal]; omega
    have hmul_ge : 2 * (K0 : ℤ) ≤ 2 * (K0 : ℤ) * s := by nlinarith
    rw [hr1] at hrc
    have hrc' : 2 * (K0 : ℤ) * s + (c.val : ℤ) = (K0 : ℤ) + ((j : ℤ) + 1) := by
      simpa [vPlus, Nat.cast_add] using hrc
    have hj_ge : K0 ≤ j + 1 := by
      have : (K0 : ℤ) ≤ (j : ℤ) + 1 := by linarith
      omega
    have hvm : (vMinus K0 j : ℤ) = ((j : ℤ) + 1) - (K0 : ℤ) := by
      rw [vMinus_eq_if]; split_ifs <;> [omega; exact Nat.cast_sub hj_ge |>.trans (by push_cast; ring)]
    rw [hvm, hr2]
    linarith
  · simp only [hspos, ↓reduceIte]
    have hsneg : s < 0 := lt_of_le_of_ne (not_lt.mp hspos) hs0
    have hc1 : 1 ≤ c.val := by by_contra h0; exact absurd (hboundary (Or.inl (by omega))) (by omega)
    have hc2 : c.val < K0 := by
      by_contra hK; have := c.isLt; exact absurd (hboundary (Or.inr (by omega))) (by omega)
    have hc_lt : (c.val : ℤ) < (K0 : ℤ) := by exact_mod_cast hc2
    have hr1 : rootVal K0 c s = 2 * (K0 : ℤ) * (-s) - (c.val : ℤ) := by
      simp [rootVal, not_le.mpr hsneg]
    rw [hr1] at hrc
    have hrc' : 2 * (K0 : ℤ) * (-s) - (c.val : ℤ) = (K0 : ℤ) + ((j : ℤ) + 1) := by
      simpa [vPlus, Nat.cast_add] using hrc
    by_cases hs1 : s = -1
    · rw [hs1] at hrc' ⊢
      have hj_le : j + 1 ≤ K0 := by
        have : (j : ℤ) + 1 ≤ (K0 : ℤ) := by linarith
        omega
      have hvm : (vMinus K0 j : ℤ) = (K0 : ℤ) - ((j : ℤ) + 1) := by
        rw [vMinus_eq_if, if_pos hj_le, Nat.cast_sub hj_le]; push_cast; ring
      simp only [rootVal, neg_add_cancel, le_refl, ↓reduceIte, mul_zero, zero_add]
      linarith
    · have hsle : s + 1 < 0 := by omega
      have hr2 : rootVal K0 c (s + 1) = 2 * (K0 : ℤ) * (-(s + 1)) - (c.val : ℤ) := by
        simp [rootVal, not_le.mpr hsle]
      have hmul_ge : 4 * (K0 : ℤ) ≤ 2 * (K0 : ℤ) * (-s) := by nlinarith
      have hj_gt : K0 < j + 1 := by
        have : (K0 : ℤ) < (j : ℤ) + 1 := by linarith
        omega
      have hvm : (vMinus K0 j : ℤ) = ((j : ℤ) + 1) - (K0 : ℤ) := by
        rw [vMinus_eq_if, if_neg (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      rw [hvm, hr2]
      linarith

def choiceOfY (K0 m : ℕ) (hK0 : 0 < K0) (y : Fin (K0 + 1) → ℤ) (j : Fin m) : Bool :=
  let p := coord K0 hK0 (vPlus K0 j.val)
  decide ((0 < y p.1 ∧ 0 < p.2 ∧ p.2 ≤ y p.1) ∨ (y p.1 < 0 ∧ y p.1 ≤ p.2 ∧ p.2 < 0))

lemma edgeTarget_coord (K0 m : ℕ) (hK0 : 0 < K0) (choice : Fin m → Bool) (j : Fin m) :
    let p := coord K0 hK0 (vPlus K0 j.val)
    coord K0 hK0 (edgeTarget K0 m choice j).val =
      (p.1, if choice j then (if 0 < p.2 then p.2 - 1 else p.2 + 1) else p.2) := by
  dsimp only
  set c := (coord K0 hK0 (vPlus K0 j.val)).1
  set s := (coord K0 hK0 (vPlus K0 j.val)).2
  obtain ⟨hs0, hb, hvm⟩ := coord_vPlus_and_vMinus K0 hK0 j.val
  by_cases hc : choice j
  · simp only [edgeTarget, hc, ↓reduceIte]
    have hcr := coord_rootVal K0 hK0 c (if 0 < s then s - 1 else s + 1) (by
      intro hbnd
      have := hb hbnd
      split_ifs <;> omega)
    have hto : (vMinus K0 j.val : ℤ).toNat = vMinus K0 j.val := Int.toNat_natCast _
    rw [← hvm, hto] at hcr
    exact hcr.2
  · simp only [edgeTarget, hc, ↓reduceIte]
    have hcr := coord_rootVal K0 hK0 c s (fun hbnd => le_of_lt (hb hbnd))
    have hrc := rootVal_coord K0 hK0 (vPlus K0 j.val)
    rw [hrc] at hcr
    exact hcr.2

lemma choiceOfY_inj_and_miss (K0 m : ℕ) (hK0 : 0 < K0) (y : Fin (K0 + 1) → ℤ) (hy : admissible K0 m y) :
    Function.Injective (edgeTarget K0 m (choiceOfY K0 m hK0 y)) ∧
      (∀ c : Fin (K0 + 1), ∀ j : Fin m,
        ((edgeTarget K0 m (choiceOfY K0 m hK0 y) j).val : ℤ) ≠ rootVal K0 c (y c)) := by
  have hy_bnd : ∀ c : Fin (K0 + 1), c.val = 0 ∨ c.val = K0 → 0 ≤ y c := by
    rintro c (hc0 | hcK)
    · have : c = ⟨0, by omega⟩ := Fin.ext hc0
      rw [this]; exact hy.1
    · have : c = ⟨K0, by omega⟩ := Fin.ext hcK
      rw [this]; exact hy.2.1
  constructor
  · intro j1 j2 heq
    have hce := congrArg (fun v : Fin (K0 + m + 1) => coord K0 hK0 v.val) heq
    rw [edgeTarget_coord, edgeTarget_coord] at hce
    have hc_eq : (coord K0 hK0 (vPlus K0 j1.val)).1 = (coord K0 hK0 (vPlus K0 j2.val)).1 :=
      (Prod.mk.inj hce).1
    have hs_eq : (if choiceOfY K0 m hK0 y j1 then
          (if 0 < (coord K0 hK0 (vPlus K0 j1.val)).2 then (coord K0 hK0 (vPlus K0 j1.val)).2 - 1
          else (coord K0 hK0 (vPlus K0 j1.val)).2 + 1)
        else (coord K0 hK0 (vPlus K0 j1.val)).2) =
        (if choiceOfY K0 m hK0 y j2 then
          (if 0 < (coord K0 hK0 (vPlus K0 j2.val)).2 then (coord K0 hK0 (vPlus K0 j2.val)).2 - 1
          else (coord K0 hK0 (vPlus K0 j2.val)).2 + 1)
        else (coord K0 hK0 (vPlus K0 j2.val)).2) := (Prod.mk.inj hce).2
    obtain ⟨hs1_ne, _, _⟩ := coord_vPlus_and_vMinus K0 hK0 j1.val
    obtain ⟨hs2_ne, _, _⟩ := coord_vPlus_and_vMinus K0 hK0 j2.val
    have hs_same : (coord K0 hK0 (vPlus K0 j1.val)).2 = (coord K0 hK0 (vPlus K0 j2.val)).2 := by
      by_cases hb1 : choiceOfY K0 m hK0 y j1 <;> by_cases hb2 : choiceOfY K0 m hK0 y j2
      · simp only [hb1, hb2, ↓reduceIte] at hs_eq
        simp only [choiceOfY, decide_eq_true_eq, hc_eq] at hb1 hb2
        split_ifs at hs_eq <;> omega
      · simp only [hb1, hb2, ↓reduceIte, Bool.false_eq_true] at hs_eq
        simp only [choiceOfY, decide_eq_true_eq, Bool.not_eq_true, decide_eq_false_iff_not, hc_eq] at hb1 hb2
        split_ifs at hs_eq <;> omega
      · simp only [hb1, hb2, ↓reduceIte, Bool.false_eq_true] at hs_eq
        simp only [choiceOfY, decide_eq_true_eq, Bool.not_eq_true, decide_eq_false_iff_not, hc_eq] at hb1 hb2
        split_ifs at hs_eq <;> omega
      · simp only [hb1, hb2, ↓reduceIte, Bool.false_eq_true] at hs_eq
        exact hs_eq
    have hvp_eq : (vPlus K0 j1.val : ℤ) = (vPlus K0 j2.val : ℤ) := by
      rw [← rootVal_coord K0 hK0 (vPlus K0 j1.val), ← rootVal_coord K0 hK0 (vPlus K0 j2.val), hc_eq, hs_same]
    simp only [vPlus] at hvp_eq
    exact Fin.ext (by omega)
  · intro c j heq
    have hce := congrArg (fun v : ℤ => coord K0 hK0 v.toNat) heq
    have hcr := (coord_rootVal K0 hK0 c (y c) (hy_bnd c)).2
    have hto : ((edgeTarget K0 m (choiceOfY K0 m hK0 y) j).val : ℤ).toNat =
        (edgeTarget K0 m (choiceOfY K0 m hK0 y) j).val := Int.toNat_natCast _
    rw [hto, hcr, edgeTarget_coord] at hce
    have hc_eq : (coord K0 hK0 (vPlus K0 j.val)).1 = c := (Prod.mk.inj hce).1
    have hs_eq : (if choiceOfY K0 m hK0 y j then
          (if 0 < (coord K0 hK0 (vPlus K0 j.val)).2 then (coord K0 hK0 (vPlus K0 j.val)).2 - 1
          else (coord K0 hK0 (vPlus K0 j.val)).2 + 1)
        else (coord K0 hK0 (vPlus K0 j.val)).2) = y c := (Prod.mk.inj hce).2
    obtain ⟨hs1_ne, _, _⟩ := coord_vPlus_and_vMinus K0 hK0 j.val
    by_cases hb1 : choiceOfY K0 m hK0 y j
    · simp only [hb1, ↓reduceIte] at hs_eq
      simp only [choiceOfY, decide_eq_true_eq, hc_eq] at hb1
      split_ifs at hs_eq <;> omega
    · simp only [hb1, ↓reduceIte, Bool.false_eq_true] at hs_eq
      simp only [choiceOfY, Bool.not_eq_true, decide_eq_false_iff_not, hc_eq] at hb1
      omega

lemma choiceInjEquiv_exists_unique (K0 m : ℕ) (hK0 : 0 < K0) (choice : Fin m → Bool)
    (hInj : Function.Injective (edgeTarget K0 m choice)) :
    ∃! y : Fin (K0 + 1) → ℤ, admissible K0 m y ∧ choiceOfY K0 m hK0 y = choice := by
  let V := Finset.univ (α := Fin (K0 + m + 1))
  let compV (c : Fin (K0 + 1)) : Finset (Fin (K0 + m + 1)) :=
    V.filter fun v => (coord K0 hK0 v.val).1 = c
  let compE (c : Fin (K0 + 1)) : Finset (Fin m) :=
    (Finset.univ : Finset (Fin m)).filter fun j => (coord K0 hK0 (vPlus K0 j.val)).1 = c
  have hcomp_card : ∀ c : Fin (K0 + 1), (compV c).card = (compE c).card + 1 := by
    intro c
    let root_c : Fin (K0 + m + 1) := ⟨c.val, by have := c.isLt; omega⟩
    have hroot_mem : root_c ∈ compV c := by
      simp only [compV, V, Finset.mem_filter, Finset.mem_univ, true_and]
      have hcr := (coord_rootVal K0 hK0 c 0 (fun _ => le_refl 0)).2
      have hrv0 : rootVal K0 c 0 = c.val := by simp [rootVal]
      rw [hrv0, Int.toNat_natCast] at hcr
      exact congrArg Prod.fst hcr
    have hsplit : (compV c \ {root_c}).card + 1 = (compV c).card := by
      simpa [Finset.card_singleton] using
        Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hroot_mem)
    rw [← hsplit]
    congr 1
    refine (Finset.card_nbij (fun j : Fin m => ⟨vPlus K0 j.val, by simp [vPlus, j.isLt]⟩)
      ?_ ?_ ?_).symm
    · intro j hj
      simp only [compE, compV, V, Finset.mem_coe, Finset.mem_filter, Finset.mem_sdiff,
        Finset.mem_singleton, Finset.mem_univ, true_and] at hj ⊢
      refine ⟨hj, fun heq => ?_⟩
      have hv := congrArg Fin.val heq
      simp only [vPlus, root_c] at hv
      have := c.isLt
      omega
    · intro j1 _ j2 _ heq
      have hv := congrArg Fin.val heq
      simp only [vPlus] at hv
      exact Fin.ext (by omega)
    · intro v hv
      simp only [compV, V, Finset.mem_coe, Finset.mem_filter, Finset.mem_sdiff,
        Finset.mem_singleton, Finset.mem_univ, true_and] at hv
      have hv_gt : K0 < v.val := by
        by_contra hle
        have hq : v.val / (2 * K0) = 0 := Nat.div_eq_of_lt (by omega)
        have hm : v.val % (2 * K0) = v.val := Nat.mod_eq_of_lt (by omega)
        have h1 : (coord K0 hK0 v.val).1 = ⟨v.val, by omega⟩ := by
          simp only [coord, hm, show v.val ≤ K0 by omega, ↓reduceDIte]
        rw [hv.1] at h1
        exact hv.2 (Fin.ext (congrArg Fin.val h1).symm)
      have hj_lt : v.val - K0 - 1 < m := by have := v.isLt; omega
      refine ⟨⟨v.val - K0 - 1, hj_lt⟩, ?_, Fin.ext (by simp [vPlus]; omega)⟩
      simp only [compE, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      have heq : vPlus K0 (v.val - K0 - 1) = v.val := by simp [vPlus]; omega
      rw [heq]
      exact hv.1
  have hmap_comp : ∀ c : Fin (K0 + 1), ∀ j ∈ compE c, edgeTarget K0 m choice j ∈ compV c := by
    intro c j hj
    simp only [compE, compV, V, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [edgeTarget_coord]
    exact hj
  have hmiss_card : ∀ c : Fin (K0 + 1),
      (compV c \ (compE c).image (edgeTarget K0 m choice)).card = 1 := by
    intro c
    have hsub : (compE c).image (edgeTarget K0 m choice) ⊆ compV c := by
      intro v hv
      simp only [Finset.mem_image] at hv
      rcases hv with ⟨j, hj, rfl⟩
      exact hmap_comp c j hj
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_image_of_injective _ hInj, hcomp_card c]
    omega
  have hex_miss : ∀ c : Fin (K0 + 1), ∃ vMiss, compV c \ (compE c).image (edgeTarget K0 m choice) = {vMiss} :=
    fun c => Finset.card_eq_one.mp (hmiss_card c)
  let vMiss : Fin (K0 + 1) → Fin (K0 + m + 1) := fun c => Classical.choose (hex_miss c)
  have hvMiss_eq : ∀ c, compV c \ (compE c).image (edgeTarget K0 m choice) = {vMiss c} :=
    fun c => Classical.choose_spec (hex_miss c)
  have hvMiss_mem : ∀ c, vMiss c ∈ compV c := fun c => by
    have : vMiss c ∈ compV c \ (compE c).image (edgeTarget K0 m choice) := by
      rw [hvMiss_eq c]; simp
    exact (Finset.mem_sdiff.mp this).1
  have hvMiss_not_hit : ∀ c j, edgeTarget K0 m choice j ≠ vMiss c := by
    intro c j heq
    by_cases hj : j ∈ compE c
    · have hmem : vMiss c ∈ (compE c).image (edgeTarget K0 m choice) := Finset.mem_image.mpr ⟨j, hj, heq⟩
      have hnot : vMiss c ∈ compV c \ (compE c).image (edgeTarget K0 m choice) := by
        rw [hvMiss_eq c]; simp
      exact (Finset.mem_sdiff.mp hnot).2 hmem
    · have hcomp_v : (coord K0 hK0 (vMiss c).val).1 = c :=
        (Finset.mem_filter.mp (hvMiss_mem c)).2
      have hcomp_t : (coord K0 hK0 (edgeTarget K0 m choice j).val).1 =
          (coord K0 hK0 (vPlus K0 j.val)).1 := by rw [edgeTarget_coord]
      rw [heq, hcomp_v] at hcomp_t
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcomp_t.symm⟩)
  have hvMiss_else_hit : ∀ c (v : Fin (K0 + m + 1)), v ∈ compV c → v ≠ vMiss c →
      ∃ j ∈ compE c, edgeTarget K0 m choice j = v := by
    intro c v hv hne
    have hmem : v ∉ compV c \ (compE c).image (edgeTarget K0 m choice) := by
      rw [hvMiss_eq c, Finset.mem_singleton]; exact hne
    have him : v ∈ (compE c).image (edgeTarget K0 m choice) := by
      by_contra hnot; exact hmem (Finset.mem_sdiff.mpr ⟨hv, hnot⟩)
    exact Finset.mem_image.mp him
  let y : Fin (K0 + 1) → ℤ := fun c => (coord K0 hK0 (vMiss c).val).2
  have hc_miss : ∀ c, (coord K0 hK0 (vMiss c).val).1 = c :=
    fun c => (Finset.mem_filter.mp (hvMiss_mem c)).2
  have hrv_miss : ∀ c, rootVal K0 c (y c) = ((vMiss c).val : ℤ) := fun c => by
    have h1 := rootVal_coord K0 hK0 (vMiss c).val
    rw [hc_miss c] at h1
    exact h1
  have hy_adm : admissible K0 m y := by
    have hcoord_bnd : ∀ v : ℕ, (coord K0 hK0 v).1.val = 0 ∨ (coord K0 hK0 v).1.val = K0 →
        0 ≤ (coord K0 hK0 v).2 := by
      intro v hv
      dsimp only [coord] at hv ⊢
      split_ifs at hv ⊢ with h
      · exact Int.natCast_nonneg _
      · exfalso
        dsimp only at hv
        have hlt := Nat.mod_lt v (show 0 < 2 * K0 by omega)
        omega
    refine ⟨?_, ?_, ?_⟩
    · apply hcoord_bnd; rw [hc_miss]; exact Or.inl rfl
    · apply hcoord_bnd; rw [hc_miss]; exact Or.inr rfl
    · intro c; rw [hrv_miss c]; have := (vMiss c).isLt; omega
  have hy_choice : ∀ D : ℕ, ∀ j : Fin m, m - j.val ≤ D → choice j = choiceOfY K0 m hK0 y j := by
    intro D
    induction D using Nat.strongRecOn with
    | ind D ih =>
      intro j hD
      set c := (coord K0 hK0 (vPlus K0 j.val)).1
      set s := (coord K0 hK0 (vPlus K0 j.val)).2
      obtain ⟨hs0, hb, hvm⟩ := coord_vPlus_and_vMinus K0 hK0 j.val
      let nextS : ℤ := if 0 < s then s + 1 else s - 1
      have hNext_unique : ∀ j2 : Fin m, vMinus K0 j2.val = vPlus K0 j.val → j2.val = j.val + 2 * K0 := by
        intro j2 hj2
        obtain ⟨hs2, hb2, hvm2⟩ := coord_vPlus_and_vMinus K0 hK0 j2.val
        set c2 := (coord K0 hK0 (vPlus K0 j2.val)).1
        set s2 := (coord K0 hK0 (vPlus K0 j2.val)).2
        have hp_eq : rootVal K0 c2 (if 0 < s2 then s2 - 1 else s2 + 1) = (vPlus K0 j.val : ℤ) := by
          rw [← hvm2, hj2]
        have hc_eq := congrArg (fun z : ℤ => coord K0 hK0 z.toNat) hp_eq
        have hcr2 := (coord_rootVal K0 hK0 c2 (if 0 < s2 then s2 - 1 else s2 + 1)
          (fun hbnd => by have := hb2 hbnd; split_ifs <;> omega)).2
        have hrc1 := rootVal_coord K0 hK0 (vPlus K0 j.val)
        have hcr1 := (coord_rootVal K0 hK0 c s (fun hbnd => le_of_lt (hb hbnd))).2
        rw [hrc1, Int.toNat_natCast] at hcr1
        rw [Int.toNat_natCast, hcr1] at hc_eq
        rw [hcr2] at hc_eq
        have hc21 : c2 = c := (Prod.mk.inj hc_eq).1
        have hs21 : (if 0 < s2 then s2 - 1 else s2 + 1) = s := (Prod.mk.inj hc_eq).2
        have hs2_same : s2 = nextS := by
          dsimp only [nextS]
          split_ifs at hs21 ⊢ <;> omega
        have hrv2 : (vPlus K0 j2.val : ℤ) = rootVal K0 c2 s2 := (rootVal_coord K0 hK0 _).symm
        have hrv1 : (vPlus K0 j.val : ℤ) = rootVal K0 c s := (rootVal_coord K0 hK0 _).symm
        rw [hc21, hs2_same] at hrv2
        have hdiff20 : rootVal K0 c nextS = rootVal K0 c s + 2 * (K0 : ℤ) := by
          have hs_ne : s ≠ 0 := hs0
          rcases lt_or_gt_of_ne hs_ne with hneg | hpos
          · have h1 : nextS = s - 1 := if_neg (not_lt_of_gt hneg)
            have h2 : ¬ 0 ≤ nextS := by rw [h1]; omega
            rw [rootVal, if_neg h2, rootVal, if_neg (not_le_of_gt hneg), h1]; ring
          · have h1 : nextS = s + 1 := if_pos hpos
            have h2 : 0 ≤ nextS := by rw [h1]; omega
            rw [rootVal, if_pos h2, rootVal, if_pos (le_of_lt hpos), h1]; ring
        rw [hdiff20] at hrv2
        simp only [vPlus] at hrv1 hrv2
        omega
      have hNext_fwd : ∀ hN : j.val + 2 * K0 < m,
          let jN : Fin m := ⟨j.val + 2 * K0, hN⟩
          coord K0 hK0 (vPlus K0 jN.val) = (c, nextS) ∧ vMinus K0 jN.val = vPlus K0 j.val := by
        intro hN jN
        have hdiff20 : rootVal K0 c nextS = ((vPlus K0 jN.val : ℕ) : ℤ) := by
          have h1 : ((vPlus K0 j.val : ℕ) : ℤ) = rootVal K0 c s := (rootVal_coord K0 hK0 _).symm
          have h2 : rootVal K0 c nextS = rootVal K0 c s + 2 * (K0 : ℤ) := by
            have hs_ne : s ≠ 0 := hs0
            rcases lt_or_gt_of_ne hs_ne with hneg | hpos
            · have ha : nextS = s - 1 := if_neg (not_lt_of_gt hneg)
              have hb' : ¬ 0 ≤ nextS := by rw [ha]; omega
              rw [rootVal, if_neg hb', rootVal, if_neg (not_le_of_gt hneg), ha]; ring
            · have ha : nextS = s + 1 := if_pos hpos
              have hb' : 0 ≤ nextS := by rw [ha]; omega
              rw [rootVal, if_pos hb', rootVal, if_pos (le_of_lt hpos), ha]; ring
          simp only [jN, vPlus] at h1 ⊢
          push_cast at h1 ⊢
          linarith
        have hcr := (coord_rootVal K0 hK0 c nextS (fun hbnd => by
          have := hb hbnd; dsimp only [nextS]; split_ifs <;> omega)).2
        rw [hdiff20, Int.toNat_natCast] at hcr
        obtain ⟨_, _, hvmN⟩ := coord_vPlus_and_vMinus K0 hK0 jN.val
        rw [hcr] at hvmN
        have hpar : (if 0 < nextS then nextS - 1 else nextS + 1) = s := by
          dsimp only [nextS]; split_ifs <;> omega
        rw [hpar, rootVal_coord] at hvmN
        exact ⟨hcr, by omega⟩
      have hroot_v : rootVal K0 c s = ((vPlus K0 j.val : ℕ) : ℤ) := rootVal_coord K0 hK0 _
      have hvp_mem : (⟨vPlus K0 j.val, by dsimp only [vPlus]; omega⟩ : Fin (K0 + m + 1)) ∈ compV c := by
        simp only [compV, V, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
      have hmiss_eq_iff : (⟨vPlus K0 j.val, by dsimp only [vPlus]; omega⟩ : Fin (K0 + m + 1)) = vMiss c ↔
          s = y c := by
        constructor
        · intro heq
          have hv := congrArg Fin.val heq
          dsimp only at hv
          have := congrArg (fun z : ℕ => (coord K0 hK0 z).2) hv
          exact this
        · intro hsy
          apply Fin.ext
          dsimp only
          have h1 : (vPlus K0 j.val : ℤ) = (vMiss c).val := by
            rw [← hroot_v, hsy, hrv_miss c]
          omega
      by_cases hCase : (0 < y c ∧ 0 < s ∧ s < y c) ∨ (y c < 0 ∧ y c < s ∧ s < 0)
      · have hchY : choiceOfY K0 m hK0 y j = true := by
          simp only [choiceOfY, decide_eq_true_eq]
          change (0 < y c ∧ 0 < s ∧ s ≤ y c) ∨ (y c < 0 ∧ y c ≤ s ∧ s < 0)
          omega
        rw [hchY]
        have hN : j.val + 2 * K0 < m := by
          have hnext_le : rootVal K0 c nextS ≤ rootVal K0 c (y c) := by
            rcases hCase with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
            · have hn1 : 0 ≤ nextS := by dsimp only [nextS]; omega
              rw [rootVal, if_pos hn1, rootVal, if_pos (le_of_lt h1)]
              have hns : nextS = s + 1 := if_pos h2
              rw [hns]; nlinarith
            · have hn1 : ¬ 0 ≤ nextS := by dsimp only [nextS]; omega
              rw [rootVal, if_neg hn1, rootVal, if_neg (not_le.mpr h1)]
              have hns : nextS = s - 1 := if_neg (by omega)
              rw [hns]; nlinarith
          have hrv_next : rootVal K0 c nextS = (vPlus K0 j.val : ℤ) + 2 * (K0 : ℤ) := by
            rw [← hroot_v]
            have hs_ne : s ≠ 0 := hs0
            rcases lt_or_gt_of_ne hs_ne with hneg | hpos
            · have ha : nextS = s - 1 := if_neg (not_lt_of_gt hneg)
              have hb' : ¬ 0 ≤ nextS := by rw [ha]; omega
              rw [rootVal, if_neg hb', rootVal, if_neg (not_le_of_gt hneg), ha]; ring
            · have ha : nextS = s + 1 := if_pos hpos
              have hb' : 0 ≤ nextS := by rw [ha]; omega
              rw [rootVal, if_pos hb', rootVal, if_pos (le_of_lt hpos), ha]; ring
          have hle_m := (hy_adm.2.2 c).2
          simp only [vPlus] at hrv_next
          push_cast at hrv_next
          linarith [hrv_next, hnext_le, hle_m]
        let jN : Fin m := ⟨j.val + 2 * K0, hN⟩
        obtain ⟨hcoordN, hvmN⟩ := hNext_fwd hN
        have hD_lt : m - jN.val < D := by dsimp only [jN]; omega
        have hcN := ih (m - jN.val) hD_lt jN (le_refl _)
        have hchYN : choiceOfY K0 m hK0 y jN = true := by
          simp only [choiceOfY, jN, hcoordN, decide_eq_true_eq]
          dsimp only [nextS]
          rcases hCase with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> [left; right] <;> omega
        rw [hchYN] at hcN
        by_contra hfalse
        have hbf : choice j = false := Bool.eq_false_iff.mpr hfalse
        have heq_t : edgeTarget K0 m choice j = edgeTarget K0 m choice jN := by
          apply Fin.ext
          simp only [edgeTarget, hbf, hcN, Bool.false_eq_true, ↓reduceIte, jN, hvmN]
        have hij := hInj heq_t
        have hvj := congrArg Fin.val hij
        dsimp only [jN] at hvj
        omega
      · by_cases hsy : s = y c
        · have hchY : choiceOfY K0 m hK0 y j = true := by
            simp only [choiceOfY, decide_eq_true_eq]
            change (0 < y c ∧ 0 < s ∧ s ≤ y c) ∨ (y c < 0 ∧ y c ≤ s ∧ s < 0)
            omega
          rw [hchY]
          by_contra hfalse
          have hbf : choice j = false := Bool.eq_false_iff.mpr hfalse
          have hhit : edgeTarget K0 m choice j = vMiss c := by
            rw [← hmiss_eq_iff.mpr hsy]
            apply Fin.ext; simp [edgeTarget, hbf]
          exact hvMiss_not_hit c j hhit
        · have hchY : choiceOfY K0 m hK0 y j = false := by
            simp only [choiceOfY, decide_eq_false_iff_not]
            change ¬ ((0 < y c ∧ 0 < s ∧ s ≤ y c) ∨ (y c < 0 ∧ y c ≤ s ∧ s < 0))
            omega
          rw [hchY]
          have hne_miss : (⟨vPlus K0 j.val, by dsimp only [vPlus]; omega⟩ : Fin (K0 + m + 1)) ≠ vMiss c := by
            intro heq; exact hsy (hmiss_eq_iff.mp heq)
          obtain ⟨j2, _, hj2_hit⟩ := hvMiss_else_hit c _ hvp_mem hne_miss
          by_cases hc2 : choice j2
          · exfalso
            have hvm2 : vMinus K0 j2.val = vPlus K0 j.val := by
              have hv := congrArg Fin.val hj2_hit
              simpa [edgeTarget, hc2] using hv
            have hj2_val := hNext_unique j2 hvm2
            have hN : j.val + 2 * K0 < m := by omega
            have hj2_eq : j2 = ⟨j.val + 2 * K0, hN⟩ := Fin.ext hj2_val
            obtain ⟨hcoordN, _⟩ := hNext_fwd hN
            have hD_lt : m - j2.val < D := by omega
            have hc2_eq := ih (m - j2.val) hD_lt j2 (le_refl _)
            have hc2_false : choiceOfY K0 m hK0 y j2 = false := by
              simp only [choiceOfY, hj2_eq, hcoordN, decide_eq_false_iff_not]
              dsimp only [nextS]
              split_ifs <;> omega
            rw [hc2_false] at hc2_eq
            exact Bool.false_ne_true (hc2_eq.symm.trans hc2)
          · have hvp2 : vPlus K0 j2.val = vPlus K0 j.val := by
              have hv := congrArg Fin.val hj2_hit
              simpa [edgeTarget, hc2] using hv
            have hj2_eq : j2 = j := Fin.ext (by simp only [vPlus] at hvp2; omega)
            rw [← hj2_eq]
            exact Bool.eq_false_iff.mpr hc2
  refine ⟨y, ⟨hy_adm, ?_⟩, ?_⟩
  · ext j; exact (hy_choice m j (Nat.sub_le m j.val)).symm
  · rintro y' ⟨hy', hcy'⟩
    have hmiss_eq : ∀ c : Fin (K0 + 1), ∀ j : Fin m,
        ((edgeTarget K0 m choice j).val : ℤ) ≠ rootVal K0 c (y' c) := by
      intro c j
      rw [← hcy']
      exact (choiceOfY_inj_and_miss K0 m hK0 y' hy').2 c j
    ext c
    have hy'_bnd : c.val = 0 ∨ c.val = K0 → 0 ≤ y' c := by
      rintro (hc0 | hcK)
      · have : c = ⟨0, by omega⟩ := Fin.ext hc0; rw [this]; exact hy'.1
      · have : c = ⟨K0, by omega⟩ := Fin.ext hcK; rw [this]; exact hy'.2.1
    have hrv'_le := hy'.2.2 c
    let v' : Fin (K0 + m + 1) := ⟨(rootVal K0 c (y' c)).toNat, by omega⟩
    have hv'_mem : v' ∈ compV c := by
      simp only [compV, V, Finset.mem_filter, Finset.mem_univ, true_and]
      exact congrArg Prod.fst (coord_rootVal K0 hK0 c (y' c) hy'_bnd).2
    have hv'_not_hit : ∀ j : Fin m, edgeTarget K0 m choice j ≠ v' := by
      intro j heq
      apply hmiss_eq c j
      have hv := congrArg Fin.val heq
      change (edgeTarget K0 m choice j).val = (rootVal K0 c (y' c)).toNat at hv
      omega
    have hv'_eq : v' = vMiss c := by
      by_contra hne
      obtain ⟨j, _, hj⟩ := hvMiss_else_hit c v' hv'_mem hne
      exact hv'_not_hit j hj
    have hv_val := congrArg Fin.val hv'_eq
    have hcr' := (coord_rootVal K0 hK0 c (y' c) hy'_bnd).2
    have h2 : (coord K0 hK0 v'.val).2 = y' c := congrArg Prod.snd hcr'
    rw [hv_val] at h2
    exact h2.symm

def zMiss (K0 m : ℕ) (y : Fin (K0 + 1) → ℤ) (hy : admissible K0 m y)
    (c : Fin (K0 + 1)) : Fin (K0 + m + 1) :=
  ⟨(rootVal K0 c (y c)).toNat, by have := (hy.2.2 c).1; have := (hy.2.2 c).2; omega⟩

lemma admissible_bnd {K0 m : ℕ} {y : Fin (K0 + 1) → ℤ} (hy : admissible K0 m y)
    (c : Fin (K0 + 1)) : c.val = 0 ∨ c.val = K0 → 0 ≤ y c := by
  rintro (h0 | hK)
  · have : c = ⟨0, by omega⟩ := Fin.ext h0; rw [this]; exact hy.1
  · have : c = ⟨K0, by omega⟩ := Fin.ext hK; rw [this]; exact hy.2.1

lemma zMiss_inj (K0 m : ℕ) (hK0 : 0 < K0) (y : Fin (K0 + 1) → ℤ) (hy : admissible K0 m y) :
    Function.Injective (zMiss K0 m y hy) := by
  intro c1 c2 heq
  have hv : (rootVal K0 c1 (y c1)).toNat = (rootVal K0 c2 (y c2)).toNat := congrArg Fin.val heq
  have hce := congrArg (coord K0 hK0) hv
  rw [(coord_rootVal K0 hK0 c1 (y c1) (admissible_bnd hy c1)).2,
    (coord_rootVal K0 hK0 c2 (y c2) (admissible_bnd hy c2)).2] at hce
  exact (Prod.mk.inj hce).1

noncomputable def eTarget (K0 m : ℕ) (hK0 : 0 < K0) (y : Fin (K0 + 1) → ℤ)
    (hy : admissible K0 m y) : Fin (K0 + 1) ⊕ Fin m ≃ Fin (K0 + m + 1) :=
  Equiv.ofBijective
    (fun q => match q with
      | Sum.inl c => zMiss K0 m y hy c
      | Sum.inr j => edgeTarget K0 m (choiceOfY K0 m hK0 y) j)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro q1 q2 heq
      rcases q1 with c1 | j1 <;> rcases q2 with c2 | j2
      · exact congrArg Sum.inl (zMiss_inj K0 m hK0 y hy heq)
      · exfalso
        have hv := congrArg Fin.val heq
        have h1 : ((edgeTarget K0 m (choiceOfY K0 m hK0 y) j2).val : ℤ) = rootVal K0 c1 (y c1) := by
          have := (hy.2.2 c1).1
          change (zMiss K0 m y hy c1).val = (edgeTarget K0 m (choiceOfY K0 m hK0 y) j2).val at hv
          dsimp only [zMiss] at hv
          omega
        exact (choiceOfY_inj_and_miss K0 m hK0 y hy).2 c1 j2 h1
      · exfalso
        have hv := congrArg Fin.val heq
        have h1 : ((edgeTarget K0 m (choiceOfY K0 m hK0 y) j1).val : ℤ) = rootVal K0 c2 (y c2) := by
          have := (hy.2.2 c2).1
          change (edgeTarget K0 m (choiceOfY K0 m hK0 y) j1).val = (zMiss K0 m y hy c2).val at hv
          dsimp only [zMiss] at hv
          omega
        exact (choiceOfY_inj_and_miss K0 m hK0 y hy).2 c2 j1 h1
      · exact congrArg Sum.inr ((choiceOfY_inj_and_miss K0 m hK0 y hy).1 heq),
      by simp; omega⟩)

def eBase (K0 m : ℕ) : Fin (K0 + 1) ⊕ Fin m ≃ Fin (K0 + m + 1) :=
  finSumFinEquiv.trans (Fin.castOrderIso (by omega)).toEquiv

lemma eBase_inl (K0 m : ℕ) (c : Fin (K0 + 1)) : (eBase K0 m (Sum.inl c)).val = c.val := rfl

lemma eBase_inr (K0 m : ℕ) (j : Fin m) : (eBase K0 m (Sum.inr j)).val = K0 + 1 + j.val := by
  simp [eBase, finSumFinEquiv_apply_right]

noncomputable def piND (K0 m : ℕ) (hK0 : 0 < K0) (y : Fin (K0 + 1) → ℤ)
    (hy : admissible K0 m y) : Equiv.Perm (Fin (K0 + m + 1)) :=
  (eBase K0 m).symm.trans (eTarget K0 m hK0 y hy)

lemma sign_pi_nd (K0 m : ℕ) (hK0 : 0 < K0) (y : Fin (K0 + 1) → ℤ) (hy : admissible K0 m y) :
    (Equiv.Perm.sign (piND K0 m hK0 y hy) : ℤ) = (-1 : ℤ) ^ (∑ c : Fin (K0 + 1), (y c).natAbs) := by
  have hmain : ∀ S : ℕ, ∀ y : Fin (K0 + 1) → ℤ, ∀ hy : admissible K0 m y,
      (∑ c : Fin (K0 + 1), (y c).natAbs) = S →
      (Equiv.Perm.sign (piND K0 m hK0 y hy) : ℤ) = (-1 : ℤ) ^ S := by
    intro S
    induction S with
    | zero =>
      intro y hy hsum
      have hy0 : ∀ c : Fin (K0 + 1), y c = 0 := fun c => by
        have hnat : (y c).natAbs = 0 :=
          Finset.sum_eq_zero_iff.mp hsum c (Finset.mem_univ c)
        exact Int.natAbs_eq_zero.mp hnat
      have hid : piND K0 m hK0 y hy = 1 := by
        apply Equiv.ext
        intro v
        obtain ⟨q, rfl⟩ := (eBase K0 m).surjective v
        simp only [piND, Equiv.Perm.coe_one, id_eq, Equiv.trans_apply, Equiv.symm_apply_apply]
        rcases q with c | j
        · apply Fin.ext
          simp only [eTarget, Equiv.ofBijective_apply, zMiss, hy0 c, rootVal, le_refl, ↓reduceIte,
            mul_zero, zero_add, Int.toNat_natCast, eBase_inl]
        · apply Fin.ext
          have hch : choiceOfY K0 m hK0 y j = false := by
            simp only [choiceOfY, hy0, decide_eq_false_iff_not]
            omega
          simp only [eTarget, Equiv.ofBijective_apply, edgeTarget, hch, Bool.false_eq_true,
            ↓reduceIte, vPlus, eBase_inr]
          omega
      rw [hid, map_one, pow_zero]; rfl
    | succ S ih =>
      intro y hy hsum
      have hex : ∃ c0 : Fin (K0 + 1), y c0 ≠ 0 := by
        by_contra hall
        push Not at hall
        have h0 : ∑ c : Fin (K0 + 1), (y c).natAbs = 0 :=
          Finset.sum_eq_zero fun c _ => by simp [hall c]
        omega
      rcases hex with ⟨c0, hc0_ne⟩
      let s' : ℤ := if 0 < y c0 then y c0 - 1 else y c0 + 1
      let y' : Fin (K0 + 1) → ℤ := Function.update y c0 s'
      have hy'_bnd : ∀ c : Fin (K0 + 1), c.val = 0 ∨ c.val = K0 → 0 ≤ y' c := by
        rintro c (hc0 | hcK)
        · have hc_eq : c = ⟨0, by omega⟩ := Fin.ext hc0
          by_cases hcc0 : c = c0
          · subst hcc0; have := hy.1; rw [← hc_eq] at this
            simp only [y', Function.update_self, s']; split_ifs <;> omega
          · simp only [y', Function.update_of_ne hcc0]; exact admissible_bnd hy c (Or.inl hc0)
        · by_cases hcc0 : c = c0
          · subst hcc0; have := admissible_bnd hy c (Or.inr hcK)
            simp only [y', Function.update_self, s']; split_ifs <;> omega
          · simp only [y', Function.update_of_ne hcc0]; exact admissible_bnd hy c (Or.inr hcK)
      have hc0_inner : y c0 < 0 → 1 ≤ c0.val ∧ c0.val < K0 := by
        intro hneg
        have hc_ne0 : c0.val ≠ 0 := fun h => by have := admissible_bnd hy c0 (Or.inl h); omega
        have hc_neK : c0.val ≠ K0 := fun h => by have := admissible_bnd hy c0 (Or.inr h); omega
        have := c0.isLt
        omega
      have hy' : admissible K0 m y' := by
        refine ⟨hy'_bnd ⟨0, by omega⟩ (Or.inl rfl), hy'_bnd ⟨K0, by omega⟩ (Or.inr rfl), fun c => ?_⟩
        by_cases hcc0 : c = c0
        · subst hcc0
          simp only [y', Function.update_self]
          have hrv_bnd := hy.2.2 c
          rcases lt_or_gt_of_ne hc0_ne with hneg | hpos
          · have hs'_eq : s' = y c + 1 := if_neg (not_lt_of_gt hneg)
            obtain ⟨hc1, hcK⟩ := hc0_inner hneg
            have hrv_orig : rootVal K0 c (y c) = 2 * (K0 : ℤ) * (-(y c)) - (c.val : ℤ) := by
              simp [rootVal, not_le_of_gt hneg]
            rw [hs'_eq]
            by_cases hm1 : y c = -1
            · rw [hm1, neg_add_cancel, rootVal, if_pos (le_refl 0)]
              rw [hm1] at hrv_orig
              have h1 : (c.val : ℤ) ≤ 2 * (K0 : ℤ) - (c.val : ℤ) := by omega
              omega
            · have hs'_neg : ¬ 0 ≤ y c + 1 := by omega
              rw [rootVal, if_neg hs'_neg]
              have hle : 2 * (K0 : ℤ) * (-(y c + 1)) - (c.val : ℤ) ≤ rootVal K0 c (y c) := by
                rw [hrv_orig]; nlinarith
              have hnn : 0 ≤ 2 * (K0 : ℤ) * (-(y c + 1)) - (c.val : ℤ) := by
                have : (2 * (K0 : ℤ)) ≤ 2 * (K0 : ℤ) * (-(y c + 1)) := by nlinarith
                omega
              omega
          · have hs'_eq : s' = y c - 1 := if_pos hpos
            have hs'_nn : 0 ≤ s' := by rw [hs'_eq]; omega
            rw [rootVal, if_pos hs'_nn, hs'_eq]
            have hrv_orig : rootVal K0 c (y c) = 2 * (K0 : ℤ) * (y c) + (c.val : ℤ) := by
              simp [rootVal, le_of_lt hpos]
            have hnn : 0 ≤ 2 * (K0 : ℤ) * (y c - 1) + (c.val : ℤ) := by
              have : 0 ≤ 2 * (K0 : ℤ) * (y c - 1) := mul_nonneg (by positivity) (by omega)
              omega
            have hle : 2 * (K0 : ℤ) * (y c - 1) + (c.val : ℤ) ≤ rootVal K0 c (y c) := by
              rw [hrv_orig]; nlinarith
            omega
        · simp only [y', Function.update_of_ne hcc0]; exact hy.2.2 c
      have hsum' : (∑ c : Fin (K0 + 1), (y' c).natAbs) = S := by
        have hstep : (y' c0).natAbs + 1 = (y c0).natAbs := by
          simp only [y', Function.update_self, s']
          split_ifs <;> omega
        have h1 : (∑ c ∈ Finset.univ.erase c0, (y' c).natAbs) =
            ∑ c ∈ Finset.univ.erase c0, (y c).natAbs :=
          Finset.sum_congr rfl fun c hc => by
            simp only [y', Function.update_of_ne (Finset.mem_erase.mp hc).1]
        have hsplit1 : (y c0).natAbs + ∑ c ∈ Finset.univ.erase c0, (y c).natAbs =
            ∑ c : Fin (K0 + 1), (y c).natAbs :=
          Finset.add_sum_erase Finset.univ (fun c => (y c).natAbs) (Finset.mem_univ c0)
        have hsplit2 : (y' c0).natAbs + ∑ c ∈ Finset.univ.erase c0, (y' c).natAbs =
            ∑ c : Fin (K0 + 1), (y' c).natAbs :=
          Finset.add_sum_erase Finset.univ (fun c => (y' c).natAbs) (Finset.mem_univ c0)
        omega
      have hv1_ge : (K0 : ℤ) + 1 ≤ rootVal K0 c0 (y c0) := by
        rcases lt_or_gt_of_ne hc0_ne with hneg | hpos
        · obtain ⟨_, hcK⟩ := hc0_inner hneg
          rw [rootVal, if_neg (not_le_of_gt hneg)]
          have : 2 * (K0 : ℤ) ≤ 2 * (K0 : ℤ) * (-y c0) := by nlinarith
          omega
        · rw [rootVal, if_pos (le_of_lt hpos)]
          have : 2 * (K0 : ℤ) ≤ 2 * (K0 : ℤ) * (y c0) := by nlinarith
          omega
      have hv1_le := (hy.2.2 c0).2
      let j0 : Fin m := ⟨(rootVal K0 c0 (y c0)).toNat - (K0 + 1), by omega⟩
      have hj0_vp : vPlus K0 j0.val = (rootVal K0 c0 (y c0)).toNat := by
        simp only [vPlus, j0]; omega
      have hj0_coord : coord K0 hK0 (vPlus K0 j0.val) = (c0, y c0) := by
        rw [hj0_vp]
        exact (coord_rootVal K0 hK0 c0 (y c0) (admissible_bnd hy c0)).2
      have hvm_j0 : (vMinus K0 j0.val : ℤ) = rootVal K0 c0 (y' c0) := by
        obtain ⟨_, _, hvm⟩ := coord_vPlus_and_vMinus K0 hK0 j0.val
        rw [hj0_coord] at hvm
        have hs'_eq : (if 0 < y c0 then y c0 - 1 else y c0 + 1) = y' c0 := by
          simp only [y', Function.update_self, s']
        rw [hs'_eq] at hvm
        exact hvm
      have hcY_j0_y : choiceOfY K0 m hK0 y j0 = true := by
        simp only [choiceOfY, hj0_coord, decide_eq_true_eq]
        rcases lt_or_gt_of_ne hc0_ne with hneg | hpos <;> [right; left] <;> omega
      have hcY_j0_y' : choiceOfY K0 m hK0 y' j0 = false := by
        simp only [choiceOfY, hj0_coord, decide_eq_false_iff_not]
        simp only [y', Function.update_self, s']
        split_ifs <;> omega
      have hcY_ne : ∀ j : Fin m, j ≠ j0 → choiceOfY K0 m hK0 y j = choiceOfY K0 m hK0 y' j := by
        intro j hj_ne
        set c := (coord K0 hK0 (vPlus K0 j.val)).1
        set s := (coord K0 hK0 (vPlus K0 j.val)).2
        have hp_ne : (c, s) ≠ (c0, y c0) := by
          intro heq
          have h1 := congrArg (fun p : Fin (K0 + 1) × ℤ => rootVal K0 p.1 p.2) heq
          have hr1 := rootVal_coord K0 hK0 (vPlus K0 j.val)
          have hr2 := rootVal_coord K0 hK0 (vPlus K0 j0.val)
          rw [hj0_coord] at hr2
          have hvp_eq : (vPlus K0 j.val : ℤ) = (vPlus K0 j0.val : ℤ) := by
            dsimp only [c, s] at h1; rw [← hr1, ← hr2]; exact h1
          simp only [vPlus] at hvp_eq
          exact hj_ne (Fin.ext (by omega))
        by_cases hcc0 : c = c0
        · subst hcc0
          have hs_ne : s ≠ y c := fun heq => hp_ne (Prod.ext rfl heq)
          have hc_eq : choiceOfY K0 m hK0 y j = choiceOfY K0 m hK0 y' j ↔
              ((0 < y c ∧ 0 < s ∧ s ≤ y c) ∨ (y c < 0 ∧ y c ≤ s ∧ s < 0) ↔
              (0 < y' c ∧ 0 < s ∧ s ≤ y' c) ∨ (y' c < 0 ∧ y' c ≤ s ∧ s < 0)) := by
            simp only [choiceOfY, decide_eq_decide]
            rfl
          rw [hc_eq]
          simp only [y', Function.update_self, s']
          rcases lt_or_gt_of_ne hc0_ne with hneg | hpos
          · simp only [if_neg (not_lt_of_gt hneg)]
            constructor <;> intro h <;> omega
          · simp only [if_pos hpos]
            constructor <;> intro h <;> omega
        · simp only [choiceOfY]
          change decide ((0 < y c ∧ 0 < s ∧ s ≤ y c) ∨ (y c < 0 ∧ y c ≤ s ∧ s < 0)) =
            decide ((0 < y' c ∧ 0 < s ∧ s ≤ y' c) ∨ (y' c < 0 ∧ y' c ≤ s ∧ s < 0))
          simp only [y', Function.update_of_ne hcc0]
      let zOld := zMiss K0 m y' hy' c0
      let zNew := zMiss K0 m y hy c0
      have hz_ne : zOld ≠ zNew := by
        intro heq
        have hv := congrArg Fin.val heq
        have h1 : (zOld.val : ℤ) = rootVal K0 c0 (y' c0) := by
          dsimp only [zOld, zMiss]; have := (hy'.2.2 c0).1; omega
        have h2 : (zNew.val : ℤ) = rootVal K0 c0 (y c0) := by
          dsimp only [zNew, zMiss]; have := (hy.2.2 c0).1; omega
        have hrv_eq : rootVal K0 c0 (y' c0) = rootVal K0 c0 (y c0) := by rw [← h1, ← h2, hv]
        have hce := congrArg (fun z : ℤ => coord K0 hK0 z.toNat) hrv_eq
        rw [(coord_rootVal K0 hK0 c0 (y' c0) (admissible_bnd hy' c0)).2,
          (coord_rootVal K0 hK0 c0 (y c0) (admissible_bnd hy c0)).2] at hce
        have hy_eq : y' c0 = y c0 := (Prod.mk.inj hce).2
        simp only [y', Function.update_self, s'] at hy_eq
        split_ifs at hy_eq <;> omega
      have hswap_eq : piND K0 m hK0 y hy = (piND K0 m hK0 y' hy').trans (Equiv.swap zOld zNew) := by
        apply Equiv.ext
        intro v
        obtain ⟨q, rfl⟩ := (eBase K0 m).surjective v
        simp only [piND, Equiv.trans_apply, Equiv.symm_apply_apply]
        rcases q with c | j
        · by_cases hcc0 : c = c0
          · subst hcc0
            have h1 : eTarget K0 m hK0 y hy (Sum.inl c) = zNew := rfl
            have h2 : eTarget K0 m hK0 y' hy' (Sum.inl c) = zOld := rfl
            rw [h1, h2, Equiv.swap_apply_left]
          · have h1 : eTarget K0 m hK0 y hy (Sum.inl c) = zMiss K0 m y hy c := rfl
            have h2 : eTarget K0 m hK0 y' hy' (Sum.inl c) = zMiss K0 m y' hy' c := rfl
            have hz_same : zMiss K0 m y hy c = zMiss K0 m y' hy' c := by
              apply Fin.ext; simp only [zMiss, y', Function.update_of_ne hcc0]
            have hne1 : zMiss K0 m y hy c ≠ zOld := by
              rw [hz_same]; exact fun h => hcc0 (zMiss_inj K0 m hK0 y' hy' h)
            have hne2 : zMiss K0 m y hy c ≠ zNew :=
              fun h => hcc0 (zMiss_inj K0 m hK0 y hy h)
            rw [h1, h2, ← hz_same, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        · by_cases hjj0 : j = j0
          · subst hjj0
            have h1 : eTarget K0 m hK0 y hy (Sum.inr j0) = zOld := by
              apply Fin.ext
              simp only [eTarget, Equiv.ofBijective_apply, edgeTarget, hcY_j0_y, ↓reduceIte,
                zOld, zMiss]
              rw [← hvm_j0]
              have := (hy'.2.2 c0).1
              omega
            have h2 : eTarget K0 m hK0 y' hy' (Sum.inr j0) = zNew := by
              apply Fin.ext
              simp only [eTarget, Equiv.ofBijective_apply, edgeTarget, hcY_j0_y', Bool.false_eq_true,
                ↓reduceIte, zNew, zMiss]
              rw [hj0_vp]
            rw [h1, h2, Equiv.swap_apply_right]
          · have h1 : eTarget K0 m hK0 y hy (Sum.inr j) = edgeTarget K0 m (choiceOfY K0 m hK0 y) j := rfl
            have h2 : eTarget K0 m hK0 y' hy' (Sum.inr j) = edgeTarget K0 m (choiceOfY K0 m hK0 y') j := rfl
            have he_same : edgeTarget K0 m (choiceOfY K0 m hK0 y) j =
                edgeTarget K0 m (choiceOfY K0 m hK0 y') j := by
              apply Fin.ext; simp only [edgeTarget, hcY_ne j hjj0]
            have hne1 : edgeTarget K0 m (choiceOfY K0 m hK0 y') j ≠ zOld := by
              intro h
              have hv := congrArg Fin.val h
              have : ((edgeTarget K0 m (choiceOfY K0 m hK0 y') j).val : ℤ) = rootVal K0 c0 (y' c0) := by
                have := (hy'.2.2 c0).1; dsimp only [zOld, zMiss] at hv; omega
              exact (choiceOfY_inj_and_miss K0 m hK0 y' hy').2 c0 j this
            have hne2 : edgeTarget K0 m (choiceOfY K0 m hK0 y') j ≠ zNew := by
              intro h
              rw [← he_same] at h
              have hv := congrArg Fin.val h
              have : ((edgeTarget K0 m (choiceOfY K0 m hK0 y) j).val : ℤ) = rootVal K0 c0 (y c0) := by
                have := (hy.2.2 c0).1; dsimp only [zNew, zMiss] at hv; omega
              exact (choiceOfY_inj_and_miss K0 m hK0 y hy).2 c0 j this
            rw [h1, h2, he_same, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      have htrans_mul : (piND K0 m hK0 y' hy').trans (Equiv.swap zOld zNew) =
          Equiv.swap zOld zNew * piND K0 m hK0 y' hy' := rfl
      rw [hswap_eq, htrans_mul, map_mul, Equiv.Perm.sign_swap hz_ne]
      have hsign_ih := ih y' hy' hsum'
      rw [Units.val_mul, show ((-1 : ℤˣ) : ℤ) = -1 from rfl, hsign_ih, pow_succ]
      ring
  exact hmain _ y hy rfl

lemma sign_conj_equiv {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (σ : Equiv.Perm α) (e : α ≃ β) :
    Equiv.Perm.sign (e.symm.trans (σ.trans e)) = Equiv.Perm.sign σ := by
  have h : e.symm.trans (σ.trans e) = Equiv.permCongr e σ := by
    ext x; rfl
  rw [h, Equiv.Perm.sign_permCongr]

lemma sign_pi_sorted {K0 m k_z n_w : ℕ} (hK0 : 0 < K0) (hkm : K0 + m = k_z + n_w)
    (y : Fin (K0 + 1) → ℤ) (hy : admissible K0 m y)
    (z : Fin k_z → Fin (n_w + k_z)) (hz : Function.Injective z)
    (hW_card : (Finset.univ \ Finset.univ.image z).card = n_w)
    (vPos : Fin n_w → Fin (n_w + k_z)) (τ : Equiv.Perm (Fin n_w))
    (hτ : ∀ j, vPos j = (Finset.univ \ Finset.univ.image z).orderEmbOfFin hW_card (τ j))
    (hmatch0 : (piND K0 m hK0 y hy ⟨0, by omega⟩).val = 0)
    (hmatch_z : ∀ r : Fin k_z, ((z r).val + 1 : ℕ) = (piND K0 m hK0 y hy ⟨r.val + 1, by omega⟩).val)
    (hmatch_v : ∀ i : Fin n_w, ((vPos i).val + 1 : ℕ) = (piND K0 m hK0 y hy ⟨k_z + 1 + i.val, by omega⟩).val) :
    (Equiv.Perm.sign τ : ℤ) =
      (-1 : ℤ) ^ ((∑ c : Fin (K0 + 1), (y c).natAbs) + k_z * n_w + k_z * (k_z - 1) / 2 +
        invCount (fun r => (z r).val) + ∑ r : Fin k_z, (n_w + k_z - 1 - (z r).val)) := by
  let w : Fin n_w ↪o Fin (n_w + k_z) := (Finset.univ \ Finset.univ.image z).orderEmbOfFin hW_card
  have hw_ne_z : ∀ i r, w i ≠ z r := by
    intro i r heq
    have hmem : w i ∈ Finset.univ \ Finset.univ.image z := Finset.orderEmbOfFin_mem _ hW_card i
    rw [heq] at hmem
    exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)
  let σ_fun : Fin n_w ⊕ Fin k_z → Fin (n_w + k_z) := fun q => match q with
    | Sum.inl i => w i
    | Sum.inr r => z r
  have hσ_inj : Function.Injective σ_fun := by
    intro q1 q2 h
    rcases q1 with i1 | r1 <;> rcases q2 with i2 | r2
    · exact congrArg Sum.inl (w.injective h)
    · exact absurd h (hw_ne_z i1 r2)
    · exact absurd h.symm (hw_ne_z i2 r1)
    · exact congrArg Sum.inr (hz h)
  have hσ_bij : Function.Bijective σ_fun :=
    (Fintype.bijective_iff_injective_and_card σ_fun).mpr ⟨hσ_inj, by simp⟩
  let π_wz : Equiv.Perm (Fin (n_w + k_z)) :=
    finSumFinEquiv.symm.trans (Equiv.ofBijective σ_fun hσ_bij)
  have hinv_wz' : (k_z * (k_z - 1) / 2 + invCount fun a => (π_wz a).val) =
      (invCount (fun r => (z r).val) + ∑ r : Fin k_z, (n_w + k_z - 1 - (z r).val)) := by
    have h1 := invCount_w_z w z hz hw_ne_z
    dsimp only at h1
    simp only [Equiv.trans_apply, Equiv.ofBijective_apply] at h1
    simp only [π_wz, Equiv.trans_apply, Equiv.ofBijective_apply]
    dsimp only [σ_fun]
    have hcongr : ∀ f g : Fin (n_w + k_z) → ℕ, (∀ a, f a = g a) → invCount f = invCount g :=
      fun f g h => congrArg invCount (funext h)
    rw [hcongr _ (fun a => (Sum.elim (⇑w) z (finSumFinEquiv.symm a)).val)
      (fun a => by cases finSumFinEquiv.symm a <;> rfl)]
    rw [hcongr _ (fun a => (Sum.elim (⇑w) z (finSumFinEquiv.symm a)).val)
      (fun a => by cases finSumFinEquiv.symm a <;> rfl)] at h1
    exact h1
  have hsign_wz : (Equiv.Perm.sign π_wz : ℤ) =
      (-1 : ℤ) ^ (invCount (fun a => (π_wz a).val)) :=
    perm_sign_eq_neg_one_pow_invCount (invCount (fun a => (π_wz a).val)) π_wz rfl
  let castEquiv : Fin (n_w + k_z) ≃ Fin (k_z + n_w) := (Fin.castOrderIso (add_comm n_w k_z)).toEquiv
  let e1 : Fin n_w ⊕ Fin k_z ≃ Fin (k_z + n_w) := finSumFinEquiv.trans castEquiv
  let e2 : Fin k_z ⊕ Fin n_w ≃ Fin (k_z + n_w) := finSumFinEquiv
  let ψ : Equiv.Perm (Fin (k_z + n_w)) := e2.symm.trans ((Equiv.sumComm (Fin k_z) (Fin n_w)).trans e1)
  have hinv_bs : invCount (fun x => (ψ x).val) = k_z * n_w := invCount_blockSwap k_z n_w
  have hsign_ψ : (Equiv.Perm.sign ψ : ℤ) = (-1 : ℤ) ^ (k_z * n_w) :=
    perm_sign_eq_neg_one_pow_invCount (k_z * n_w) ψ hinv_bs
  let π_wz' : Equiv.Perm (Fin (k_z + n_w)) := castEquiv.symm.trans (π_wz.trans castEquiv)
  have hsign_wz' : (Equiv.Perm.sign π_wz' : ℤ) = (Equiv.Perm.sign π_wz : ℤ) :=
    congrArg Units.val (sign_conj_equiv π_wz castEquiv)
  let Q_τ : Equiv.Perm (Fin (k_z + n_w)) :=
    e2.symm.trans ((Equiv.sumCongr (Equiv.refl (Fin k_z)) τ).trans e2)
  have hsign_Qτ : (Equiv.Perm.sign Q_τ : ℤ) = (Equiv.Perm.sign τ : ℤ) :=
    sign_conj_sumCongr τ e2
  let π_pos : Equiv.Perm (Fin (k_z + n_w)) := Q_τ.trans (ψ.trans π_wz')
  let cast1 : Fin (K0 + m + 1) ≃ Fin (1 + (k_z + n_w)) :=
    (Fin.castOrderIso (by omega)).toEquiv
  let π_nd' : Equiv.Perm (Fin (1 + (k_z + n_w))) :=
    cast1.symm.trans ((piND K0 m hK0 y hy).trans cast1)
  have hsign_nd' : (Equiv.Perm.sign π_nd' : ℤ) = (Equiv.Perm.sign (piND K0 m hK0 y hy) : ℤ) :=
    congrArg Units.val (sign_conj_equiv (piND K0 m hK0 y hy) cast1)
  let e_top : Fin 1 ⊕ Fin (k_z + n_w) ≃ Fin (1 + (k_z + n_w)) := finSumFinEquiv
  have hnd'_eq : π_nd' =
      e_top.symm.trans ((Equiv.sumCongr (Equiv.refl (Fin 1)) π_pos).trans e_top) := by
    apply Equiv.ext
    intro x
    obtain ⟨q, rfl⟩ := e_top.surjective x
    apply Fin.ext
    simp only [π_nd', Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply]
    have hL : ∀ v : Fin (K0 + m + 1), (cast1 v).val = v.val := fun _ => rfl
    have hLs : ∀ v : Fin (1 + (k_z + n_w)), (cast1.symm v).val = v.val := fun _ => rfl
    rcases q with u | p
    · have hu : u = 0 := Fin.ext (by omega)
      subst hu
      have h0 : (e_top (Sum.inl 0)).val = 0 := by simp [e_top, finSumFinEquiv_apply_left]
      have hcast0 : cast1.symm (e_top (Sum.inl 0)) = ⟨0, by omega⟩ := Fin.ext (by rw [hLs, h0])
      rw [hcast0, hL, hmatch0, Sum.map_inl, Equiv.refl_apply, h0]
    · have hp_top : (e_top (Sum.inr p)).val = 1 + p.val := by simp [e_top, finSumFinEquiv_apply_right]
      have hp_rhs : (e_top (Sum.inr (π_pos p))).val = 1 + (π_pos p).val := by
        simp [e_top, finSumFinEquiv_apply_right]
      rw [Sum.map_inr, hp_rhs, hL]
      obtain ⟨s, rfl⟩ := e2.surjective p
      rcases s with r | i
      · have hs_val : (e2 (Sum.inl r)).val = r.val := by simp [e2, finSumFinEquiv_apply_left]
        have hcast_r : cast1.symm (e_top (Sum.inr (e2 (Sum.inl r)))) = ⟨r.val + 1, by omega⟩ := by
          apply Fin.ext; rw [hLs, hp_top, hs_val]; dsimp only; omega
        have hpos_r : (π_pos (e2 (Sum.inl r))).val = (z r).val := by
          have hq : Q_τ (e2 (Sum.inl r)) = e2 (Sum.inl r) := by simp [Q_τ]
          have hψ : ψ (e2 (Sum.inl r)) = e1 (Sum.inr r) := by simp [ψ]
          have he1_r : e1 (Sum.inr r) = castEquiv (finSumFinEquiv ((Sum.inr r : Fin n_w ⊕ Fin k_z))) := rfl
          have hπ_r : π_wz (finSumFinEquiv ((Sum.inr r : Fin n_w ⊕ Fin k_z))) = z r := by
            simp [π_wz, σ_fun]
          have hcast_z : (castEquiv (z r)).val = (z r).val := rfl
          dsimp only [π_pos]
          rw [Equiv.trans_apply, Equiv.trans_apply, hq, hψ, he1_r]
          simp only [π_wz', Equiv.trans_apply, Equiv.symm_apply_apply, hπ_r, hcast_z]
        rw [hcast_r, ← hmatch_z r, hpos_r]
        omega
      · have hs_val : (e2 (Sum.inr i)).val = k_z + i.val := by simp [e2, finSumFinEquiv_apply_right]
        have hcast_i : cast1.symm (e_top (Sum.inr (e2 (Sum.inr i)))) = ⟨k_z + 1 + i.val, by omega⟩ := by
          apply Fin.ext; rw [hLs, hp_top, hs_val]; dsimp only; omega
        have hpos_i : (π_pos (e2 (Sum.inr i))).val = (vPos i).val := by
          have hq : Q_τ (e2 (Sum.inr i)) = e2 (Sum.inr (τ i)) := by simp [Q_τ]
          have hψ : ψ (e2 (Sum.inr (τ i))) = e1 (Sum.inl (τ i)) := by simp [ψ]
          have he1_i : e1 (Sum.inl (τ i)) = castEquiv (finSumFinEquiv ((Sum.inl (τ i) : Fin n_w ⊕ Fin k_z))) := rfl
          have hπ_i : π_wz (finSumFinEquiv ((Sum.inl (τ i) : Fin n_w ⊕ Fin k_z))) = w (τ i) := by
            simp [π_wz, σ_fun]
          have hcast_v : (castEquiv (w (τ i))).val = (vPos i).val := by
            rw [← hτ i]; rfl
          dsimp only [π_pos]
          rw [Equiv.trans_apply, Equiv.trans_apply, hq, hψ, he1_i]
          simp only [π_wz', Equiv.trans_apply, Equiv.symm_apply_apply, hπ_i, hcast_v]
        rw [hcast_i, ← hmatch_v i, hpos_i]
        omega
  have hsign_nd_pos : (Equiv.Perm.sign π_nd' : ℤ) = (Equiv.Perm.sign π_pos : ℤ) := by
    rw [hnd'_eq]
    exact sign_conj_sumCongr π_pos e_top
  have hsign_pos_mul : (Equiv.Perm.sign π_pos : ℤ) =
      (Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign ψ : ℤ) * (Equiv.Perm.sign π_wz : ℤ) := by
    have hmul : π_pos = π_wz' * (ψ * Q_τ) := rfl
    rw [hmul, map_mul, map_mul, Units.val_mul, Units.val_mul, hsign_wz', hsign_Qτ]
    ring
  have hsign_nd_val := sign_pi_nd K0 m hK0 y hy
  have h1_sq : ∀ a : ℕ, ((-1 : ℤ) ^ a) * ((-1 : ℤ) ^ a) = 1 := fun a => by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have h_inv_wz_pow : (-1 : ℤ) ^ (invCount (fun a => (π_wz a).val)) =
      (-1 : ℤ) ^ (k_z * (k_z - 1) / 2 + invCount (fun r => (z r).val) +
        ∑ r : Fin k_z, (n_w + k_z - 1 - (z r).val)) := by
    calc (-1 : ℤ) ^ (invCount (fun a => (π_wz a).val))
      _ = (-1 : ℤ) ^ (k_z * (k_z - 1) / 2) *
            ((-1 : ℤ) ^ (k_z * (k_z - 1) / 2) * (-1 : ℤ) ^ (invCount (fun a => (π_wz a).val))) := by
          rw [← mul_assoc, h1_sq, one_mul]
      _ = (-1 : ℤ) ^ (k_z * (k_z - 1) / 2) *
            (-1 : ℤ) ^ (k_z * (k_z - 1) / 2 + invCount (fun a => (π_wz a).val)) := by
          rw [pow_add]
      _ = (-1 : ℤ) ^ (k_z * (k_z - 1) / 2) *
            (-1 : ℤ) ^ (invCount (fun r => (z r).val) + ∑ r : Fin k_z, (n_w + k_z - 1 - (z r).val)) := by
          rw [hinv_wz']
      _ = (-1 : ℤ) ^ (k_z * (k_z - 1) / 2 + invCount (fun r => (z r).val) +
            ∑ r : Fin k_z, (n_w + k_z - 1 - (z r).val)) := by
          rw [← pow_add]; ring_nf
  have h1_sq' : ∀ a : ℕ, ((-1 : ℤ) ^ a) ^ 2 = 1 := fun a => by
    rw [sq, ← pow_add, ← two_mul, pow_mul]; norm_num
  have hsign_nd_full : (Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign ψ : ℤ) *
      (Equiv.Perm.sign π_wz : ℤ) = (-1 : ℤ) ^ (∑ c : Fin (K0 + 1), (y c).natAbs) := by
    rw [← hsign_pos_mul, ← hsign_nd_pos, hsign_nd', hsign_nd_val]
  calc (Equiv.Perm.sign τ : ℤ)
    _ = (Equiv.Perm.sign τ : ℤ) *
          (((Equiv.Perm.sign ψ : ℤ) * (Equiv.Perm.sign π_wz : ℤ)) *
            ((Equiv.Perm.sign ψ : ℤ) * (Equiv.Perm.sign π_wz : ℤ))) := by
        have hp : ((Equiv.Perm.sign ψ : ℤ) * (Equiv.Perm.sign π_wz : ℤ)) *
            ((Equiv.Perm.sign ψ : ℤ) * (Equiv.Perm.sign π_wz : ℤ)) = 1 := by
          rw [hsign_ψ, hsign_wz]
          calc ((-1 : ℤ) ^ (k_z * n_w) * (-1 : ℤ) ^ invCount (fun a => (π_wz a).val)) *
                ((-1 : ℤ) ^ (k_z * n_w) * (-1 : ℤ) ^ invCount (fun a => (π_wz a).val))
            _ = (((-1 : ℤ) ^ (k_z * n_w)) ^ 2) * (((-1 : ℤ) ^ invCount (fun a => (π_wz a).val)) ^ 2) := by ring
            _ = 1 * 1 := by rw [h1_sq', h1_sq']
            _ = 1 := one_mul 1
        rw [hp, mul_one]
    _ = ((Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign ψ : ℤ) * (Equiv.Perm.sign π_wz : ℤ)) *
          ((Equiv.Perm.sign ψ : ℤ) * (Equiv.Perm.sign π_wz : ℤ)) := by ring
    _ = (-1 : ℤ) ^ (∑ c : Fin (K0 + 1), (y c).natAbs) *
          ((-1 : ℤ) ^ (k_z * n_w) * (-1 : ℤ) ^ (k_z * (k_z - 1) / 2 + invCount (fun r => (z r).val) +
            ∑ r : Fin k_z, (n_w + k_z - 1 - (z r).val))) := by
        rw [hsign_nd_full, hsign_ψ, hsign_wz, h_inv_wz_pow]
    _ = _ := by
        simp only [← pow_add]
        congr 1; ring

def sgnCount (K0 : ℕ) (yc : ℤ) (c : Fin (K0 + 1)) : ℕ :=
  if yc ≤ 0 then yc.natAbs - 1 else if c.val = 0 then yc.natAbs - 1 else yc.natAbs

lemma sum_fin_succ_int (Y : ℕ) :
    2 * (∑ q : Fin Y, ((q.val : ℤ) + 1)) = (Y : ℤ) * ((Y : ℤ) + 1) := by
  induction Y with
  | zero => simp
  | succ Y ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [mul_add, ih]
    push_cast
    ring

lemma prod_fin_first_pos {n : ℕ} (Y : ℕ) :
    (∏ q : Fin Y, (if q.val = 0 then (1 : Coeff n) else -1)) = (-1 : Coeff n) ^ (Y - 1) := by
  cases Y with
  | zero => simp
  | succ Y =>
    rw [Fin.prod_univ_succ]
    have h0 : (if (0 : Fin (Y + 1)).val = 0 then (1 : Coeff n) else -1) = 1 := rfl
    have hs : ∀ q : Fin Y, (if (q.succ).val = 0 then (1 : Coeff n) else -1) = -1 := fun q => by
      simp
    simp_rw [hs]
    rw [h0, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp

lemma edge_weight_prod_spec {n K0 m : ℕ} (hK0 : 0 < K0) (eps t : Coeff n) (ht : t ≠ 0)
    (y : Fin (K0 + 1) → ℤ) (hy : admissible K0 m y) :
    (∏ j : Fin m, if choiceOfY K0 m hK0 y j then
        sgnMinus (R := Coeff n) K0 j.val * (eps * t ^ (j.val + 1)) else 1) =
      eps ^ (∑ c : Fin (K0 + 1), (y c).natAbs) *
        (-1 : Coeff n) ^ (∑ c : Fin (K0 + 1), sgnCount K0 (y c) c) *
        t ^ (∑ c : Fin (K0 + 1), ((K0 : ℤ) * (y c) ^ 2 + (c.val : ℤ) * y c)) := by
  let comp : Fin m → Fin (K0 + 1) := fun j => (coord K0 hK0 (vPlus K0 j.val)).1
  rw [← Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin m)))
      (t := (Finset.univ : Finset (Fin (K0 + 1)))) (g := comp)
      (f := fun j => if choiceOfY K0 m hK0 y j then
        sgnMinus (R := Coeff n) K0 j.val * (eps * t ^ (j.val + 1)) else 1)
      (fun j _ => Finset.mem_univ _)]
  have hcomp : ∀ c : Fin (K0 + 1),
      (∏ j ∈ (Finset.univ : Finset (Fin m)).filter (fun j => comp j = c),
        if choiceOfY K0 m hK0 y j then
          sgnMinus (R := Coeff n) K0 j.val * (eps * t ^ (j.val + 1)) else 1) =
      eps ^ (y c).natAbs * (-1 : Coeff n) ^ (sgnCount K0 (y c) c) *
        t ^ ((K0 : ℤ) * (y c) ^ 2 + (c.val : ℤ) * y c) := by
    intro c
    let F := (Finset.univ : Finset (Fin m)).filter (fun j => comp j = c)
    rw [← Finset.prod_filter_mul_prod_filter_not F (fun j => choiceOfY K0 m hK0 y j = true)]
    have hfalse_prod : (∏ j ∈ F.filter (fun j => ¬ choiceOfY K0 m hK0 y j = true),
        if choiceOfY K0 m hK0 y j then
          sgnMinus (R := Coeff n) K0 j.val * (eps * t ^ (j.val + 1)) else 1) = 1 :=
      Finset.prod_eq_one fun j hj => by simp [(Finset.mem_filter.mp hj).2]
    rw [hfalse_prod, mul_one]
    have htrue_prod : (∏ j ∈ F.filter (fun j => choiceOfY K0 m hK0 y j = true),
        if choiceOfY K0 m hK0 y j then
          sgnMinus (R := Coeff n) K0 j.val * (eps * t ^ (j.val + 1)) else 1) =
        ∏ j ∈ F.filter (fun j => choiceOfY K0 m hK0 y j = true),
          sgnMinus (R := Coeff n) K0 j.val * (eps * t ^ (j.val + 1)) :=
      Finset.prod_congr rfl fun j hj => if_pos (Finset.mem_filter.mp hj).2
    rw [htrue_prod]
    rcases lt_trichotomy (y c) 0 with hy_neg | hy_zero | hy_pos
    · have hc_inner : 1 ≤ c.val ∧ c.val < K0 := by
        have hne0 : c.val ≠ 0 := fun h => by have := admissible_bnd hy c (Or.inl h); omega
        have hneK : c.val ≠ K0 := fun h => by have := admissible_bnd hy c (Or.inr h); omega
        have := c.isLt; omega
      let Y : ℕ := (-y c).toNat
      have hY_pos : 0 < Y := by dsimp only [Y]; omega
      have hY_eq : (Y : ℤ) = -y c := by dsimp only [Y]; omega
      have hnat_eq : (y c).natAbs = Y := by omega
      have hrv_c : rootVal K0 c (y c) = 2 * (K0 : ℤ) * (Y : ℤ) - (c.val : ℤ) := by
        rw [rootVal, if_neg (not_le_of_gt hy_neg), hY_eq]
      have hrv_le := (hy.2.2 c).2
      have h2KY : c.val ≤ 2 * K0 * Y :=
        le_trans (by omega) (Nat.le_mul_of_pos_right (2 * K0) hY_pos)
      have hrv_le_nat : 2 * K0 * Y - c.val ≤ K0 + m := by
        have hz : ((2 * K0 * Y - c.val : ℕ) : ℤ) = rootVal K0 c (y c) := by
          rw [hrv_c, Nat.cast_sub h2KY]; push_cast; ring
        omega
      let φ : Fin Y → Fin m := fun q => ⟨2 * K0 * (q.val + 1) - c.val - (K0 + 1), by
        have hq : q.val + 1 ≤ Y := q.isLt
        have h1 : 2 * K0 * (q.val + 1) ≤ 2 * K0 * Y := Nat.mul_le_mul_left _ hq
        have h2 : K0 + 1 ≤ 2 * K0 * (q.val + 1) - c.val := by
          have : 2 * K0 ≤ 2 * K0 * (q.val + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
          omega
        omega⟩
      have hφ_vp : ∀ q : Fin Y, vPlus K0 (φ q).val = 2 * K0 * (q.val + 1) - c.val := fun q => by
        have hq : 2 * K0 ≤ 2 * K0 * (q.val + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        simp only [vPlus, φ]; omega
      have hφ_coord : ∀ q : Fin Y, coord K0 hK0 (vPlus K0 (φ q).val) = (c, -((q.val : ℤ) + 1)) := by
        intro q
        have h1 : (vPlus K0 (φ q).val : ℤ) = rootVal K0 c (-((q.val : ℤ) + 1)) := by
          have hsub : c.val ≤ 2 * K0 * (q.val + 1) :=
            le_trans (by omega) (Nat.le_mul_of_pos_right (2 * K0) (Nat.succ_pos _))
          rw [hφ_vp q, rootVal, if_neg (by omega), Nat.cast_sub hsub]; push_cast; ring
        have hcr := (coord_rootVal K0 hK0 c (-((q.val : ℤ) + 1)) (fun hb => by omega)).2
        rw [← h1, Int.toNat_natCast] at hcr
        exact hcr
      have hbij : ∏ j ∈ F.filter (fun j => choiceOfY K0 m hK0 y j = true),
            sgnMinus (R := Coeff n) K0 j.val * (eps * t ^ (j.val + 1)) =
          ∏ q : Fin Y, sgnMinus (R := Coeff n) K0 (φ q).val * (eps * t ^ ((φ q).val + 1)) := by
        refine (Finset.prod_bij (fun q _ => φ q) ?_ ?_ ?_ ?_).symm
        · intro q _
          simp only [F, comp, Finset.mem_filter, Finset.mem_univ, true_and, hφ_coord q,
            choiceOfY, decide_eq_true_eq]
          exact Or.inr ⟨hy_neg, by omega, by omega⟩
        · intro q1 _ q2 _ heq
          have hv := congrArg (fun j : Fin m => vPlus K0 j.val) heq
          rw [hφ_vp q1, hφ_vp q2] at hv
          have : 2 * K0 * (q1.val + 1) = 2 * K0 * (q2.val + 1) := by
            have : c.val < 2 * K0 := by omega
            have h1 : c.val ≤ 2 * K0 * (q1.val + 1) := by
              have := Nat.le_mul_of_pos_right (2 * K0) (show 0 < q1.val + 1 by omega); omega
            have h2 : c.val ≤ 2 * K0 * (q2.val + 1) := by
              have := Nat.le_mul_of_pos_right (2 * K0) (show 0 < q2.val + 1 by omega); omega
            omega
          exact Fin.ext (by nlinarith)
        · intro j hj
          simp only [F, comp, Finset.mem_filter, Finset.mem_univ, true_and, choiceOfY,
            decide_eq_true_eq] at hj
          rcases hj with ⟨hcj, hch⟩
          rw [hcj] at hch
          set s := (coord K0 hK0 (vPlus K0 j.val)).2
          have hs_bnd : y c ≤ s ∧ s < 0 := by
            rcases hch with ⟨h1, _⟩ | h2 <;> [omega; exact ⟨h2.2.1, h2.2.2⟩]
          let q : Fin Y := ⟨(-s - 1).toNat, by omega⟩
          refine ⟨q, Finset.mem_univ _, ?_⟩
          apply Fin.ext
          have h1 : (vPlus K0 (φ q).val : ℤ) = (vPlus K0 j.val : ℤ) := by
            rw [← rootVal_coord K0 hK0 (vPlus K0 j.val), hcj]
            have hrv_s : rootVal K0 c s = 2 * (K0 : ℤ) * (-s) - (c.val : ℤ) := by
              simp [rootVal, not_le_of_gt hs_bnd.2]
            have hs_q : -s = (q.val : ℤ) + 1 := by dsimp only [q]; omega
            have hsub : c.val ≤ 2 * K0 * (q.val + 1) :=
              le_trans (by omega) (Nat.le_mul_of_pos_right (2 * K0) (Nat.succ_pos q.val))
            rw [hrv_s, hs_q, hφ_vp q, Nat.cast_sub hsub]; push_cast; ring
          simp only [vPlus] at h1; omega
        · intro _ _; rfl
      rw [hbij, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      have hprod_eps : (∏ _q : Fin Y, eps) = eps ^ (y c).natAbs := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hnat_eq]
      have hprod_sgn : (∏ q : Fin Y, sgnMinus (R := Coeff n) K0 (φ q).val) =
          (-1 : Coeff n) ^ (sgnCount K0 (y c) c) := by
        have hsc : sgnCount K0 (y c) c = Y - 1 := by
          simp [sgnCount, le_of_lt hy_neg, hnat_eq]
        rw [hsc, ← prod_fin_first_pos Y]
        refine Finset.prod_congr rfl fun q _ => ?_
        simp only [sgnMinus]
        have hlen : (φ q).val + 1 = 2 * K0 * (q.val + 1) - c.val - K0 := by
          have := hφ_vp q; simp only [vPlus] at this; omega
        by_cases hq0 : q.val = 0
        · rw [hq0, zero_add, mul_one] at hlen
          rw [if_pos hq0, if_pos (by omega)]
        · have : 2 ≤ q.val + 1 := by omega
          have : 4 * K0 ≤ 2 * K0 * (q.val + 1) := by nlinarith
          rw [if_neg hq0, if_neg (by omega)]
      have hprod_t : (∏ q : Fin Y, t ^ ((φ q).val + 1)) =
          t ^ ((K0 : ℤ) * (y c) ^ 2 + (c.val : ℤ) * y c) := by
        rw [Finset.prod_pow_eq_pow_sum, ← zpow_natCast t]
        congr 1
        have hsum_nat : ∑ q : Fin Y, ((φ q).val + 1) =
            ∑ q : Fin Y, (2 * K0 * (q.val + 1) - c.val - K0) :=
          Finset.sum_congr rfl fun q _ => by
            have := hφ_vp q; simp only [vPlus] at this; omega
        rw [hsum_nat]
        have hsum_z : ((∑ q : Fin Y, (2 * K0 * (q.val + 1) - c.val - K0) : ℕ) : ℤ) =
            ∑ q : Fin Y, (2 * (K0 : ℤ) * ((q.val : ℤ) + 1) - (c.val : ℤ) - (K0 : ℤ)) := by
          push_cast
          refine Finset.sum_congr rfl fun q _ => ?_
          have h2K : 2 * K0 ≤ 2 * K0 * (q.val + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
          have h1 : c.val + K0 ≤ 2 * K0 * (q.val + 1) := by omega
          have h2' : c.val ≤ 2 * K0 * (q.val + 1) := by omega
          rw [Nat.cast_sub (by omega), Nat.cast_sub h2']
          push_cast; ring
        rw [hsum_z]
        have hsum_eq : ∑ q : Fin Y, (2 * (K0 : ℤ) * ((q.val : ℤ) + 1) - (c.val : ℤ) - (K0 : ℤ)) =
            (K0 : ℤ) * (2 * ∑ q : Fin Y, ((q.val : ℤ) + 1)) - (Y : ℤ) * ((c.val : ℤ) + (K0 : ℤ)) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]
          ring
        rw [hsum_eq, sum_fin_succ_int Y]
        have hy_val : y c = -(Y : ℤ) := by omega
        rw [hy_val]
        ring
      rw [hprod_eps, hprod_sgn, hprod_t]
      ring
    · rw [hy_zero]
      have hcard0 : F.filter (fun j => choiceOfY K0 m hK0 y j = true) = ∅ := by
        ext j
        simp only [F, comp, Finset.mem_filter, Finset.mem_univ, true_and, choiceOfY,
          decide_eq_true_eq, Finset.notMem_empty, iff_false]
        rintro ⟨hcj, hch⟩
        rw [hcj, hy_zero] at hch
        omega
      rw [hcard0, Finset.prod_empty]
      simp [sgnCount]
    · let Y : ℕ := (y c).toNat
      have hY_pos : 0 < Y := by dsimp only [Y]; omega
      have hY_eq : (Y : ℤ) = y c := by dsimp only [Y]; omega
      have hnat_eq : (y c).natAbs = Y := by omega
      have hrv_c : rootVal K0 c (y c) = 2 * (K0 : ℤ) * (Y : ℤ) + (c.val : ℤ) := by
        rw [rootVal, if_pos (le_of_lt hy_pos), hY_eq]
      have hrv_le := (hy.2.2 c).2
      have hrv_le_nat : 2 * K0 * Y + c.val ≤ K0 + m := by
        have hz : ((2 * K0 * Y + c.val : ℕ) : ℤ) = rootVal K0 c (y c) := by
          rw [hrv_c]; push_cast; ring
        omega
      let φ : Fin Y → Fin m := fun q => ⟨2 * K0 * (q.val + 1) + c.val - (K0 + 1), by
        have hq : q.val + 1 ≤ Y := q.isLt
        have h1 : 2 * K0 * (q.val + 1) ≤ 2 * K0 * Y := Nat.mul_le_mul_left _ hq
        have h2 : 2 * K0 ≤ 2 * K0 * (q.val + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        omega⟩
      have hφ_vp : ∀ q : Fin Y, vPlus K0 (φ q).val = 2 * K0 * (q.val + 1) + c.val := fun q => by
        have hq : 2 * K0 ≤ 2 * K0 * (q.val + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
        simp only [vPlus, φ]; omega
      have hφ_coord : ∀ q : Fin Y, coord K0 hK0 (vPlus K0 (φ q).val) = (c, (q.val : ℤ) + 1) := by
        intro q
        have h1 : (vPlus K0 (φ q).val : ℤ) = rootVal K0 c ((q.val : ℤ) + 1) := by
          rw [hφ_vp q, rootVal, if_pos (by omega)]; push_cast; ring
        have hcr := (coord_rootVal K0 hK0 c ((q.val : ℤ) + 1) (fun _ => by omega)).2
        rw [← h1, Int.toNat_natCast] at hcr
        exact hcr
      have hbij : ∏ j ∈ F.filter (fun j => choiceOfY K0 m hK0 y j = true),
            sgnMinus (R := Coeff n) K0 j.val * (eps * t ^ (j.val + 1)) =
          ∏ q : Fin Y, sgnMinus (R := Coeff n) K0 (φ q).val * (eps * t ^ ((φ q).val + 1)) := by
        refine (Finset.prod_bij (fun q _ => φ q) ?_ ?_ ?_ ?_).symm
        · intro q _
          simp only [F, comp, Finset.mem_filter, Finset.mem_univ, true_and, hφ_coord q,
            choiceOfY, decide_eq_true_eq]
          exact Or.inl ⟨hy_pos, by omega, by omega⟩
        · intro q1 _ q2 _ heq
          have hv := congrArg (fun j : Fin m => vPlus K0 j.val) heq
          rw [hφ_vp q1, hφ_vp q2] at hv
          have : 2 * K0 * (q1.val + 1) = 2 * K0 * (q2.val + 1) := by omega
          exact Fin.ext (by nlinarith)
        · intro j hj
          simp only [F, comp, Finset.mem_filter, Finset.mem_univ, true_and, choiceOfY,
            decide_eq_true_eq] at hj
          rcases hj with ⟨hcj, hch⟩
          rw [hcj] at hch
          set s := (coord K0 hK0 (vPlus K0 j.val)).2
          have hs_bnd : 0 < s ∧ s ≤ y c := by
            rcases hch with h1 | ⟨h2, _⟩ <;> [exact ⟨h1.2.1, h1.2.2⟩; omega]
          let q : Fin Y := ⟨(s - 1).toNat, by omega⟩
          refine ⟨q, Finset.mem_univ _, ?_⟩
          apply Fin.ext
          have h1 : (vPlus K0 (φ q).val : ℤ) = (vPlus K0 j.val : ℤ) := by
            rw [← rootVal_coord K0 hK0 (vPlus K0 j.val), hcj]
            have hrv_s : rootVal K0 c s = 2 * (K0 : ℤ) * s + (c.val : ℤ) := by
              simp [rootVal, le_of_lt hs_bnd.1]
            have hs_q : s = (q.val : ℤ) + 1 := by dsimp only [q]; omega
            rw [hrv_s, hs_q, hφ_vp q]; push_cast; ring
          simp only [vPlus] at h1; omega
        · intro _ _; rfl
      rw [hbij, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      have hprod_eps : (∏ _q : Fin Y, eps) = eps ^ (y c).natAbs := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hnat_eq]
      have hprod_sgn : (∏ q : Fin Y, sgnMinus (R := Coeff n) K0 (φ q).val) =
          (-1 : Coeff n) ^ (sgnCount K0 (y c) c) := by
        by_cases hc0 : c.val = 0
        · have hsc : sgnCount K0 (y c) c = Y - 1 := by
            simp [sgnCount, not_le_of_gt hy_pos, hc0, hnat_eq]
          rw [hsc, ← prod_fin_first_pos Y]
          refine Finset.prod_congr rfl fun q _ => ?_
          simp only [sgnMinus]
          have hlen : (φ q).val + 1 = 2 * K0 * (q.val + 1) - K0 := by
            have := hφ_vp q; simp only [vPlus, hc0, add_zero] at this; omega
          by_cases hq0 : q.val = 0
          · rw [hq0, zero_add, mul_one] at hlen
            rw [if_pos hq0, if_pos (by omega)]
          · have : 2 ≤ q.val + 1 := by omega
            have : 4 * K0 ≤ 2 * K0 * (q.val + 1) := by nlinarith
            rw [if_neg hq0, if_neg (by omega)]
        · have hsc : sgnCount K0 (y c) c = Y := by
            simp [sgnCount, not_le_of_gt hy_pos, hc0, hnat_eq]
          have hall : (∏ q : Fin Y, sgnMinus (R := Coeff n) K0 (φ q).val) =
              ∏ _q : Fin Y, (-1 : Coeff n) := by
            refine Finset.prod_congr rfl fun q _ => ?_
            simp only [sgnMinus]
            have hlen : (φ q).val + 1 = 2 * K0 * (q.val + 1) + c.val - K0 := by
              have := hφ_vp q; simp only [vPlus] at this; omega
            have : 2 * K0 ≤ 2 * K0 * (q.val + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
            rw [if_neg (by omega)]
          rw [hall, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hsc]
      have hprod_t : (∏ q : Fin Y, t ^ ((φ q).val + 1)) =
          t ^ ((K0 : ℤ) * (y c) ^ 2 + (c.val : ℤ) * y c) := by
        rw [Finset.prod_pow_eq_pow_sum, ← zpow_natCast t]
        congr 1
        have hsum_nat : ∑ q : Fin Y, ((φ q).val + 1) =
            ∑ q : Fin Y, (2 * K0 * (q.val + 1) + c.val - K0) :=
          Finset.sum_congr rfl fun q _ => by
            have := hφ_vp q; simp only [vPlus] at this; omega
        rw [hsum_nat]
        have hsum_z : ((∑ q : Fin Y, (2 * K0 * (q.val + 1) + c.val - K0) : ℕ) : ℤ) =
            ∑ q : Fin Y, (2 * (K0 : ℤ) * ((q.val : ℤ) + 1) + (c.val : ℤ) - (K0 : ℤ)) := by
          push_cast
          refine Finset.sum_congr rfl fun q _ => ?_
          have h1 : K0 ≤ 2 * K0 * (q.val + 1) :=
            le_trans (by omega) (Nat.le_mul_of_pos_right (2 * K0) (Nat.succ_pos _))
          rw [Nat.cast_sub (by omega)]
          push_cast; ring
        rw [hsum_z]
        have hsum_eq : ∑ q : Fin Y, (2 * (K0 : ℤ) * ((q.val : ℤ) + 1) + (c.val : ℤ) - (K0 : ℤ)) =
            (K0 : ℤ) * (2 * ∑ q : Fin Y, ((q.val : ℤ) + 1)) + (Y : ℤ) * ((c.val : ℤ) - (K0 : ℤ)) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
          ring
        rw [hsum_eq, sum_fin_succ_int Y, ← hY_eq]
        ring
      rw [hprod_eps, hprod_sgn, hprod_t]
      ring
  simp_rw [hcomp, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hpow_z : ∏ c : Fin (K0 + 1), t ^ ((K0 : ℤ) * y c ^ 2 + (c.val : ℤ) * y c) =
      t ^ ∑ c : Fin (K0 + 1), ((K0 : ℤ) * y c ^ 2 + (c.val : ℤ) * y c) := by
    clear hcomp
    induction (Finset.univ : Finset (Fin (K0 + 1))) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← zpow_add₀ ht]
  rw [hpow_z]

lemma neg_one_pow_eq_of_mod_two {R : Type*} [Ring R] {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : R) ^ a = (-1 : R) ^ b := by
  rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, pow_add, pow_add, pow_mul, pow_mul]
  simp [h]

lemma sum_mod_two_even {α : Type*} (s : Finset α) (f g : α → ℕ)
    (h : ∀ a ∈ s, (f a + g a) % 2 = 0) :
    ((∑ a ∈ s, f a) + ∑ a ∈ s, g a) % 2 = 0 := by
  classical
  rw [← Finset.sum_add_distrib]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    omega

lemma sum_fin_id_double (k : ℕ) : 2 * (∑ r : Fin k, r.val) = k * (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [mul_add, ih]
    cases k with
    | zero => simp
    | succ k' =>
      have : (k' + 1) * (k' + 1 - 1) + 2 * (k' + 1) = (k' + 1 + 1) * (k' + 1 + 1 - 1) := by
        simp; ring
      exact this

lemma zVal_parity (K0 r : ℕ) (hr : r + 1 < K0 + 1) (y : ℤ) (z : ℕ)
    (hz : (z : ℤ) + 1 = rootVal K0 ⟨r + 1, hr⟩ y) (hinner : y < 0 → r + 1 < K0) :
    (z + r) % 2 = 0 := by
  by_cases hy : 0 ≤ y
  · rw [rootVal, if_pos hy] at hz
    dsimp only at hz
    push_cast at hz
    let u : ℤ := (K0 : ℤ) * y
    have h1 : (z : ℤ) + (r : ℤ) = 2 * u + 2 * (r : ℤ) := by
      dsimp only [u]; linarith
    omega
  · have hlt := hinner (lt_of_not_ge hy)
    rw [rootVal, if_neg hy] at hz
    dsimp only at hz
    push_cast at hz
    let u : ℤ := (K0 : ℤ) * (-y)
    have h1 : (z : ℤ) + (r : ℤ) = 2 * u - 2 := by
      dsimp only [u]; linarith
    omega

lemma parity_cancel_w_z (n k : ℕ) (hn : 0 < n) (z : Fin k → Fin (n + k))
    (hz_par : ∀ r : Fin k, ((z r).val + r.val) % 2 = 0) :
    (k * n + k * (k - 1) / 2 + ∑ r : Fin k, (n + k - 1 - (z r).val)) % 2 = 0 := by
  have h2 := sum_fin_id_double k
  have hsum_r : ∑ r : Fin k, r.val = k * (k - 1) / 2 := by omega
  have hfz : ∀ r ∈ (Finset.univ : Finset (Fin k)),
      ((n + k - 1 - (z r).val) + (n + k - 1 - r.val)) % 2 = 0 := by
    intro r _
    have h1 := (z r).isLt
    have h2' := r.isLt
    have h3 := hz_par r
    omega
  have hsum_fz := sum_mod_two_even Finset.univ
    (fun r => n + k - 1 - (z r).val) (fun r => n + k - 1 - r.val) hfz
  have hsum_f : (∑ r : Fin k, (n + k - 1 - r.val)) + ∑ r : Fin k, r.val = k * (n + k - 1) := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ r : Fin k, (n + k - 1 - r.val) + r.val = n + k - 1 := fun r => by
      have := r.isLt; omega
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hsum_kn : k * n + k * (n + k - 1) = 2 * (k * n) + k * (k - 1) := by
    cases k with
    | zero => simp
    | succ k' =>
      have : n + (k' + 1) - 1 = n + k' := by omega
      rw [this, Nat.add_sub_cancel]
      ring
  omega

lemma adm_y_bound {K0 m B : ℕ} (hK0 : 0 < K0) (hKmB : K0 + m ≤ B)
    {y : Fin (K0 + 1) → ℤ} (hy : admissible K0 m y) (c : Fin (K0 + 1)) :
    -(B : ℤ) ≤ y c ∧ y c ≤ (B : ℤ) := by
  have hle := (hy.2.2 c).2
  by_cases hnn : 0 ≤ y c
  · rw [rootVal, if_pos hnn] at hle
    have hc_nn : (0 : ℤ) ≤ c.val := Int.natCast_nonneg _
    have hK : (1 : ℤ) ≤ K0 := by omega
    have h1 : 2 * y c ≤ 2 * (K0 : ℤ) * y c := by nlinarith
    omega
  · have hc_ne0 : c.val ≠ 0 := fun h => hnn (admissible_bnd hy c (Or.inl h))
    have hc_neK : c.val ≠ K0 := fun h => hnn (admissible_bnd hy c (Or.inr h))
    have hc_lt : c.val < K0 := by have := c.isLt; omega
    rw [rootVal, if_neg hnn] at hle
    have h1 : 2 * (K0 : ℤ) * (-y c) ≤ (K0 : ℤ) + (m : ℤ) + (c.val : ℤ) := by linarith
    have hK : (1 : ℤ) ≤ K0 := by omega
    have h3 : (c.val : ℤ) < (K0 : ℤ) := by exact_mod_cast hc_lt
    have hKmBZ : (K0 : ℤ) + (m : ℤ) ≤ (B : ℤ) := by exact_mod_cast hKmB
    by_contra hlt
    have hge : (B : ℤ) + 1 ≤ -y c := by omega
    have hBnn : (0 : ℤ) ≤ B := by omega
    have hmul1 : (B : ℤ) + 1 ≤ (K0 : ℤ) * (-y c) := by nlinarith
    have hmul2 : (K0 : ℤ) ≤ (K0 : ℤ) * (-y c) := by nlinarith
    linarith

lemma rootVal_core_pos {K0 : ℕ} (hK0 : 0 < K0) (c : Fin (K0 + 1)) (hc0 : c.val ≠ 0)
    (y : ℤ) (hc_in : y < 0 → c.val < K0) : 1 ≤ rootVal K0 c y := by
  by_cases hy : 0 ≤ y
  · rw [rootVal, if_pos hy]
    have h1 : 0 ≤ 2 * (K0 : ℤ) * y := mul_nonneg (by positivity) hy
    omega
  · have hc_lt := hc_in (lt_of_not_ge hy)
    rw [rootVal, if_neg hy]
    have h1 : 2 * (K0 : ℤ) ≤ 2 * (K0 : ℤ) * (-y) := by nlinarith
    omega

lemma det_zero_of_hit_zero {n K0 m : ℕ} (hK0 : 0 < K0)
    (eSum : Fin (n - m) ⊕ Fin m ≃ Fin n) (x : Fin n → Coeff n)
    (M : Fin n → Fin (n - m) → Coeff n) (y : Fin (K0 + 1) → ℤ)
    (hy : admissible K0 m y) (hy0 : y ⟨0, by omega⟩ ≠ 0) :
    ((Matrix.of fun (i : Fin n) (q : Fin (n - m) ⊕ Fin m) =>
      match q with
      | Sum.inl c => M i c
      | Sum.inr j => eta x i ((edgeTarget K0 m (choiceOfY K0 m hK0 y) j).val : ℤ)).submatrix
        id eSum.symm).det = 0 := by
  have hz_ne : ∀ c : Fin (K0 + 1), (zMiss K0 m y hy c).val ≠ 0 := by
    intro c
    by_cases hc0 : c.val = 0
    · have hceq : c = ⟨0, by omega⟩ := Fin.ext hc0
      rw [hceq]
      have h0 : 0 < y ⟨0, by omega⟩ := lt_of_le_of_ne hy.1 hy0.symm
      have hrv : rootVal K0 ⟨0, by omega⟩ (y ⟨0, by omega⟩) = 2 * (K0 : ℤ) * y ⟨0, by omega⟩ := by
        rw [rootVal, if_pos (le_of_lt h0)]; ring
      have hpos : 0 < rootVal K0 ⟨0, by omega⟩ (y ⟨0, by omega⟩) := by
        rw [hrv]; nlinarith
      dsimp only [zMiss]; omega
    · have hrv := rootVal_core_pos hK0 c hc0 (y c) fun hneg => by
        have hneK : c.val ≠ K0 := fun h => by have := admissible_bnd hy c (Or.inr h); omega
        have := c.isLt; omega
      dsimp only [zMiss]; omega
  obtain ⟨q, hq⟩ := (eTarget K0 m hK0 y hy).surjective ⟨0, by omega⟩
  rcases q with c | j0
  · exfalso
    have hv := congrArg Fin.val hq
    exact hz_ne c (by simpa [eTarget] using hv)
  · have hj0 : (edgeTarget K0 m (choiceOfY K0 m hK0 y) j0).val = 0 := by
      simpa [eTarget] using congrArg Fin.val hq
    rw [Matrix.det_apply]
    refine Finset.sum_eq_zero fun σ _ => ?_
    simp only [Units.smul_def, zsmul_eq_mul, mul_eq_zero]
    right
    refine Finset.prod_eq_zero (Finset.mem_univ (eSum (Sum.inr j0))) ?_
    simp [Matrix.submatrix_apply, eSum.symm_apply_apply, hj0, eta_zero]

lemma det_zero_of_hit_K0 {n K0 m : ℕ} (hK0 : 0 < K0) (hm1 : n - m = 1)
    (eSum : Fin (n - m) ⊕ Fin m ≃ Fin n) (x : Fin n → Coeff n)
    (M : Fin n → Fin (n - m) → Coeff n) (hM : ∀ i c, M i c = eta x i (K0 : ℤ))
    (y : Fin (K0 + 1) → ℤ) (hy : admissible K0 m y) (hyK : y ⟨K0, by omega⟩ ≠ 0) :
    ((Matrix.of fun (i : Fin n) (q : Fin (n - m) ⊕ Fin m) =>
      match q with
      | Sum.inl c => M i c
      | Sum.inr j => eta x i ((edgeTarget K0 m (choiceOfY K0 m hK0 y) j).val : ℤ)).submatrix
        id eSum.symm).det = 0 := by
  let vK : Fin (K0 + m + 1) := ⟨K0, by omega⟩
  have hz_ne : ∀ c : Fin (K0 + 1), zMiss K0 m y hy c ≠ vK := by
    intro c heq
    have hv := congrArg Fin.val heq
    have hce := congrArg (coord K0 hK0) hv
    dsimp only [zMiss, vK] at hce
    rw [(coord_rootVal K0 hK0 c (y c) (admissible_bnd hy c)).2] at hce
    have hcrK : coord K0 hK0 K0 = (⟨K0, by omega⟩, 0) := by
      have hdiv : K0 / (2 * K0) = 0 := Nat.div_eq_of_lt (by omega)
      have hmod : K0 % (2 * K0) = K0 := Nat.mod_eq_of_lt (by omega)
      simp only [coord, hdiv, hmod, le_refl, ↓reduceDIte]
      rfl
    rw [hcrK] at hce
    have hceq : c = ⟨K0, by omega⟩ := (Prod.mk.inj hce).1
    have hy0 : y c = 0 := (Prod.mk.inj hce).2
    rw [hceq] at hy0
    exact hyK hy0
  obtain ⟨q, hq⟩ := (eTarget K0 m hK0 y hy).surjective vK
  rcases q with c | j0
  · exact absurd hq (hz_ne c)
  · have hj0 : (edgeTarget K0 m (choiceOfY K0 m hK0 y) j0).val = K0 := by
      simpa [eTarget, vK] using congrArg Fin.val hq
    let c0 : Fin (n - m) := ⟨0, by omega⟩
    refine Matrix.det_zero_of_column_eq (i := eSum (Sum.inl c0)) (j := eSum (Sum.inr j0))
      (fun h => by cases (eSum.injective h)) ?_
    intro i
    simp only [Matrix.submatrix_apply, Matrix.of_apply, id_eq, eSum.symm_apply_apply,
      hM i c0, hj0]

lemma perm_of_vPos {n k : ℕ} (z : Fin k → Fin (n + k)) (hz : Function.Injective z)
    (hW_card : (Finset.univ \ Finset.univ.image z).card = n)
    (vPos : Fin n → Fin (n + k)) (hv_inj : Function.Injective vPos)
    (hv_mem : ∀ i : Fin n, vPos i ∈ Finset.univ \ Finset.univ.image z) :
    ∃ τ : Equiv.Perm (Fin n),
      ∀ i : Fin n, vPos i = (Finset.univ \ Finset.univ.image z).orderEmbOfFin hW_card (τ i) := by
  let Wset := Finset.univ \ Finset.univ.image z
  let w := Wset.orderEmbOfFin hW_card
  have him_w : Finset.univ.image w = Wset :=
    Finset.eq_of_subset_of_card_le
      (fun v hv => by
        rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
        exact Finset.orderEmbOfFin_mem _ hW_card i)
      (by rw [Finset.card_image_of_injective _ w.injective, Finset.card_fin, hW_card])
  have hex : ∀ i : Fin n, ∃ j : Fin n, w j = vPos i := fun i => by
    have hmem := hv_mem i
    change vPos i ∈ Wset at hmem
    rw [← him_w, Finset.mem_image] at hmem
    rcases hmem with ⟨j, _, hj⟩
    exact ⟨j, hj⟩
  let f : Fin n → Fin n := fun i => Classical.choose (hex i)
  have hf_spec : ∀ i : Fin n, w (f i) = vPos i := fun i => Classical.choose_spec (hex i)
  have hf_inj : Function.Injective f := fun i1 i2 heq => by
    have h1 : vPos i1 = vPos i2 := by rw [← hf_spec i1, ← hf_spec i2, heq]
    exact hv_inj h1
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩
  exact ⟨Equiv.ofBijective f hf_bij, fun i => (hf_spec i).symm⟩

lemma det_submatrix_perm_col {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (τ : Equiv.Perm (Fin n)) :
    (A.submatrix id τ).det = (Equiv.Perm.sign τ : R) * A.det := by
  rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute, Matrix.det_transpose]

lemma noodle_doodle_s0 {n : ℕ} (hn : 0 < n) (k : ℕ) (hk : 0 < k) :
    let t : Coeff n := variableAt none
    let x : Fin n → Coeff n := fun i => variableAt (some i)
    let B := n + 2 * k
    hallLittlewoodC t 0 x k =
      ∑ a : Fin k → Fin (2 * B + 1),
        let y : Fin k → ℤ := fun r => ((a r).val : ℤ) - (B : ℤ)
        if ∀ r : Fin k, 0 ≤ rootVal (k + 1) ⟨r.val + 1, by omega⟩ (y r) ∧
            rootVal (k + 1) ⟨r.val + 1, by omega⟩ (y r) ≤ (k : ℤ) + (n : ℤ) then
          (-1 : Coeff n) ^ ((Finset.univ.filter fun r : Fin k => y r < 0).card) *
          t ^ (∑ r : Fin k, (((k : ℤ) + 1) * (y r) ^ 2 + ((r.val : ℤ) + 1) * y r)) *
          (Matrix.of fun r c : Fin k =>
            elementary x ((n : ℤ) - rootVal (k + 1) ⟨r.val + 1, by omega⟩ (y r) + ((c.val : ℤ) + 1)) -
            elementary x ((n : ℤ) - rootVal (k + 1) ⟨r.val + 1, by omega⟩ (y r) - ((c.val : ℤ) + 1))).det
        else 0 := by
  intro t x B
  classical
  have ht := t_ne_zero (n := n)
  rw [hlC_zero_det hn k hk]
  let K0 : ℕ := k + 1
  have hK0 : 0 < K0 := by omega
  let m : ℕ := n - 1
  have hm1 : n - m = 1 := by omega
  let eSum : Fin (n - m) ⊕ Fin m ≃ Fin n :=
    finSumFinEquiv.trans (Fin.castOrderIso (by omega)).toEquiv
  let M : Fin n → Fin (n - m) → Coeff n := fun i _ => eta x i ((k : ℤ) + 1)
  let w : Fin m → Coeff n := fun j => (1 : Coeff n) * t ^ (j.val + 1)
  have hmat_eq : (Matrix.of fun i j : Fin n =>
      if j.val = 0 then eta x i ((k : ℤ) + 1)
      else eta x i ((k : ℤ) + 1 + j.val) + t ^ j.val * eta x i ((k : ℤ) + 1 - j.val)) =
      (Matrix.of fun (i : Fin n) (q : Fin (n - m) ⊕ Fin m) =>
        match q with
        | Sum.inl c => M i c
        | Sum.inr j => eta x i ((K0 : ℤ) + (j.val : ℤ) + 1) +
            w j * eta x i ((K0 : ℤ) - ((j.val : ℤ) + 1))).submatrix id eSum.symm := by
    ext i j
    obtain ⟨q, rfl⟩ := eSum.surjective j
    simp only [Matrix.submatrix_apply, Matrix.of_apply, id_eq, Equiv.symm_apply_apply]
    rcases q with c | r
    · have hc0 : (eSum (Sum.inl c)).val = 0 := by
        have h1 : (eSum (Sum.inl c)).val = c.val := rfl
        have := c.isLt
        omega
      simp only [hc0, ↓reduceIte, M]
    · have hr0 : (eSum (Sum.inr r)).val = 1 + r.val := by
        change (finSumFinEquiv (Sum.inr r)).val = 1 + r.val
        rw [finSumFinEquiv_apply_right, Fin.val_natAdd, hm1]
      simp only [hr0, Nat.add_eq_zero_iff, one_ne_zero, false_and, ↓reduceIte, K0, w, one_mul]
      push_cast
      have h1 : (k : ℤ) + 1 + (1 + (r.val : ℤ)) = (k : ℤ) + 1 + (r.val : ℤ) + 1 := by ring
      have h2 : (k : ℤ) + 1 - (1 + (r.val : ℤ)) = (k : ℤ) + 1 - ((r.val : ℤ) + 1) := by ring
      have h3 : 1 + r.val = r.val + 1 := by ring
      rw [h1, h2, h3]
  rw [hmat_eq, det_noodle_expand eSum x M w]
  let yFull : (Fin (K0 + 1) → Fin (2 * B + 1)) → (Fin (K0 + 1) → ℤ) :=
    fun a c => ((a c).val : ℤ) - (B : ℤ)
  let admSet : Finset (Fin (K0 + 1) → Fin (2 * B + 1)) :=
    Finset.univ.filter fun a => admissible K0 m (yFull a)
  have hsum_adm : ∑ choice ∈ (Finset.univ : Finset (Fin m → Bool)).filter
        (fun choice => Function.Injective (edgeTarget K0 m choice)),
      (∏ j : Fin m, if choice j then sgnMinus (R := Coeff n) K0 j.val * w j else 1) *
        ((Matrix.of fun (i : Fin n) (q : Fin (n - m) ⊕ Fin m) =>
          match q with
          | Sum.inl c => M i c
          | Sum.inr j => eta x i ((edgeTarget K0 m choice j).val : ℤ)).submatrix id eSum.symm).det =
      ∑ a ∈ admSet,
        (∏ j : Fin m, if choiceOfY K0 m hK0 (yFull a) j then
            sgnMinus (R := Coeff n) K0 j.val * w j else 1) *
          ((Matrix.of fun (i : Fin n) (q : Fin (n - m) ⊕ Fin m) =>
            match q with
            | Sum.inl c => M i c
            | Sum.inr j => eta x i ((edgeTarget K0 m (choiceOfY K0 m hK0 (yFull a)) j).val : ℤ)).submatrix
              id eSum.symm).det := by
    refine (Finset.sum_bij (fun a _ => choiceOfY K0 m hK0 (yFull a)) ?_ ?_ ?_ ?_).symm
    · intro a ha
      rw [Finset.mem_filter] at ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (choiceOfY_inj_and_miss K0 m hK0 (yFull a) ha.2).1⟩
    · intro a1 ha1 a2 ha2 heq
      rw [Finset.mem_filter] at ha1 ha2
      have hInj := (choiceOfY_inj_and_miss K0 m hK0 (yFull a1) ha1.2).1
      obtain ⟨y0, _, huniq⟩ := choiceInjEquiv_exists_unique K0 m hK0
        (choiceOfY K0 m hK0 (yFull a1)) hInj
      have h1 := huniq (yFull a1) ⟨ha1.2, rfl⟩
      have h2 := huniq (yFull a2) ⟨ha2.2, heq.symm⟩
      have hy_eq : yFull a1 = yFull a2 := h1.trans h2.symm
      ext c
      have hvc := congrFun hy_eq c
      dsimp only [yFull] at hvc
      omega
    · intro choice hc
      rw [Finset.mem_filter] at hc
      obtain ⟨y, ⟨hy_adm, hcy⟩, _⟩ := choiceInjEquiv_exists_unique K0 m hK0 choice hc.2
      have hbnd : ∀ c, -(B : ℤ) ≤ y c ∧ y c ≤ (B : ℤ) :=
        fun c => adm_y_bound hK0 (show K0 + m ≤ B by dsimp only [K0, m, B]; omega) hy_adm c
      let a : Fin (K0 + 1) → Fin (2 * B + 1) := fun c => ⟨(y c + (B : ℤ)).toNat, by
        have := (hbnd c).1; have := (hbnd c).2; omega⟩
      have hya : yFull a = y := by
        ext c
        dsimp only [yFull, a]
        have := (hbnd c).1
        omega
      refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hya]; exact hy_adm⟩, ?_⟩
      rw [hya, hcy]
    · intro _ _; rfl
  rw [hsum_adm]
  let zeroSet : Finset (Fin (K0 + 1) → Fin (2 * B + 1)) :=
    admSet.filter fun a => yFull a ⟨0, by omega⟩ = 0 ∧ yFull a ⟨K0, by omega⟩ = 0
  have hsum_zero : ∑ a ∈ admSet,
        (∏ j : Fin m, if choiceOfY K0 m hK0 (yFull a) j then
            sgnMinus (R := Coeff n) K0 j.val * w j else 1) *
          ((Matrix.of fun (i : Fin n) (q : Fin (n - m) ⊕ Fin m) =>
            match q with
            | Sum.inl c => M i c
            | Sum.inr j => eta x i ((edgeTarget K0 m (choiceOfY K0 m hK0 (yFull a)) j).val : ℤ)).submatrix
              id eSum.symm).det =
      ∑ a ∈ zeroSet,
        (∏ j : Fin m, if choiceOfY K0 m hK0 (yFull a) j then
            sgnMinus (R := Coeff n) K0 j.val * w j else 1) *
          ((Matrix.of fun (i : Fin n) (q : Fin (n - m) ⊕ Fin m) =>
            match q with
            | Sum.inl c => M i c
            | Sum.inr j => eta x i ((edgeTarget K0 m (choiceOfY K0 m hK0 (yFull a)) j).val : ℤ)).submatrix
              id eSum.symm).det := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro a ha hnot
    have hadm : admissible K0 m (yFull a) := by
      dsimp only [admSet] at ha
      exact (Finset.mem_filter.mp ha).2
    have hnot' : ¬ (yFull a ⟨0, by omega⟩ = 0 ∧ yFull a ⟨K0, by omega⟩ = 0) :=
      fun h => hnot (Finset.mem_filter.mpr ⟨ha, h⟩)
    by_cases hy0 : yFull a ⟨0, by omega⟩ = 0
    · have hyK : yFull a ⟨K0, by omega⟩ ≠ 0 := fun h => hnot' ⟨hy0, h⟩
      have hz := det_zero_of_hit_K0 hK0 hm1 eSum x M (fun _ _ => rfl) (yFull a) hadm hyK
      rw [hz, mul_zero]
    · have hz := det_zero_of_hit_zero hK0 eSum x M (yFull a) hadm hy0
      rw [hz, mul_zero]
  rw [hsum_zero]
  let lift : (Fin k → Fin (2 * B + 1)) → (Fin (K0 + 1) → Fin (2 * B + 1)) := fun aCore c =>
    if h0 : c.val = 0 then ⟨B, by omega⟩
    else if hK : c.val = K0 then ⟨B, by omega⟩
    else aCore ⟨c.val - 1, by have := c.isLt; dsimp only [K0] at this; omega⟩
  have hlift_val : ∀ aCore c, yFull (lift aCore) c =
      if h0 : c.val = 0 then 0
      else if hK : c.val = K0 then 0
      else ((aCore ⟨c.val - 1, by have := c.isLt; dsimp only [K0] at this; omega⟩).val : ℤ) - (B : ℤ) := by
    intro aCore c
    dsimp only [yFull, lift]
    split_ifs <;> simp
  let corePred : (Fin k → Fin (2 * B + 1)) → Prop := fun aCore =>
    ∀ r : Fin k, 0 ≤ rootVal K0 ⟨r.val + 1, by dsimp only [K0]; omega⟩
        (((aCore r).val : ℤ) - (B : ℤ)) ∧
      rootVal K0 ⟨r.val + 1, by dsimp only [K0]; omega⟩ (((aCore r).val : ℤ) - (B : ℤ)) ≤
        (k : ℤ) + (n : ℤ)
  have hl_bij : ∑ a ∈ zeroSet,
        (∏ j : Fin m, if choiceOfY K0 m hK0 (yFull a) j then
            sgnMinus (R := Coeff n) K0 j.val * w j else 1) *
          ((Matrix.of fun (i : Fin n) (q : Fin (n - m) ⊕ Fin m) =>
            match q with
            | Sum.inl c => M i c
            | Sum.inr j => eta x i ((edgeTarget K0 m (choiceOfY K0 m hK0 (yFull a)) j).val : ℤ)).submatrix
              id eSum.symm).det =
      ∑ aCore ∈ Finset.univ.filter corePred,
        (∏ j : Fin m, if choiceOfY K0 m hK0 (yFull (lift aCore)) j then
            sgnMinus (R := Coeff n) K0 j.val * w j else 1) *
          ((Matrix.of fun (i : Fin n) (q : Fin (n - m) ⊕ Fin m) =>
            match q with
            | Sum.inl c => M i c
            | Sum.inr j => eta x i ((edgeTarget K0 m (choiceOfY K0 m hK0 (yFull (lift aCore))) j).val : ℤ)).submatrix
              id eSum.symm).det := by
    refine (Finset.sum_bij (fun aCore _ => lift aCore) ?_ ?_ ?_ ?_).symm
    · intro aCore ha
      rw [Finset.mem_filter] at ha
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · refine ⟨?_, ?_, fun c => ?_⟩
        · rw [hlift_val]; simp
        · have hne : (⟨K0, by omega⟩ : Fin (K0 + 1)).val ≠ 0 := by dsimp; omega
          rw [hlift_val]; simp [hne]
        · by_cases h0 : c.val = 0
          · rw [hlift_val, dif_pos h0, rootVal, if_pos (le_refl 0)]
            dsimp only [K0, m]; omega
          · by_cases hK : c.val = K0
            · rw [hlift_val, dif_neg h0, dif_pos hK, rootVal, if_pos (le_refl 0)]
              dsimp only [K0, m]; omega
            · have hrc := ha.2 ⟨c.val - 1, by have := c.isLt; dsimp only [K0] at this; omega⟩
              rw [hlift_val, dif_neg h0, dif_neg hK]
              have hr1 : (⟨c.val - 1 + 1, by have := c.isLt; dsimp only [K0] at this ⊢; omega⟩ : Fin (K0 + 1)) = c :=
                Fin.ext (by dsimp; omega)
              dsimp only at hrc
              rw [hr1] at hrc
              have hKm : (K0 : ℤ) + (m : ℤ) = (k : ℤ) + (n : ℤ) := by dsimp only [K0, m]; omega
              exact ⟨hrc.1, le_trans hrc.2 (le_of_eq hKm.symm)⟩
      · constructor
        · rw [hlift_val]; simp
        · have hne : (⟨K0, by omega⟩ : Fin (K0 + 1)).val ≠ 0 := by dsimp; omega
          rw [hlift_val]; simp [hne]
    · intro a1 _ a2 _ heq
      ext r
      have h := congrFun heq ⟨r.val + 1, by dsimp only [K0]; omega⟩
      have h0 : (r.val + 1 : ℕ) ≠ 0 := by omega
      have hK : r.val + 1 ≠ K0 := by dsimp only [K0]; omega
      simp only [lift, dif_neg h0, dif_neg hK] at h
      exact congrArg Fin.val h
    · intro a ha
      simp only [zeroSet, admSet, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      rcases ha with ⟨hadm, ha0, haK⟩
      let aCore : Fin k → Fin (2 * B + 1) := fun r => a ⟨r.val + 1, by dsimp only [K0]; omega⟩
      have ha_eq : lift aCore = a := by
        ext c
        by_cases h0 : c.val = 0
        · have hc0 : c = ⟨0, by omega⟩ := Fin.ext h0
          rw [hc0]
          dsimp only [yFull] at ha0
          simp only [lift, ↓reduceDIte]
          omega
        · by_cases hK : c.val = K0
          · have hcK : c = ⟨K0, by omega⟩ := Fin.ext hK
            have hKne : K0 ≠ 0 := by omega
            rw [hcK]
            dsimp only [yFull] at haK
            simp only [lift, Fin.val_mk, dif_neg hKne, ↓reduceDIte]
            omega
          · have hceq : c = ⟨(c.val - 1) + 1, by have := c.isLt; omega⟩ := Fin.ext (by dsimp; omega)
            simp only [lift, dif_neg h0, dif_neg hK, aCore]
            exact congrArg (Fin.val ∘ a) hceq.symm
      refine ⟨aCore, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => ?_⟩, ha_eq⟩
      have hrv := hadm.2.2 ⟨r.val + 1, by dsimp only [K0]; omega⟩
      have hKm : (K0 : ℤ) + (m : ℤ) = (k : ℤ) + (n : ℤ) := by dsimp only [K0, m]; omega
      dsimp only [aCore, yFull] at hrv ⊢
      exact ⟨hrv.1, le_trans hrv.2 (by omega)⟩
    · intro _ _; rfl
  rw [hl_bij]
  have hterm_eq : ∀ aCore ∈ Finset.univ.filter corePred,
      ((Matrix.of fun i j : Fin n => eta x i ((n : ℤ) - j.val)).det)⁻¹ *
        (-1 : Coeff n) ^ (n * (n - 1) / 2) *
        ((∏ j : Fin m, if choiceOfY K0 m hK0 (yFull (lift aCore)) j then
            sgnMinus (R := Coeff n) K0 j.val * w j else 1) *
          ((Matrix.of fun (i : Fin n) (q : Fin (n - m) ⊕ Fin m) =>
            match q with
            | Sum.inl c => M i c
            | Sum.inr j => eta x i ((edgeTarget K0 m (choiceOfY K0 m hK0 (yFull (lift aCore))) j).val : ℤ)).submatrix
              id eSum.symm).det) =
      let y : Fin k → ℤ := fun r => ((aCore r).val : ℤ) - (B : ℤ)
      (-1 : Coeff n) ^ ((Finset.univ.filter fun r : Fin k => y r < 0).card) *
        t ^ (∑ r : Fin k, (((k : ℤ) + 1) * (y r) ^ 2 + ((r.val : ℤ) + 1) * y r)) *
        (Matrix.of fun r c : Fin k =>
          elementary x ((n : ℤ) - rootVal (k + 1) ⟨r.val + 1, by omega⟩ (y r) + ((c.val : ℤ) + 1)) -
          elementary x ((n : ℤ) - rootVal (k + 1) ⟨r.val + 1, by omega⟩ (y r) - ((c.val : ℤ) + 1))).det := by
    intro aCore ha
    rw [Finset.mem_filter] at ha
    let y : Fin k → ℤ := fun r => ((aCore r).val : ℤ) - (B : ℤ)
    let yf := yFull (lift aCore)
    have hyf_0 : yf ⟨0, by omega⟩ = 0 := by dsimp only [yf]; rw [hlift_val]; simp
    have hyf_K : yf ⟨K0, by omega⟩ = 0 := by
      have hne : (⟨K0, by omega⟩ : Fin (K0 + 1)).val ≠ 0 := by dsimp; omega
      dsimp only [yf]; rw [hlift_val]; simp [hne]
    have hyf_r : ∀ r : Fin k, yf ⟨r.val + 1, by dsimp only [K0]; omega⟩ = y r := fun r => by
      have h0 : (r.val + 1 : ℕ) ≠ 0 := by omega
      have hK : r.val + 1 ≠ K0 := by dsimp only [K0]; omega
      dsimp only [yf, y]; rw [hlift_val, dif_neg h0, dif_neg hK]
      have hr_eq : (⟨r.val + 1 - 1, by have := r.isLt; omega⟩ : Fin k) = r :=
        Fin.ext rfl
      simp only [hr_eq]
    have hyf_adm : admissible K0 m yf := by
      refine ⟨by rw [hyf_0], by rw [hyf_K], fun c => ?_⟩
      by_cases h0 : c.val = 0
      · have hc0 : c = ⟨0, by omega⟩ := Fin.ext h0
        rw [hc0, hyf_0, rootVal, if_pos (le_refl 0)]; dsimp only [K0, m]; omega
      · by_cases hK : c.val = K0
        · have hcK : c = ⟨K0, by omega⟩ := Fin.ext hK
          rw [hcK, hyf_K, rootVal, if_pos (le_refl 0)]; dsimp only [K0, m]; omega
        · let r : Fin k := ⟨c.val - 1, by have := c.isLt; dsimp only [K0] at this; omega⟩
          have hc_eq : c = ⟨r.val + 1, by dsimp only [K0]; omega⟩ := Fin.ext (by dsimp [r]; omega)
          rw [hc_eq, hyf_r r]
          have h1 := ha.2 r
          have hKm : (K0 : ℤ) + (m : ℤ) = (k : ℤ) + (n : ℤ) := by dsimp only [K0, m]; omega
          dsimp only [K0] at h1 ⊢
          exact ⟨h1.1, le_trans h1.2 (le_of_eq hKm.symm)⟩
    have hw_prod := edge_weight_prod_spec hK0 (1 : Coeff n) t ht yf hyf_adm
    have heps1 : (1 : Coeff n) ^ (∑ c : Fin (K0 + 1), (yf c).natAbs) = 1 := one_pow _
    have hsgn_sum : (∑ c : Fin (K0 + 1), sgnCount K0 (yf c) c) =
        ∑ r : Fin k, sgnCount K0 (y r) ⟨r.val + 1, by dsimp only [K0]; omega⟩ := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      have h0' : sgnCount K0 (yf 0) 0 = 0 := by
        have : (0 : Fin (K0 + 1)) = ⟨0, by omega⟩ := rfl
        rw [this, hyf_0]; simp [sgnCount]
      have hK' : sgnCount K0 (yf (Fin.last k).succ) (Fin.last k).succ = 0 := by
        have : (Fin.last k).succ = ⟨K0, by omega⟩ := Fin.ext (by simp [K0])
        rw [this, hyf_K]; simp [sgnCount]
      rw [h0', hK', zero_add, add_zero]
      refine Finset.sum_congr rfl fun r _ => ?_
      have h1 : r.castSucc.succ = ⟨r.val + 1, by omega⟩ := Fin.ext rfl
      rw [h1, hyf_r r]
    have ht_sum : (∑ c : Fin (K0 + 1), ((K0 : ℤ) * (yf c) ^ 2 + (c.val : ℤ) * yf c)) =
        ∑ r : Fin k, (((k : ℤ) + 1) * (y r) ^ 2 + ((r.val : ℤ) + 1) * y r) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      have h0' : (K0 : ℤ) * (yf 0) ^ 2 + ((0 : Fin (K0 + 1)).val : ℤ) * yf 0 = 0 := by
        have : (0 : Fin (K0 + 1)) = ⟨0, by omega⟩ := rfl
        rw [this, hyf_0]; simp
      have hK' : (K0 : ℤ) * (yf (Fin.last k).succ) ^ 2 +
          (((Fin.last k).succ : Fin (K0 + 1)).val : ℤ) * yf (Fin.last k).succ = 0 := by
        have : (Fin.last k).succ = ⟨K0, by omega⟩ := Fin.ext (by simp [K0])
        rw [this, hyf_K]; simp
      rw [h0', hK', zero_add, add_zero]
      refine Finset.sum_congr rfl fun r _ => ?_
      have h1 : r.castSucc.succ = ⟨r.val + 1, by omega⟩ := Fin.ext rfl
      rw [h1, hyf_r r]; rfl
    have hyabs_sum : (∑ c : Fin (K0 + 1), (yf c).natAbs) = ∑ r : Fin k, (y r).natAbs := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
      have h0' : (yf 0).natAbs = 0 := by
        have : (0 : Fin (K0 + 1)) = ⟨0, by omega⟩ := rfl
        rw [this, hyf_0]; simp
      have hK' : (yf (Fin.last k).succ).natAbs = 0 := by
        have : (Fin.last k).succ = ⟨K0, by omega⟩ := Fin.ext (by simp [K0])
        rw [this, hyf_K]; simp
      rw [h0', hK', zero_add, add_zero]
      refine Finset.sum_congr rfl fun r _ => ?_
      have h1 : r.castSucc.succ = ⟨r.val + 1, by omega⟩ := Fin.ext rfl
      rw [h1, hyf_r r]
    let z : Fin k → Fin (n + k) := fun r =>
      ⟨(rootVal K0 ⟨r.val + 1, by dsimp only [K0]; omega⟩ (y r)).toNat - 1, by
        have hpos := rootVal_core_pos hK0 ⟨r.val + 1, by dsimp only [K0]; omega⟩ (by simp) (y r)
          (fun _ => by have := r.isLt; dsimp only [K0]; omega)
        have hle : rootVal K0 ⟨r.val + 1, by dsimp only [K0]; omega⟩ (y r) ≤ (k : ℤ) + (n : ℤ) := (ha.2 r).2
        omega⟩
    have hz_val1 : ∀ r : Fin k, ((z r).val + 1 : ℤ) =
        rootVal K0 ⟨r.val + 1, by dsimp only [K0]; omega⟩ (y r) := fun r => by
      have hpos := rootVal_core_pos hK0 ⟨r.val + 1, by dsimp only [K0]; omega⟩ (by simp) (y r)
        (fun _ => by have := r.isLt; dsimp only [K0]; omega)
      dsimp only [z]; omega
    have hz_inj : Function.Injective z := fun r1 r2 heq => by
      have h1 : zMiss K0 m yf hyf_adm ⟨r1.val + 1, by dsimp only [K0]; omega⟩ =
          zMiss K0 m yf hyf_adm ⟨r2.val + 1, by dsimp only [K0]; omega⟩ := by
        apply Fin.ext
        have hpos1 := rootVal_core_pos hK0 ⟨r1.val + 1, by dsimp only [K0]; omega⟩ (by simp) (y r1)
          (fun _ => by have := r1.isLt; dsimp only [K0]; omega)
        have hpos2 := rootVal_core_pos hK0 ⟨r2.val + 1, by dsimp only [K0]; omega⟩ (by simp) (y r2)
          (fun _ => by have := r2.isLt; dsimp only [K0]; omega)
        have hv := congrArg Fin.val heq
        dsimp only [zMiss, z] at hv ⊢
        rw [hyf_r r1, hyf_r r2]
        omega
      have hinj := zMiss_inj K0 m hK0 yf hyf_adm h1
      exact Fin.ext (by have := congrArg Fin.val hinj; dsimp at this; omega)
    let Wset := Finset.univ \ Finset.univ.image z
    have hW_card : Wset.card = n := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Finset.card_image_of_injective _ hz_inj, Finset.card_fin, Fintype.card_fin]
      omega
    let wOrd := Wset.orderEmbOfFin hW_card
    let vPos : Fin n → Fin (n + k) := fun i =>
      if hi0 : i.val = 0 then ⟨k, by omega⟩
      else ⟨(edgeTarget K0 m (choiceOfY K0 m hK0 yf) ⟨i.val - 1, by have := i.isLt; dsimp only [m]; omega⟩).val - 1, by
        have hmiss := (choiceOfY_inj_and_miss K0 m hK0 yf hyf_adm).2 ⟨0, by omega⟩
          ⟨i.val - 1, by have := i.isLt; dsimp only [m]; omega⟩
        rw [hyf_0, rootVal, if_pos (le_refl 0)] at hmiss
        have hlt := (edgeTarget K0 m (choiceOfY K0 m hK0 yf)
          ⟨i.val - 1, by have := i.isLt; dsimp only [m]; omega⟩).isLt
        dsimp only [K0, m] at hlt
        omega⟩
    have hv_val1 : ∀ i : Fin n, (vPos i).val + 1 =
        if hi0 : i.val = 0 then K0
        else (edgeTarget K0 m (choiceOfY K0 m hK0 yf) ⟨i.val - 1, by have := i.isLt; dsimp only [m]; omega⟩).val := by
      intro i
      by_cases hi0 : i.val = 0
      · simp [vPos, hi0, K0]
      · have hmiss := (choiceOfY_inj_and_miss K0 m hK0 yf hyf_adm).2 ⟨0, by omega⟩
          ⟨i.val - 1, by have := i.isLt; dsimp only [m]; omega⟩
        rw [hyf_0, rootVal, if_pos (le_refl 0)] at hmiss
        simp only [mul_zero, zero_add] at hmiss
        have hne0 : (edgeTarget K0 m (choiceOfY K0 m hK0 yf) ⟨i.val - 1, by have := i.isLt; dsimp only [m]; omega⟩).val ≠ 0 :=
          fun h => hmiss (by simp [h])
        simp only [vPos, dif_neg hi0, Fin.val_mk]
        omega
    have hv_inj : Function.Injective vPos := fun i1 i2 heq => by
      have hv := congrArg (fun v : Fin (n + k) => v.val + 1) heq
      rw [hv_val1 i1, hv_val1 i2] at hv
      by_cases h1 : i1.val = 0 <;> by_cases h2 : i2.val = 0
      · exact Fin.ext (by omega)
      · rw [dif_pos h1, dif_neg h2] at hv
        exfalso
        have hmiss := (choiceOfY_inj_and_miss K0 m hK0 yf hyf_adm).2 ⟨K0, by omega⟩
          ⟨i2.val - 1, by have := i2.isLt; dsimp only [m]; omega⟩
        rw [hyf_K, rootVal, if_pos (le_refl 0)] at hmiss
        exact hmiss (by dsimp; omega)
      · rw [dif_neg h1, dif_pos h2] at hv
        exfalso
        have hmiss := (choiceOfY_inj_and_miss K0 m hK0 yf hyf_adm).2 ⟨K0, by omega⟩
          ⟨i1.val - 1, by have := i1.isLt; dsimp only [m]; omega⟩
        rw [hyf_K, rootVal, if_pos (le_refl 0)] at hmiss
        exact hmiss (by dsimp; omega)
      · rw [dif_neg h1, dif_neg h2] at hv
        have hinj := (choiceOfY_inj_and_miss K0 m hK0 yf hyf_adm).1 (Fin.ext hv)
        have hval := congrArg Fin.val hinj
        dsimp at hval
        exact Fin.ext (by omega)
    have hv_mem : ∀ i : Fin n, vPos i ∈ Wset := fun i => by
      simp only [Wset, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and, not_exists]
      intro r hr
      have hv : (z r).val + 1 = (vPos i).val + 1 := congrArg (fun v : Fin (n + k) => v.val + 1) hr
      rw [hv_val1 i] at hv
      split_ifs at hv with hi0
      · have hpos := rootVal_core_pos hK0 ⟨r.val + 1, by dsimp only [K0]; omega⟩ (by simp) (y r)
          (fun _ => by have := r.isLt; dsimp only [K0]; omega)
        have hce := congrArg (coord K0 hK0) (show (z r).val + 1 = K0 from hv)
        have hrv : (z r).val + 1 = (rootVal K0 ⟨r.val + 1, by dsimp only [K0]; omega⟩ (y r)).toNat := by
          have := hz_val1 r; omega
        rw [hrv, (coord_rootVal K0 hK0 ⟨r.val + 1, by dsimp only [K0]; omega⟩ (y r)
          (fun hb => by have := r.isLt; dsimp only [K0] at hb ⊢; omega)).2] at hce
        have hcrK : coord K0 hK0 K0 = (⟨K0, by omega⟩, 0) := by
          have hdiv : K0 / (2 * K0) = 0 := Nat.div_eq_of_lt (by omega)
          have hmod : K0 % (2 * K0) = K0 := Nat.mod_eq_of_lt (by omega)
          simp only [coord, hdiv, hmod, le_refl, ↓reduceDIte]; rfl
        rw [hcrK] at hce
        have h1 := congrArg Fin.val (Prod.mk.inj hce).1
        have := r.isLt; dsimp only [K0] at h1; omega
      · have hmiss := (choiceOfY_inj_and_miss K0 m hK0 yf hyf_adm).2 ⟨r.val + 1, by dsimp only [K0]; omega⟩
          ⟨i.val - 1, by have := i.isLt; dsimp only [m]; omega⟩
        rw [hyf_r r] at hmiss
        have := hz_val1 r
        exact hmiss (by omega)
    obtain ⟨τ, hτ⟩ := perm_of_vPos z hz_inj hW_card vPos hv_inj hv_mem
    have hmatch0 : (piND K0 m hK0 yf hyf_adm ⟨0, by omega⟩).val = 0 := by
      have : (⟨0, by omega⟩ : Fin (K0 + m + 1)) = eBase K0 m (Sum.inl ⟨0, by omega⟩) :=
        Fin.ext (by rw [eBase_inl])
      rw [this]
      simp only [piND, Equiv.trans_apply, Equiv.symm_apply_apply, eTarget, Equiv.ofBijective_apply,
        zMiss, hyf_0, rootVal, le_refl, ↓reduceIte, mul_zero, zero_add, Int.toNat_natCast]
    have hmatch_z : ∀ r : Fin k, ((z r).val + 1 : ℕ) =
        (piND K0 m hK0 yf hyf_adm ⟨r.val + 1, by omega⟩).val := fun r => by
      have : (⟨r.val + 1, by omega⟩ : Fin (K0 + m + 1)) =
          eBase K0 m (Sum.inl ⟨r.val + 1, by dsimp only [K0]; omega⟩) :=
        Fin.ext (by rw [eBase_inl])
      rw [this]
      simp only [piND, Equiv.trans_apply, Equiv.symm_apply_apply, eTarget, Equiv.ofBijective_apply,
        zMiss, hyf_r r]
      have := hz_val1 r
      have hpos := rootVal_core_pos hK0 ⟨r.val + 1, by dsimp only [K0]; omega⟩ (by simp) (y r)
        (fun _ => by have := r.isLt; dsimp only [K0]; omega)
      omega
    have hmatch_v : ∀ i : Fin n, ((vPos i).val + 1 : ℕ) =
        (piND K0 m hK0 yf hyf_adm ⟨k + 1 + i.val, by omega⟩).val := fun i => by
      rw [hv_val1 i]
      split_ifs with hi0
      · have h0' : k + 1 + i.val = K0 := by dsimp only [K0]; omega
        have : (⟨k + 1 + i.val, by omega⟩ : Fin (K0 + m + 1)) =
            eBase K0 m (Sum.inl ⟨K0, by omega⟩) := Fin.ext (by rw [eBase_inl]; omega)
        rw [this]
        simp only [piND, Equiv.trans_apply, Equiv.symm_apply_apply, eTarget, Equiv.ofBijective_apply,
          zMiss, hyf_K, rootVal, le_refl, ↓reduceIte, mul_zero, zero_add, Int.toNat_natCast]
      · let j : Fin m := ⟨i.val - 1, by have := i.isLt; dsimp only [m]; omega⟩
        have : (⟨k + 1 + i.val, by omega⟩ : Fin (K0 + m + 1)) = eBase K0 m (Sum.inr j) :=
          Fin.ext (by rw [eBase_inr]; dsimp only [K0, j]; omega)
        rw [this]
        simp only [piND, Equiv.trans_apply, Equiv.symm_apply_apply, eTarget, Equiv.ofBijective_apply]
        rfl
    have hsign_τ := sign_pi_sorted hK0 (show K0 + m = k + n by dsimp only [K0, m]; omega)
      yf hyf_adm z hz_inj hW_card vPos τ hτ hmatch0 hmatch_z hmatch_v
    have hG_eq : (Matrix.of fun (i : Fin n) (q : Fin (n - m) ⊕ Fin m) =>
        match q with
        | Sum.inl c => M i c
        | Sum.inr j => eta x i ((edgeTarget K0 m (choiceOfY K0 m hK0 yf) j).val : ℤ)).submatrix
          id eSum.symm =
        (Matrix.of fun i j : Fin n => eta x i ((wOrd j).val + 1)).submatrix id τ := by
      have hv_val1Z : ∀ j : Fin n, ((vPos j).val : ℤ) + 1 =
          if hj : j.val = 0 then (K0 : ℤ)
          else ((edgeTarget K0 m (choiceOfY K0 m hK0 yf) ⟨j.val - 1, by have := j.isLt; dsimp only [m]; omega⟩).val : ℤ) :=
        fun j => by
          have := hv_val1 j
          split_ifs at this ⊢ <;> exact_mod_cast this
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.of_apply, id_eq]
      rw [← hτ j, hv_val1Z j]
      rcases hq_case : eSum.symm j with c | r
      · have hj0 : j.val = 0 := by
          have : j = eSum (Sum.inl c) := (eSum.symm_apply_eq.mp hq_case)
          rw [this]
          have h1 : (eSum (Sum.inl c)).val = c.val := rfl
          have := c.isLt
          omega
        simp only [hj0, ↓reduceIte, M, K0]; rfl
      · have h1 : (eSum (Sum.inr r)).val = 1 + r.val := by
          change (finSumFinEquiv (Sum.inr r)).val = 1 + r.val
          rw [finSumFinEquiv_apply_right, Fin.val_natAdd, hm1]
        have hj_pos : j.val ≠ 0 := by
          have : j = eSum (Sum.inr r) := (eSum.symm_apply_eq.mp hq_case)
          rw [this, h1]; omega
        have hr_eq : r = ⟨j.val - 1, by have := j.isLt; dsimp only [m]; omega⟩ := by
          apply Fin.ext
          change r.val = j.val - 1
          have hjeq : j = eSum (Sum.inr r) := (eSum.symm_apply_eq.mp hq_case)
          have hjval : j.val = 1 + r.val := by rw [hjeq, h1]
          omega
        simp only [dif_neg hj_pos, ← hr_eq]
    have hdet_G : ((Matrix.of fun (i : Fin n) (q : Fin (n - m) ⊕ Fin m) =>
        match q with
        | Sum.inl c => M i c
        | Sum.inr j => eta x i ((edgeTarget K0 m (choiceOfY K0 m hK0 yf) j).val : ℤ)).submatrix
          id eSum.symm).det =
        (Equiv.Perm.sign τ : Coeff n) * (Matrix.of fun i j : Fin n => eta x i ((wOrd j).val + 1)).det := by
      rw [hG_eq, det_submatrix_perm_col]
    have horth := orth_comp_minor hn z hz_inj
    dsimp only at horth
    have hW_sub : (Matrix.of fun i j : Fin n => eta x i ((wOrd j).val + 1)).det =
        (-1 : Coeff n) ^ (n * (n - 1) / 2 + invCount fun r => (z r).val) *
        (Matrix.of fun i j : Fin n => eta x i ((n : ℤ) - j.val)).det *
        (Matrix.of fun r c : Fin k =>
          elementary x ((n : ℤ) - ((z r).val + 1) + (c.val + 1)) -
            elementary x ((n : ℤ) - ((z r).val + 1) - (c.val + 1))).det := by
      have hD_ne := weylC_det_ne_zero hn
      have hsq : (-1 : Coeff n) ^ (n * (n - 1) / 2 + invCount fun r => (z r).val) *
          (-1 : Coeff n) ^ (n * (n - 1) / 2 + invCount fun r => (z r).val) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have horth' := horth
      rw [eq_div_iff hD_ne] at horth'
      calc (Matrix.of fun i j : Fin n => eta x i ((wOrd j).val + 1)).det
        _ = ((-1 : Coeff n) ^ (n * (n - 1) / 2 + invCount fun r => (z r).val) *
              (-1 : Coeff n) ^ (n * (n - 1) / 2 + invCount fun r => (z r).val)) *
              (Matrix.of fun i j : Fin n => eta x i ((wOrd j).val + 1)).det := by
            rw [hsq, one_mul]
        _ = (-1 : Coeff n) ^ (n * (n - 1) / 2 + invCount fun r => (z r).val) *
              ((-1 : Coeff n) ^ (n * (n - 1) / 2 + invCount fun r => (z r).val) *
                (Matrix.of fun i j : Fin n => eta x i ((wOrd j).val + 1)).det) := by ring
        _ = _ := by rw [← horth']; ring
    have hz_par : ∀ r : Fin k, ((z r).val + r.val) % 2 = 0 := fun r =>
      zVal_parity K0 r.val (by dsimp only [K0]; omega) (y r) (z r).val (hz_val1 r)
        (fun _ => by have := r.isLt; dsimp only [K0]; omega)
    have hpar_wz := parity_cancel_w_z n k hn z hz_par
    have hpar_y : ((∑ r : Fin k, sgnCount K0 (y r) ⟨r.val + 1, by dsimp only [K0]; omega⟩) +
        ∑ r : Fin k, (y r).natAbs) % 2 =
        (Finset.univ.filter fun r : Fin k => y r < 0).card % 2 := by
      have hcard_sum : (Finset.univ.filter fun r : Fin k => y r < 0).card =
          ∑ r : Fin k, if y r < 0 then 1 else 0 := by
        rw [Finset.card_filter]
      have hterm : ∀ r ∈ (Finset.univ : Finset (Fin k)),
          ((sgnCount K0 (y r) ⟨r.val + 1, by dsimp only [K0]; omega⟩ + (y r).natAbs) +
            (if y r < 0 then 1 else 0)) % 2 = 0 := by
        intro r _
        simp only [sgnCount]
        have hne : (⟨r.val + 1, by dsimp only [K0]; omega⟩ : Fin (K0 + 1)).val ≠ 0 := by simp
        by_cases hneg : y r < 0
        · have hle : y r ≤ 0 := le_of_lt hneg
          have hpos : 1 ≤ (y r).natAbs := by omega
          simp only [hle, hneg, ↓reduceIte]
          omega
        · by_cases hy0 : y r = 0
          · simp [hy0]
          · have hgt : ¬ y r ≤ 0 := by omega
            simp only [hgt, hneg, hne, ↓reduceIte]
            omega
      have heven := sum_mod_two_even Finset.univ
        (fun r => sgnCount K0 (y r) ⟨r.val + 1, by dsimp only [K0]; omega⟩ + (y r).natAbs)
        (fun r => if y r < 0 then 1 else 0) hterm
      simp only [Finset.sum_add_distrib] at heven
      rw [← hcard_sum] at heven
      omega
    have hsign_τ_cast : (Equiv.Perm.sign τ : Coeff n) =
        (-1 : Coeff n) ^ ((∑ c : Fin (K0 + 1), (yf c).natAbs) + k * n + k * (k - 1) / 2 +
          invCount (fun r => (z r).val) + ∑ r : Fin k, (n + k - 1 - (z r).val)) := by
      have := congrArg (Int.cast (R := Coeff n)) hsign_τ
      simpa using this
    have hD_ne := weylC_det_ne_zero hn
    rw [hw_prod, heps1, one_mul, hsgn_sum, ht_sum, hdet_G, hW_sub, hsign_τ_cast, hyabs_sum]
    have hpow_total : (-1 : Coeff n) ^ (n * (n - 1) / 2) *
        (-1 : Coeff n) ^ (∑ r : Fin k, sgnCount K0 (y r) ⟨r.val + 1, by dsimp only [K0]; omega⟩) *
        (-1 : Coeff n) ^ ((∑ r : Fin k, (y r).natAbs) + k * n + k * (k - 1) / 2 +
          invCount (fun r => (z r).val) + ∑ r : Fin k, (n + k - 1 - (z r).val)) *
        (-1 : Coeff n) ^ (n * (n - 1) / 2 + invCount fun r => (z r).val) =
        (-1 : Coeff n) ^ ((Finset.univ.filter fun r : Fin k => y r < 0).card) := by
      simp only [← pow_add]
      apply neg_one_pow_eq_of_mod_two
      omega
    have hdet_mat_eq : (Matrix.of fun r c : Fin k =>
        elementary x ((n : ℤ) - ((z r).val + 1) + (c.val + 1)) -
          elementary x ((n : ℤ) - ((z r).val + 1) - (c.val + 1))).det =
        (Matrix.of fun r c : Fin k =>
          elementary x ((n : ℤ) - rootVal (k + 1) ⟨r.val + 1, by omega⟩ (y r) + ((c.val : ℤ) + 1)) -
            elementary x ((n : ℤ) - rootVal (k + 1) ⟨r.val + 1, by omega⟩ (y r) - ((c.val : ℤ) + 1))).det := by
      congr 1; ext r c; simp only [Matrix.of_apply, hz_val1 r]; rfl
    rw [hdet_mat_eq]
    calc ((Matrix.of fun i j : Fin n => eta x i ((n : ℤ) - j.val)).det)⁻¹ *
          (-1 : Coeff n) ^ (n * (n - 1) / 2) *
          ((-1 : Coeff n) ^ (∑ r : Fin k, sgnCount K0 (y r) ⟨r.val + 1, by dsimp only [K0]; omega⟩) *
            t ^ (∑ r : Fin k, (((k : ℤ) + 1) * (y r) ^ 2 + ((r.val : ℤ) + 1) * y r)) *
            ((-1 : Coeff n) ^ ((∑ r : Fin k, (y r).natAbs) + k * n + k * (k - 1) / 2 +
                invCount (fun r => (z r).val) + ∑ r : Fin k, (n + k - 1 - (z r).val)) *
              ((-1 : Coeff n) ^ (n * (n - 1) / 2 + invCount fun r => (z r).val) *
                (Matrix.of fun i j : Fin n => eta x i ((n : ℤ) - j.val)).det *
                (Matrix.of fun r c : Fin k =>
                  elementary x ((n : ℤ) - rootVal (k + 1) ⟨r.val + 1, by omega⟩ (y r) + ((c.val : ℤ) + 1)) -
                  elementary x ((n : ℤ) - rootVal (k + 1) ⟨r.val + 1, by omega⟩ (y r) - ((c.val : ℤ) + 1))).det)))
      _ = (((Matrix.of fun i j : Fin n => eta x i ((n : ℤ) - j.val)).det)⁻¹ *
            (Matrix.of fun i j : Fin n => eta x i ((n : ℤ) - j.val)).det) *
            ((-1 : Coeff n) ^ (n * (n - 1) / 2) *
              (-1 : Coeff n) ^ (∑ r : Fin k, sgnCount K0 (y r) ⟨r.val + 1, by dsimp only [K0]; omega⟩) *
              (-1 : Coeff n) ^ ((∑ r : Fin k, (y r).natAbs) + k * n + k * (k - 1) / 2 +
                invCount (fun r => (z r).val) + ∑ r : Fin k, (n + k - 1 - (z r).val)) *
              (-1 : Coeff n) ^ (n * (n - 1) / 2 + invCount fun r => (z r).val)) *
            t ^ (∑ r : Fin k, (((k : ℤ) + 1) * (y r) ^ 2 + ((r.val : ℤ) + 1) * y r)) *
            (Matrix.of fun r c : Fin k =>
              elementary x ((n : ℤ) - rootVal (k + 1) ⟨r.val + 1, by omega⟩ (y r) + ((c.val : ℤ) + 1)) -
              elementary x ((n : ℤ) - rootVal (k + 1) ⟨r.val + 1, by omega⟩ (y r) - ((c.val : ℤ) + 1))).det := by ring
      _ = _ := by rw [inv_mul_cancel₀ hD_ne, one_mul, hpow_total]
  rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl hterm_eq]
  rw [Finset.sum_filter]

lemma noodle_doodle_st {n : ℕ} (hn : 0 < n) (k : ℕ) (hk : 0 < k) :
    let t : Coeff n := variableAt none
    let x : Fin n → Coeff n := fun i => variableAt (some i)
    let B := n + 2 * k
    hallLittlewoodC t t x k =
      ∑ a : Fin k → Fin (2 * B + 1),
        let y : Fin k → ℤ := fun r => ((a r).val : ℤ) - (B : ℤ)
        if 0 ≤ y ⟨k - 1, by omega⟩ ∧
            ∀ r : Fin k, 0 ≤ rootVal k ⟨r.val + 1, by omega⟩ (y r) ∧
              rootVal k ⟨r.val + 1, by omega⟩ (y r) ≤ (k : ℤ) + (n : ℤ) then
          (-1 : Coeff n) ^ ((Finset.univ.filter fun r : Fin k => y r < 0).card +
              ∑ r : Fin k, (y r).natAbs) *
          t ^ (∑ r : Fin k, ((k : ℤ) * (y r) ^ 2 + ((r.val : ℤ) + 1) * y r)) *
          (Matrix.of fun r c : Fin k =>
            elementary x ((n : ℤ) - rootVal k ⟨r.val + 1, by omega⟩ (y r) + ((c.val : ℤ) + 1)) -
            elementary x ((n : ℤ) - rootVal k ⟨r.val + 1, by omega⟩ (y r) - ((c.val : ℤ) + 1))).det
        else 0 := by
  intro t x B
  classical
  have ht := t_ne_zero (n := n)
  rw [hlC_t_det hn k hk]
  let K0 : ℕ := k
  have hK0 : 0 < K0 := hk
  let m : ℕ := n
  have hm0 : n - m = 0 := Nat.sub_self n
  let eSum : Fin (n - m) ⊕ Fin m ≃ Fin n :=
    finSumFinEquiv.trans (Fin.castOrderIso (by omega)).toEquiv
  let M : Fin n → Fin (n - m) → Coeff n := fun _ c => absurd c.isLt (by omega)
  let w : Fin m → Coeff n := fun j => (-1 : Coeff n) * t ^ (j.val + 1)
  have hmat_eq : (Matrix.of fun i j : Fin n =>
      eta x i ((k : ℤ) + (j.val : ℤ) + 1) - t ^ (j.val + 1) * eta x i ((k : ℤ) - ((j.val : ℤ) + 1))) =
      (Matrix.of fun (i : Fin n) (q : Fin (n - m) ⊕ Fin m) =>
        match q with
        | Sum.inl c => M i c
        | Sum.inr j => eta x i ((K0 : ℤ) + (j.val : ℤ) + 1) +
            w j * eta x i ((K0 : ℤ) - ((j.val : ℤ) + 1))).submatrix id eSum.symm := by
    ext i j
    obtain ⟨q, rfl⟩ := eSum.surjective j
    simp only [Matrix.submatrix_apply, Matrix.of_apply, id_eq, Equiv.symm_apply_apply]
    rcases q with c | r
    · exact absurd c.isLt (by omega)
    · have hr_val : (eSum (Sum.inr r)).val = r.val := by
        change (finSumFinEquiv (Sum.inr r)).val = r.val
        rw [finSumFinEquiv_apply_right, Fin.val_natAdd, hm0, zero_add]
      simp only [hr_val, K0, w]; ring
  rw [hmat_eq, det_noodle_expand eSum x M w]
  let yFull : (Fin (K0 + 1) → Fin (2 * B + 1)) → (Fin (K0 + 1) → ℤ) :=
    fun a c => ((a c).val : ℤ) - (B : ℤ)
  let admSet : Finset (Fin (K0 + 1) → Fin (2 * B + 1)) :=
    Finset.univ.filter fun a => admissible K0 m (yFull a)
  have hsum_adm : ∑ choice ∈ (Finset.univ : Finset (Fin m → Bool)).filter
        (fun choice => Function.Injective (edgeTarget K0 m choice)),
      (∏ j : Fin m, if choice j then sgnMinus (R := Coeff n) K0 j.val * w j else 1) *
        ((Matrix.of fun (i : Fin n) (q : Fin (n - m) ⊕ Fin m) =>
          match q with
          | Sum.inl c => M i c
          | Sum.inr j => eta x i ((edgeTarget K0 m choice j).val : ℤ)).submatrix id eSum.symm).det =
      ∑ a ∈ admSet,
        (∏ j : Fin m, if choiceOfY K0 m hK0 (yFull a) j then
            sgnMinus (R := Coeff n) K0 j.val * w j else 1) *
          ((Matrix.of fun (i : Fin n) (q : Fin (n - m) ⊕ Fin m) =>
            match q with
            | Sum.inl c => M i c
            | Sum.inr j => eta x i ((edgeTarget K0 m (choiceOfY K0 m hK0 (yFull a)) j).val : ℤ)).submatrix
              id eSum.symm).det := by
    refine (Finset.sum_bij (fun a _ => choiceOfY K0 m hK0 (yFull a)) ?_ ?_ ?_ ?_).symm
    · intro a ha
      rw [Finset.mem_filter] at ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (choiceOfY_inj_and_miss K0 m hK0 (yFull a) ha.2).1⟩
    · intro a1 ha1 a2 ha2 heq
      rw [Finset.mem_filter] at ha1 ha2
      have hInj := (choiceOfY_inj_and_miss K0 m hK0 (yFull a1) ha1.2).1
      obtain ⟨y0, _, huniq⟩ := choiceInjEquiv_exists_unique K0 m hK0
        (choiceOfY K0 m hK0 (yFull a1)) hInj
      have h1 := huniq (yFull a1) ⟨ha1.2, rfl⟩
      have h2 := huniq (yFull a2) ⟨ha2.2, heq.symm⟩
      have hy_eq : yFull a1 = yFull a2 := h1.trans h2.symm
      ext c
      have hvc := congrFun hy_eq c
      dsimp only [yFull] at hvc
      omega
    · intro choice hc
      rw [Finset.mem_filter] at hc
      obtain ⟨y, ⟨hy_adm, hcy⟩, _⟩ := choiceInjEquiv_exists_unique K0 m hK0 choice hc.2
      have hbnd : ∀ c, -(B : ℤ) ≤ y c ∧ y c ≤ (B : ℤ) :=
        fun c => adm_y_bound hK0 (show K0 + m ≤ B by dsimp only [K0, m, B]; omega) hy_adm c
      let a : Fin (K0 + 1) → Fin (2 * B + 1) := fun c => ⟨(y c + (B : ℤ)).toNat, by
        have := (hbnd c).1; have := (hbnd c).2; omega⟩
      have hya : yFull a = y := by
        ext c
        dsimp only [yFull, a]
        have := (hbnd c).1
        omega
      refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hya]; exact hy_adm⟩, ?_⟩
      rw [hya, hcy]
    · intro _ _; rfl
  rw [hsum_adm]
  let zeroSet : Finset (Fin (K0 + 1) → Fin (2 * B + 1)) :=
    admSet.filter fun a => yFull a ⟨0, by omega⟩ = 0
  have hsum_zero : ∑ a ∈ admSet,
        (∏ j : Fin m, if choiceOfY K0 m hK0 (yFull a) j then
            sgnMinus (R := Coeff n) K0 j.val * w j else 1) *
          ((Matrix.of fun (i : Fin n) (q : Fin (n - m) ⊕ Fin m) =>
            match q with
            | Sum.inl c => M i c
            | Sum.inr j => eta x i ((edgeTarget K0 m (choiceOfY K0 m hK0 (yFull a)) j).val : ℤ)).submatrix
              id eSum.symm).det =
      ∑ a ∈ zeroSet,
        (∏ j : Fin m, if choiceOfY K0 m hK0 (yFull a) j then
            sgnMinus (R := Coeff n) K0 j.val * w j else 1) *
          ((Matrix.of fun (i : Fin n) (q : Fin (n - m) ⊕ Fin m) =>
            match q with
            | Sum.inl c => M i c
            | Sum.inr j => eta x i ((edgeTarget K0 m (choiceOfY K0 m hK0 (yFull a)) j).val : ℤ)).submatrix
              id eSum.symm).det := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro a ha hnot
    have hadm : admissible K0 m (yFull a) := by
      dsimp only [admSet] at ha
      exact (Finset.mem_filter.mp ha).2
    have hy0 : yFull a ⟨0, by omega⟩ ≠ 0 :=
      fun h => hnot (Finset.mem_filter.mpr ⟨ha, h⟩)
    have hz := det_zero_of_hit_zero hK0 eSum x M (yFull a) hadm hy0
    rw [hz, mul_zero]
  rw [hsum_zero]
  let lift : (Fin k → Fin (2 * B + 1)) → (Fin (K0 + 1) → Fin (2 * B + 1)) := fun aCore c =>
    if h0 : c.val = 0 then ⟨B, by omega⟩
    else aCore ⟨c.val - 1, by have := c.isLt; dsimp only [K0] at this; omega⟩
  have hlift_val : ∀ aCore c, yFull (lift aCore) c =
      if h0 : c.val = 0 then 0
      else ((aCore ⟨c.val - 1, by have := c.isLt; dsimp only [K0] at this; omega⟩).val : ℤ) - (B : ℤ) := by
    intro aCore c
    dsimp only [yFull, lift]
    split_ifs <;> simp
  let corePred : (Fin k → Fin (2 * B + 1)) → Prop := fun aCore =>
    0 ≤ (((aCore ⟨k - 1, by omega⟩).val : ℤ) - (B : ℤ)) ∧
    ∀ r : Fin k, 0 ≤ rootVal K0 ⟨r.val + 1, by dsimp only [K0]; omega⟩
        (((aCore r).val : ℤ) - (B : ℤ)) ∧
      rootVal K0 ⟨r.val + 1, by dsimp only [K0]; omega⟩ (((aCore r).val : ℤ) - (B : ℤ)) ≤
        (k : ℤ) + (n : ℤ)
  have hl_bij : ∑ a ∈ zeroSet,
        (∏ j : Fin m, if choiceOfY K0 m hK0 (yFull a) j then
            sgnMinus (R := Coeff n) K0 j.val * w j else 1) *
          ((Matrix.of fun (i : Fin n) (q : Fin (n - m) ⊕ Fin m) =>
            match q with
            | Sum.inl c => M i c
            | Sum.inr j => eta x i ((edgeTarget K0 m (choiceOfY K0 m hK0 (yFull a)) j).val : ℤ)).submatrix
              id eSum.symm).det =
      ∑ aCore ∈ Finset.univ.filter corePred,
        (∏ j : Fin m, if choiceOfY K0 m hK0 (yFull (lift aCore)) j then
            sgnMinus (R := Coeff n) K0 j.val * w j else 1) *
          ((Matrix.of fun (i : Fin n) (q : Fin (n - m) ⊕ Fin m) =>
            match q with
            | Sum.inl c => M i c
            | Sum.inr j => eta x i ((edgeTarget K0 m (choiceOfY K0 m hK0 (yFull (lift aCore))) j).val : ℤ)).submatrix
              id eSum.symm).det := by
    refine (Finset.sum_bij (fun aCore _ => lift aCore) ?_ ?_ ?_ ?_).symm
    · intro aCore ha
      rw [Finset.mem_filter] at ha
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · refine ⟨?_, ?_, fun c => ?_⟩
        · rw [hlift_val]; simp
        · have hne : (⟨K0, by omega⟩ : Fin (K0 + 1)).val ≠ 0 := by dsimp [K0]; omega
          rw [hlift_val, dif_neg hne]
          have h1 := ha.2.1
          have hkeq : (⟨K0 - 1, by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ := rfl
          dsimp only [K0] at h1 ⊢
          exact h1
        · by_cases h0 : c.val = 0
          · rw [hlift_val, dif_pos h0, rootVal, if_pos (le_refl 0)]
            dsimp only [K0, m]; omega
          · have hrc := ha.2.2 ⟨c.val - 1, by have := c.isLt; dsimp only [K0] at this; omega⟩
            have hr1 : (⟨c.val - 1 + 1, by have := c.isLt; dsimp only [K0] at this ⊢; omega⟩ : Fin (K0 + 1)) = c :=
              Fin.ext (by dsimp; omega)
            rw [hlift_val, dif_neg h0]
            dsimp only at hrc
            rw [hr1] at hrc
            have hKm : (K0 : ℤ) + (m : ℤ) = (k : ℤ) + (n : ℤ) := by dsimp only [K0, m]
            exact ⟨hrc.1, le_trans hrc.2 (le_of_eq hKm.symm)⟩
      · rw [hlift_val]; simp
    · intro a1 _ a2 _ heq
      ext r
      have h := congrFun heq ⟨r.val + 1, by dsimp only [K0]; omega⟩
      have h0 : (r.val + 1 : ℕ) ≠ 0 := by omega
      simp only [lift, dif_neg h0] at h
      exact congrArg Fin.val h
    · intro a ha
      simp only [zeroSet, admSet, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      rcases ha with ⟨hadm, ha0⟩
      let aCore : Fin k → Fin (2 * B + 1) := fun r => a ⟨r.val + 1, by dsimp only [K0]; omega⟩
      have ha_eq : lift aCore = a := by
        ext c
        by_cases h0 : c.val = 0
        · have hc0 : c = ⟨0, by omega⟩ := Fin.ext h0
          rw [hc0]
          dsimp only [yFull] at ha0
          simp only [lift, ↓reduceDIte]
          omega
        · have hceq : c = ⟨(c.val - 1) + 1, by have := c.isLt; omega⟩ := Fin.ext (by dsimp; omega)
          simp only [lift, dif_neg h0, aCore]
          exact congrArg (Fin.val ∘ a) hceq.symm
      refine ⟨aCore, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun r => ?_⟩, ha_eq⟩
      · have hyK := hadm.2.1
        dsimp only [aCore, yFull] at hyK ⊢
        have : (⟨(k - 1) + 1, by dsimp only [K0]; omega⟩ : Fin (K0 + 1)) = ⟨K0, by omega⟩ :=
          Fin.ext (by dsimp [K0]; omega)
        rw [← this] at hyK
        exact hyK
      · have hrv := hadm.2.2 ⟨r.val + 1, by dsimp only [K0]; omega⟩
        have hKm : (K0 : ℤ) + (m : ℤ) = (k : ℤ) + (n : ℤ) := by dsimp only [K0, m]
        dsimp only [aCore, yFull] at hrv ⊢
        exact ⟨hrv.1, le_trans hrv.2 (by omega)⟩
    · intro _ _; rfl
  rw [hl_bij]
  have hterm_eq : ∀ aCore ∈ Finset.univ.filter corePred,
      ((Matrix.of fun i j : Fin n => eta x i ((n : ℤ) - j.val)).det)⁻¹ *
        (-1 : Coeff n) ^ (n * (n - 1) / 2) *
        ((∏ j : Fin m, if choiceOfY K0 m hK0 (yFull (lift aCore)) j then
            sgnMinus (R := Coeff n) K0 j.val * w j else 1) *
          ((Matrix.of fun (i : Fin n) (q : Fin (n - m) ⊕ Fin m) =>
            match q with
            | Sum.inl c => M i c
            | Sum.inr j => eta x i ((edgeTarget K0 m (choiceOfY K0 m hK0 (yFull (lift aCore))) j).val : ℤ)).submatrix
              id eSum.symm).det) =
      let y : Fin k → ℤ := fun r => ((aCore r).val : ℤ) - (B : ℤ)
      (-1 : Coeff n) ^ ((Finset.univ.filter fun r : Fin k => y r < 0).card +
          ∑ r : Fin k, (y r).natAbs) *
        t ^ (∑ r : Fin k, ((k : ℤ) * (y r) ^ 2 + ((r.val : ℤ) + 1) * y r)) *
        (Matrix.of fun r c : Fin k =>
          elementary x ((n : ℤ) - rootVal k ⟨r.val + 1, by omega⟩ (y r) + ((c.val : ℤ) + 1)) -
          elementary x ((n : ℤ) - rootVal k ⟨r.val + 1, by omega⟩ (y r) - ((c.val : ℤ) + 1))).det := by
    intro aCore ha
    rw [Finset.mem_filter] at ha
    let y : Fin k → ℤ := fun r => ((aCore r).val : ℤ) - (B : ℤ)
    let yf := yFull (lift aCore)
    have hyf_0 : yf ⟨0, by omega⟩ = 0 := by dsimp only [yf]; rw [hlift_val]; simp
    have hyf_r : ∀ r : Fin k, yf ⟨r.val + 1, by dsimp only [K0]; omega⟩ = y r := fun r => by
      have h0 : (r.val + 1 : ℕ) ≠ 0 := by omega
      dsimp only [yf, y]; rw [hlift_val, dif_neg h0]
      have hr_eq : (⟨r.val + 1 - 1, by have := r.isLt; omega⟩ : Fin k) = r :=
        Fin.ext rfl
      simp only [hr_eq]
    have hyf_K : 0 ≤ yf ⟨K0, by omega⟩ := by
      have h1 : (⟨K0, by omega⟩ : Fin (K0 + 1)) = ⟨(k - 1) + 1, by dsimp only [K0]; omega⟩ :=
        Fin.ext (by dsimp [K0]; omega)
      rw [h1, hyf_r ⟨k - 1, by omega⟩]
      exact ha.2.1
    have hyf_adm : admissible K0 m yf := by
      refine ⟨by rw [hyf_0], hyf_K, fun c => ?_⟩
      by_cases h0 : c.val = 0
      · have hc0 : c = ⟨0, by omega⟩ := Fin.ext h0
        rw [hc0, hyf_0, rootVal, if_pos (le_refl 0)]; dsimp only [K0, m]; omega
      · let r : Fin k := ⟨c.val - 1, by have := c.isLt; dsimp only [K0] at this; omega⟩
        have hc_eq : c = ⟨r.val + 1, by dsimp only [K0]; omega⟩ := Fin.ext (by dsimp [r]; omega)
        rw [hc_eq, hyf_r r]
        have h1 := ha.2.2 r
        have hKm : (K0 : ℤ) + (m : ℤ) = (k : ℤ) + (n : ℤ) := by dsimp only [K0, m]
        dsimp only [K0] at h1 ⊢
        exact ⟨h1.1, le_trans h1.2 (le_of_eq hKm.symm)⟩
    have hr_inner : ∀ r : Fin k, y r < 0 → r.val + 1 < K0 := fun r hneg => by
      by_contra hge
      have hreq : r = ⟨k - 1, by omega⟩ := Fin.ext (by have := r.isLt; dsimp only [K0] at hge; dsimp; omega)
      rw [hreq] at hneg
      exact absurd ha.2.1 (not_le_of_gt hneg)
    have hw_prod := edge_weight_prod_spec hK0 (-1 : Coeff n) t ht yf hyf_adm
    have hsgn_sum : (∑ c : Fin (K0 + 1), sgnCount K0 (yf c) c) =
        ∑ r : Fin k, sgnCount K0 (y r) ⟨r.val + 1, by dsimp only [K0]; omega⟩ := by
      rw [Fin.sum_univ_succ]
      have h0' : sgnCount K0 (yf 0) 0 = 0 := by
        have : (0 : Fin (K0 + 1)) = ⟨0, by omega⟩ := rfl
        rw [this, hyf_0]; simp [sgnCount]
      rw [h0', zero_add]
      refine Finset.sum_congr rfl fun r _ => ?_
      have h1 : r.succ = ⟨r.val + 1, by dsimp only [K0]; omega⟩ := Fin.ext rfl
      rw [h1, hyf_r r]
    have ht_sum : (∑ c : Fin (K0 + 1), ((K0 : ℤ) * (yf c) ^ 2 + (c.val : ℤ) * yf c)) =
        ∑ r : Fin k, ((k : ℤ) * (y r) ^ 2 + ((r.val : ℤ) + 1) * y r) := by
      rw [Fin.sum_univ_succ]
      have h0' : (K0 : ℤ) * (yf 0) ^ 2 + ((0 : Fin (K0 + 1)).val : ℤ) * yf 0 = 0 := by
        have : (0 : Fin (K0 + 1)) = ⟨0, by omega⟩ := rfl
        rw [this, hyf_0]; simp
      rw [h0', zero_add]
      refine Finset.sum_congr rfl fun r _ => ?_
      have h1 : r.succ = ⟨r.val + 1, by dsimp only [K0]; omega⟩ := Fin.ext rfl
      rw [h1, hyf_r r]; rfl
    have hyabs_sum : (∑ c : Fin (K0 + 1), (yf c).natAbs) = ∑ r : Fin k, (y r).natAbs := by
      rw [Fin.sum_univ_succ]
      have h0' : (yf 0).natAbs = 0 := by
        have : (0 : Fin (K0 + 1)) = ⟨0, by omega⟩ := rfl
        rw [this, hyf_0]; simp
      rw [h0', zero_add]
      refine Finset.sum_congr rfl fun r _ => ?_
      have h1 : r.succ = ⟨r.val + 1, by dsimp only [K0]; omega⟩ := Fin.ext rfl
      rw [h1, hyf_r r]
    let z : Fin k → Fin (n + k) := fun r =>
      ⟨(rootVal K0 ⟨r.val + 1, by dsimp only [K0]; omega⟩ (y r)).toNat - 1, by
        have hpos := rootVal_core_pos hK0 ⟨r.val + 1, by dsimp only [K0]; omega⟩ (by simp) (y r)
          (hr_inner r)
        have hle : rootVal K0 ⟨r.val + 1, by dsimp only [K0]; omega⟩ (y r) ≤ (k : ℤ) + (n : ℤ) := (ha.2.2 r).2
        omega⟩
    have hz_val1 : ∀ r : Fin k, ((z r).val + 1 : ℤ) =
        rootVal K0 ⟨r.val + 1, by dsimp only [K0]; omega⟩ (y r) := fun r => by
      have hpos := rootVal_core_pos hK0 ⟨r.val + 1, by dsimp only [K0]; omega⟩ (by simp) (y r)
        (hr_inner r)
      dsimp only [z]; omega
    have hz_inj : Function.Injective z := fun r1 r2 heq => by
      have h1 : zMiss K0 m yf hyf_adm ⟨r1.val + 1, by dsimp only [K0]; omega⟩ =
          zMiss K0 m yf hyf_adm ⟨r2.val + 1, by dsimp only [K0]; omega⟩ := by
        apply Fin.ext
        have hpos1 := rootVal_core_pos hK0 ⟨r1.val + 1, by dsimp only [K0]; omega⟩ (by simp) (y r1)
          (hr_inner r1)
        have hpos2 := rootVal_core_pos hK0 ⟨r2.val + 1, by dsimp only [K0]; omega⟩ (by simp) (y r2)
          (hr_inner r2)
        have hv := congrArg Fin.val heq
        dsimp only [zMiss, z] at hv ⊢
        rw [hyf_r r1, hyf_r r2]
        omega
      have hinj := zMiss_inj K0 m hK0 yf hyf_adm h1
      exact Fin.ext (by have := congrArg Fin.val hinj; dsimp at this; omega)
    let Wset := Finset.univ \ Finset.univ.image z
    have hW_card : Wset.card = n := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Finset.card_image_of_injective _ hz_inj, Finset.card_fin, Fintype.card_fin]
      omega
    let wOrd := Wset.orderEmbOfFin hW_card
    let vPos : Fin n → Fin (n + k) := fun i =>
      ⟨(edgeTarget K0 m (choiceOfY K0 m hK0 yf) i).val - 1, by
        have hmiss := (choiceOfY_inj_and_miss K0 m hK0 yf hyf_adm).2 ⟨0, by omega⟩ i
        rw [hyf_0, rootVal, if_pos (le_refl 0)] at hmiss
        have hlt := (edgeTarget K0 m (choiceOfY K0 m hK0 yf) i).isLt
        dsimp only [K0, m] at hlt
        omega⟩
    have hv_val1 : ∀ i : Fin n, (vPos i).val + 1 =
        (edgeTarget K0 m (choiceOfY K0 m hK0 yf) i).val := fun i => by
      have hmiss := (choiceOfY_inj_and_miss K0 m hK0 yf hyf_adm).2 ⟨0, by omega⟩ i
      rw [hyf_0, rootVal, if_pos (le_refl 0)] at hmiss
      simp only [mul_zero, zero_add] at hmiss
      have hne0 : (edgeTarget K0 m (choiceOfY K0 m hK0 yf) i).val ≠ 0 :=
        fun h => hmiss (by simp [h])
      dsimp only [vPos]; omega
    have hv_inj : Function.Injective vPos := fun i1 i2 heq => by
      have hv := congrArg (fun v : Fin (n + k) => v.val + 1) heq
      rw [hv_val1 i1, hv_val1 i2] at hv
      exact (choiceOfY_inj_and_miss K0 m hK0 yf hyf_adm).1 (Fin.ext hv)
    have hv_mem : ∀ i : Fin n, vPos i ∈ Wset := fun i => by
      simp only [Wset, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and, not_exists]
      intro r hr
      have hv : (z r).val + 1 = (vPos i).val + 1 := congrArg (fun v : Fin (n + k) => v.val + 1) hr
      rw [hv_val1 i] at hv
      have hmiss := (choiceOfY_inj_and_miss K0 m hK0 yf hyf_adm).2 ⟨r.val + 1, by dsimp only [K0]; omega⟩ i
      rw [hyf_r r] at hmiss
      have := hz_val1 r
      exact hmiss (by omega)
    obtain ⟨τ, hτ⟩ := perm_of_vPos z hz_inj hW_card vPos hv_inj hv_mem
    have hmatch0 : (piND K0 m hK0 yf hyf_adm ⟨0, by omega⟩).val = 0 := by
      have : (⟨0, by omega⟩ : Fin (K0 + m + 1)) = eBase K0 m (Sum.inl ⟨0, by omega⟩) :=
        Fin.ext (by rw [eBase_inl])
      rw [this]
      simp only [piND, Equiv.trans_apply, Equiv.symm_apply_apply, eTarget, Equiv.ofBijective_apply,
        zMiss, hyf_0, rootVal, le_refl, ↓reduceIte, mul_zero, zero_add, Int.toNat_natCast]
    have hmatch_z : ∀ r : Fin k, ((z r).val + 1 : ℕ) =
        (piND K0 m hK0 yf hyf_adm ⟨r.val + 1, by omega⟩).val := fun r => by
      have : (⟨r.val + 1, by omega⟩ : Fin (K0 + m + 1)) =
          eBase K0 m (Sum.inl ⟨r.val + 1, by dsimp only [K0]; omega⟩) :=
        Fin.ext (by rw [eBase_inl])
      rw [this]
      simp only [piND, Equiv.trans_apply, Equiv.symm_apply_apply, eTarget, Equiv.ofBijective_apply,
        zMiss, hyf_r r]
      have := hz_val1 r
      have hpos := rootVal_core_pos hK0 ⟨r.val + 1, by dsimp only [K0]; omega⟩ (by simp) (y r)
        (hr_inner r)
      omega
    have hmatch_v : ∀ i : Fin n, ((vPos i).val + 1 : ℕ) =
        (piND K0 m hK0 yf hyf_adm ⟨k + 1 + i.val, by omega⟩).val := fun i => by
      have : (⟨k + 1 + i.val, by omega⟩ : Fin (K0 + m + 1)) = eBase K0 m (Sum.inr i) :=
        Fin.ext (by rw [eBase_inr])
      rw [this]
      simp only [piND, Equiv.trans_apply, Equiv.symm_apply_apply, eTarget, Equiv.ofBijective_apply]
      exact hv_val1 i
    have hsign_τ := sign_pi_sorted hK0 (show K0 + m = k + n by dsimp only [K0, m])
      yf hyf_adm z hz_inj hW_card vPos τ hτ hmatch0 hmatch_z hmatch_v
    have hG_eq : (Matrix.of fun (i : Fin n) (q : Fin (n - m) ⊕ Fin m) =>
        match q with
        | Sum.inl c => M i c
        | Sum.inr j => eta x i ((edgeTarget K0 m (choiceOfY K0 m hK0 yf) j).val : ℤ)).submatrix
          id eSum.symm =
        (Matrix.of fun i j : Fin n => eta x i ((wOrd j).val + 1)).submatrix id τ := by
      have hv_val1Z : ∀ j : Fin n, ((vPos j).val : ℤ) + 1 =
          ((edgeTarget K0 m (choiceOfY K0 m hK0 yf) j).val : ℤ) :=
        fun j => by exact_mod_cast hv_val1 j
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.of_apply, id_eq]
      rw [← hτ j, hv_val1Z j]
      rcases hq_case : eSum.symm j with c | r
      · exact absurd c.isLt (by omega)
      · have hr_eq : r = j := by
          apply Fin.ext
          have : j = eSum (Sum.inr r) := eSum.symm_apply_eq.mp hq_case
          have h1 : (eSum (Sum.inr r)).val = r.val := by
            change (finSumFinEquiv (Sum.inr r)).val = r.val
            rw [finSumFinEquiv_apply_right, Fin.val_natAdd, hm0, zero_add]
          rw [this, h1]
        rw [hr_eq]
    have hdet_G : ((Matrix.of fun (i : Fin n) (q : Fin (n - m) ⊕ Fin m) =>
        match q with
        | Sum.inl c => M i c
        | Sum.inr j => eta x i ((edgeTarget K0 m (choiceOfY K0 m hK0 yf) j).val : ℤ)).submatrix
          id eSum.symm).det =
        (Equiv.Perm.sign τ : Coeff n) * (Matrix.of fun i j : Fin n => eta x i ((wOrd j).val + 1)).det := by
      rw [hG_eq, det_submatrix_perm_col]
    have horth := orth_comp_minor hn z hz_inj
    dsimp only at horth
    have hW_sub : (Matrix.of fun i j : Fin n => eta x i ((wOrd j).val + 1)).det =
        (-1 : Coeff n) ^ (n * (n - 1) / 2 + invCount fun r => (z r).val) *
        (Matrix.of fun i j : Fin n => eta x i ((n : ℤ) - j.val)).det *
        (Matrix.of fun r c : Fin k =>
          elementary x ((n : ℤ) - ((z r).val + 1) + (c.val + 1)) -
            elementary x ((n : ℤ) - ((z r).val + 1) - (c.val + 1))).det := by
      have hD_ne := weylC_det_ne_zero hn
      have hsq : (-1 : Coeff n) ^ (n * (n - 1) / 2 + invCount fun r => (z r).val) *
          (-1 : Coeff n) ^ (n * (n - 1) / 2 + invCount fun r => (z r).val) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have horth' := horth
      rw [eq_div_iff hD_ne] at horth'
      calc (Matrix.of fun i j : Fin n => eta x i ((wOrd j).val + 1)).det
        _ = ((-1 : Coeff n) ^ (n * (n - 1) / 2 + invCount fun r => (z r).val) *
              (-1 : Coeff n) ^ (n * (n - 1) / 2 + invCount fun r => (z r).val)) *
              (Matrix.of fun i j : Fin n => eta x i ((wOrd j).val + 1)).det := by
            rw [hsq, one_mul]
        _ = (-1 : Coeff n) ^ (n * (n - 1) / 2 + invCount fun r => (z r).val) *
              ((-1 : Coeff n) ^ (n * (n - 1) / 2 + invCount fun r => (z r).val) *
                (Matrix.of fun i j : Fin n => eta x i ((wOrd j).val + 1)).det) := by ring
        _ = _ := by rw [← horth']; ring
    have hz_par : ∀ r : Fin k, ((z r).val + r.val) % 2 = 0 := fun r =>
      zVal_parity K0 r.val (by dsimp only [K0]; omega) (y r) (z r).val (hz_val1 r) (hr_inner r)
    have hpar_wz := parity_cancel_w_z n k hn z hz_par
    have hpar_y : ((∑ r : Fin k, (y r).natAbs) +
        (∑ r : Fin k, sgnCount K0 (y r) ⟨r.val + 1, by dsimp only [K0]; omega⟩) +
        (∑ r : Fin k, (y r).natAbs)) % 2 =
        ((Finset.univ.filter fun r : Fin k => y r < 0).card + ∑ r : Fin k, (y r).natAbs) % 2 := by
      have hcard_sum : (Finset.univ.filter fun r : Fin k => y r < 0).card =
          ∑ r : Fin k, if y r < 0 then 1 else 0 := Finset.card_filter _ _
      have hterm : ∀ r ∈ (Finset.univ : Finset (Fin k)),
          (((y r).natAbs + sgnCount K0 (y r) ⟨r.val + 1, by dsimp only [K0]; omega⟩) +
            (if y r < 0 then 1 else 0)) % 2 = 0 := by
        intro r _
        simp only [sgnCount]
        have hne : (⟨r.val + 1, by dsimp only [K0]; omega⟩ : Fin (K0 + 1)).val ≠ 0 := by simp
        by_cases hneg : y r < 0
        · have hle : y r ≤ 0 := le_of_lt hneg
          have hpos : 1 ≤ (y r).natAbs := by omega
          simp only [hle, hneg, ↓reduceIte]
          omega
        · by_cases hy0 : y r = 0
          · simp [hy0]
          · have hgt : ¬ y r ≤ 0 := by omega
            simp only [hgt, hneg, hne, ↓reduceIte]
            omega
      have heven := sum_mod_two_even Finset.univ
        (fun r => (y r).natAbs + sgnCount K0 (y r) ⟨r.val + 1, by dsimp only [K0]; omega⟩)
        (fun r => if y r < 0 then 1 else 0) hterm
      simp only [Finset.sum_add_distrib] at heven
      rw [← hcard_sum] at heven
      omega
    have hsign_τ_cast : (Equiv.Perm.sign τ : Coeff n) =
        (-1 : Coeff n) ^ ((∑ c : Fin (K0 + 1), (yf c).natAbs) + k * n + k * (k - 1) / 2 +
          invCount (fun r => (z r).val) + ∑ r : Fin k, (n + k - 1 - (z r).val)) := by
      have := congrArg (Int.cast (R := Coeff n)) hsign_τ
      simpa using this
    have hD_ne := weylC_det_ne_zero hn
    rw [hw_prod, hsgn_sum, ht_sum, hdet_G, hW_sub, hsign_τ_cast, hyabs_sum]
    have hpow_total : (-1 : Coeff n) ^ (n * (n - 1) / 2) *
        (-1 : Coeff n) ^ (∑ r : Fin k, (y r).natAbs) *
        (-1 : Coeff n) ^ (∑ r : Fin k, sgnCount K0 (y r) ⟨r.val + 1, by dsimp only [K0]; omega⟩) *
        (-1 : Coeff n) ^ ((∑ r : Fin k, (y r).natAbs) + k * n + k * (k - 1) / 2 +
          invCount (fun r => (z r).val) + ∑ r : Fin k, (n + k - 1 - (z r).val)) *
        (-1 : Coeff n) ^ (n * (n - 1) / 2 + invCount fun r => (z r).val) =
        (-1 : Coeff n) ^ ((Finset.univ.filter fun r : Fin k => y r < 0).card +
          ∑ r : Fin k, (y r).natAbs) := by
      simp only [← pow_add]
      apply neg_one_pow_eq_of_mod_two
      omega
    have hdet_mat_eq : (Matrix.of fun r c : Fin k =>
        elementary x ((n : ℤ) - ((z r).val + 1) + (c.val + 1)) -
          elementary x ((n : ℤ) - ((z r).val + 1) - (c.val + 1))).det =
        (Matrix.of fun r c : Fin k =>
          elementary x ((n : ℤ) - rootVal k ⟨r.val + 1, by omega⟩ (y r) + ((c.val : ℤ) + 1)) -
            elementary x ((n : ℤ) - rootVal k ⟨r.val + 1, by omega⟩ (y r) - ((c.val : ℤ) + 1))).det := by
      congr 1; ext r c; simp only [Matrix.of_apply, hz_val1 r]; rfl
    rw [hdet_mat_eq]
    calc ((Matrix.of fun i j : Fin n => eta x i ((n : ℤ) - j.val)).det)⁻¹ *
          (-1 : Coeff n) ^ (n * (n - 1) / 2) *
          ((-1 : Coeff n) ^ (∑ r : Fin k, (y r).natAbs) *
            (-1 : Coeff n) ^ (∑ r : Fin k, sgnCount K0 (y r) ⟨r.val + 1, by dsimp only [K0]; omega⟩) *
            t ^ (∑ r : Fin k, ((k : ℤ) * (y r) ^ 2 + ((r.val : ℤ) + 1) * y r)) *
            ((-1 : Coeff n) ^ ((∑ r : Fin k, (y r).natAbs) + k * n + k * (k - 1) / 2 +
                invCount (fun r => (z r).val) + ∑ r : Fin k, (n + k - 1 - (z r).val)) *
              ((-1 : Coeff n) ^ (n * (n - 1) / 2 + invCount fun r => (z r).val) *
                (Matrix.of fun i j : Fin n => eta x i ((n : ℤ) - j.val)).det *
                (Matrix.of fun r c : Fin k =>
                  elementary x ((n : ℤ) - rootVal k ⟨r.val + 1, by omega⟩ (y r) + ((c.val : ℤ) + 1)) -
                  elementary x ((n : ℤ) - rootVal k ⟨r.val + 1, by omega⟩ (y r) - ((c.val : ℤ) + 1))).det)))
      _ = (((Matrix.of fun i j : Fin n => eta x i ((n : ℤ) - j.val)).det)⁻¹ *
            (Matrix.of fun i j : Fin n => eta x i ((n : ℤ) - j.val)).det) *
            ((-1 : Coeff n) ^ (n * (n - 1) / 2) *
              (-1 : Coeff n) ^ (∑ r : Fin k, (y r).natAbs) *
              (-1 : Coeff n) ^ (∑ r : Fin k, sgnCount K0 (y r) ⟨r.val + 1, by dsimp only [K0]; omega⟩) *
              (-1 : Coeff n) ^ ((∑ r : Fin k, (y r).natAbs) + k * n + k * (k - 1) / 2 +
                invCount (fun r => (z r).val) + ∑ r : Fin k, (n + k - 1 - (z r).val)) *
              (-1 : Coeff n) ^ (n * (n - 1) / 2 + invCount fun r => (z r).val)) *
            t ^ (∑ r : Fin k, ((k : ℤ) * (y r) ^ 2 + ((r.val : ℤ) + 1) * y r)) *
            (Matrix.of fun r c : Fin k =>
              elementary x ((n : ℤ) - rootVal k ⟨r.val + 1, by omega⟩ (y r) + ((c.val : ℤ) + 1)) -
              elementary x ((n : ℤ) - rootVal k ⟨r.val + 1, by omega⟩ (y r) - ((c.val : ℤ) + 1))).det := by ring
      _ = _ := by rw [inv_mul_cancel₀ hD_ne, one_mul, hpow_total]
  rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl hterm_eq]
  rw [Finset.sum_filter]

end NoodleDoodle

section FinalBridge

lemma prod_zpow_eq {R : Type*} [Field R] {ι : Type*} (s : Finset ι)
    (t : R) (ht : t ≠ 0) (f : ι → ℤ) :
    ∏ i ∈ s, t ^ (f i) = t ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ ht]

lemma det_mul_row_diag {R : Type*} [CommRing R] {k : ℕ}
    (s : Fin k → R) (A : Fin k → Fin k → R) :
    (Matrix.of fun r c => s r * A r c).det = (∏ r : Fin k, s r) * (Matrix.of A).det := by
  have h : Matrix.of (fun r c => s r * A r c) = Matrix.diagonal s * Matrix.of A := by
    ext r c
    simp [Matrix.diagonal_mul]
  rw [h, Matrix.det_mul, Matrix.det_diagonal]

lemma det_zero_of_row_zero {R : Type*} [CommRing R] {k : ℕ}
    (A : Matrix (Fin k) (Fin k) R) (r : Fin k) (hr : ∀ c : Fin k, A r c = 0) :
    A.det = 0 := by
  letI := Classical.decEq (Fin k)
  have hA : A = Matrix.of fun i j => (if i = r then (0 : R) else 1) * A i j := by
    ext i j
    by_cases hi : i = r
    · subst hi; simp [hr j]
    · simp [hi]
  have hd := det_mul_row_diag (fun i => if i = r then (0 : R) else 1) (fun i j => A i j)
  rw [hA, hd]
  have hp : (∏ i : Fin k, if i = r then (0 : R) else 1) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ r) (by simp)
  rw [hp, zero_mul]

lemma neg_one_pow_sum_natAbs_eq_of_even_iff {R : Type*} [CommRing R] {k : ℕ} (y : Fin k → ℤ) :
    (Even (∑ r : Fin k, y r) → (-1 : R) ^ (∑ r : Fin k, (y r).natAbs) = 1) ∧
    (¬ Even (∑ r : Fin k, y r) → (-1 : R) ^ (∑ r : Fin k, (y r).natAbs) = -1) := by
  have hs : ∀ s : Finset (Fin k),
      (Even (∑ r ∈ s, y r) → (-1 : R) ^ (∑ r ∈ s, (y r).natAbs) = 1) ∧
      (¬ Even (∑ r ∈ s, y r) → (-1 : R) ^ (∑ r ∈ s, (y r).natAbs) = -1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, pow_add]
      have hpar : Even (y a) ↔ Even (y a).natAbs := by
        rcases Int.natAbs_eq (y a) with h | h
        · conv_lhs => rw [h]
          exact Int.even_coe_nat _
        · conv_lhs => rw [h, even_neg]
          exact Int.even_coe_nat _
      constructor
      · intro hsum
        by_cases h1 : Even (y a)
        · have h2 : Even (∑ i ∈ s, y i) := (Int.even_add.mp hsum).mp h1
          rw [(hpar.mp h1).neg_one_pow, ih.1 h2, one_mul]
        · have h2 : ¬ Even (∑ i ∈ s, y i) := fun h => h1 ((Int.even_add.mp hsum).mpr h)
          have ho : Odd (y a).natAbs := Nat.not_even_iff_odd.mp (fun h => h1 (hpar.mpr h))
          rw [ho.neg_one_pow, ih.2 h2]; ring
      · intro hnsum
        by_cases h1 : Even (y a)
        · have h2 : ¬ Even (∑ i ∈ s, y i) := fun h => hnsum (h1.add h)
          rw [(hpar.mp h1).neg_one_pow, ih.2 h2, one_mul]
        · have h2 : Even (∑ i ∈ s, y i) := by
            by_contra hn
            exact hnsum (Int.even_add.mpr (iff_of_false h1 hn))
          have ho : Odd (y a).natAbs := Nat.not_even_iff_odd.mp (fun h => h1 (hpar.mpr h))
          rw [ho.neg_one_pow, ih.1 h2, mul_one]
  exact hs Finset.univ

lemma orth_mat_flip_neg_rows {n k K0 : ℕ} (x : Fin n → Coeff n)
    (hx : ∀ i : Fin n, x i ≠ 0) (hK0_bnd : ∀ r : Fin k, r.val + 1 < K0 + 1)
    (y : Fin k → ℤ) :
    (-1 : Coeff n) ^ ((Finset.univ.filter fun r : Fin k => y r < 0).card) *
      (Matrix.of fun r c : Fin k =>
        elementary x ((n : ℤ) - rootVal K0 ⟨r.val + 1, hK0_bnd r⟩ (y r) + ((c.val : ℤ) + 1)) -
        elementary x ((n : ℤ) - rootVal K0 ⟨r.val + 1, hK0_bnd r⟩ (y r) - ((c.val : ℤ) + 1))).det =
      (Matrix.of fun r c : Fin k =>
        elementary x ((n : ℤ) - (2 * (K0 : ℤ) * y r + ((r.val : ℤ) + 1)) + ((c.val : ℤ) + 1)) -
        elementary x ((n : ℤ) - (2 * (K0 : ℤ) * y r + ((r.val : ℤ) + 1)) - ((c.val : ℤ) + 1))).det := by
  let sgnVec : Fin k → Coeff n := fun r => if y r < 0 then -1 else 1
  have hprod : (∏ r : Fin k, sgnVec r) =
      (-1 : Coeff n) ^ ((Finset.univ.filter fun r : Fin k => y r < 0).card) := by
    simp only [sgnVec, Finset.prod_ite, Finset.prod_const, mul_one, one_pow]
  have hmat : (Matrix.of fun r c : Fin k =>
        elementary x ((n : ℤ) - rootVal K0 ⟨r.val + 1, hK0_bnd r⟩ (y r) + ((c.val : ℤ) + 1)) -
        elementary x ((n : ℤ) - rootVal K0 ⟨r.val + 1, hK0_bnd r⟩ (y r) - ((c.val : ℤ) + 1))) =
      Matrix.of fun r c : Fin k => sgnVec r *
        (elementary x ((n : ℤ) - (2 * (K0 : ℤ) * y r + ((r.val : ℤ) + 1)) + ((c.val : ℤ) + 1)) -
         elementary x ((n : ℤ) - (2 * (K0 : ℤ) * y r + ((r.val : ℤ) + 1)) - ((c.val : ℤ) + 1))) := by
    ext r c
    dsimp only [Matrix.of_apply, sgnVec]
    by_cases hneg : y r < 0
    · have hnot : ¬ 0 ≤ y r := not_le_of_gt hneg
      rw [rootVal, if_neg hnot, if_pos hneg]
      simp only [Nat.cast_add, Nat.cast_one]
      have ha1 : (n : ℤ) - (2 * (K0 : ℤ) * -y r - ((r.val : ℤ) + 1)) + ((c.val : ℤ) + 1) =
          (n : ℤ) + (2 * (K0 : ℤ) * y r + ((r.val : ℤ) + 1) + ((c.val : ℤ) + 1)) := by ring
      have ha2 : (n : ℤ) - (2 * (K0 : ℤ) * -y r - ((r.val : ℤ) + 1)) - ((c.val : ℤ) + 1) =
          (n : ℤ) + (2 * (K0 : ℤ) * y r + ((r.val : ℤ) + 1) - ((c.val : ℤ) + 1)) := by ring
      rw [ha1, ha2, elementary_symm x hx, elementary_symm x hx]
      have hb1 : (n : ℤ) - (2 * (K0 : ℤ) * y r + ((r.val : ℤ) + 1) + ((c.val : ℤ) + 1)) =
          (n : ℤ) - (2 * (K0 : ℤ) * y r + ((r.val : ℤ) + 1)) - ((c.val : ℤ) + 1) := by ring
      have hb2 : (n : ℤ) - (2 * (K0 : ℤ) * y r + ((r.val : ℤ) + 1) - ((c.val : ℤ) + 1)) =
          (n : ℤ) - (2 * (K0 : ℤ) * y r + ((r.val : ℤ) + 1)) + ((c.val : ℤ) + 1) := by ring
      rw [hb1, hb2]; ring
    · have hnn : 0 ≤ y r := not_lt.mp hneg
      rw [rootVal, if_pos hnn, if_neg hneg]
      simp
  rw [hmat, det_mul_row_diag, hprod, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

lemma rootVal_det_eq_zero_of_not_adm {n k K0 : ℕ} (hK0 : 0 < K0)
    (x : Fin n → Coeff n) (hK0_bnd : ∀ r : Fin k, r.val + 1 < K0 + 1)
    (y : Fin k → ℤ) (hc_in : ∀ r : Fin k, y r < 0 → r.val + 1 < K0)
    (hnot : ¬ ∀ r : Fin k, 0 ≤ rootVal K0 ⟨r.val + 1, hK0_bnd r⟩ (y r) ∧
        rootVal K0 ⟨r.val + 1, hK0_bnd r⟩ (y r) ≤ (k : ℤ) + (n : ℤ)) :
    (Matrix.of fun r c : Fin k =>
      elementary x ((n : ℤ) - rootVal K0 ⟨r.val + 1, hK0_bnd r⟩ (y r) + ((c.val : ℤ) + 1)) -
      elementary x ((n : ℤ) - rootVal K0 ⟨r.val + 1, hK0_bnd r⟩ (y r) - ((c.val : ℤ) + 1))).det = 0 := by
  push Not at hnot
  rcases hnot with ⟨r, hr⟩
  have hpos : 1 ≤ rootVal K0 ⟨r.val + 1, hK0_bnd r⟩ (y r) :=
    rootVal_core_pos hK0 ⟨r.val + 1, hK0_bnd r⟩ (by simp) (y r) (hc_in r)
  have hgt : (k : ℤ) + (n : ℤ) < rootVal K0 ⟨r.val + 1, hK0_bnd r⟩ (y r) := hr (by omega)
  refine det_zero_of_row_zero _ r fun c => ?_
  have hc_lt : (c.val : ℤ) + 1 ≤ k := by have := c.isLt; omega
  have hlt1 : (n : ℤ) - rootVal K0 ⟨r.val + 1, hK0_bnd r⟩ (y r) + ((c.val : ℤ) + 1) < 0 := by omega
  have hlt2 : (n : ℤ) - rootVal K0 ⟨r.val + 1, hK0_bnd r⟩ (y r) - ((c.val : ℤ) + 1) < 0 := by omega
  simp [elementary_eq_zero_of_lt x hlt1, elementary_eq_zero_of_lt x hlt2]

lemma sum_det_transpose_row_reindex {n k M : ℕ} (R_fin : Finset (Fin k → Fin M))
    (hR : ∀ (σ : Equiv.Perm (Fin k)) (a : Fin k → Fin M), a ∈ R_fin → (fun i => a (σ i)) ∈ R_fin)
    (B : ℕ) (w : Fin k → ℤ → Coeff n) (E : Fin k → Fin k → ℤ → Coeff n) :
    (∑ a ∈ R_fin,
      let y : Fin k → ℤ := fun r => ((a r).val : ℤ) - (B : ℤ)
      (∏ r : Fin k, w r (y r)) * (Matrix.of fun r c : Fin k => E c r (y r)).det) =
    (∑ a ∈ R_fin,
      let y : Fin k → ℤ := fun i => ((a i).val : ℤ) - (B : ℤ)
      (Matrix.of fun i j : Fin k => w j (y i) * E i j (y i)).det) := by
  have hL : (∑ a ∈ R_fin,
      let y : Fin k → ℤ := fun r => ((a r).val : ℤ) - (B : ℤ)
      (∏ r : Fin k, w r (y r)) * (Matrix.of fun r c : Fin k => E c r (y r)).det) =
      ∑ a ∈ R_fin, ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : Coeff n) *
        ∏ c : Fin k, w (σ c) (((a (σ c)).val : ℤ) - (B : ℤ)) *
          E c (σ c) (((a (σ c)).val : ℤ) - (B : ℤ)) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only
    rw [← det_mul_row_diag (fun r => w r (((a r).val : ℤ) - (B : ℤ))) (fun r c => E c r (((a r).val : ℤ) - (B : ℤ))),
      Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    rfl
  have hR' : (∑ a ∈ R_fin,
      let y : Fin k → ℤ := fun i => ((a i).val : ℤ) - (B : ℤ)
      (Matrix.of fun i j : Fin k => w j (y i) * E i j (y i)).det) =
      ∑ a ∈ R_fin, ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : Coeff n) *
        ∏ c : Fin k, w (σ c) (((a c).val : ℤ) - (B : ℤ)) *
          E c (σ c) (((a c).val : ℤ) - (B : ℤ)) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only
    rw [← Matrix.det_transpose, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    rfl
  rw [hL, hR', Finset.sum_comm, Finset.sum_comm (s := R_fin)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_bij (fun a _ => fun i => a (σ i)) (fun a ha => hR σ a ha) ?_ ?_ ?_
  · intro a1 _ a2 _ heq
    ext i
    have h1 := congrFun heq (σ.symm i)
    simp only [Equiv.apply_symm_apply] at h1
    exact congrArg Fin.val h1
  · intro b hb
    refine ⟨fun i => b (σ.symm i), hR σ.symm b hb, ?_⟩
    ext i
    simp
  · intro _ _; rfl

lemma halfTerm_eq_determinantSum {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (halfPeriod : ℤ)
    (requireEven : Bool)
    [DecidablePred (fun a : Fin k → Fin (2 * (n + 2 * k) + 1) =>
      requireEven = false ∨ Even (∑ r : Fin k, (((a r).val : ℤ) - ((n + 2 * k : ℕ) : ℤ))))] :
    let t : Coeff n := variableAt none
    let x : Fin n → Coeff n := fun i => variableAt (some i)
    let B := n + 2 * k
    (∑ a ∈ Finset.univ.filter (fun a : Fin k → Fin (2 * B + 1) =>
        requireEven = false ∨ Even (∑ r : Fin k, (((a r).val : ℤ) - (B : ℤ)))),
      let y : Fin k → ℤ := fun r => ((a r).val : ℤ) - (B : ℤ)
      t ^ (∑ r : Fin k, (halfPeriod * (y r) ^ 2 + ((r.val : ℤ) + 1) * y r)) *
        (Matrix.of fun r c : Fin k =>
          elementary x ((n : ℤ) - (2 * halfPeriod * y r + ((r.val : ℤ) + 1)) + ((c.val : ℤ) + 1)) -
          elementary x ((n : ℤ) - (2 * halfPeriod * y r + ((r.val : ℤ) + 1)) - ((c.val : ℤ) + 1))).det) =
    determinantSum t x k halfPeriod requireEven := by
  intro t x B
  have ht := t_ne_zero (n := n)
  have hx := x_ne_zero (n := n)
  let R : Finset (Fin k → Fin (2 * B + 1)) := Finset.univ.filter fun a =>
    requireEven = false ∨ Even (∑ r : Fin k, (((a r).val : ℤ) - (B : ℤ)))
  have hneg_mem : ∀ a ∈ R, (fun r : Fin k => (⟨2 * B - (a r).val, by have := (a r).isLt; omega⟩ : Fin (2 * B + 1))) ∈ R := by
    intro a ha
    rw [Finset.mem_filter] at ha ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases ha.2 with hreq | hev
    · exact Or.inl hreq
    · right
      have hsum : (∑ r : Fin k, (((2 * B - (a r).val : ℕ) : ℤ) - (B : ℤ))) =
          -(∑ r : Fin k, (((a r).val : ℤ) - (B : ℤ))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        have := (a r).isLt; omega
      change Even (∑ r : Fin k, (((2 * B - (a r).val : ℕ) : ℤ) - (B : ℤ)))
      rw [hsum, even_neg]
      exact hev
  have hneg_bij :
      (∑ a ∈ R,
        let y : Fin k → ℤ := fun r => ((a r).val : ℤ) - (B : ℤ)
        t ^ (∑ r : Fin k, (halfPeriod * (y r) ^ 2 + ((r.val : ℤ) + 1) * y r)) *
          (Matrix.of fun r c : Fin k =>
            elementary x ((n : ℤ) - (2 * halfPeriod * y r + ((r.val : ℤ) + 1)) + ((c.val : ℤ) + 1)) -
            elementary x ((n : ℤ) - (2 * halfPeriod * y r + ((r.val : ℤ) + 1)) - ((c.val : ℤ) + 1))).det) =
      (∑ a ∈ R,
        let y : Fin k → ℤ := fun r => ((a r).val : ℤ) - (B : ℤ)
        (∏ r : Fin k, t ^ (halfPeriod * (y r) ^ 2 - ((r.val : ℤ) + 1) * y r)) *
          (Matrix.of fun r c : Fin k =>
            elementary x ((n : ℤ) - ((c.val : ℤ) + 1) + ((r.val : ℤ) + 1) - 2 * halfPeriod * y r) -
            elementary x ((n : ℤ) + ((c.val : ℤ) + 1) + ((r.val : ℤ) + 1) - 2 * halfPeriod * y r)).det) := by
    refine Finset.sum_bij (fun a _ => fun r => ⟨2 * B - (a r).val, by have := (a r).isLt; omega⟩)
      hneg_mem ?_ ?_ ?_
    · intro a1 _ a2 _ heq
      ext r
      have h := congrFun heq r
      have h1 := (a1 r).isLt
      have h2 := (a2 r).isLt
      have hv := congrArg Fin.val h
      dsimp at hv
      omega
    · intro b hb
      refine ⟨fun r => ⟨2 * B - (b r).val, by have := (b r).isLt; omega⟩, hneg_mem b hb, ?_⟩
      ext r
      have := (b r).isLt
      dsimp; omega
    · intro a _
      dsimp only
      have hy_neg : ∀ r : Fin k, (((2 * B - (a r).val : ℕ) : ℤ) - (B : ℤ)) =
          -(((a r).val : ℤ) - (B : ℤ)) := fun r => by
        have := (a r).isLt; omega
      have hprod : (t ^ ∑ r : Fin k, (halfPeriod * (((a r).val : ℤ) - (B : ℤ)) ^ 2 +
            ((r.val : ℤ) + 1) * (((a r).val : ℤ) - (B : ℤ)))) =
          ∏ r : Fin k, t ^ (halfPeriod * (((2 * B - (a r).val : ℕ) : ℤ) - (B : ℤ)) ^ 2 -
            ((r.val : ℤ) + 1) * (((2 * B - (a r).val : ℕ) : ℤ) - (B : ℤ))) := by
        rw [prod_zpow_eq Finset.univ t ht]
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hy_neg r]; ring
      rw [hprod]
      congr 2
      ext r c
      dsimp only [Matrix.of_apply]
      rw [hy_neg r]
      have h1 : (n : ℤ) - (2 * halfPeriod * (((a r).val : ℤ) - (B : ℤ)) + ((r.val : ℤ) + 1)) +
            ((c.val : ℤ) + 1) =
          (n : ℤ) + (-2 * halfPeriod * (((a r).val : ℤ) - (B : ℤ)) - ((r.val : ℤ) + 1) + ((c.val : ℤ) + 1)) := by ring
      have h2 : (n : ℤ) - (2 * halfPeriod * (((a r).val : ℤ) - (B : ℤ)) + ((r.val : ℤ) + 1)) -
            ((c.val : ℤ) + 1) =
          (n : ℤ) + (-2 * halfPeriod * (((a r).val : ℤ) - (B : ℤ)) - ((r.val : ℤ) + 1) - ((c.val : ℤ) + 1)) := by ring
      rw [h1, h2, elementary_symm x hx, elementary_symm x hx]
      have h3 : (n : ℤ) - (-2 * halfPeriod * (((a r).val : ℤ) - (B : ℤ)) - ((r.val : ℤ) + 1) + ((c.val : ℤ) + 1)) =
          (n : ℤ) - ((c.val : ℤ) + 1) + ((r.val : ℤ) + 1) - 2 * halfPeriod * -(((a r).val : ℤ) - (B : ℤ)) := by ring
      have h4 : (n : ℤ) - (-2 * halfPeriod * (((a r).val : ℤ) - (B : ℤ)) - ((r.val : ℤ) + 1) - ((c.val : ℤ) + 1)) =
          (n : ℤ) + ((c.val : ℤ) + 1) + ((r.val : ℤ) + 1) - 2 * halfPeriod * -(((a r).val : ℤ) - (B : ℤ)) := by ring
      rw [h3, h4]
  have hR_perm : ∀ (σ : Equiv.Perm (Fin k)) (a : Fin k → Fin (2 * B + 1)),
      a ∈ R → (fun i => a (σ i)) ∈ R := by
    intro σ a ha
    rw [Finset.mem_filter] at ha ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases ha.2 with hreq | hev
    · exact Or.inl hreq
    · right
      have hsum : (∑ r : Fin k, (((a (σ r)).val : ℤ) - (B : ℤ))) =
          ∑ r : Fin k, (((a r).val : ℤ) - (B : ℤ)) :=
        Equiv.sum_comp σ (fun r : Fin k => ((a r).val : ℤ) - (B : ℤ))
      change Even (∑ r : Fin k, (((a (σ r)).val : ℤ) - (B : ℤ)))
      rw [hsum]
      exact hev
  rw [hneg_bij, sum_det_transpose_row_reindex R hR_perm B
    (fun j yr => t ^ (halfPeriod * yr ^ 2 - ((j.val : ℤ) + 1) * yr))
    (fun i j yi =>
      elementary x ((n : ℤ) - ((i.val : ℤ) + 1) + ((j.val : ℤ) + 1) - 2 * halfPeriod * yi) -
      elementary x ((n : ℤ) + ((i.val : ℤ) + 1) + ((j.val : ℤ) + 1) - 2 * halfPeriod * yi))]
  unfold determinantSum
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only [B]
  cases requireEven
  · rw [if_pos (Or.inl rfl), if_neg (by simp)]
    rfl
  · by_cases hev : Even (∑ r : Fin k, (((a r).val : ℤ) - ((n + 2 * k : ℕ) : ℤ)))
    · rw [if_pos (Or.inr hev), if_neg (fun h => h.2 hev)]
      rfl
    · rw [if_neg (fun h => h.elim (by simp) hev), if_pos ⟨rfl, hev⟩]

lemma noodle_s0_final {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    let t : Coeff n := variableAt none
    let x : Fin n → Coeff n := fun i => variableAt (some i)
    hallLittlewoodC t 0 x k = determinantSum t x k ((k : ℤ) + 1) false := by
  intro t x
  have hx := x_ne_zero (n := n)
  let B := n + 2 * k
  rw [noodle_doodle_s0 hn k hk]
  have h1 : (∑ a : Fin k → Fin (2 * B + 1),
      let y : Fin k → ℤ := fun r => ((a r).val : ℤ) - (B : ℤ)
      if ∀ r : Fin k, 0 ≤ rootVal (k + 1) ⟨r.val + 1, by omega⟩ (y r) ∧
          rootVal (k + 1) ⟨r.val + 1, by omega⟩ (y r) ≤ (k : ℤ) + (n : ℤ) then
        (-1 : Coeff n) ^ ((Finset.univ.filter fun r : Fin k => y r < 0).card) *
        t ^ (∑ r : Fin k, (((k : ℤ) + 1) * (y r) ^ 2 + ((r.val : ℤ) + 1) * y r)) *
        (Matrix.of fun r c : Fin k =>
          elementary x ((n : ℤ) - rootVal (k + 1) ⟨r.val + 1, by omega⟩ (y r) + ((c.val : ℤ) + 1)) -
          elementary x ((n : ℤ) - rootVal (k + 1) ⟨r.val + 1, by omega⟩ (y r) - ((c.val : ℤ) + 1))).det
      else 0) =
      ∑ a : Fin k → Fin (2 * B + 1),
        let y : Fin k → ℤ := fun r => ((a r).val : ℤ) - (B : ℤ)
        t ^ (∑ r : Fin k, (((k : ℤ) + 1) * (y r) ^ 2 + ((r.val : ℤ) + 1) * y r)) *
        (Matrix.of fun r c : Fin k =>
          elementary x ((n : ℤ) - (2 * ((k : ℤ) + 1) * y r + ((r.val : ℤ) + 1)) + ((c.val : ℤ) + 1)) -
          elementary x ((n : ℤ) - (2 * ((k : ℤ) + 1) * y r + ((r.val : ℤ) + 1)) - ((c.val : ℤ) + 1))).det := by
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only
    let y : Fin k → ℤ := fun r => ((a r).val : ℤ) - (B : ℤ)
    have hflip := orth_mat_flip_neg_rows x hx (K0 := k + 1) (fun r => by omega) y
    have hpow_rearr : (-1 : Coeff n) ^ ((Finset.univ.filter fun r : Fin k => y r < 0).card) *
        t ^ (∑ r : Fin k, (((k : ℤ) + 1) * (y r) ^ 2 + ((r.val : ℤ) + 1) * y r)) *
        (Matrix.of fun r c : Fin k =>
          elementary x ((n : ℤ) - rootVal (k + 1) ⟨r.val + 1, by omega⟩ (y r) + ((c.val : ℤ) + 1)) -
          elementary x ((n : ℤ) - rootVal (k + 1) ⟨r.val + 1, by omega⟩ (y r) - ((c.val : ℤ) + 1))).det =
        t ^ (∑ r : Fin k, (((k : ℤ) + 1) * (y r) ^ 2 + ((r.val : ℤ) + 1) * y r)) *
        (Matrix.of fun r c : Fin k =>
          elementary x ((n : ℤ) - (2 * ((k : ℤ) + 1) * y r + ((r.val : ℤ) + 1)) + ((c.val : ℤ) + 1)) -
          elementary x ((n : ℤ) - (2 * ((k : ℤ) + 1) * y r + ((r.val : ℤ) + 1)) - ((c.val : ℤ) + 1))).det := by
      calc _ = t ^ (∑ r : Fin k, (((k : ℤ) + 1) * (y r) ^ 2 + ((r.val : ℤ) + 1) * y r)) *
          ((-1 : Coeff n) ^ ((Finset.univ.filter fun r : Fin k => y r < 0).card) *
            (Matrix.of fun r c : Fin k =>
              elementary x ((n : ℤ) - rootVal (k + 1) ⟨r.val + 1, by omega⟩ (y r) + ((c.val : ℤ) + 1)) -
              elementary x ((n : ℤ) - rootVal (k + 1) ⟨r.val + 1, by omega⟩ (y r) - ((c.val : ℤ) + 1))).det) := by ring
        _ = _ := by rw [hflip]; push_cast; ring
    by_cases hadm : ∀ r : Fin k, 0 ≤ rootVal (k + 1) ⟨r.val + 1, by omega⟩ (y r) ∧
        rootVal (k + 1) ⟨r.val + 1, by omega⟩ (y r) ≤ (k : ℤ) + (n : ℤ)
    · rw [if_pos hadm]; exact hpow_rearr
    · rw [if_neg hadm]
      have hzero := rootVal_det_eq_zero_of_not_adm (K0 := k + 1) (by omega) x (fun r => by omega)
        y (fun r _ => by have := r.isLt; omega) hadm
      have hzero2 : (Matrix.of fun r c : Fin k =>
          elementary x ((n : ℤ) - (2 * ((k : ℤ) + 1) * y r + ((r.val : ℤ) + 1)) + ((c.val : ℤ) + 1)) -
          elementary x ((n : ℤ) - (2 * ((k : ℤ) + 1) * y r + ((r.val : ℤ) + 1)) - ((c.val : ℤ) + 1))).det = 0 := by
        push_cast at hflip
        rw [← hflip, hzero, mul_zero]
      rw [hzero2, mul_zero]
  rw [h1]
  have h2 := halfTerm_eq_determinantSum hn hk ((k : ℤ) + 1) false
  dsimp only at h2
  rw [Finset.filter_eq_self.mpr (fun _ _ => Or.inl rfl)] at h2
  exact h2

noncomputable def stHalfTerm (n k : ℕ) (a : Fin k → Fin (2 * (n + 2 * k) + 1)) : Coeff n :=
  let t : Coeff n := variableAt none
  let x : Fin n → Coeff n := fun i => variableAt (some i)
  let B := n + 2 * k
  let y : Fin k → ℤ := fun r => ((a r).val : ℤ) - (B : ℤ)
  t ^ (∑ r : Fin k, ((k : ℤ) * (y r) ^ 2 + ((r.val : ℤ) + 1) * y r)) *
    (Matrix.of fun r c : Fin k =>
      elementary x ((n : ℤ) - (2 * (k : ℤ) * y r + ((r.val : ℤ) + 1)) + ((c.val : ℤ) + 1)) -
      elementary x ((n : ℤ) - (2 * (k : ℤ) * y r + ((r.val : ℤ) + 1)) - ((c.val : ℤ) + 1))).det

noncomputable def stSign (n k : ℕ) (a : Fin k → Fin (2 * (n + 2 * k) + 1)) : Coeff n :=
  let B := n + 2 * k
  letI : Decidable (Even (∑ r : Fin k, (((a r).val : ℤ) - (B : ℤ)))) := Classical.dec _
  if Even (∑ r : Fin k, (((a r).val : ℤ) - (B : ℤ))) then 1 else -1

lemma stSign_of_even {n k : ℕ} {a : Fin k → Fin (2 * (n + 2 * k) + 1)}
    (h : Even (∑ r : Fin k, (((a r).val : ℤ) - ((n + 2 * k : ℕ) : ℤ)))) :
    stSign n k a = 1 := if_pos h

lemma stSign_of_not_even {n k : ℕ} {a : Fin k → Fin (2 * (n + 2 * k) + 1)}
    (h : ¬ Even (∑ r : Fin k, (((a r).val : ℤ) - ((n + 2 * k : ℕ) : ℤ)))) :
    stSign n k a = -1 := if_neg h

lemma st_halfTerm_bd_zero {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (a : Fin k → Fin (2 * (n + 2 * k) + 1))
    (haB : (a ⟨k - 1, by omega⟩).val = 2 * (n + 2 * k)) :
    stHalfTerm n k a = 0 := by
  dsimp only [stHalfTerm]
  let B := n + 2 * k
  let r0 : Fin k := ⟨k - 1, by omega⟩
  let x : Fin n → Coeff n := fun i => variableAt (some i)
  have hdet : (Matrix.of fun r c : Fin k =>
      elementary x ((n : ℤ) - (2 * (k : ℤ) * (((a r).val : ℤ) - (B : ℤ)) + ((r.val : ℤ) + 1)) +
        ((c.val : ℤ) + 1)) -
      elementary x ((n : ℤ) - (2 * (k : ℤ) * (((a r).val : ℤ) - (B : ℤ)) + ((r.val : ℤ) + 1)) -
        ((c.val : ℤ) + 1))).det = 0 := by
    refine det_zero_of_row_zero _ r0 fun c => ?_
    have hy0 : ((a r0).val : ℤ) - (B : ℤ) = (B : ℤ) := by
      dsimp only [r0, B]; omega
    have hc_le : (c.val : ℤ) + 1 ≤ k := by have := c.isLt; omega
    have hk_ge : (1 : ℤ) ≤ k := by exact_mod_cast hk
    have hmul : 2 * (B : ℤ) ≤ 2 * (k : ℤ) * (B : ℤ) := by nlinarith
    have hB_eq : (B : ℤ) = (n : ℤ) + 2 * (k : ℤ) := by omega
    have hr0_val : (r0.val : ℤ) + 1 = k := by dsimp [r0]; omega
    have hlt1 : (n : ℤ) - (2 * (k : ℤ) * (((a r0).val : ℤ) - (B : ℤ)) + ((r0.val : ℤ) + 1)) +
        ((c.val : ℤ) + 1) < 0 := by
      rw [hy0, hr0_val]; linarith
    have hlt2 : (n : ℤ) - (2 * (k : ℤ) * (((a r0).val : ℤ) - (B : ℤ)) + ((r0.val : ℤ) + 1)) -
        ((c.val : ℤ) + 1) < 0 := by
      rw [hy0, hr0_val]; linarith
    simp [elementary_eq_zero_of_lt x hlt1, elementary_eq_zero_of_lt x hlt2]
  rw [hdet, mul_zero]

lemma st_involution_halving {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    [DecidablePred (fun a : Fin k → Fin (2 * (n + 2 * k) + 1) =>
      Even (∑ r : Fin k, (((a r).val : ℤ) - ((n + 2 * k : ℕ) : ℤ))))] :
    (∑ a ∈ Finset.univ.filter (fun a : Fin k → Fin (2 * (n + 2 * k) + 1) =>
        0 ≤ (((a ⟨k - 1, by omega⟩).val : ℤ) - ((n + 2 * k : ℕ) : ℤ))),
      stSign n k a * stHalfTerm n k a) =
    ∑ a ∈ Finset.univ.filter (fun a : Fin k → Fin (2 * (n + 2 * k) + 1) =>
      Even (∑ r : Fin k, (((a r).val : ℤ) - ((n + 2 * k : ℕ) : ℤ)))), stHalfTerm n k a := by
  let B := n + 2 * k
  let r0 : Fin k := ⟨k - 1, by omega⟩
  let x : Fin n → Coeff n := fun i => variableAt (some i)
  have hx := x_ne_zero (n := n)
  let lowBox : Finset (Fin k → Fin (2 * B + 1)) :=
    Finset.univ.filter fun a => (a r0).val < 2 * B
  let halfPosBox : Finset (Fin k → Fin (2 * B + 1)) :=
    lowBox.filter fun a => 0 ≤ (((a r0).val : ℤ) - (B : ℤ))
  let negBox : Finset (Fin k → Fin (2 * B + 1)) :=
    lowBox.filter fun a => (((a r0).val : ℤ) - (B : ℤ)) < 0
  have hpos_eq : (∑ a ∈ Finset.univ.filter (fun a : Fin k → Fin (2 * B + 1) =>
      0 ≤ (((a r0).val : ℤ) - (B : ℤ))), stSign n k a * stHalfTerm n k a) =
      ∑ a ∈ halfPosBox, stSign n k a * stHalfTerm n k a := by
    refine (Finset.sum_subset (fun a ha => by
        rw [Finset.mem_filter] at ha ⊢
        exact ⟨Finset.mem_univ _, ha.2⟩) ?_).symm
    intro a ha hnot
    rw [Finset.mem_filter] at ha
    have haB : (a r0).val = 2 * B := by
      have hlt := (a r0).isLt
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ a, by omega⟩, ha.2⟩)
    rw [st_halfTerm_bd_zero hn hk a haB, mul_zero]
  let flipLast : (Fin k → Fin (2 * B + 1)) → (Fin k → Fin (2 * B + 1)) := fun a =>
    if h : (a r0).val < 2 * B then Function.update a r0 ⟨2 * B - 1 - (a r0).val, by omega⟩
    else a
  have hflip_lt : ∀ a, (a r0).val < 2 * B → (flipLast a r0).val = 2 * B - 1 - (a r0).val := by
    intro a hlt
    simp [flipLast, hlt, Fin.val_mk]
  have hflip_inv : ∀ a, (a r0).val < 2 * B → flipLast (flipLast a) = a := by
    intro a hlt
    have hlt2 : (flipLast a r0).val < 2 * B := by rw [hflip_lt a hlt]; omega
    ext r
    by_cases hr : r = r0
    · subst hr
      have hlt2' : 2 * B - 1 - (a r0).val < 2 * B := by omega
      simp only [flipLast, dif_pos hlt, Function.update_self, Fin.val_mk, dif_pos hlt2']
      omega
    · have hlt2' : 2 * B - 1 - (a r0).val < 2 * B := by omega
      simp only [flipLast, dif_pos hlt, Function.update_self, Fin.val_mk, dif_pos hlt2',
        Function.update_of_ne hr]
  have hflip_y0 : ∀ a, (a r0).val < 2 * B →
      (((flipLast a r0).val : ℤ) - (B : ℤ)) = -1 - (((a r0).val : ℤ) - (B : ℤ)) := by
    intro a hlt
    rw [hflip_lt a hlt]; omega
  have hflip_yr : ∀ a r, (a r0).val < 2 * B → r ≠ r0 →
      flipLast a r = a r := fun a r hlt hne => by
    simp [flipLast, hlt, hne]
  have hflip_sum : ∀ a, (a r0).val < 2 * B →
      (∑ r : Fin k, (((flipLast a r).val : ℤ) - (B : ℤ))) =
        (∑ r : Fin k, (((a r).val : ℤ) - (B : ℤ))) - 2 * (((a r0).val : ℤ) - (B : ℤ)) - 1 := by
    intro a hlt
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r0),
      ← Finset.add_sum_erase Finset.univ (fun r => ((a r).val : ℤ) - (B : ℤ)) (Finset.mem_univ r0)]
    have hrest : (∑ r ∈ Finset.univ.erase r0, (((flipLast a r).val : ℤ) - (B : ℤ))) =
        ∑ r ∈ Finset.univ.erase r0, (((a r).val : ℤ) - (B : ℤ)) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [hflip_yr a r hlt (Finset.ne_of_mem_erase hr)]
    rw [hrest, hflip_y0 a hlt]
    ring
  have hflip_par : ∀ a, (a r0).val < 2 * B →
      (Even (∑ r : Fin k, (((flipLast a r).val : ℤ) - (B : ℤ))) ↔
        ¬ Even (∑ r : Fin k, (((a r).val : ℤ) - (B : ℤ)))) := by
    intro a hlt
    rw [hflip_sum a hlt]
    have hev2 : Even (2 * (((a r0).val : ℤ) - (B : ℤ))) := even_two_mul _
    have hno1 : ¬ Even (1 : ℤ) := by decide
    constructor
    · intro h hev
      have h1 : Even ((∑ r, (((a r).val : ℤ) - (B : ℤ))) - 2 * (((a r0).val : ℤ) - (B : ℤ))) :=
        hev.sub hev2
      have h2 : Even (1 : ℤ) := by
        simpa using h1.sub h
      exact hno1 h2
    · intro hnev
      have ho : Odd (∑ r, (((a r).val : ℤ) - (B : ℤ))) := Int.not_even_iff_odd.mp hnev
      have ho1 : Odd (1 : ℤ) := by decide
      have : Odd ((∑ r, (((a r).val : ℤ) - (B : ℤ))) - 2 * (((a r0).val : ℤ) - (B : ℤ))) :=
        ho.sub_even hev2
      exact this.sub_odd ho1
  have hflip_sgn : ∀ a, (a r0).val < 2 * B → stSign n k (flipLast a) = - stSign n k a := by
    intro a hlt
    by_cases he : Even (∑ r : Fin k, (((a r).val : ℤ) - (B : ℤ)))
    · have hne : ¬ Even (∑ r : Fin k, (((flipLast a r).val : ℤ) - (B : ℤ))) :=
        fun h => ((hflip_par a hlt).mp h) he
      rw [stSign_of_not_even hne, stSign_of_even he]
    · have he' : Even (∑ r : Fin k, (((flipLast a r).val : ℤ) - (B : ℤ))) :=
        (hflip_par a hlt).mpr he
      rw [stSign_of_even he', stSign_of_not_even he]; ring
  have hflip_ht : ∀ a, (a r0).val < 2 * B → stHalfTerm n k (flipLast a) = - stHalfTerm n k a := by
    intro a hlt
    dsimp only [stHalfTerm]
    have hexp : (∑ r : Fin k, ((k : ℤ) * (((flipLast a r).val : ℤ) - (B : ℤ)) ^ 2 +
          ((r.val : ℤ) + 1) * (((flipLast a r).val : ℤ) - (B : ℤ)))) =
        ∑ r : Fin k, ((k : ℤ) * (((a r).val : ℤ) - (B : ℤ)) ^ 2 +
          ((r.val : ℤ) + 1) * (((a r).val : ℤ) - (B : ℤ))) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r0),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r0)]
      have hrest : (∑ r ∈ Finset.univ.erase r0, ((k : ℤ) * (((flipLast a r).val : ℤ) - (B : ℤ)) ^ 2 +
            ((r.val : ℤ) + 1) * (((flipLast a r).val : ℤ) - (B : ℤ)))) =
          ∑ r ∈ Finset.univ.erase r0, ((k : ℤ) * (((a r).val : ℤ) - (B : ℤ)) ^ 2 +
            ((r.val : ℤ) + 1) * (((a r).val : ℤ) - (B : ℤ))) :=
        Finset.sum_congr rfl fun r hr => by rw [hflip_yr a r hlt (Finset.ne_of_mem_erase hr)]
      have hr0_val : (r0.val : ℤ) + 1 = k := by dsimp [r0]; omega
      rw [hrest, hflip_y0 a hlt, hr0_val]
      ring
    have hmat : (Matrix.of fun r c : Fin k =>
          elementary x ((n : ℤ) - (2 * (k : ℤ) * (((flipLast a r).val : ℤ) - (B : ℤ)) +
            ((r.val : ℤ) + 1)) + ((c.val : ℤ) + 1)) -
          elementary x ((n : ℤ) - (2 * (k : ℤ) * (((flipLast a r).val : ℤ) - (B : ℤ)) +
            ((r.val : ℤ) + 1)) - ((c.val : ℤ) + 1))) =
        Matrix.of fun r c : Fin k => (if r = r0 then (-1 : Coeff n) else 1) *
          (elementary x ((n : ℤ) - (2 * (k : ℤ) * (((a r).val : ℤ) - (B : ℤ)) +
            ((r.val : ℤ) + 1)) + ((c.val : ℤ) + 1)) -
          elementary x ((n : ℤ) - (2 * (k : ℤ) * (((a r).val : ℤ) - (B : ℤ)) +
            ((r.val : ℤ) + 1)) - ((c.val : ℤ) + 1))) := by
      ext r c
      dsimp only [Matrix.of_apply]
      by_cases hr : r = r0
      · subst hr
        rw [if_pos rfl, hflip_y0 a hlt]
        have hr0_val : (r0.val : ℤ) + 1 = k := by dsimp [r0]; omega
        have h1 : (n : ℤ) - (2 * (k : ℤ) * (-1 - (((a r0).val : ℤ) - (B : ℤ))) +
              ((r0.val : ℤ) + 1)) + ((c.val : ℤ) + 1) =
            (n : ℤ) + (2 * (k : ℤ) * (((a r0).val : ℤ) - (B : ℤ)) +
              ((r0.val : ℤ) + 1) + ((c.val : ℤ) + 1)) := by rw [hr0_val]; ring
        have h2 : (n : ℤ) - (2 * (k : ℤ) * (-1 - (((a r0).val : ℤ) - (B : ℤ))) +
              ((r0.val : ℤ) + 1)) - ((c.val : ℤ) + 1) =
            (n : ℤ) + (2 * (k : ℤ) * (((a r0).val : ℤ) - (B : ℤ)) +
              ((r0.val : ℤ) + 1) - ((c.val : ℤ) + 1)) := by rw [hr0_val]; ring
        rw [h1, h2, elementary_symm x hx, elementary_symm x hx]
        have h3 : (n : ℤ) - (2 * (k : ℤ) * (((a r0).val : ℤ) - (B : ℤ)) +
              ((r0.val : ℤ) + 1) + ((c.val : ℤ) + 1)) =
            (n : ℤ) - (2 * (k : ℤ) * (((a r0).val : ℤ) - (B : ℤ)) +
              ((r0.val : ℤ) + 1)) - ((c.val : ℤ) + 1) := by ring
        have h4 : (n : ℤ) - (2 * (k : ℤ) * (((a r0).val : ℤ) - (B : ℤ)) +
              ((r0.val : ℤ) + 1) - ((c.val : ℤ) + 1)) =
            (n : ℤ) - (2 * (k : ℤ) * (((a r0).val : ℤ) - (B : ℤ)) +
              ((r0.val : ℤ) + 1)) + ((c.val : ℤ) + 1) := by ring
        rw [h3, h4]; ring
      · rw [if_neg hr, one_mul, hflip_yr a r hlt hr]
    rw [hexp, hmat, det_mul_row_diag]
    have hprod : (∏ r : Fin k, if r = r0 then (-1 : Coeff n) else 1) = -1 := by
      simp [Finset.prod_ite, Finset.filter_eq]
    rw [hprod]; ring
  have hsplit_low : (∑ a ∈ lowBox, stSign n k a * stHalfTerm n k a) =
      (∑ a ∈ halfPosBox, stSign n k a * stHalfTerm n k a) + ∑ a ∈ negBox, stSign n k a * stHalfTerm n k a := by
    have hunion : lowBox = halfPosBox ∪ negBox := by
      ext a
      simp only [lowBox, halfPosBox, negBox, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hdisj : Disjoint halfPosBox negBox := by
      rw [Finset.disjoint_filter]
      intro a _ h1 h2; omega
    rw [hunion, Finset.sum_union hdisj]
  have hpos_neg : (∑ a ∈ negBox, stSign n k a * stHalfTerm n k a) =
      ∑ a ∈ halfPosBox, stSign n k a * stHalfTerm n k a := by
    refine (Finset.sum_bij (fun a _ => flipLast a) ?_ ?_ ?_ ?_).symm
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      have hlt : (a r0).val < 2 * B := (Finset.mem_filter.mp ha.1).2
      have hlt2 : (flipLast a r0).val < 2 * B := by rw [hflip_lt a hlt]; omega
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt2⟩, by rw [hflip_y0 a hlt]; omega⟩
    · intro a1 ha1 a2 ha2 heq
      have h1 : (a1 r0).val < 2 * B := (Finset.mem_filter.mp (Finset.mem_filter.mp ha1).1).2
      have h2 : (a2 r0).val < 2 * B := (Finset.mem_filter.mp (Finset.mem_filter.mp ha2).1).2
      rw [← hflip_inv a1 h1, ← hflip_inv a2 h2, heq]
    · intro b hb
      rw [Finset.mem_filter] at hb
      have hlt : (b r0).val < 2 * B := (Finset.mem_filter.mp hb.1).2
      have hlt2 : (flipLast b r0).val < 2 * B := by rw [hflip_lt b hlt]; omega
      refine ⟨flipLast b, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt2⟩,
        by rw [hflip_y0 b hlt]; linarith [hb.2]⟩, hflip_inv b hlt⟩
    · intro a ha
      have hlt : (a r0).val < 2 * B := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
      rw [hflip_sgn a hlt, hflip_ht a hlt]; ring
  let evenLow : Finset (Fin k → Fin (2 * B + 1)) :=
    lowBox.filter fun a => Even (∑ r : Fin k, (((a r).val : ℤ) - (B : ℤ)))
  let oddLow : Finset (Fin k → Fin (2 * B + 1)) :=
    lowBox.filter fun a => ¬ Even (∑ r : Fin k, (((a r).val : ℤ) - (B : ℤ)))
  have hsplit_ev : (∑ a ∈ lowBox, stSign n k a * stHalfTerm n k a) =
      (∑ a ∈ evenLow, stHalfTerm n k a) - ∑ a ∈ oddLow, stHalfTerm n k a := by
    have hunion : lowBox = evenLow ∪ oddLow := by
      ext a
      simp only [lowBox, evenLow, oddLow, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hdisj : Disjoint evenLow oddLow := by
      rw [Finset.disjoint_filter]
      intro a _ h1 h2; exact h2 h1
    have h1' : (∑ a ∈ evenLow, stSign n k a * stHalfTerm n k a) = ∑ a ∈ evenLow, stHalfTerm n k a := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mem_filter] at ha
      rw [stSign_of_even ha.2, one_mul]
    have h2' : (∑ a ∈ oddLow, stSign n k a * stHalfTerm n k a) = - ∑ a ∈ oddLow, stHalfTerm n k a := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mem_filter] at ha
      rw [stSign_of_not_even ha.2]; ring
    rw [hunion, Finset.sum_union hdisj, h1', h2', sub_eq_add_neg]
  have hev_odd : - (∑ a ∈ oddLow, stHalfTerm n k a) = ∑ a ∈ evenLow, stHalfTerm n k a := by
    rw [← Finset.sum_neg_distrib]
    refine (Finset.sum_bij (fun a _ => flipLast a) ?_ ?_ ?_ ?_).symm
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      have hlt : (a r0).val < 2 * B := (Finset.mem_filter.mp ha.1).2
      have hlt2 : (flipLast a r0).val < 2 * B := by rw [hflip_lt a hlt]; omega
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt2⟩, fun h => (hflip_par a hlt).mp h ha.2⟩
    · intro a1 ha1 a2 ha2 heq
      have h1 : (a1 r0).val < 2 * B := (Finset.mem_filter.mp (Finset.mem_filter.mp ha1).1).2
      have h2 : (a2 r0).val < 2 * B := (Finset.mem_filter.mp (Finset.mem_filter.mp ha2).1).2
      rw [← hflip_inv a1 h1, ← hflip_inv a2 h2, heq]
    · intro b hb
      rw [Finset.mem_filter] at hb
      have hlt : (b r0).val < 2 * B := (Finset.mem_filter.mp hb.1).2
      have hlt2 : (flipLast b r0).val < 2 * B := by rw [hflip_lt b hlt]; omega
      have hev : Even (∑ r : Fin k, (((flipLast b r).val : ℤ) - (B : ℤ))) := by
        have hp := (hflip_par b hlt).mpr hb.2
        simpa using hp
      refine ⟨flipLast b, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt2⟩, hev⟩,
        hflip_inv b hlt⟩
    · intro a ha
      have hlt : (a r0).val < 2 * B := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
      rw [hflip_ht a hlt]; ring
  have hev_all : (∑ a ∈ evenLow, stHalfTerm n k a) =
      ∑ a ∈ Finset.univ.filter (fun a : Fin k → Fin (2 * B + 1) =>
        Even (∑ r : Fin k, (((a r).val : ℤ) - (B : ℤ)))), stHalfTerm n k a := by
    refine Finset.sum_subset (fun a ha => by
        rw [Finset.mem_filter] at ha ⊢
        exact ⟨Finset.mem_univ _, ha.2⟩) ?_
    intro a ha hnot
    rw [Finset.mem_filter] at ha
    have haB : (a r0).val = 2 * B := by
      have hlt := (a r0).isLt
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ a, by omega⟩, ha.2⟩)
    exact st_halfTerm_bd_zero hn hk a haB
  have h2_pos : (2 : Coeff n) * ∑ a ∈ halfPosBox, stSign n k a * stHalfTerm n k a =
      (2 : Coeff n) * ∑ a ∈ evenLow, stHalfTerm n k a := by
    calc (2 : Coeff n) * ∑ a ∈ halfPosBox, stSign n k a * stHalfTerm n k a
      _ = ∑ a ∈ lowBox, stSign n k a * stHalfTerm n k a := by rw [hsplit_low, hpos_neg]; ring
      _ = (2 : Coeff n) * ∑ a ∈ evenLow, stHalfTerm n k a := by
        rw [hsplit_ev, sub_eq_add_neg, hev_odd]; ring
  have htwo : (2 : Coeff n) ≠ 0 := two_ne_zero
  rw [hpos_eq, mul_left_cancel₀ htwo h2_pos, hev_all]

lemma noodle_st_final {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    let t : Coeff n := variableAt none
    let x : Fin n → Coeff n := fun i => variableAt (some i)
    hallLittlewoodC t t x k = determinantSum t x k (k : ℤ) true := by
  intro t x
  have hx := x_ne_zero (n := n)
  let B := n + 2 * k
  let r0 : Fin k := ⟨k - 1, by omega⟩
  have h1 : hallLittlewoodC t t x k =
      ∑ a ∈ Finset.univ.filter (fun a : Fin k → Fin (2 * B + 1) =>
          0 ≤ (((a r0).val : ℤ) - (B : ℤ))),
        stSign n k a * stHalfTerm n k a := by
    rw [noodle_doodle_st hn k hk, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [stHalfTerm]
    let y : Fin k → ℤ := fun r => ((a r).val : ℤ) - (B : ℤ)
    by_cases hy0 : 0 ≤ y r0
    · have hc_in : ∀ r : Fin k, y r < 0 → r.val + 1 < k := fun r hneg => by
        by_contra hge
        have hreq : r = r0 := Fin.ext (by have := r.isLt; dsimp only [r0]; omega)
        rw [hreq] at hneg
        exact absurd hy0 (not_le_of_gt hneg)
      have hflip := orth_mat_flip_neg_rows x hx (K0 := k) (fun r => by have := r.isLt; omega) y
      have hev := neg_one_pow_sum_natAbs_eq_of_even_iff (R := Coeff n) y
      have hy_sgn : (-1 : Coeff n) ^ (∑ r : Fin k, (y r).natAbs) = stSign n k a := by
        by_cases hp : Even (∑ r : Fin k, y r)
        · rw [hev.1 hp, stSign_of_even hp]
        · rw [hev.2 hp, stSign_of_not_even hp]
      by_cases hadm : ∀ r : Fin k, 0 ≤ rootVal k ⟨r.val + 1, by omega⟩ (y r) ∧
          rootVal k ⟨r.val + 1, by omega⟩ (y r) ≤ (k : ℤ) + (n : ℤ)
      · rw [if_pos ⟨hy0, hadm⟩, if_pos hy0, pow_add, hy_sgn]
        calc _ = stSign n k a *
              (t ^ (∑ r : Fin k, ((k : ℤ) * (y r) ^ 2 + ((r.val : ℤ) + 1) * y r)) *
                ((-1 : Coeff n) ^ ((Finset.univ.filter fun r : Fin k => y r < 0).card) *
                  (Matrix.of fun r c : Fin k =>
                    elementary x ((n : ℤ) - rootVal k ⟨r.val + 1, by omega⟩ (y r) + ((c.val : ℤ) + 1)) -
                    elementary x ((n : ℤ) - rootVal k ⟨r.val + 1, by omega⟩ (y r) - ((c.val : ℤ) + 1))).det)) := by ring
          _ = _ := by rw [hflip]
      · rw [if_neg (fun h => hadm h.2), if_pos hy0]
        have hzero := rootVal_det_eq_zero_of_not_adm hk x (fun r => by have := r.isLt; omega)
          y hc_in hadm
        have hzero2 : (Matrix.of fun r c : Fin k =>
            elementary x ((n : ℤ) - (2 * (k : ℤ) * y r + ((r.val : ℤ) + 1)) + ((c.val : ℤ) + 1)) -
            elementary x ((n : ℤ) - (2 * (k : ℤ) * y r + ((r.val : ℤ) + 1)) - ((c.val : ℤ) + 1))).det = 0 := by
          rw [← hflip, hzero, mul_zero]
        dsimp only [y] at hzero2
        rw [hzero2, mul_zero, mul_zero]
    · rw [if_neg (fun h => hy0 h.1), if_neg hy0]
  let := Classical.decPred (fun a : Fin k → Fin (2 * (n + 2 * k) + 1) =>
    Even (∑ r : Fin k, (((a r).val : ℤ) - ((n + 2 * k : ℕ) : ℤ))))
  let := Classical.decPred (fun a : Fin k → Fin (2 * (n + 2 * k) + 1) =>
    true = false ∨ Even (∑ r : Fin k, (((a r).val : ℤ) - ((n + 2 * k : ℕ) : ℤ))))
  rw [h1, st_involution_halving hn hk]
  have h4 := halfTerm_eq_determinantSum hn hk (k : ℤ) true
  dsimp only at h4
  have hfilt :
      (Finset.univ.filter (fun a : Fin k → Fin (2 * (n + 2 * k) + 1) =>
        true = false ∨ Even (∑ r : Fin k, (((a r).val : ℤ) - ((n + 2 * k : ℕ) : ℤ))))) =
      Finset.univ.filter (fun a : Fin k → Fin (2 * (n + 2 * k) + 1) =>
        Even (∑ r : Fin k, (((a r).val : ℤ) - ((n + 2 * k : ℕ) : ℤ)))) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.true_eq_false, false_or]
  rw [← hfilt]
  simpa only [stHalfTerm] using h4

theorem arxiv_2511_17034_sol : ∀ n : ℕ, 0 < n → ∀ k : ℕ,
    let t : Coeff n := variableAt none
    let x : Fin n → Coeff n := fun i => variableAt (some i)
    hallLittlewoodC t 0 x k = determinantSum t x k ((k : ℤ) + 1) false ∧
      hallLittlewoodC t t x k = determinantSum t x k (k : ℤ) true := by
  intro n hn k t x
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h_ds : ∀ halfPeriod : ℤ, ∀ req : Bool, determinantSum t x 0 halfPeriod req = 1 := by
      intro halfPeriod req
      unfold determinantSum
      have hu : ∀ f : Fin 0 → Fin (2 * (n + 2 * 0) + 1), f = Fin.elim0 :=
        fun f => funext fun r => Fin.elim0 r
      rw [Finset.sum_eq_single Fin.elim0 (fun b _ hne => absurd (hu b) hne)
        (fun h => absurd (Finset.mem_univ _) h)]
      cases req
      · dsimp only
        rw [if_neg (by simp)]
        change (Matrix.of _).det = 1
        rw [Matrix.det_apply]; simp
      · dsimp only
        rw [if_neg (by simp [Finset.univ_eq_empty])]
        change (Matrix.of _).det = 1
        rw [Matrix.det_apply]; simp
    have hhl0 : ∀ s : Coeff n, hallLittlewoodC t s x 0 = 1 := by
      intro s
      simp [hallLittlewoodC]
    exact ⟨by rw [hhl0 0, h_ds], by rw [hhl0 t, h_ds]⟩
  · exact ⟨noodle_s0_final hn hk, noodle_st_final hn hk⟩

end FinalBridge


end OMA_2511_17034

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_17034.main :=
  OMA_2511_17034.arxiv_2511_17034_sol
