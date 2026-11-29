import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H1_R1
import Mathlib

/-!
# Generalized von Neumann in `ZMod (6 N + 1)` for a `4`-AP-free `A ⊆ [0, N)` (step `H2`)

For `A ⊆ [0, N)` without nontrivial four-term progressions, `64 N^2 ≤ |A|^3`, and
`f = 1_A - (|A| / N) 1_[0, N)` on `ZMod (6 N + 1)`: `|A|^32 ≤ 2^60 N^28 U³(f)`.

Proof. `gvn`: for weights bounded by one with square sum at most `S`, on forms whose coefficients differ from
the coefficient of `g` by units, `(|Λ| / (S m))^(2^n) ≤ cube n g / (S m^n)` (Cauchy-Schwarz induction on the
number `n` of other forms). `telescope` writes `Λ(1_A) - Λ(α 1_I)` (`I = [0, N)`, `α = |A| / N`) as four counts
`T_j`, each with `f` in one position and weights `1_A` or `α 1_I`, which have square sum at most `N`.
`no_wrap`: a progression of `ZMod (6 N + 1)` inside `[0, N)` is a progression of integers, so
`Λ(1_A) ≤ |A| ≤ |A|^4 / (64 N^2)`. `Λ(α 1_I) ≥ α^4 N^2 / 6` by counting the pairs `x + 3 d < N`. Hence some
`|T_j| ≥ (29 / 768) |A|^4 / N^2`, and `gvn` with `S = N`, `m = 6 N + 1 ≤ 7 N` and three other forms gives
`|T_j|^8 ≤ 7^5 N^12 U³(f)`. Finally `7^5 (768 / 29)^8 ≤ 2^60`.

`consEquiv`, `cube`, `Lam`, `lam_sq_le`, `gvn` and `telescope` adapt the ones of my merged proof of
`Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H2.R1.H1` from a prime modulus to any modulus.
-/

namespace E142U3ZMod

/-- `G × G^n ≃ G^(n+1)` by `Fin.cons`. -/
def consEquiv (n : ℕ) (β : Type*) : (β × (Fin n → β)) ≃ (Fin (n + 1) → β) where
  toFun q := Fin.cons q.1 q.2
  invFun f := (f 0, fun j => f j.succ)
  left_inv q := by
    refine Prod.ext ?_ ?_
    · simp
    · funext j
      simp
  right_inv f := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

section General

variable {m : ℕ} [NeZero m]

/-- The (unnormalized) `U^n` cube sum. -/
noncomputable def cube (n : ℕ) (g : ZMod m → ℝ) : ℝ :=
  ∑ x : ZMod m, ∑ h : Fin n → ZMod m, ∏ ω : Fin n → Bool,
    g (x + ∑ j : Fin n, if ω j = true then h j else 0)

lemma cube_zero (g : ZMod m → ℝ) : cube 0 g = ∑ x : ZMod m, g x := by
  simp [cube]

lemma cube_succ (n : ℕ) (g : ZMod m → ℝ) :
    cube (n + 1) g = ∑ t : ZMod m, cube n (fun y => g y * g (y + t)) := by
  unfold cube
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have key : ∀ (t : ZMod m) (h : Fin n → ZMod m),
      ∏ ω : Fin (n + 1) → Bool,
        g (x + ∑ j : Fin (n + 1),
          if ω j = true then (Fin.cons t h : Fin (n + 1) → ZMod m) j else 0) =
      ∏ ω : Fin n → Bool,
        (g (x + ∑ j : Fin n, if ω j = true then h j else 0) *
          g (x + (∑ j : Fin n, if ω j = true then h j else 0) + t)) := by
    intro t h
    rw [← Equiv.prod_comp (consEquiv n Bool), Fintype.prod_prod_type, Fintype.prod_bool,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ω _ => ?_
    have e1 : ∀ b : Bool, ∑ j : Fin (n + 1),
        (if (consEquiv n Bool (b, ω)) j = true then (Fin.cons t h : Fin (n + 1) → ZMod m) j else 0) =
        (if b = true then t else 0) + ∑ j : Fin n, if ω j = true then h j else 0 := by
      intro b
      rw [Fin.sum_univ_succ]
      simp [consEquiv]
    rw [e1 true, e1 false]
    simp only [if_true, Bool.false_eq_true, if_false, zero_add]
    rw [mul_comm]
    congr 2
    abel
  rw [← Equiv.sum_comp (consEquiv n (ZMod m)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun h _ => ?_
  exact key t h

/-- The count along the forms `x + c d` (weight `g`) and `x + a i d` (weights `f i`, `i ∈ s`). -/
noncomputable def Lam {ι : Type*} (s : Finset ι) (a : ι → ZMod m) (c : ZMod m)
    (g : ZMod m → ℝ) (f : ι → ZMod m → ℝ) : ℝ :=
  ∑ x : ZMod m, ∑ d : ZMod m, g (x + c * d) * ∏ i ∈ s, f i (x + a i * d)

/-- One Cauchy-Schwarz step: remove the form `i0` and differentiate all the others. -/
lemma lam_sq_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ZMod m) (c : ZMod m)
    (g : ZMod m → ℝ) (f : ι → ZMod m → ℝ) (i0 : ι) (hi0 : i0 ∈ s)
    (S : ℝ) (hf : ∑ y : ZMod m, (f i0 y) ^ 2 ≤ S) :
    (Lam s a c g f) ^ 2 ≤ S * ∑ h : ZMod m,
      Lam (s.erase i0) (fun i => a i - a i0) (c - a i0)
        (fun y => g y * g (y + (c - a i0) * h))
        (fun i y => f i y * f i (y + (a i - a i0) * h)) := by
  obtain ⟨G, hG⟩ : ∃ G : ZMod m → ZMod m → ℝ, ∀ x d, G x d =
      g (x + (c - a i0) * d) * ∏ i ∈ s.erase i0, f i (x + (a i - a i0) * d) :=
    ⟨_, fun _ _ => rfl⟩
  have h1 : Lam s a c g f = ∑ x : ZMod m, f i0 x * ∑ d : ZMod m, G x d := by
    calc Lam s a c g f
        = ∑ d : ZMod m, ∑ x : ZMod m, g (x + c * d) * ∏ i ∈ s, f i (x + a i * d) := by
          unfold Lam
          exact Finset.sum_comm
      _ = ∑ d : ZMod m, ∑ x : ZMod m, f i0 x * G x d := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [← Equiv.sum_comp (Equiv.subRight (a i0 * d))]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [Equiv.subRight_apply, hG]
          rw [← Finset.mul_prod_erase s _ hi0]
          have e1 : x - a i0 * d + c * d = x + (c - a i0) * d := by ring
          have e2 : x - a i0 * d + a i0 * d = x := by ring
          have e3 : ∀ i, x - a i0 * d + a i * d = x + (a i - a i0) * d := fun i => by ring
          simp only [e1, e2, e3]
          ring
      _ = ∑ x : ZMod m, f i0 x * ∑ d : ZMod m, G x d := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
  have h2 : (Lam s a c g f) ^ 2 ≤
      (∑ x : ZMod m, (f i0 x) ^ 2) * ∑ x : ZMod m, (∑ d : ZMod m, G x d) ^ 2 := by
    rw [h1]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h4 : ∑ x : ZMod m, (∑ d : ZMod m, G x d) ^ 2 = ∑ h : ZMod m,
      Lam (s.erase i0) (fun i => a i - a i0) (c - a i0)
        (fun y => g y * g (y + (c - a i0) * h))
        (fun i y => f i y * f i (y + (a i - a i0) * h)) := by
    unfold Lam
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [sq, Finset.sum_mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Equiv.sum_comp (Equiv.addLeft d)]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [Equiv.coe_addLeft, hG]
    rw [Finset.prod_mul_distrib]
    have e1 : x + (c - a i0) * (d + h) = x + (c - a i0) * d + (c - a i0) * h := by ring
    have e3 : ∀ i, x + (a i - a i0) * (d + h) = x + (a i - a i0) * d + (a i - a i0) * h :=
      fun i => by ring
    simp only [e1, e3]
    ring
  have h5 : (0 : ℝ) ≤ ∑ x : ZMod m, (∑ d : ZMod m, G x d) ^ 2 :=
    Finset.sum_nonneg fun x _ => sq_nonneg _
  calc (Lam s a c g f) ^ 2
      ≤ (∑ x : ZMod m, (f i0 x) ^ 2) * ∑ x : ZMod m, (∑ d : ZMod m, G x d) ^ 2 := h2
    _ ≤ S * ∑ x : ZMod m, (∑ d : ZMod m, G x d) ^ 2 := mul_le_mul_of_nonneg_right hf h5
    _ = _ := by rw [h4]

/-- Generalized von Neumann with `ℓ²` mass `S`: `n + 1` weights bounded by one, each of square sum at most
`S`, on forms whose coefficient differs from the coefficient of `g` by a unit. -/
theorem gvn {ι : Type*} [DecidableEq ι] (S : ℝ) (hS : 0 < S) :
    ∀ (n : ℕ) (s : Finset ι), s.card = n + 1 →
    ∀ (a : ι → ZMod m) (c : ZMod m) (g : ZMod m → ℝ) (f : ι → ZMod m → ℝ),
      (∀ i ∈ s, ∀ y, |f i y| ≤ 1) → (∀ i ∈ s, ∑ y : ZMod m, (f i y) ^ 2 ≤ S) →
      (∀ i ∈ s, IsUnit (c - a i)) →
      (|Lam s a c g f| / (S * (m : ℝ))) ^ (2 ^ (n + 1)) ≤
        cube (n + 1) g / (S * (m : ℝ) ^ (n + 1)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_neZero m
  have hS' : S ≠ 0 := hS.ne'
  have hm' : (m : ℝ) ≠ 0 := hm0.ne'
  have hSm : 0 < S * (m : ℝ) := mul_pos hS hm0
  intro n
  induction n with
  | zero =>
    intro s hs a c g f hf hsq hunit
    obtain ⟨i0, hi0⟩ : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, hu⟩ := hunit i0 hi0
    have hcs := lam_sq_le s a c g f i0 hi0 S (hsq i0 hi0)
    have hempty : s.erase i0 = ∅ :=
      Finset.card_eq_zero.mp (by rw [Finset.card_erase_of_mem hi0]; omega)
    have hL : ∀ h : ZMod m, Lam (s.erase i0) (fun i => a i - a i0) (c - a i0)
        (fun y => g y * g (y + (c - a i0) * h))
        (fun i y => f i y * f i (y + (a i - a i0) * h)) =
        (m : ℝ) * ∑ y : ZMod m, g y * g (y + (c - a i0) * h) := by
      intro h
      unfold Lam
      rw [hempty, Finset.sum_comm]
      simp only [Finset.prod_empty, mul_one]
      have hd : ∀ d : ZMod m,
          ∑ x : ZMod m, g (x + (c - a i0) * d) * g (x + (c - a i0) * d + (c - a i0) * h) =
            ∑ y : ZMod m, g y * g (y + (c - a i0) * h) := fun d =>
        Equiv.sum_comp (Equiv.addRight ((c - a i0) * d)) (fun y => g y * g (y + (c - a i0) * h))
      simp only [hd, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have hcube : cube 1 g = ∑ h : ZMod m, ∑ y : ZMod m, g y * g (y + (c - a i0) * h) := by
      rw [cube_succ]
      simp only [cube_zero]
      refine ((Equiv.sum_comp (Units.mulLeft u)
        (fun t => ∑ y : ZMod m, g y * g (y + t))).symm).trans ?_
      refine Finset.sum_congr rfl fun h _ => ?_
      show ∑ y : ZMod m, g y * g (y + (u : ZMod m) * h) = _
      rw [hu]
    simp only [hL] at hcs
    rw [← Finset.mul_sum, ← hcube] at hcs
    have e2 : (2 : ℕ) ^ (0 + 1) = 2 := by norm_num
    rw [e2, div_pow, sq_abs, div_le_div_iff₀ (pow_pos hSm 2) (mul_pos hS (pow_pos hm0 _))]
    calc Lam s a c g f ^ 2 * (S * (m : ℝ) ^ (0 + 1))
        ≤ (S * ((m : ℝ) * cube 1 g)) * (S * (m : ℝ) ^ (0 + 1)) :=
          mul_le_mul_of_nonneg_right hcs (mul_pos hS (pow_pos hm0 _)).le
      _ = cube (0 + 1) g * (S * (m : ℝ)) ^ 2 := by ring
  | succ n ih =>
    intro s hs a c g f hf hsq hunit
    obtain ⟨i0, hi0⟩ : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u, hu⟩ := hunit i0 hi0
    have hcs := lam_sq_le s a c g f i0 hi0 S (hsq i0 hi0)
    obtain ⟨L, hLdef⟩ : ∃ L : ZMod m → ℝ, ∀ h, L h =
        Lam (s.erase i0) (fun i => a i - a i0) (c - a i0)
          (fun y => g y * g (y + (c - a i0) * h))
          (fun i y => f i y * f i (y + (a i - a i0) * h)) := ⟨_, fun _ => rfl⟩
    simp only [← hLdef] at hcs
    have hih : ∀ h : ZMod m, (|L h| / (S * (m : ℝ))) ^ (2 ^ (n + 1)) ≤
        cube (n + 1) (fun y => g y * g (y + (c - a i0) * h)) / (S * (m : ℝ) ^ (n + 1)) := by
      intro h
      rw [hLdef]
      refine ih (s.erase i0) (by rw [Finset.card_erase_of_mem hi0]; omega) _ _ _ _ ?_ ?_ ?_
      · intro i hi y
        have hi' := Finset.mem_of_mem_erase hi
        rw [abs_mul]
        exact mul_le_one₀ (hf i hi' y) (abs_nonneg _) (hf i hi' _)
      · intro i hi
        have hi' := Finset.mem_of_mem_erase hi
        refine le_trans (Finset.sum_le_sum fun y _ => ?_) (hsq i hi')
        have h1 := abs_le.mp (hf i hi' (y + (a i - a i0) * h))
        have h2 : (f i (y + (a i - a i0) * h)) ^ 2 ≤ 1 := by nlinarith [h1.1, h1.2]
        calc (f i y * f i (y + (a i - a i0) * h)) ^ 2
            = (f i y) ^ 2 * (f i (y + (a i - a i0) * h)) ^ 2 := by ring
          _ ≤ (f i y) ^ 2 * 1 := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
          _ = (f i y) ^ 2 := mul_one _
      · intro i hi
        have e : c - a i0 - (a i - a i0) = c - a i := by ring
        rw [e]
        exact hunit i (Finset.mem_of_mem_erase hi)
    have hcube : cube (n + 1 + 1) g =
        ∑ h : ZMod m, cube (n + 1) (fun y => g y * g (y + (c - a i0) * h)) := by
      rw [cube_succ]
      refine ((Equiv.sum_comp (Units.mulLeft u)
        (fun t => cube (n + 1) (fun y => g y * g (y + t)))).symm).trans ?_
      refine Finset.sum_congr rfl fun h _ => ?_
      show cube (n + 1) (fun y => g y * g (y + (u : ZMod m) * h)) = _
      rw [hu]
    have hw : ∑ _h : ZMod m, (1 / (m : ℝ)) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      field_simp
    have hJ := Real.pow_arith_mean_le_arith_mean_pow (Finset.univ : Finset (ZMod m))
      (fun _ => 1 / (m : ℝ)) (fun h => |L h| / (S * (m : ℝ))) (fun _ _ => by positivity) hw
      (fun _ _ => div_nonneg (abs_nonneg _) hSm.le) (2 ^ (n + 1))
    have hbase : (|Lam s a c g f| / (S * (m : ℝ))) ^ 2 ≤
        ∑ h : ZMod m, 1 / (m : ℝ) * (|L h| / (S * (m : ℝ))) := by
      rw [div_pow, sq_abs, ← Finset.mul_sum, ← Finset.sum_div]
      have h5 : ∑ h : ZMod m, L h ≤ ∑ h : ZMod m, |L h| :=
        Finset.sum_le_sum fun h _ => le_abs_self _
      rw [div_le_iff₀ (pow_pos hSm 2)]
      calc Lam s a c g f ^ 2 ≤ S * ∑ h : ZMod m, L h := hcs
        _ ≤ S * ∑ h : ZMod m, |L h| := mul_le_mul_of_nonneg_left h5 hS.le
        _ = 1 / (m : ℝ) * ((∑ h : ZMod m, |L h|) / (S * (m : ℝ))) * (S * (m : ℝ)) ^ 2 := by
          field_simp
    calc (|Lam s a c g f| / (S * (m : ℝ))) ^ (2 ^ (n + 1 + 1))
        = ((|Lam s a c g f| / (S * (m : ℝ))) ^ 2) ^ (2 ^ (n + 1)) := by
          rw [← pow_mul]
          congr 1
          ring
      _ ≤ (∑ h : ZMod m, 1 / (m : ℝ) * (|L h| / (S * (m : ℝ)))) ^ (2 ^ (n + 1)) :=
          pow_le_pow_left₀ (by positivity) hbase _
      _ ≤ ∑ h : ZMod m, 1 / (m : ℝ) * (|L h| / (S * (m : ℝ))) ^ (2 ^ (n + 1)) := hJ
      _ ≤ ∑ h : ZMod m, 1 / (m : ℝ) *
            (cube (n + 1) (fun y => g y * g (y + (c - a i0) * h)) / (S * (m : ℝ) ^ (n + 1))) :=
          Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hih h) (by positivity)
      _ = cube (n + 1 + 1) g / (S * (m : ℝ) ^ (n + 1 + 1)) := by
          rw [hcube, Finset.sum_div]
          refine Finset.sum_congr rfl fun h _ => ?_
          field_simp
          ring

/-- A sum of a nonnegative function over `ZMod m` dominates the sum over the residues `0, …, K - 1`. -/
lemma sum_ge_range (K : ℕ) (hK : K ≤ m) (F : ZMod m → ℝ) (hF : ∀ y, 0 ≤ F y) :
    ∑ k ∈ Finset.range K, F (k : ZMod m) ≤ ∑ y : ZMod m, F y := by
  have hinj : ∀ a ∈ Finset.range K, ∀ b ∈ Finset.range K,
      ((a : ℕ) : ZMod m) = ((b : ℕ) : ZMod m) → a = b := by
    intro a ha b hb hab
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    have h := congrArg ZMod.val hab
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at h
  have himg : ∑ y ∈ (Finset.range K).image (fun k : ℕ => (k : ZMod m)), F y =
      ∑ k ∈ Finset.range K, F (k : ZMod m) := Finset.sum_image hinj
  rw [← himg]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun y _ _ => hF y)

end General

/-- Telescoping a difference of two products over `range k`. -/
lemma telescope (k : ℕ) (A B : ℕ → ℝ) :
    ∏ i ∈ Finset.range k, A i - ∏ i ∈ Finset.range k, B i =
      ∑ j ∈ Finset.range k, (A j - B j) *
        ∏ i ∈ (Finset.range k).erase j, (if i < j then A i else B i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.sum_range_succ]
    have h1 : ∀ j ∈ Finset.range k, (A j - B j) *
        ∏ i ∈ (Finset.range (k + 1)).erase j, (if i < j then A i else B i) =
        ((A j - B j) * ∏ i ∈ (Finset.range k).erase j, (if i < j then A i else B i)) * B k := by
      intro j hj
      have hjk : j < k := Finset.mem_range.mp hj
      have hset : (Finset.range (k + 1)).erase j = insert k ((Finset.range k).erase j) := by
        ext i
        simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_insert]
        omega
      have hnot : k ∉ (Finset.range k).erase j := by simp
      rw [hset, Finset.prod_insert hnot, if_neg (by omega)]
      ring
    have h2 : ∏ i ∈ (Finset.range (k + 1)).erase k, (if i < k then A i else B i) =
        ∏ i ∈ Finset.range k, A i := by
      have hset : (Finset.range (k + 1)).erase k = Finset.range k := by
        ext i
        simp only [Finset.mem_erase, Finset.mem_range]
        omega
      rw [hset]
      exact Finset.prod_congr rfl fun i hi => if_pos (Finset.mem_range.mp hi)
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ← ih, h2]
    ring


lemma sum_rot {ι : Type*} [Fintype ι] (G : ι → ι → ι → ι → ℝ) :
    ∑ x, ∑ h₁, ∑ h₂, ∑ h₃, G x h₁ h₂ h₃ = ∑ h₃, ∑ x, ∑ h₁, ∑ h₂, G x h₁ h₂ h₃ := by
  calc ∑ x, ∑ h₁, ∑ h₂, ∑ h₃, G x h₁ h₂ h₃ = ∑ x, ∑ h₁, ∑ h₃, ∑ h₂, G x h₁ h₂ h₃ :=
        Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun h₁ _ => Finset.sum_comm))
    _ = ∑ x, ∑ h₃, ∑ h₁, ∑ h₂, G x h₁ h₂ h₃ :=
        Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
    _ = ∑ h₃, ∑ x, ∑ h₁, ∑ h₂, G x h₁ h₂ h₃ := Finset.sum_comm

section Main

section C3

variable {m : ℕ} [NeZero m]

/-- The `U^3` cube sum written out. -/
lemma cube_three (g : ZMod m → ℝ) :
    cube (2 + 1) g = ∑ x : ZMod m, ∑ h₁ : ZMod m, ∑ h₂ : ZMod m, ∑ h₃ : ZMod m,
      g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) *
      g (x + h₃) * g (x + h₁ + h₃) * g (x + h₂ + h₃) * g (x + h₁ + h₂ + h₃) := by
  have e3 : cube (2 + 1) g = ∑ t : ZMod m, cube 2 (fun y => g y * g (y + t)) := cube_succ 2 g
  have e2 : ∀ G : ZMod m → ℝ, cube 2 G = ∑ t : ZMod m, cube 1 (fun y => G y * G (y + t)) :=
    fun G => cube_succ 1 G
  have e1 : ∀ G : ZMod m → ℝ, cube 1 G = ∑ t : ZMod m, cube 0 (fun y => G y * G (y + t)) :=
    fun G => cube_succ 0 G
  rw [e3]
  simp only [e2, e1, cube_zero]
  rw [sum_rot]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h₁ _ =>
    Finset.sum_congr rfl fun h₂ _ => Finset.sum_congr rfl fun h₃ _ => ?_
  have a1 : x + h₂ + h₁ = x + h₁ + h₂ := by ring
  have a2 : x + h₃ + h₁ = x + h₁ + h₃ := by ring
  have a3 : x + h₃ + h₂ = x + h₂ + h₃ := by ring
  have a4 : x + h₃ + h₂ + h₁ = x + h₁ + h₂ + h₃ := by ring
  rw [a4, a1, a2, a3]
  ring

end C3

/-- `±1, ±2, ±3` are units modulo `6 N + 1`. -/
lemma unit_small (N : ℕ) (k : ℤ) (hk : k ≠ 0) (h1 : -3 ≤ k) (h2 : k ≤ 3) :
    IsUnit ((k : ℤ) : ZMod (6 * N + 1)) := by
  have h0 : ((6 * N + 1 : ℕ) : ZMod (6 * N + 1)) = 0 := ZMod.natCast_self _
  push_cast at h0
  have u1 : IsUnit (1 : ZMod (6 * N + 1)) := isUnit_one
  have u2 : IsUnit (2 : ZMod (6 * N + 1)) :=
    isUnit_iff_exists_inv.mpr ⟨3 * (N : ZMod (6 * N + 1)) + 1, by linear_combination h0⟩
  have u3 : IsUnit (3 : ZMod (6 * N + 1)) :=
    isUnit_iff_exists_inv.mpr ⟨4 * (N : ZMod (6 * N + 1)) + 1, by linear_combination 2 * h0⟩
  interval_cases k
  · simpa using u3.neg
  · simpa using u2.neg
  · simp
  · exact absurd rfl hk
  · simp
  · simpa using u2
  · simpa using u3

/-- A progression in `ZMod (6 N + 1)` whose four points have residues in `A ⊆ [0, N)` is a progression
of integers, so its difference is zero. -/
lemma no_wrap (N : ℕ) (A : Finset ℕ) (hsub : A ⊆ Finset.range N)
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin 4, a + i.val * d ∈ A)
    (x d : ZMod (6 * N + 1)) (hd : d ≠ 0)
    (h : ∀ i : ℕ, i < 4 → (x + (i : ZMod (6 * N + 1)) * d).val ∈ A) : False := by
  have key : ∀ (a e : ℕ), 0 < e → a ∈ A → a + e ∈ A → a + 2 * e ∈ A → a + 3 * e ∈ A → False := by
    intro a e he m0 m1 m2 m3
    refine hfree ⟨a, e, he, fun i => ?_⟩
    obtain ⟨i, hi⟩ := i
    interval_cases i
    · simpa using m0
    · simpa using m1
    · simpa using m2
    · simpa using m3
  obtain ⟨z0, hz0⟩ : ∃ z0 : ℕ, z0 = (x + ((0 : ℕ) : ZMod (6 * N + 1)) * d).val := ⟨_, rfl⟩
  obtain ⟨z1, hz1⟩ : ∃ z1 : ℕ, z1 = (x + ((1 : ℕ) : ZMod (6 * N + 1)) * d).val := ⟨_, rfl⟩
  obtain ⟨z2, hz2⟩ : ∃ z2 : ℕ, z2 = (x + ((2 : ℕ) : ZMod (6 * N + 1)) * d).val := ⟨_, rfl⟩
  obtain ⟨z3, hz3⟩ : ∃ z3 : ℕ, z3 = (x + ((3 : ℕ) : ZMod (6 * N + 1)) * d).val := ⟨_, rfl⟩
  have m0 : z0 ∈ A := by rw [hz0]; exact h 0 (by norm_num)
  have m1 : z1 ∈ A := by rw [hz1]; exact h 1 (by norm_num)
  have m2 : z2 ∈ A := by rw [hz2]; exact h 2 (by norm_num)
  have m3 : z3 ∈ A := by rw [hz3]; exact h 3 (by norm_num)
  have l0 := Finset.mem_range.mp (hsub m0)
  have l1 := Finset.mem_range.mp (hsub m1)
  have l2 := Finset.mem_range.mp (hsub m2)
  have l3 := Finset.mem_range.mp (hsub m3)
  have c0 : ((z0 : ℕ) : ZMod (6 * N + 1)) = x := by
    rw [hz0, ZMod.natCast_zmod_val]; simp
  have c1 : ((z1 : ℕ) : ZMod (6 * N + 1)) = x + d := by
    rw [hz1, ZMod.natCast_zmod_val]; simp
  have c2 : ((z2 : ℕ) : ZMod (6 * N + 1)) = x + 2 * d := by
    rw [hz2, ZMod.natCast_zmod_val]; simp
  have c3 : ((z3 : ℕ) : ZMod (6 * N + 1)) = x + 3 * d := by
    rw [hz3, ZMod.natCast_zmod_val]; simp
  have e2 : (z2 : ℤ) - z0 - 2 * ((z1 : ℤ) - z0) = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd (m := ((6 * N + 1 : ℕ) : ℤ))
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [c0, c1, c2]
      ring
    · rw [abs_lt]
      constructor <;> push_cast <;> omega
  have e3 : (z3 : ℤ) - z0 - 3 * ((z1 : ℤ) - z0) = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd (m := ((6 * N + 1 : ℕ) : ℤ))
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [c0, c1, c3]
      ring
    · rw [abs_lt]
      constructor <;> push_cast <;> omega
  rcases lt_trichotomy z1 z0 with hlt | heq | hgt
  · refine key z3 (z0 - z1) (by omega) m3 ?_ ?_ ?_
    · have e : z3 + (z0 - z1) = z2 := by omega
      rwa [e]
    · have e : z3 + 2 * (z0 - z1) = z1 := by omega
      rwa [e]
    · have e : z3 + 3 * (z0 - z1) = z0 := by omega
      rwa [e]
  · apply hd
    have e : ((z1 : ℕ) : ZMod (6 * N + 1)) = ((z0 : ℕ) : ZMod (6 * N + 1)) := by rw [heq]
    rw [c0, c1] at e
    simpa using e
  · refine key z0 (z1 - z0) (by omega) m0 ?_ ?_ ?_
    · have e : z0 + (z1 - z0) = z1 := by omega
      rwa [e]
    · have e : z0 + 2 * (z1 - z0) = z2 := by omega
      rwa [e]
    · have e : z0 + 3 * (z1 - z0) = z3 := by omega
      rwa [e]

theorem h2_main : ∀ (N : ℕ) (A : Finset ℕ), A ⊆ Finset.range N → 64 * N ^ 2 ≤ A.card ^ 3 →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin 4, a + i.val * d ∈ A) →
    let f : ZMod (6 * N + 1) → ℝ := fun x =>
      (if x.val ∈ A then 1 else 0) - (if x.val < N then (A.card : ℝ) / N else 0);
    (A.card : ℝ) ^ 32 ≤ 2 ^ 60 * (N : ℝ) ^ 28 *
      ∑ x, ∑ u, ∑ v, ∑ w, f x * f (x + u) * f (x + v) * f (x + w) *
        f (x + u + v) * f (x + u + w) * f (x + v + w) * f (x + u + v + w) := by
  intro N A hsub hbig hfree
  rcases Nat.eq_zero_or_pos N with hN0 | hN
  · intro f
    subst hN0
    have hA0 : A.card = 0 := by
      rw [Finset.card_eq_zero]
      exact Finset.subset_empty.mp (by simpa using hsub)
    rw [hA0]
    simp
  intro f
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hcardle : A.card ≤ N := by
    have h := Finset.card_le_card hsub
    rwa [Finset.card_range] at h
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (A.card : ℝ) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hXN : X ≤ N := by rw [hX]; exact_mod_cast hcardle
  have hbigR : 64 * (N : ℝ) ^ 2 ≤ X ^ 3 := by rw [hX]; exact_mod_cast hbig
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = X / N := ⟨_, rfl⟩
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hα1 : α ≤ 1 := by rw [hα]; exact (div_le_one hNr).mpr hXN
  obtain ⟨A', hA'⟩ : ∃ A' : ZMod (6 * N + 1) → ℝ, ∀ y, A' y = if y.val ∈ A then (1 : ℝ) else 0 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ZMod (6 * N + 1) → ℝ, ∀ y, B y = if y.val < N then α else 0 :=
    ⟨_, fun _ => rfl⟩
  have hf : ∀ y, f y = A' y - B y := fun y => by rw [hA', hB, hα, hX]
  have hA1 : ∀ y, |A' y| ≤ 1 := fun y => by
    rw [hA']
    split_ifs <;> simp
  have hB0 : ∀ y, 0 ≤ B y := fun y => by
    rw [hB]
    split_ifs
    · exact hα0
    · exact le_rfl
  have hB1 : ∀ y, |B y| ≤ 1 := fun y => by
    rw [abs_of_nonneg (hB0 y), hB]
    split_ifs
    · exact hα1
    · exact zero_le_one
  have hI : ∑ y : ZMod (6 * N + 1), (if y.val < N then (1 : ℝ) else 0) ≤ N := by
    rw [Finset.sum_boole]
    have h : (Finset.univ.filter (fun y : ZMod (6 * N + 1) => y.val < N)).card ≤ (Finset.range N).card :=
      Finset.card_le_card_of_injOn (fun y => y.val) (fun y hy => by simpa using hy)
        ((ZMod.val_injective _).injOn)
    rw [Finset.card_range] at h
    exact_mod_cast h
  have hSA : ∑ y : ZMod (6 * N + 1), (A' y) ^ 2 ≤ (N : ℝ) := by
    refine le_trans (Finset.sum_le_sum fun y _ => ?_) hI
    rw [hA']
    by_cases h : y.val ∈ A
    · rw [if_pos h, if_pos (Finset.mem_range.mp (hsub h))]
      norm_num
    · rw [if_neg h]
      split_ifs <;> norm_num
  have hSB : ∑ y : ZMod (6 * N + 1), (B y) ^ 2 ≤ (N : ℝ) := by
    refine le_trans (Finset.sum_le_sum fun y _ => ?_) hI
    rw [hB]
    split_ifs
    · nlinarith
    · norm_num
  obtain ⟨TA, hTA⟩ : ∃ TA : ℝ, TA =
      ∑ x : ZMod (6 * N + 1), ∑ d : ZMod (6 * N + 1), ∏ i ∈ Finset.range 4, A' (x + (i : ZMod (6 * N + 1)) * d) := ⟨_, rfl⟩
  obtain ⟨TB, hTB⟩ : ∃ TB : ℝ, TB =
      ∑ x : ZMod (6 * N + 1), ∑ d : ZMod (6 * N + 1), ∏ i ∈ Finset.range 4, B (x + (i : ZMod (6 * N + 1)) * d) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℝ, ∀ j, T j =
      Lam ((Finset.range 4).erase j) (fun i : ℕ => (i : ZMod (6 * N + 1))) (j : ZMod (6 * N + 1)) f
        (fun i => if i < j then A' else B) := ⟨_, fun _ => rfl⟩
  have htel : TA - TB = ∑ j ∈ Finset.range 4, T j := by
    rw [hTA, hTB, ← Finset.sum_sub_distrib]
    have hx : ∀ x : ZMod (6 * N + 1),
        (∑ d : ZMod (6 * N + 1), ∏ i ∈ Finset.range 4, A' (x + (i : ZMod (6 * N + 1)) * d)) -
          (∑ d : ZMod (6 * N + 1), ∏ i ∈ Finset.range 4, B (x + (i : ZMod (6 * N + 1)) * d)) =
        ∑ j ∈ Finset.range 4, ∑ d : ZMod (6 * N + 1), f (x + (j : ZMod (6 * N + 1)) * d) *
          ∏ i ∈ (Finset.range 4).erase j,
            (if i < j then A' else B) (x + (i : ZMod (6 * N + 1)) * d) := by
      intro x
      rw [← Finset.sum_sub_distrib, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [telescope 4 (fun i => A' (x + (i : ZMod (6 * N + 1)) * d)) (fun i => B (x + (i : ZMod (6 * N + 1)) * d))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hf]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases h : i < j
      · simp only [if_pos h]
      · simp only [if_neg h]
    rw [Finset.sum_congr rfl fun x _ => hx x, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hT]
    rfl
  have hTA_le : TA ≤ X := by
    rw [hTA]
    calc ∑ x : ZMod (6 * N + 1), ∑ d : ZMod (6 * N + 1), ∏ i ∈ Finset.range 4, A' (x + (i : ZMod (6 * N + 1)) * d)
        ≤ ∑ x : ZMod (6 * N + 1), A' x := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [Finset.sum_eq_single (0 : ZMod (6 * N + 1))]
          · simp only [mul_zero, add_zero, Finset.prod_const, Finset.card_range]
            rw [hA']
            split_ifs <;> simp
          · intro d _ hd
            have hex : ∃ i : ℕ, i < 4 ∧ (x + (i : ZMod (6 * N + 1)) * d).val ∉ A := by
              by_contra hcon
              push Not at hcon
              exact no_wrap N A hsub hfree x d hd hcon
            obtain ⟨i, hi, hiE⟩ := hex
            exact Finset.prod_eq_zero (Finset.mem_range.mpr hi) (by rw [hA', if_neg hiE])
          · intro h
            exact absurd (Finset.mem_univ _) h
      _ ≤ X := by
          simp only [hA']
          rw [Finset.sum_boole, hX]
          have h : (Finset.univ.filter (fun y : ZMod (6 * N + 1) => y.val ∈ A)).card ≤ A.card :=
            Finset.card_le_card_of_injOn (fun y => y.val) (fun y hy => by simpa using hy)
              ((ZMod.val_injective _).injOn)
          exact_mod_cast h
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = (N + 2) / 3 := ⟨_, rfl⟩
  have hD1 : N ≤ 3 * D := by omega
  have hD2 : 3 * D ≤ N + 2 := by omega
  have hTB_ge : α ^ 4 * ((D : ℝ) * N - 3 * D * (D - 1) / 2) ≤ TB := by
    have hinner : ∀ d' ∈ Finset.range D, α ^ 4 * ((N : ℝ) - 3 * d') ≤
        ∑ x : ZMod (6 * N + 1), ∏ i ∈ Finset.range 4, B (x + (i : ZMod (6 * N + 1)) * ((d' : ℕ) : ZMod (6 * N + 1))) := by
      intro d' hd'
      have hd'D := Finset.mem_range.mp hd'
      have h3 : 3 * d' < N := by omega
      refine le_trans ?_ (sum_ge_range (N - 3 * d') (by omega)
        (fun x : ZMod (6 * N + 1) => ∏ i ∈ Finset.range 4, B (x + (i : ZMod (6 * N + 1)) * ((d' : ℕ) : ZMod (6 * N + 1))))
        (fun x => Finset.prod_nonneg fun i _ => hB0 _))
      have hterm : ∀ x' ∈ Finset.range (N - 3 * d'),
          ∏ i ∈ Finset.range 4, B (((x' : ℕ) : ZMod (6 * N + 1)) + (i : ZMod (6 * N + 1)) * ((d' : ℕ) : ZMod (6 * N + 1))) = α ^ 4 := by
        intro x' hx'
        have hx'' := Finset.mem_range.mp hx'
        have hfac : ∀ i ∈ Finset.range 4,
            B (((x' : ℕ) : ZMod (6 * N + 1)) + (i : ZMod (6 * N + 1)) * ((d' : ℕ) : ZMod (6 * N + 1))) = α := by
          intro i hi
          have hi4 := Finset.mem_range.mp hi
          have hmul : i * d' ≤ 3 * d' := Nat.mul_le_mul_right d' (by omega)
          have hcast : ((x' : ℕ) : ZMod (6 * N + 1)) + (i : ZMod (6 * N + 1)) * ((d' : ℕ) : ZMod (6 * N + 1)) =
              ((x' + i * d' : ℕ) : ZMod (6 * N + 1)) := by
            push_cast
            ring
          rw [hcast, hB, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), if_pos (by omega)]
        rw [Finset.prod_congr rfl hfac, Finset.prod_const, Finset.card_range]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.cast_sub h3.le]
      exact le_of_eq (by push_cast; ring)
    have houter : ∑ d' ∈ Finset.range D, α ^ 4 * ((N : ℝ) - 3 * d') ≤ TB := by
      rw [hTB, Finset.sum_comm]
      refine le_trans (Finset.sum_le_sum hinner) ?_
      exact sum_ge_range D (by omega)
        (fun d : ZMod (6 * N + 1) => ∑ x : ZMod (6 * N + 1), ∏ i ∈ Finset.range 4, B (x + (i : ZMod (6 * N + 1)) * d))
        (fun d => Finset.sum_nonneg fun x _ => Finset.prod_nonneg fun i _ => hB0 _)
    have hgauss : ∀ K : ℕ, ∑ d' ∈ Finset.range K, α ^ 4 * ((N : ℝ) - 3 * d') =
        α ^ 4 * ((K : ℝ) * N - 3 * K * (K - 1) / 2) := by
      intro K
      induction K with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
    rw [← hgauss D]
    exact houter
  have hDr1 : (N : ℝ) ≤ 3 * D := by exact_mod_cast hD1
  have hDr2 : 3 * (D : ℝ) ≤ N + 2 := by exact_mod_cast hD2
  have hquad : (N : ℝ) ^ 2 / 6 ≤ (D : ℝ) * N - 3 * D * (D - 1) / 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hDr1) (by linarith : (0 : ℝ) ≤ N + 3 - 3 * D), hNr]
  have hcnt : α ^ 4 * ((N : ℝ) ^ 2 / 6) ≤ TB :=
    le_trans (mul_le_mul_of_nonneg_left hquad (pow_nonneg hα0 4)) hTB_ge
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = X ^ 4 / (N : ℝ) ^ 2 := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  have hWN : W * (N : ℝ) ^ 2 = X ^ 4 := by
    rw [hW]
    field_simp
  have hWα : α ^ 4 * (N : ℝ) ^ 2 = W := by
    rw [hW, hα]
    field_simp
  have hXW : X ≤ W / 64 := by
    rw [le_div_iff₀ (by norm_num)]
    have h1 : X * 64 * (N : ℝ) ^ 2 ≤ W * (N : ℝ) ^ 2 := by
      rw [hWN]
      calc X * 64 * (N : ℝ) ^ 2 = X * (64 * (N : ℝ) ^ 2) := by ring
        _ ≤ X * X ^ 3 := mul_le_mul_of_nonneg_left hbigR hX0
        _ = X ^ 4 := by ring
    exact le_of_mul_le_mul_right h1 (pow_pos hNr 2)
  have hsum : 29 * W / 192 ≤ ∑ j ∈ Finset.range 4, |T j| := by
    have h1 : -(∑ j ∈ Finset.range 4, T j) ≤ ∑ j ∈ Finset.range 4, |T j| := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun j _ => neg_le_abs _
    have h2 : α ^ 4 * ((N : ℝ) ^ 2 / 6) = W / 6 := by
      rw [← hWα]
      ring
    rw [h2] at hcnt
    linarith
  obtain ⟨j, hj, hjle⟩ : ∃ j ∈ Finset.range 4, 29 * W / 768 ≤ |T j| := by
    apply Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.mpr (by norm_num))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc ((4 : ℕ) : ℝ) * (29 * W / 768) = 29 * W / 192 := by
          push_cast
          ring
      _ ≤ _ := hsum
  have hj4 : j < 4 := Finset.mem_range.mp hj
  have hgv := gvn (m := 6 * N + 1) (ι := ℕ) (N : ℝ) hNr 2 ((Finset.range 4).erase j)
    (by rw [Finset.card_erase_of_mem hj, Finset.card_range])
    (fun i : ℕ => (i : ZMod (6 * N + 1))) (j : ZMod (6 * N + 1)) f
    (fun i => if i < j then A' else B)
    (by
      intro i _ y
      by_cases h : i < j
      · rw [if_pos h]
        exact hA1 y
      · rw [if_neg h]
        exact hB1 y)
    (by
      intro i _
      by_cases h : i < j
      · rw [if_pos h]
        exact hSA
      · rw [if_neg h]
        exact hSB)
    (by
      intro i hi
      have hi' := Finset.mem_erase.mp hi
      have hik : i < 4 := Finset.mem_range.mp hi'.2
      have hne : i ≠ j := hi'.1
      have hcast : ((j : ℕ) : ZMod (6 * N + 1)) - ((i : ℕ) : ZMod (6 * N + 1)) = (((j : ℤ) - (i : ℤ) : ℤ) : ZMod (6 * N + 1)) := by
        push_cast
        ring
      rw [hcast]
      exact unit_small N _ (by omega) (by omega) (by omega))
  rw [← hT j] at hgv
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = cube (2 + 1) f := ⟨_, rfl⟩
  obtain ⟨mr, hmr⟩ : ∃ mr : ℝ, mr = ((6 * N + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hU, ← hmr] at hgv
  have hmr0 : 0 < mr := by
    rw [hmr]
    positivity
  have hmr7 : mr ≤ 7 * N := by
    rw [hmr]
    push_cast
    linarith
  have hP1 : 0 < (N : ℝ) * mr ^ 3 := mul_pos hNr (pow_pos hmr0 3)
  have hP2 : 0 < ((N : ℝ) * mr) ^ 8 := pow_pos (mul_pos hNr hmr0) 8
  have h8 : (|T j| / ((N : ℝ) * mr)) ^ 8 ≤ U / ((N : ℝ) * mr ^ 3) := hgv
  rw [div_pow, div_le_div_iff₀ hP2 hP1] at h8
  have hU0 : 0 ≤ U := by
    by_contra hneg
    push Not at hneg
    have h1 := mul_neg_of_neg_of_pos hneg hP2
    have h2 : 0 ≤ |T j| ^ 8 * ((N : ℝ) * mr ^ 3) :=
      mul_nonneg (pow_nonneg (abs_nonneg _) 8) hP1.le
    linarith
  have hT8 : |T j| ^ 8 ≤ U * (N : ℝ) ^ 7 * mr ^ 5 := by
    have h : |T j| ^ 8 * ((N : ℝ) * mr ^ 3) ≤
        (U * (N : ℝ) ^ 7 * mr ^ 5) * ((N : ℝ) * mr ^ 3) := by
      calc |T j| ^ 8 * ((N : ℝ) * mr ^ 3) ≤ U * ((N : ℝ) * mr) ^ 8 := h8
        _ = _ := by ring
    exact le_of_mul_le_mul_right h hP1
  have hm5 : mr ^ 5 ≤ (7 * (N : ℝ)) ^ 5 := pow_le_pow_left₀ hmr0.le hmr7 5
  have hT8' : |T j| ^ 8 ≤ 16807 * (N : ℝ) ^ 12 * U := by
    calc |T j| ^ 8 ≤ U * (N : ℝ) ^ 7 * mr ^ 5 := hT8
      _ ≤ U * (N : ℝ) ^ 7 * (7 * (N : ℝ)) ^ 5 :=
          mul_le_mul_of_nonneg_left hm5 (mul_nonneg hU0 (pow_nonneg hNr.le 7))
      _ = 16807 * (N : ℝ) ^ 12 * U := by ring
  have hw0 : 0 ≤ 29 * W / 768 := by linarith
  have hw8 : (29 * W / 768) ^ 8 ≤ |T j| ^ 8 := pow_le_pow_left₀ hw0 hjle 8
  have hX32 : (29 * W / 768) ^ 8 * (N : ℝ) ^ 16 = (29 / 768) ^ 8 * X ^ 32 := by
    have e : X ^ 32 = (W * (N : ℝ) ^ 2) ^ 8 := by
      rw [hWN]
      ring
    rw [e]
    ring
  have hfin : (29 / 768 : ℝ) ^ 8 * X ^ 32 ≤ 16807 * ((N : ℝ) ^ 28 * U) := by
    rw [← hX32]
    calc (29 * W / 768) ^ 8 * (N : ℝ) ^ 16 ≤ (16807 * (N : ℝ) ^ 12 * U) * (N : ℝ) ^ 16 :=
          mul_le_mul_of_nonneg_right (hw8.trans hT8') (pow_nonneg hNr.le 16)
      _ = _ := by ring
  have hZ0 : 0 ≤ (N : ℝ) ^ 28 * U := mul_nonneg (pow_nonneg hNr.le 28) hU0
  have hUeq : (∑ x, ∑ u, ∑ v, ∑ w, f x * f (x + u) * f (x + v) * f (x + w) *
        f (x + u + v) * f (x + u + w) * f (x + v + w) * f (x + u + v + w)) = U := by
    rw [hU, cube_three]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ =>
      Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
    ring
  rw [hUeq, ← hX]
  have hre : (2 : ℝ) ^ 60 * (N : ℝ) ^ 28 * U = 2 ^ 60 * ((N : ℝ) ^ 28 * U) := by ring
  rw [hre]
  generalize X ^ 32 = P at hfin ⊢
  generalize (N : ℝ) ^ 28 * U = Z at hfin hZ0 ⊢
  norm_num at hfin ⊢
  linarith

end Main

end E142U3ZMod

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H1_R1.H2 :=
  E142U3ZMod.h2_main
