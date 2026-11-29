import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R1_H3_R3
import Mathlib

/-! A common value for the one-hit triangles in a dense family of four-point lines.

The statement is H3 of gdyan2022's reduction in PR 65162. For a suitable
subfamily, each one-hit gain equals 1. The finite averaging argument below
applies to any three multiplicative labels with diagonal product 1.
-/

namespace Select101

def near (y : ℝ) : Prop := ⌊y⌋ % 32 ∈ ({0, 1, 30, 31} : Finset ℤ)

noncomputable section

private def turn (x : ℝ) (f : ℝ → ℚ) (s : ℝ) : ℚ :=
  (∑ k : Fin 32, f (s + k.val / x)) / 32

private def avg : List ℝ → (ℝ → ℚ) → ℝ → ℚ
  | [], f => f
  | x :: xs, f => turn x (avg xs f)

private theorem turn_comm (x y : ℝ) (f : ℝ → ℚ) :
    turn x (turn y f) = turn y (turn x f) := by
  funext s
  simp only [turn, ← Finset.sum_div]
  rw [Finset.sum_comm]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [add_right_comm]

private theorem avg_turn (xs : List ℝ) (y : ℝ) (f : ℝ → ℚ) :
    avg xs (turn y f) = turn y (avg xs f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa only [avg, ih] using turn_comm x y (avg xs f)

private theorem avg_const (xs : List ℝ) (q : ℚ) (s : ℝ) :
    avg xs (fun _ => q) s = q := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp [avg, turn, ih]

private theorem avg_mono (xs : List ℝ) {f g : ℝ → ℚ} (h : ∀ t, f t ≤ g t)
    (s : ℝ) : avg xs f s ≤ avg xs g s := by
  induction xs generalizing s with
  | nil => exact h s
  | cons x xs ih =>
    apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℚ) ≤ 32)
    exact Finset.sum_le_sum (fun _ _ => ih _)

private theorem avg_lt (xs : List ℝ) {f g : ℝ → ℚ} (h : ∀ t, f t < g t)
    (s : ℝ) : avg xs f s < avg xs g s := by
  induction xs generalizing s with
  | nil => exact h s
  | cons x xs ih =>
    apply div_lt_div_of_pos_right _ (by norm_num : (0:ℚ) < 32)
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun _ _ => ih _)

private theorem avg_sum {ι : Type*} (A : Finset ι) (xs : List ℝ) (f : ι → ℝ → ℚ) (s : ℝ) :
    avg xs (fun t => ∑ i ∈ A, f i t) s = ∑ i ∈ A, avg xs (f i) s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [avg, turn, ih, ← Finset.sum_div]
    rw [Finset.sum_comm]

private def bad (x s : ℝ) : ℚ := by
  classical
  exact if x ≠ 0 ∧ near (s * x) then 1 else 0

private theorem count_grid (z : ℤ) :
    (∑ k : Fin 32, (if (z+k.val)%32 ∈ ({0,1,30,31} : Finset ℤ) then 1 else 0 : ℚ)) = 4 := by
  have h (a : Fin 32) :
      (∑ k : Fin 32, (if ((a.val : ℤ)+k.val)%32 ∈ ({0,1,30,31} : Finset ℤ) then 1 else 0 : ℚ)) = 4 := by
    revert a
    decide +kernel
  let a : Fin 32 := ⟨(z % 32).toNat, by omega⟩
  convert h a using 2 with k
  have ha : (a.val : ℤ) = z % 32 := by dsimp [a]; omega
  rw [ha, Int.emod_add_emod]

private theorem turn_bad (x s : ℝ) : turn x (bad x) s ≤ 1/8 := by
  classical
  by_cases hx : x = 0
  · simp [hx, turn, bad]
  · have hr (k : Fin 32) : (s + (k.val : ℝ)/x)*x = s*x + k.val := by
      rw [add_mul, div_mul_cancel₀ _ hx]
    simp only [turn, bad, hx, ne_eq, not_false_eq_true, true_and, hr, near, Int.floor_add_natCast]
    rw [count_grid]
    norm_num

private theorem avg_bad (xs : List ℝ) (x : ℝ) (hx : x ∈ xs) (s : ℝ) :
    avg xs (bad x) s ≤ 1/8 := by
  induction xs generalizing s with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with e | h
    · subst y
      change turn x (avg ys (bad x)) s ≤ _
      rw [← avg_turn, ← avg_const ys (1/8) s]
      exact avg_mono ys (turn_bad x) s
    · calc
        avg (y::ys) (bad x) s ≤ turn y (fun _ => 1/8) s :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => ih h _) (by norm_num)
        _ = 1/8 := by simp [turn]

theorem avoid {ι : Type*} [DecidableEq ι] (A : Finset ι) (x : ι → Fin 3 → ℝ) :
    ∃ θ : ℝ, ∃ G ⊆ A, A.card ≤ 2 * G.card ∧
      ∀ i ∈ G, ∀ t, x i t ≠ 0 → ¬ near (θ * x i t) := by
  classical
  let labels := (A ×ˢ (Finset.univ : Finset (Fin 3))).image (fun p => x p.1 p.2)
  let xs := labels.toList
  have hx (i) (hi : i ∈ A) (t) : x i t ∈ xs := by
    apply Finset.mem_toList.mpr
    exact Finset.mem_image.mpr ⟨(i,t), Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩, rfl⟩
  let total (s : ℝ) := ∑ i ∈ A, ∑ t : Fin 3, bad (x i t) s
  have expBound : avg xs total 0 ≤ (A.card : ℚ) * (3/8) := by
    change avg xs (fun s => ∑ i ∈ A, ∑ t : Fin 3, bad (x i t) s) 0 ≤ _
    rw [avg_sum]
    calc
      _ ≤ ∑ i ∈ A, ∑ _t : Fin 3, (1/8 : ℚ) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [avg_sum]
        exact Finset.sum_le_sum (fun t _ => avg_bad xs _ (hx i hi t) 0)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
  obtain ⟨θ,hθ⟩ : ∃ θ, total θ ≤ (A.card : ℚ) * (3/8) := by
    by_contra! h
    have h' := avg_lt xs h 0
    rw [avg_const] at h'
    linarith
  let good (i : ι) := ∀ t, x i t ≠ 0 → ¬ near (θ * x i t)
  let G := A.filter good
  refine ⟨θ, G, Finset.filter_subset _ _, ?_, fun i hi => (Finset.mem_filter.mp hi).2⟩
  have hb (i : ι) : (if good i then 0 else 1 : ℚ) ≤ ∑ t : Fin 3, bad (x i t) θ := by
    have hn (t : Fin 3) : 0 ≤ bad (x i t) θ := by unfold bad; split <;> norm_num
    by_cases hh : good i
    · simp only [hh, if_true]
      exact Finset.sum_nonneg (fun t _ => hn t)
    · simp only [hh, if_false]
      change ¬(∀ t, x i t ≠ 0 → ¬ near (θ*x i t)) at hh
      push Not at hh
      obtain ⟨t,ht,hu⟩ := hh
      calc
        (1:ℚ) = bad (x i t) θ := by simp [bad, ht, hu]
        _ ≤ _ := Finset.single_le_sum (fun t _ => hn t) (Finset.mem_univ t)
  have hsum := Finset.sum_le_sum (s:=A) (fun i _ => hb i)
  change _ ≤ total θ at hsum
  have cover : (A.card : ℚ) = (G.card : ℚ) + ∑ i ∈ A, (if good i then 0 else 1 : ℚ) := by
    change _ = ((A.filter good).card : ℚ) + _
    rw [Finset.natCast_card_filter, ← Finset.sum_add_distrib]
    calc
      (A.card : ℚ) = ∑ _i ∈ A, (1 : ℚ) := by simp
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        change (1:ℚ) = (if good i then 1 else 0) + (if good i then 0 else 1)
        by_cases h : good i <;> simp only [h, if_true, if_false, zero_add, add_zero]
  have hcast : (A.card : ℚ) ≤ 2 * G.card := by linarith
  exact_mod_cast hcast

end
end Select101

namespace Select101

private def paletteNear (x : ℝ) : Prop :=
  ⌊x⌋ % 32 ∈ ({0, 1, 30, 31} : Finset ℤ)

private noncomputable def bin (x : ℝ) : Fin 32 :=
  ⟨(⌊x⌋ % 32).toNat, by omega⟩

private theorem bin_eq_mod {x y : ℝ} (h : bin x = bin y) :
    ⌊x⌋ % 32 = ⌊y⌋ % 32 := by
  have he := congrArg Fin.val h
  change (⌊x⌋ % 32).toNat = (⌊y⌋ % 32).toNat at he
  omega

private theorem near_differences {x y z t : ℝ} (hxy : bin x = bin y) (hzt : bin z = bin t) :
    paletteNear ((x - y) + (z - t)) := by
  have h₁ := bin_eq_mod hxy
  have h₂ := bin_eq_mod hzt
  let m : ℤ := ⌊x⌋ - ⌊y⌋ + (⌊z⌋ - ⌊t⌋)
  have hm : m % 32 = 0 := by dsimp [m]; omega
  have hlo : m - 2 ≤ ⌊(x - y) + (z - t)⌋ := by
    apply Int.le_floor.mpr
    dsimp [m]
    push_cast
    linarith [Int.floor_le x, Int.lt_floor_add_one y, Int.floor_le z, Int.lt_floor_add_one t]
  have hhi : ⌊(x - y) + (z - t)⌋ < m + 2 := by
    apply Int.floor_lt.mpr
    dsimp [m]
    push_cast
    linarith [Int.lt_floor_add_one x, Int.floor_le y, Int.lt_floor_add_one z, Int.floor_le t]
  simp only [paletteNear, Finset.mem_insert, Finset.mem_singleton]
  omega

private theorem best_cell {ι : Type*} [DecidableEq ι] (G : Finset ι)
    (color : ι → Fin 32 × Fin 32) :
    ∃ p, G.card ≤ 1024 * (G.filter (fun i => color i = p)).card := by
  classical
  by_cases h : G.card = 0
  · exact ⟨(0,0), by omega⟩
  have hn : (Finset.univ : Finset (Fin 32 × Fin 32)).card *
      ((G.card - 1) / 1024) < G.card := by
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    omega
  obtain ⟨p, _, hp⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := G) (f := color) (fun _ _ => Finset.mem_univ _) hn
  exact ⟨p, by omega⟩

theorem mass_of_avoid {ι : Type*} [DecidableEq ι] (A : Finset ι)
    (hav : ∀ x : ι → Fin 3 → ℝ, ∃ θ : ℝ, ∃ G ⊆ A, A.card ≤ 2 * G.card ∧
      ∀ i ∈ G, ∀ t, x i t ≠ 0 → ¬ (⌊θ * x i t⌋ % 32 ∈ ({0, 1, 30, 31} : Finset ℤ)))
    (a b c r₀ r₁ r₂ : ι → ℝ) (hd : ∀ l ∈ A, a l * b l * c l = 1) :
    ∃ B ⊆ A, A.card ≤ 8192 * B.card ∧ ∀ i ∈ B, ∀ j ∈ B, ∀ k ∈ B,
      (a i * b j * c k = r₀ i ∨ a i * b j * c k = r₁ j ∨ a i * b j * c k = r₂ k) →
      |a i * b j * c k| = 1 := by
  classical
  let x : ι → Fin 3 → ℝ := fun i => ![Real.log (r₀ i), Real.log (r₁ i), Real.log (r₂ i)]
  obtain ⟨θ,G,hGA,hcards,hsafe⟩ := hav x
  let color : ι → Fin 32 × Fin 32 := fun l => (bin (θ * Real.log (a l)), bin (θ * Real.log (b l)))
  obtain ⟨p,hcell⟩ := best_cell G color
  refine ⟨G.filter (fun l => color l = p), (Finset.filter_subset _ _).trans hGA, by omega, ?_⟩
  intro i hi j hj k hk hit
  obtain ⟨hi, hpi⟩ := Finset.mem_filter.mp hi
  obtain ⟨hj, hpj⟩ := Finset.mem_filter.mp hj
  obtain ⟨hk, hpk⟩ := Finset.mem_filter.mp hk
  have nz (l : ι) (hl : l ∈ G) : a l ≠ 0 ∧ b l ≠ 0 ∧ c l ≠ 0 := by
    have hn := hd l (hGA hl)
    exact ⟨fun h => by simp [h] at hn, fun h => by simp [h] at hn, fun h => by simp [h] at hn⟩
  have log_prod : Real.log (a i * b j * c k) =
      Real.log (a i) + Real.log (b j) + Real.log (c k) := by
    rw [Real.log_mul (mul_ne_zero (nz i hi).1 (nz j hj).2.1) (nz k hk).2.2,
      Real.log_mul (nz i hi).1 (nz j hj).2.1]
  have diag : Real.log (a k) + Real.log (b k) + Real.log (c k) = 0 := by
    rw [← Real.log_mul (nz k hk).1 (nz k hk).2.1,
      ← Real.log_mul (mul_ne_zero (nz k hk).1 (nz k hk).2.1) (nz k hk).2.2,
      hd k (hGA hk), Real.log_one]
  have hnear : paletteNear (θ * Real.log (a i * b j * c k)) := by
    have he : θ * Real.log (a i * b j * c k) =
        (θ * Real.log (a i) - θ * Real.log (a k)) +
        (θ * Real.log (b j) - θ * Real.log (b k)) := by
      rw [log_prod]
      linear_combination θ * diag
    rw [he]
    exact near_differences (congrArg Prod.fst (hpi.trans hpk.symm))
      (congrArg Prod.snd (hpj.trans hpk.symm))
  have force (l : ι) (hl : l ∈ G) (t : Fin 3)
      (he : Real.log (a i * b j * c k) = x l t) :
      Real.log (a i * b j * c k) = 0 := by
    rw [he] at hnear ⊢
    by_contra h
    exact hsafe l hl t h hnear
  have hlog : Real.log (a i * b j * c k) = 0 := by
    rcases hit with he | he | he
    · exact force i hi 0 (by simpa [x] using congrArg Real.log he)
    · exact force j hj 1 (by simpa [x] using congrArg Real.log he)
    · exact force k hk 2 (by simpa [x] using congrArg Real.log he)
  rcases Real.log_eq_zero.mp hlog with he | he | he
  · exact ((mul_ne_zero (mul_ne_zero (nz i hi).1 (nz j hj).2.1) (nz k hk).2.2) he).elim
  · simp [he]
  · simp [he]

end Select101

namespace Select101

theorem mass {ι : Type*} [DecidableEq ι] (A : Finset ι)
    (a b c r₀ r₁ r₂ : ι → ℝ) (hd : ∀ l ∈ A, a l * b l * c l = 1) :
    ∃ B ⊆ A, A.card ≤ 8192 * B.card ∧ ∀ i ∈ B, ∀ j ∈ B, ∀ k ∈ B,
      (a i * b j * c k = r₀ i ∨ a i * b j * c k = r₁ j ∨ a i * b j * c k = r₂ k) →
      |a i * b j * c k| = 1 :=
  mass_of_avoid A (avoid A) a b c r₀ r₁ r₂ hd

end Select101

/- The projective-coordinate identities, witness record and line selectors
in the first namespace are from gdyan2022, PR 65181, including its citation of
the affine-span calculation from PR 48920. The argument after these
identities selects a common character class for the first three points. -/

namespace OMA.Erdos101OppositeTransversals
open EuclideanGeometry

/-- The affine linear form that cuts out the line through its first two arguments. -/
def bracket (a b p : ℝ²) : ℝ :=
  (b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0)

private theorem bracket_cycle (a b p : ℝ²) : bracket a b p = bracket b p a := by
  unfold bracket
  ring

/-- The directed value if the fourth point is on the opposite transversal. -/
noncomputable def rowValue (a b c d : ℝ) := (c-a)*(d-b)/((b-c)*(d-a))

noncomputable def nextValue (r : ℝ) := -1-1/r

noncomputable def sector (r : ℝ) : ℕ := if 0<r then 0 else if r < -1 then 1 else 2

theorem value_ne {a b c d : ℝ} (ab : a≠b) (ac : a≠c) (ad : a≠d)
    (bc : b≠c) (bd : b≠d) (cd : c≠d) :
    rowValue a b c d≠0 ∧ rowValue a b c d≠-1 := by
  unfold rowValue
  have den := mul_ne_zero (sub_ne_zero.mpr bc) (sub_ne_zero.mpr ad.symm)
  refine ⟨div_ne_zero (mul_ne_zero (sub_ne_zero.mpr ac.symm) (sub_ne_zero.mpr bd.symm)) den,?_⟩
  intro h
  have bad := (div_eq_iff den).mp h
  exact (mul_ne_zero (sub_ne_zero.mpr ab) (sub_ne_zero.mpr cd)) (by nlinarith)

/-- The coordinate expression for the fourth-point value is independent of the affine
coordinate chosen on the supporting line. -/
theorem row_of_affine {a b t s : ℝ} (ab : a≠b) (ht : 1-t≠0) (hs : s≠0) :
    rowValue a b ((1-t)*a+t*b) ((1-s)*a+s*b) = t*(s-1)/((1-t)*s) := by
  unfold rowValue
  have u : b-((1-t)*a+t*b) = (1-t)*(b-a) := by ring
  have v : (1-s)*a+s*b-a = s*(b-a) := by ring
  rw [u,v]
  field_simp [ht,hs,sub_ne_zero.mpr ab.symm]
  ring

/-- Three side witnesses have cyclic affine coordinates t,j,k. If the fourth
point d on the first edge is on the opposite transversal, the triangle has
exactly the corresponding oriented row value. -/
theorem transversal_fourth {x y z p q w d : ℝ²} {t j k s : ℝ}
    (tri : bracket x y z≠0) (xy : x 0≠y 0)
    (ht : 1-t≠0) (hj : 1-j≠0) (hk : 1-k≠0) (hs : s≠0)
    (hp : p=(1-k) • z+k • x) (hq : q=(1-j) • y+j • z)
    (hw : w=(1-t) • x+t • y) (hd : d=(1-s) • x+s • y)
    (hit : bracket p q d=0) :
    (t/(1-t))*(j/(1-j))*(k/(1-k)) = rowValue (x 0) (y 0) (w 0) (d 0) := by
  have det : bracket p q d = -((1-s)*(1-k)*(1-j)+s*j*k)*bracket x y z := by
    rw [hp,hq,hd]
    simp only [bracket,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  rw [det] at hit
  have scalar := neg_eq_zero.mp ((mul_eq_zero.mp hit).resolve_right tri)
  rw [hw,hd]
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  rw [row_of_affine xy ht hs]
  field_simp [ht,hj,hk,hs]
  linear_combination t*scalar

/-- Convert the affine description of a side in the opposite direction. -/
theorem invert_affine {x y z : ℝ²} {t : ℝ} (h : z=(1-t) • x+t • y) (ht : t≠0) :
    y=(1-((t-1)/t)) • z+((t-1)/t) • x ∧
    y=(1-1/t) • x+(1/t) • z := by
  rw [h]
  constructor <;> ext i
  all_goals simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  all_goals field_simp; ring

theorem rotate_last {x y z : ℝ²} {t : ℝ} (h : z=(1-t) • x+t • y) (ht : 1-t≠0) :
    x=(1-1/(1-t)) • y+(1/(1-t)) • z := by
  rw [h]
  ext i
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  field_simp
  ring

noncomputable def hitCount (p q r : Prop) : ℕ := by
  classical
  exact (if p then 1 else 0)+(if q then 1 else 0)+(if r then 1 else 0)

open Finset Nat EuclideanGeometry
open scoped Classical

abbrev PlaneLine := AffineSubspace ℝ ℝ²

structure Frame where
  S : Finset ℝ²
  V : Fin 4 → Finset ℝ²
  incl : ∀ i, V i ⊆ S
  disj : ∀ i j, i≠j → Disjoint (V i) (V j)
  noFive : NonCollinearFor 5 (S : Set ℝ²)

structure Good (C : Frame) (L : PlaneLine) : Prop where
  four : L ∈ linesWithPointsFor 4 (C.S : Set ℝ²)
  unique : ∀ i, ((C.V i).filter fun p=>p∈L).card=1
  axes : ∀ p∈C.S, ∀ q∈C.S, p∈L → q∈L → p≠q → p 0≠q 0 ∧ p 1≠q 1

noncomputable def pick (C : Frame) (L : PlaneLine) (i : Fin 4) : ℝ² :=
  if h : ∃ p, p∈C.V i ∧ p∈L then Classical.choose h else 0

theorem picked {C : Frame} {L : PlaneLine} (g : Good C L) (i : Fin 4) :
    pick C L i∈C.V i ∧ pick C L i∈L := by
  obtain ⟨p,hp⟩ := card_pos.mp (show 0<((C.V i).filter fun p=>p∈L).card by rw [g.unique]; decide)
  have ex : ∃ p, p∈C.V i ∧ p∈L := ⟨p,mem_filter.mp hp⟩
  simpa only [pick,dif_pos ex] using Classical.choose_spec ex

theorem pick_eq {C : Frame} {L : PlaneLine} (g : Good C L) {i : Fin 4} {x : ℝ²}
    (hx : x∈C.V i) (hl : x∈L) : pick C L i=x := by
  obtain ⟨p,hh⟩ := card_eq_one.mp (g.unique i)
  have hx' := mem_filter.mpr ⟨hx,hl⟩
  have hc := mem_filter.mpr (picked g i)
  rw [hh,mem_singleton] at hx' hc
  exact hc.trans hx'.symm

theorem first_ne {C : Frame} {L : PlaneLine} (g : Good C L) {i j : Fin 4} (ij : i≠j) :
    (pick C L i) 0 ≠ (pick C L j) 0 := by
  have a := picked g i
  have b := picked g j
  apply (g.axes _ (C.incl i a.1) _ (C.incl j b.1) a.2 b.2 ?_).1
  intro h
  exact (disjoint_left.mp (C.disj i j ij)) a.1 (h ▸ b.1)

noncomputable def value (C : Frame) (L : PlaneLine) (i j k : Fin 4) : ℝ :=
  rowValue ((pick C L i) 0) ((pick C L j) 0) ((pick C L k) 0) ((pick C L 3) 0)

/-- The three rows are in cyclic order xy, yz, zx. Their point labels and affine
coefficients retain exactly the data used by the original triangle condition. -/
structure Witness (C : Frame) (L M N : PlaneLine) where
  x : ℝ²
  y : ℝ²
  z : ℝ²
  w : ℝ²
  p : ℝ²
  q : ℝ²
  xy : pick C L 0=x ∧ pick C L 1=y ∧ pick C L 2=w
  yz : pick C M 0=q ∧ pick C M 1=y ∧ pick C M 2=z
  zx : pick C N 0=x ∧ pick C N 1=p ∧ pick C N 2=z
  t : ℝ
  u : ℝ
  v : ℝ
  onXY : w=(1-t) • x+t • y
  onXZ : z=(1-u) • x+u • p
  onQY : z=(1-v) • q+v • y

noncomputable def kind {C : Frame} {L M N : PlaneLine} (T : Witness C L M N) : ℕ :=
  if bracket T.x T.y T.z=0 then 0 else
    hitCount (bracket T.p T.q (pick C L 3)=0) (bracket T.w T.p (pick C M 3)=0)
      (bracket T.q T.w (pick C N 3)=0)

theorem line_parameter {C : Frame} {L : PlaneLine} (g : Good C L) {i j : Fin 4}
    (ij : i≠j) (id : i≠3) :
    ∃ s : ℝ, s≠0 ∧ pick C L 3=(1-s) • pick C L i+s • pick C L j := by
  have hi := (picked g i).2
  have hj := (picked g j).2
  have hd := (picked g 3).2
  have ne : pick C L i≠pick C L j := fun h=>first_ne g ij (congrArg (fun x : ℝ²=>x 0) h)
  have line_of_four {U : Finset ℝ²} {K : PlaneLine} {a b : ℝ²}
      (gf : K∈linesWithPointsFor 4 (U : Set ℝ²)) (ha : a∈K) (hb : b∈K) (ab : a≠b) :
      line[ℝ,a,b]=K := by
    obtain ⟨⟨_,_,_,_,_,rfl⟩,_⟩ := gf
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne ha hb ab
  have lineEq := line_of_four g.four hi hj ne
  have dd := (congrArg (fun K : PlaneLine => pick C L 3∈K) lineEq).mpr hd
  obtain ⟨s,h⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp dd
  rw [AffineMap.lineMap_apply_module] at h
  refine ⟨s,?_,h.symm⟩
  rintro rfl
  simp only [sub_zero,one_smul,zero_smul,add_zero] at h
  exact first_ne g id (congrArg (fun x : ℝ²=>x 0) h)

theorem affine_exponents {a b w : ℝ²} {t : ℝ} (h : w=(1-t) • a+t • b)
    (ha : w 0≠a 0) (hb : w 0≠b 0) : t≠0 ∧ 1-t≠0 := by
  constructor
  · rintro rfl
    simpa using ha (congrArg (fun z : ℝ²=>z 0) (by simpa using h : w=a))
  · intro eq
    have e : t=1 := by linarith
    rw [e] at h
    simpa using hb (congrArg (fun z : ℝ²=>z 0) (by simpa using h : w=b))

noncomputable def parameter (C : Frame) (L : PlaneLine) : ℝ :=
  ((pick C L 2) 0-(pick C L 0) 0)/((pick C L 1) 0-(pick C L 0) 0)

theorem parameter_ne {C : Frame} {L : PlaneLine} (gl : Good C L) :
    parameter C L ≠ 0 ∧ 1 - parameter C L ≠ 0 := by
  have h10 := first_ne gl (i:=1) (j:=0) (by decide)
  have h20 := first_ne gl (i:=2) (j:=0) (by decide)
  have h21 := first_ne gl (i:=2) (j:=1) (by decide)
  unfold parameter
  constructor
  · exact div_ne_zero (sub_ne_zero.mpr h20) (sub_ne_zero.mpr h10)
  · intro h
    have t : ((pick C L 2) 0 - (pick C L 0) 0)/((pick C L 1) 0 - (pick C L 0) 0) = 1 := by linarith
    have e := (div_eq_iff (sub_ne_zero.mpr h10)).mp t
    apply h21
    linarith

private theorem affine_coordinate {a b w : ℝ²} {t : ℝ}
    (h : w=(1-t) • a+t • b) (ab : a 0≠b 0) : (w 0-a 0)/(b 0-a 0)=t := by
  apply (div_eq_iff (sub_ne_zero.mpr ab.symm)).mpr
  rw [h]
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

theorem witness_parameters {C : Frame} {L M N : PlaneLine} (T : Witness C L M N)
    (gl : Good C L) (gm : Good C M) (gn : Good C N) :
    parameter C L=T.t ∧ parameter C M=T.v ∧ parameter C N=T.u := by
  obtain ⟨a,b,c⟩ := T.xy
  obtain ⟨d,e,f⟩ := T.yz
  obtain ⟨g,h,j⟩ := T.zx
  have fL := first_ne gl (i:=0) (j:=1) (by decide)
  have fM := first_ne gm (i:=0) (j:=1) (by decide)
  have fN := first_ne gn (i:=0) (j:=1) (by decide)
  simp only [parameter,a,b,c,d,e,f,g,h,j] at *
  exact ⟨affine_coordinate T.onXY fL,affine_coordinate T.onQY fM,affine_coordinate T.onXZ fN⟩

theorem hit_values {C : Frame} {L M N : PlaneLine} (gl : Good C L) (gm : Good C M) (gn : Good C N)
    (T : Witness C L M N) (hk : kind T=1) :
    let G := (1-T.u)*(T.t/(1-T.t))/T.v
    G=value C L 0 1 2 ∨ G=value C M 1 2 0 ∨ G=value C N 2 0 1 := by
  have flat : bracket T.x T.y T.z ≠ 0 := by
    intro e
    simp [kind,e] at hk
  obtain ⟨a,b,c⟩ := T.xy
  obtain ⟨d,e,f⟩ := T.yz
  obtain ⟨g,h,j⟩ := T.zx
  have each {A : PlaneLine} (ga : Good C A) (m n : Fin 4) (neq : m≠n) := first_ne ga neq
  have xy : T.x 0≠T.y 0 := by rw [←a,←b];exact each gl 0 1 (by decide)
  have yz : T.y 0≠T.z 0 := by rw [←e,←f];exact each gm 1 2 (by decide)
  have zx : T.z 0≠T.x 0 := by rw [←j,←g];exact each gn 2 0 (by decide)
  have tw := affine_exponents T.onXY
    (by rw [←c,←a];exact each gl 2 0 (by decide)) (by rw [←c,←b];exact each gl 2 1 (by decide))
  have uz := affine_exponents T.onXZ zx
    (by rw [←j,←h];exact each gn 2 1 (by decide))
  have vz := affine_exponents T.onQY
    (by rw [←f,←d];exact each gm 2 0 (by decide)) yz.symm
  obtain ⟨s,hs,sd⟩ := line_parameter gl (i:=0) (j:=1) (by decide) (by decide)
  obtain ⟨b',hb,be⟩ := line_parameter gm (i:=1) (j:=2) (by decide) (by decide)
  obtain ⟨c',hc,cf⟩ := line_parameter gn (i:=2) (j:=0) (by decide) (by decide)
  rw [a,b] at sd
  rw [e,f] at be
  rw [j,g] at cf
  have q := rotate_last T.onQY vz.2
  have p := (invert_affine T.onXZ uz.1).1
  have jend := (affine_exponents q (by rw [←d,←e];exact each gm 0 1 (by decide))
    (by rw [←d,←f];exact each gm 0 2 (by decide))).2
  have kend := (affine_exponents p (by rw [←h,←j];exact each gn 1 2 (by decide))
    (by rw [←h,←g];exact each gn 1 0 (by decide))).2
  have mix : (T.t/(1-T.t))*((1/(1-T.v))/(1-1/(1-T.v)))*
      (((T.u-1)/T.u)/(1-(T.u-1)/T.u))=(1-T.u)*(T.t/(1-T.t))/T.v := by
    field_simp [tw.2,uz.1,uz.2,vz.1,vz.2,jend,kend]
    ring
  simp only [kind,if_neg flat,hitCount] at hk
  by_cases hit : bracket T.p T.q (pick C L 3)=0
  · left
    rw [←mix]
    simpa only [value,a,b,c] using transversal_fourth flat xy tw.2 jend kend hs p q T.onXY sd hit
  by_cases hit' : bracket T.w T.p (pick C M 3)=0
  · right; left
    have fl : bracket T.y T.z T.x≠0 := by rwa [←bracket_cycle T.x T.y T.z]
    have e' := transversal_fourth fl yz jend kend tw.2 hb T.onXY p q be hit'
    simp only [value,d,e,f]
    rw [←mix,←e']
    ring
  · right; right
    have last : bracket T.q T.w (pick C N 3)=0 := by
      by_contra hn
      simp [hit,hit',hn] at hk
    have fl : bracket T.z T.x T.y≠0 := by rwa [bracket_cycle T.z T.x T.y]
    have e' := transversal_fourth fl zx kend tw.2 jend hc q T.onXY p cf last
    simp only [value,g,h,j]
    rw [←mix,←e']
    ring
end OMA.Erdos101OppositeTransversals

namespace Transversal101
open OMA.Erdos101OppositeTransversals EuclideanGeometry Finset
open scoped Classical

def Palette (A : Finset PlaneLine) (a b c r₀ r₁ r₂ : PlaneLine → ℝ) : Prop :=
  ∃ B⊆A, A.card ≤ 8192*B.card ∧ ∀ i∈B, ∀ j∈B, ∀ k∈B,
    (a i*b j*c k=r₀ i ∨ a i*b j*c k=r₁ j ∨ a i*b j*c k=r₂ k) → |a i*b j*c k|=1

theorem exact_from_selection (mass : ∀ (A : Finset PlaneLine) (a b c r₀ r₁ r₂ : PlaneLine → ℝ),
    (∀ l∈A, a l*b l*c l=1) → Palette A a b c r₀ r₁ r₂) :
    OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R1_H3_R3.H3 := by
  intro ρ hρ
  refine ⟨1,ρ/8192, by positivity,0,?_⟩
  intro S V _ col incl dis _ A P dense good
  let C : Frame := ⟨S,V,incl,dis,col⟩
  have gg {L} (hl : L∈A) : Good C L :=
    ⟨(good L hl).1,fun i=>(good L hl).2.1 i |>.2.2,(good L hl).2.2⟩
  have eqP {L} (hl : L∈A) (i : Fin 4) : pick C L i = P L i :=
    pick_eq (gg hl) ((good L hl).2.1 i).1 ((good L hl).2.1 i).2.1
  let a := fun L => parameter C L/(1-parameter C L)
  let b := fun L => 1/parameter C L
  let c := fun L => 1-parameter C L
  have diag (L) (hl : L∈A) : a L*b L*c L=1 := by
    obtain ⟨nz,no⟩ := parameter_ne (gg hl)
    dsimp only [a,b,c]
    field_simp [nz,no]
  obtain ⟨B,sub,many,keep⟩ := mass A a b c (fun L=>value C L 0 1 2)
    (fun L=>value C L 1 2 0) (fun L=>value C L 2 0 1) diag
  have manyR : (A.card : ℝ) ≤ 8192*(B.card : ℝ) := by exact_mod_cast many
  have density : ρ/8192*(S.card : ℝ)^2 ≤ (B.card : ℝ) := by linarith
  refine ⟨B,sub,density,({1}:Finset ℝˣ),by simp,?_⟩
  intro L l M m N n
  have al := sub l
  have am := sub m
  have an := sub n
  dsimp only
  intro yz zx zz t u v wt zu zv hits
  let T : Witness C L M N := {
    x := P L 0, y := P L 1, w := P L 2, q := P M 0, z := P M 2, p := P N 1
    xy := ⟨eqP al 0,eqP al 1,eqP al 2⟩
    yz := ⟨eqP am 0,(eqP am 1).trans yz,eqP am 2⟩
    zx := ⟨(eqP an 0).trans zx,eqP an 1,(eqP an 2).trans zz⟩
    t := t, u := u, v := v, onXY := wt, onXZ := zu, onQY := zv
  }
  have one : kind T = 1 := by
    simpa only [kind,T,bracket,hitCount,eqP al,eqP am,eqP an] using hits
  have inc := hit_values (gg al) (gg am) (gg an) T one
  obtain ⟨eL,eM,eN⟩ := witness_parameters T (gg al) (gg am) (gg an)
  let G := (1-u)*(t/(1-t))/v
  have factor : a L*b M*c N=G := by
    dsimp only [a,b,c,G]
    rw [eL,eM,eN]
    dsimp only [T]
    ring
  have fabs : |G|=1 := by
    rw [←factor]
    apply keep L l M m N n
    rw [factor]
    exact inc
  have neq {U : PlaneLine} (gu : Good C U) (i j k : Fin 4) (ij : i≠j) (ik : i≠k)
      (io : i≠3) (jk : j≠k) (jo : j≠3) (ko : k≠3) : value C U i j k≠ -1 :=
    (value_ne (first_ne gu ij) (first_ne gu ik) (first_ne gu io)
      (first_ne gu jk) (first_ne gu jo) (first_ne gu ko)).2
  have hn : G≠ -1 := by
    change G=value C L 0 1 2 ∨ G=value C M 1 2 0 ∨ G=value C N 2 0 1 at inc
    rcases inc with h|h|h
    · rw [h]; apply neq (gg al) <;> decide
    · rw [h]; apply neq (gg am) <;> decide
    · rw [h]; apply neq (gg an) <;> decide
  refine ⟨1,by simp,?_⟩
  change 1=G
  rcases le_total 0 G with pos|neg
  · rw [abs_of_nonneg pos] at fabs
    exact fabs.symm
  · rw [abs_of_nonpos neg] at fabs
    exact (hn (by linarith)).elim

end Transversal101

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R1_H3_R3.H3 := by
  classical
  apply Transversal101.exact_from_selection
  intro A a b c r₀ r₁ r₂ h
  exact Select101.mass A a b c r₀ r₁ r₂ h
