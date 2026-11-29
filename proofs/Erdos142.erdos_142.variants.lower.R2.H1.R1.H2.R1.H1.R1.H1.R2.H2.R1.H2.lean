import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1
import Mathlib
namespace OMA.S33v
open Finset
open scoped BigOperators
variable {p : ℕ} [Fact p.Prime]
noncomputable def V : ℕ → (ZMod p → ℝ) → ℝ
  | 0, F => (∑ x, F x) ^ 2
  | m+1, F => ∑ t, V m (fun x => F x * F (x + t))
def ee : ℕ → ℕ
  | 0 => 2
  | m+1 => 2 ^ (m+2) - 1 + ee m
lemma V_nonneg : ∀ (m : ℕ) (F : ZMod p → ℝ), 0 ≤ V m F
  | 0, _ => sq_nonneg _
  | m+1, _ => Finset.sum_nonneg fun _ _ => V_nonneg m _
noncomputable def Sm (m : ℕ) (F : ZMod p → ℝ) (g : Fin m → ZMod p → ℝ) (c : Fin m → ZMod p) : ℝ :=
  ∑ x, ∑ d, F x * ∏ i, g i (x + c i * d)
lemma sum_abs_le (g : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1) : |∑ x, g x| ≤ p := by
  calc |∑ x, g x| ≤ ∑ x, |g x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : ZMod p, (1:ℝ) := Finset.sum_le_sum fun x _ => hg x
    _ = p := by simp [ZMod.card]
lemma jens (a : ZMod p → ℝ) (k : ℕ) (hk : 0 < k) (hev : Even k) :
    (∑ t, a t) ^ k ≤ (p:ℝ) ^ (k-1) * ∑ t, a t ^ k := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have h := pow_sum_div_card_le_sum_pow (s := (Finset.univ : Finset (ZMod p))) (f := fun t => |a t|)
    (fun _ _ => abs_nonneg _) n
  have hp : (0:ℝ) < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [Finset.card_univ, ZMod.card, div_le_iff₀ (by positivity)] at h
  have h1 : (∑ t, a t) ^ (n+1) ≤ (∑ t, |a t|) ^ (n+1) := by
    rw [← hev.pow_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) _
  have h2 : ∑ t, |a t| ^ (n+1) = ∑ t, a t ^ (n+1) :=
    Finset.sum_congr rfl fun t _ => hev.pow_abs _
  rw [h2] at h
  simp only [Nat.add_sub_cancel]
  linarith [h1.trans h]
lemma sum3 (L : ZMod p → ZMod p → ZMod p → ℝ) :
    ∑ y, ∑ d, ∑ t, L y d t = ∑ t, ∑ d, ∑ y, L y d t := by
  calc ∑ y, ∑ d, ∑ t, L y d t = ∑ d, ∑ y, ∑ t, L y d t := Finset.sum_comm
    _ = ∑ d, ∑ t, ∑ y, L y d t := Finset.sum_congr rfl fun d _ => Finset.sum_comm
    _ = ∑ t, ∑ d, ∑ y, L y d t := Finset.sum_comm
lemma key0 (F : ZMod p → ℝ) (g : Fin 1 → ZMod p → ℝ) (c : Fin 1 → ZMod p)
    (hg : ∀ i x, |g i x| ≤ 1) (hc : ∀ i, c i ≠ 0) :
    (Sm 1 F g c) ^ 2 ≤ (p:ℝ) ^ 2 * V 0 F := by
  have h1 : Sm 1 F g c = (∑ x, F x) * ∑ y, g 0 y := by
    unfold Sm
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    simp only [Fin.prod_univ_one]
    exact Fintype.sum_equiv ((Equiv.mulLeft₀ (c 0) (hc 0)).trans (Equiv.addLeft x)) _ _ (fun d => rfl)
  rw [h1, mul_pow, V, mul_comm]
  have h3 := sum_abs_le (g 0) (hg 0)
  have h2 : (∑ y, g 0 y) ^ 2 ≤ (p:ℝ) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
lemma step (m : ℕ) (F : ZMod p → ℝ) (g : Fin (m+2) → ZMod p → ℝ) (c : Fin (m+2) → ZMod p)
    (hg : ∀ i x, |g i x| ≤ 1) :
    (Sm (m+2) F g c) ^ 2 ≤ p * ∑ t, Sm (m+1) (fun x => F x * F (x - c (Fin.last _) * t))
      (fun i z => g i.castSucc z * g i.castSucc (z + (c i.castSucc - c (Fin.last _)) * t))
      (fun i => c i.castSucc) := by
  set cl := c (Fin.last (m+1)) with hcl
  set Φ : ZMod p → ZMod p → ℝ := fun x d => F x * ∏ i : Fin (m+1), g i.castSucc (x + c i.castSucc * d) with hΦ
  have h1 : Sm (m+2) F g c = ∑ y, g (Fin.last _) y * ∑ d, Φ (y - cl * d) d := by
    unfold Sm
    have hpr : ∀ x d, ∏ i : Fin (m+2), g i (x + c i * d) =
        (∏ i : Fin (m+1), g i.castSucc (x + c i.castSucc * d)) * g (Fin.last _) (x + cl * d) :=
      fun x d => Fin.prod_univ_castSucc _
    simp_rw [hpr, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    refine Fintype.sum_equiv (Equiv.addRight (cl * d)) _ _ (fun x => ?_)
    simp only [Equiv.coe_addRight, hΦ, add_sub_cancel_right]
    ring
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod p)) (g (Fin.last _))
    (fun y => ∑ d, Φ (y - cl * d) d)
  have h3 : ∑ y, g (Fin.last (m+1)) y ^ 2 ≤ (p:ℝ) := by
    calc ∑ y, g (Fin.last (m+1)) y ^ 2 ≤ ∑ y : ZMod p, (1:ℝ) :=
          Finset.sum_le_sum fun y _ => (sq_le_one_iff_abs_le_one _).mpr (hg _ y)
      _ = p := by simp [ZMod.card]
  have h4 : ∑ y, (∑ d, Φ (y - cl * d) d) ^ 2 =
      ∑ t, Sm (m+1) (fun x => F x * F (x - cl * t))
      (fun i z => g i.castSucc z * g i.castSucc (z + (c i.castSucc - cl) * t))
      (fun i => c i.castSucc) := by
    have e0 : ∀ y, (∑ d, Φ (y - cl * d) d) ^ 2 = ∑ d, ∑ t, Φ (y - cl * d) d * Φ (y - cl * (d + t)) (d + t) := by
      intro y
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      exact (Fintype.sum_equiv (Equiv.addLeft d) _ _ (fun t => rfl)).symm
    simp_rw [e0]
    rw [sum3 (fun y d t => Φ (y - cl * d) d * Φ (y - cl * (d + t)) (d + t))]
    unfold Sm
    refine Finset.sum_congr rfl fun t _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    refine Fintype.sum_equiv (Equiv.subRight (cl * d)) _ _ (fun y => ?_)
    simp only [Equiv.subRight_apply, hΦ]
    rw [Finset.prod_mul_distrib]
    have e1 : y - cl * (d + t) = y - cl * d - cl * t := by ring
    have e2 : ∀ i : Fin (m+1), y - cl * (d + t) + c i.castSucc * (d + t)
        = y - cl * d + c i.castSucc * d + (c i.castSucc - cl) * t := fun i => by ring
    simp_rw [e2, e1]
    ring
  rw [h1]
  calc _ ≤ _ := h2
    _ ≤ (p:ℝ) * ∑ y, (∑ d, Φ (y - cl * d) d) ^ 2 :=
      mul_le_mul_of_nonneg_right h3 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = _ := by rw [h4]
lemma key : ∀ (m : ℕ) (F : ZMod p → ℝ) (g : Fin (m+1) → ZMod p → ℝ) (c : Fin (m+1) → ZMod p),
    (∀ i x, |g i x| ≤ 1) → (∀ i, c i ≠ 0) →
    (Sm (m+1) F g c) ^ (2 ^ (m+1)) ≤ (p:ℝ) ^ (ee m) * V m F
  | 0, F, g, c, hg, hc => by simpa [ee] using key0 F g c hg hc
  | m+1, F, g, c, hg, hc => by
    have hs := step m F g c hg
    have hcl : c (Fin.last (m+1)) ≠ 0 := hc _
    have hp0 : (0:ℝ) ≤ (p:ℝ) := Nat.cast_nonneg _
    have ih : ∀ t, (Sm (m+1) (fun x => F x * F (x - c (Fin.last _) * t))
        (fun i z => g i.castSucc z * g i.castSucc (z + (c i.castSucc - c (Fin.last _)) * t))
        (fun i => c i.castSucc)) ^ (2 ^ (m+1)) ≤
        (p:ℝ) ^ (ee m) * V m (fun x => F x * F (x - c (Fin.last _) * t)) := fun t =>
      key m _ _ _ (fun i z => by
        rw [abs_mul]; exact mul_le_one₀ (hg _ _) (abs_nonneg _) (hg _ _)) (fun i => hc _)
    have hV : ∑ t, V m (fun x => F x * F (x - c (Fin.last _) * t)) = V (m+1) F := by
      rw [V]
      refine Fintype.sum_equiv ((Equiv.mulLeft₀ _ hcl).trans (Equiv.neg _)) _ _ (fun t => ?_)
      simp [sub_eq_add_neg]
    have hk : 0 < 2 ^ (m+1) := by positivity
    have hev : Even (2 ^ (m+1)) := (Nat.even_pow.mpr ⟨even_two, by omega⟩)
    have hj := jens (fun t => Sm (m+1) (fun x => F x * F (x - c (Fin.last _) * t))
        (fun i z => g i.castSucc z * g i.castSucc (z + (c i.castSucc - c (Fin.last _)) * t))
        (fun i => c i.castSucc)) (2 ^ (m+1)) hk hev
    have he : ee (m+1) = 2 ^ (m+1) + (2 ^ (m+1) - 1) + ee m := by
      rw [ee, pow_succ 2 (m+1)]; omega
    calc (Sm (m+2) F g c) ^ (2 ^ (m+2)) = ((Sm (m+2) F g c) ^ 2) ^ (2 ^ (m+1)) := by
          rw [← pow_mul, pow_succ 2 (m+1), mul_comm]
      _ ≤ ((p:ℝ) * ∑ t, Sm (m+1) (fun x => F x * F (x - c (Fin.last _) * t))
        (fun i z => g i.castSucc z * g i.castSucc (z + (c i.castSucc - c (Fin.last _)) * t))
        (fun i => c i.castSucc)) ^ (2 ^ (m+1)) := pow_le_pow_left₀ (sq_nonneg _) hs _
      _ ≤ (p:ℝ) ^ (2 ^ (m+1)) * ((p:ℝ) ^ (2 ^ (m+1) - 1) * ∑ t, (p:ℝ) ^ (ee m) *
            V m (fun x => F x * F (x - c (Fin.last _) * t))) := by
          rw [mul_pow]
          refine mul_le_mul_of_nonneg_left (hj.trans ?_) (pow_nonneg hp0 _)
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ih t) (pow_nonneg hp0 _)
      _ = (p:ℝ) ^ (ee (m+1)) * V (m+1) F := by
          rw [← Finset.mul_sum, hV, he, pow_add, pow_add]; ring
noncomputable def Lam (g : Fin 6 → ZMod p → ℝ) : ℝ :=
  ∑ x, ∑ d, ∏ i : Fin 6, g i (x + (i.val : ZMod p) * d)
lemma Lam_bound (hp : 7 ≤ p) (j : Fin 6) (g : Fin 6 → ZMod p → ℝ) (hg : ∀ i x, |g i x| ≤ 1) :
    (Lam g) ^ 32 ≤ (p:ℝ) ^ 58 * V 4 (g j) := by
  have h1 : Lam g = Sm 5 (g j) (fun i => g (j.succAbove i))
      (fun i => ((j.succAbove i).val : ZMod p) - (j.val : ZMod p)) := by
    unfold Lam Sm
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    refine Fintype.sum_equiv (Equiv.addRight ((j.val : ZMod p) * d)) _ _ (fun x => ?_)
    rw [Fin.prod_univ_succAbove _ j]
    simp only [Equiv.coe_addRight]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 1; ring
  rw [h1]
  have h2 := key 4 (g j) (fun i => g (j.succAbove i))
    (fun i => ((j.succAbove i).val : ZMod p) - (j.val : ZMod p)) (fun i x => hg _ x) (fun i => by
      rw [sub_ne_zero]
      intro h
      have h3 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h
      have h4 : (j.succAbove i).val < p := lt_of_lt_of_le (j.succAbove i).isLt (by omega)
      have h5 : j.val < p := lt_of_lt_of_le j.isLt (by omega)
      rw [Nat.mod_eq_of_lt h4, Nat.mod_eq_of_lt h5] at h3
      exact Fin.succAbove_ne j i (Fin.val_injective h3))
  have h6 : ee 4 = 58 := by decide
  rw [h6] at h2
  exact h2
lemma sq_eq (G : ZMod p → ℝ) : (∑ x, G x) ^ 2 = ∑ h, ∑ x, G x * G (x + h) := by
  rw [Finset.sum_comm, sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact (Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun t => rfl)).symm
lemma small_prime (q : ℕ) (hq : q.Prime) (h : q < 7) : q = 2 ∨ q = 3 ∨ q = 5 := by
  have h2 := hq.two_le
  interval_cases q
  · simp
  · simp
  · exact absurd hq (by norm_num)
  · simp
  · exact absurd hq (by norm_num)
lemma core (E : Finset (ZMod p))
    (hE : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 6 → a + (i : ZMod p) * d ∈ E)
    (hα : 2 ≤ ((E.card : ℝ) / (p : ℝ)) ^ 5 * (p : ℝ)) :
    (p : ℝ) ^ 6 * (((E.card : ℝ) / (p : ℝ)) ^ 6 / 12) ^ 32 ≤
      V 4 (fun x : ZMod p => (if x ∈ E then (1 : ℝ) else 0) - (E.card : ℝ) / (p : ℝ)) := by
  have hpp := (Fact.out : p.Prime)
  have hp0 : (0:ℝ) < (p:ℝ) := by exact_mod_cast hpp.pos
  have hcard : (E.card : ℝ) ≤ (p:ℝ) := by
    have := Finset.card_le_univ E
    rw [ZMod.card] at this
    exact_mod_cast this
  set α : ℝ := (E.card : ℝ) / (p : ℝ) with hαdef
  have hα0 : 0 ≤ α := by positivity
  have hα1 : α ≤ 1 := by rw [hαdef, div_le_one hp0]; exact hcard
  have hαp : α * p = E.card := by rw [hαdef]; field_simp
  have hp7 : 7 ≤ p := by
    by_contra hlt
    have hsm := small_prime p hpp (by omega)
    have hne : E ≠ Finset.univ := by
      intro hu
      exact hE ⟨0, 1, one_ne_zero, fun i _ => by rw [hu]; exact Finset.mem_univ _⟩
    have hc1 : E.card < p := by
      obtain ⟨x0, hx0⟩ : ∃ x, x ∉ E := by
        by_contra h
        exact hne (Finset.eq_univ_iff_forall.mpr (fun x => by by_contra hx; exact h ⟨x, hx⟩))
      have := Finset.card_lt_univ_of_notMem hx0
      rwa [ZMod.card] at this
    have hc2 : (E.card : ℝ) ≤ (p:ℝ) - 1 := by
      have : E.card + 1 ≤ p := hc1
      have : ((E.card + 1 : ℕ) : ℝ) ≤ (p:ℝ) := by exact_mod_cast this
      push_cast at this; linarith
    have hb : α ≤ ((p:ℝ) - 1) / p := by rw [hαdef]; exact div_le_div_of_nonneg_right hc2 hp0.le
    have hb5 : α ^ 5 ≤ (((p:ℝ) - 1) / p) ^ 5 := pow_le_pow_left₀ hα0 hb 5
    have hb6 : α ^ 5 * p ≤ (((p:ℝ) - 1) / p) ^ 5 * p := mul_le_mul_of_nonneg_right hb5 hp0.le
    rcases hsm with h | h | h
    · have hP : (p:ℝ) = 2 := by exact_mod_cast h
      rw [hP] at hb6 hα; norm_num at hb6; linarith
    · have hP : (p:ℝ) = 3 := by exact_mod_cast h
      rw [hP] at hb6 hα; norm_num at hb6; linarith
    · have hP : (p:ℝ) = 5 := by exact_mod_cast h
      rw [hP] at hb6 hα; norm_num at hb6; linarith
  set A : ZMod p → ℝ := fun x => if x ∈ E then (1 : ℝ) else 0 with hA
  have hA01 : ∀ x, A x = 0 ∨ A x = 1 := fun x => by
    by_cases h : x ∈ E <;> simp [hA, h]
  have hAabs : ∀ x, |A x| ≤ 1 := fun x => by rcases hA01 x with h | h <;> rw [h] <;> norm_num
  set f : ZMod p → ℝ := fun x => A x - α with hf
  have hfabs : ∀ x, |f x| ≤ 1 := fun x => by
    rw [hf, abs_le]; rcases hA01 x with h | h <;> simp only [h] <;> constructor <;> linarith
  set v : Fin 6 → Fin 6 → ZMod p → ℝ := fun j i => if i < j then (fun _ => α) else if i = j then f else A with hv
  have hvabs : ∀ j i x, |v j i x| ≤ 1 := fun j i x => by
    simp only [hv]
    split_ifs
    · rw [abs_of_nonneg hα0]; exact hα1
    · exact hfabs x
    · exact hAabs x
  have hvj : ∀ j, v j j = f := fun j => by simp [hv]
  have htel : Lam (fun _ => A) - Lam (fun _ : Fin 6 => fun _ : ZMod p => α) = ∑ j, Lam (v j) := by
    unfold Lam
    simp only [← Finset.sum_sub_distrib]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [Fin.prod_univ_six, Fin.sum_univ_six, hv, hf]
    simp
    ring
  have hLA : Lam (fun _ => A) ≤ E.card := by
    unfold Lam
    have h1 : ∀ x : ZMod p, ∑ d, ∏ i : Fin 6, A (x + (i.val : ZMod p) * d) ≤ A x := by
      intro x
      rw [Finset.sum_eq_single 0]
      · simp only [mul_zero, add_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rcases hA01 x with h | h <;> rw [h] <;> norm_num
      · intro d _ hd
        by_contra hne
        rw [← ne_eq, Finset.prod_ne_zero_iff] at hne
        refine hE ⟨x, d, hd, fun i hi => ?_⟩
        have h2 := hne ⟨i, hi⟩ (Finset.mem_univ _)
        by_contra hmem
        exact h2 (by simp [hA, hmem])
      · intro h; exact absurd (Finset.mem_univ _) h
    calc ∑ x, ∑ d, ∏ i : Fin 6, A (x + (i.val : ZMod p) * d) ≤ ∑ x, A x := Finset.sum_le_sum fun x _ => h1 x
      _ = E.card := by simp [hA]
  have hLα : Lam (fun _ : Fin 6 => fun _ : ZMod p => α) = (p:ℝ) ^ 2 * α ^ 6 := by
    unfold Lam
    simp [ZMod.card]
    ring
  by_contra hcon
  rw [not_le] at hcon
  set B : ℝ := (p:ℝ) ^ 2 * α ^ 6 / 12 with hB
  have hB0 : 0 ≤ B := by positivity
  have hlt : ∀ j, |Lam (v j)| < B := by
    intro j
    have h1 := Lam_bound hp7 j (v j) (hvabs j)
    rw [hvj j] at h1
    have h2 : |Lam (v j)| ^ 32 < B ^ 32 := by
      rw [Even.pow_abs (by decide)]
      calc (Lam (v j)) ^ 32 ≤ (p:ℝ) ^ 58 * V 4 f := h1
        _ < (p:ℝ) ^ 58 * ((p:ℝ) ^ 6 * (α ^ 6 / 12) ^ 32) := mul_lt_mul_of_pos_left hcon (by positivity)
        _ = B ^ 32 := by rw [hB]; ring
    exact lt_of_pow_lt_pow_left₀ 32 hB0 h2
  have hsum : ∑ j : Fin 6, |Lam (v j)| < ∑ j : Fin 6, B :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ => hlt j)
  have hneg : -(∑ j : Fin 6, Lam (v j)) ≤ ∑ j : Fin 6, |Lam (v j)| := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun j _ => neg_le_abs _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hkey : α * p * 2 ≤ (p:ℝ) ^ 2 * α ^ 6 := by
    have : α * p * 2 ≤ α * p * (α ^ 5 * p) := mul_le_mul_of_nonneg_left hα (by positivity)
    calc α * p * 2 ≤ α * p * (α ^ 5 * p) := this
      _ = (p:ℝ) ^ 2 * α ^ 6 := by ring
  rw [hB] at hsum
  push_cast at hsum
  linarith
end OMA.S33v
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1.H2 := by
  intro p _ E hE α f g1 g2 g3 g4 hα
  refine (OMA.S33v.core E hE hα).trans (le_of_eq ?_)
  simp only [OMA.S33v.V]
  refine Finset.sum_congr rfl fun h1 _ => Finset.sum_congr rfl fun h2 _ =>
    Finset.sum_congr rfl fun h3 _ => Finset.sum_congr rfl fun h4 _ => ?_
  exact OMA.S33v.sq_eq _
