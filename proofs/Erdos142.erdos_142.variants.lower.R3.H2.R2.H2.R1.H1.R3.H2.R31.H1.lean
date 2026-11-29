import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R1_H1_R3_H2_R31
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R3.H2.R2.H2.R1.H1.R3.H2.R31.H1 (popular fibres).
-- If the 2-fold derivative spectrum of f along ξ(h₁, h₂) has mass at least θ p ^ 4,
-- θ = (α ^ 5 / 10) ^ 16, then at least (θ / 2) ^ 4 p values of h₁ have a frequency function
-- ξ(h₁, ·) with at least (θ / 2) ^ 4 p ^ 3 additive quadruples.
-- Proof. For fixed h₁ put g x = f x * f (x + h₁); the fibre mass T(h₁) is the 1-fold
-- spectrum mass of g along ξ(h₁, ·). The Cauchy-Schwarz energy inequality
-- T ^ 4 ≤ p ^ 9 * E(ξ(h₁, ·)) and T ≤ p ^ 3 hold on every fibre. If E(ξ(h₁, ·)) is below
-- (θ / 2) ^ 4 p ^ 3 then T(h₁) ≤ p ^ 3 θ / 2. Summing over h₁ (Markov) gives at least
-- θ p / 2 good fibres, and (θ / 2) ^ 4 ≤ θ / 2.
--
-- The lemmas `e` to `count_eq` below (the energy inequality for a one-parameter
-- frequency function) are copied from the merged upstream proof
-- proofs/Erdos142.erdos_142.variants.lower.R3.H2.R2.H1.R2.H2.R1.H3.lean (namespace OMA.S14E
-- there). Everything after them (fibres, bounds, Markov) is new.

namespace OMA.S43F
open Finset
open scoped ComplexConjugate

noncomputable def e {p : ℕ} [Fact p.Prime] (t : ZMod p) : ℂ := ZMod.stdAddChar t

lemma e_eq {p : ℕ} [Fact p.Prime] (t : ZMod p) :
    Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (p : ℂ)) = e t := by
  unfold e
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]

lemma e_add {p : ℕ} [Fact p.Prime] (a b : ZMod p) : e (a + b) = e a * e b := by
  unfold e
  exact AddChar.map_add_eq_mul _ _ _

lemma e_conj {p : ℕ} [Fact p.Prime] (a : ZMod p) : conj (e a) = e (-a) := by
  unfold e
  rw [AddChar.map_neg_eq_conj]

lemma e_mul_conj {p : ℕ} [Fact p.Prime] (a b : ZMod p) : e a * conj (e b) = e (a - b) := by
  rw [e_conj, ← e_add, sub_eq_add_neg]

lemma e_sum {p : ℕ} [Fact p.Prime] (b : ZMod p) :
    ∑ u : ZMod p, e (u * b) = if b = 0 then (p : ℂ) else 0 := by
  unfold e
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p)]
  simp [ZMod.card]

lemma nsq_sum {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] (c : ι → ℝ) (t : ι → ZMod p) :
    ((‖∑ i, (c i : ℂ) * e (t i)‖ ^ 2 : ℝ) : ℂ) = ∑ i, ∑ j, (c i : ℂ) * (c j : ℂ) * e (t i - t j) := by
  push_cast
  rw [← Complex.mul_conj', map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul (starRingEnd ℂ), Complex.conj_ofReal, ← e_mul_conj]
  ring

lemma nsq_sum1 {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] (t : ι → ZMod p) :
    ((‖∑ i, e (t i)‖ ^ 2 : ℝ) : ℂ) = ∑ i, ∑ j, e (t i - t j) := by
  have := nsq_sum (fun _ : ι => (1 : ℝ)) t
  simpa using this

lemma ccs {ι : Type} [Fintype ι] (a : ι → ℝ) (b : ι → ℂ) (M : ℝ) (ha : ∀ i, |a i| ≤ M) :
    ‖∑ i, (a i : ℂ) * b i‖ ^ 2 ≤ M ^ 2 * (Fintype.card ι) * ∑ i, ‖b i‖ ^ 2 := by
  have h1 : ‖∑ i, (a i : ℂ) * b i‖ ≤ ∑ i, |a i| * ‖b i‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |a i|) (fun i => ‖b i‖)
  have h3 : ∑ i, |a i| ^ 2 ≤ M ^ 2 * Fintype.card ι := by
    calc ∑ i, |a i| ^ 2 ≤ ∑ _i : ι, M ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (abs_nonneg _) (ha i) 2
      _ = M ^ 2 * Fintype.card ι := by simp [mul_comm]
  calc ‖∑ i, (a i : ℂ) * b i‖ ^ 2 ≤ (∑ i, |a i| * ‖b i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ i, |a i| ^ 2) * ∑ i, ‖b i‖ ^ 2 := h2
    _ ≤ M ^ 2 * Fintype.card ι * ∑ i, ‖b i‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h3 (Finset.sum_nonneg fun i _ => sq_nonneg _)

lemma shiftC {p : ℕ} [Fact p.Prime] (y : ZMod p) (G : ZMod p → ℂ) : ∑ y', G y' = ∑ h, G (y + h) :=
  (Equiv.sum_comp (Equiv.addLeft y) G).symm

lemma shiftR {p : ℕ} [Fact p.Prime] (y : ZMod p) (G : ZMod p → ℝ) : ∑ y', G y' = ∑ h, G (y + h) :=
  (Equiv.sum_comp (Equiv.addLeft y) G).symm

lemma abs_mul_le {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  exact mul_le_one₀ ha (abs_nonneg _) hb

set_option maxHeartbeats 1000000 in
lemma energy {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) (ξ : ZMod p → ZMod p) :
    (∑ h : ZMod p, ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) * e (x * ξ h)‖ ^ 2) ^ 4 ≤
      (p : ℝ) ^ 9 * ∑ s : ZMod p, ∑ h : ZMod p, ∑ h' : ZMod p,
        (if ξ h - ξ (h + s) = ξ h' - ξ (h' + s) then (1 : ℝ) else 0) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  -- (A)
  have hA : ((∑ h : ZMod p, ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) * e (x * ξ h)‖ ^ 2 : ℝ) : ℂ)
      = ∑ u : ZMod p, ∑ x : ZMod p, ((f x * f (x + u) : ℝ) : ℂ) *
          ∑ h : ZMod p, ((f (x + h) * f (x + h + u) : ℝ) : ℂ) * e (ξ h * (-u)) := by
    rw [Complex.ofReal_sum]
    have h1 : ∀ h : ZMod p, ((‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) * e (x * ξ h)‖ ^ 2 : ℝ) : ℂ)
        = ∑ x : ZMod p, ∑ u : ZMod p, ((f x * f (x + u) : ℝ) : ℂ) *
            (((f (x + h) * f (x + h + u) : ℝ) : ℂ) * e (ξ h * (-u))) := by
      intro h
      rw [nsq_sum (fun x => f x * f (x + h)) (fun x => x * ξ h)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [shiftC x]
      refine Finset.sum_congr rfl fun u _ => ?_
      have e1 : x * ξ h - (x + u) * ξ h = ξ h * (-u) := by ring
      rw [e1, add_right_comm x u h]
      push_cast
      ring
    simp_rw [h1, Finset.mul_sum]
    exact Finset.sum_comm.trans ((Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans Finset.sum_comm)
  -- (B)
  have hB : ∀ u : ZMod p, ((∑ x : ZMod p, ‖∑ h : ZMod p, ((f (x + h) * f (x + h + u) : ℝ) : ℂ) * e (ξ h * (-u))‖ ^ 2 : ℝ) : ℂ)
      = ∑ s : ZMod p, ((∑ z : ZMod p, (f z * f (z + u)) * (f (z + s) * f (z + s + u)) : ℝ) : ℂ) *
          ∑ h : ZMod p, e ((ξ h - ξ (h + s)) * (-u)) := by
    intro u
    rw [Complex.ofReal_sum]
    have h1 : ∀ x : ZMod p, ((‖∑ h : ZMod p, ((f (x + h) * f (x + h + u) : ℝ) : ℂ) * e (ξ h * (-u))‖ ^ 2 : ℝ) : ℂ)
        = ∑ h : ZMod p, ∑ h' : ZMod p, ((f (x + h) * f (x + h + u) : ℝ) : ℂ) *
            ((f (x + h') * f (x + h' + u) : ℝ) : ℂ) * e ((ξ h - ξ h') * (-u)) := by
      intro x
      rw [nsq_sum (fun h => f (x + h) * f (x + h + u)) (fun h => ξ h * (-u))]
      refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => ?_
      have e1 : ξ h * (-u) - ξ h' * (-u) = (ξ h - ξ h') * (-u) := by ring
      rw [e1]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ h : ZMod p, (∑ x : ZMod p, ∑ h' : ZMod p, ((f (x + h) * f (x + h + u) : ℝ) : ℂ) *
            ((f (x + h') * f (x + h' + u) : ℝ) : ℂ) * e ((ξ h - ξ h') * (-u)))
        = ∑ s : ZMod p, ((∑ z : ZMod p, (f z * f (z + u)) * (f (z + s) * f (z + s + u)) : ℝ) : ℂ) *
            e ((ξ h - ξ (h + s)) * (-u)) := by
      intro h
      rw [Finset.sum_comm, shiftC h]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_mul]
      congr 1
      rw [Complex.ofReal_sum]
      refine Fintype.sum_equiv (Equiv.addRight h) _ _ (fun x => ?_)
      simp only [Equiv.coe_addRight]
      have e2 : x + (h + s) = x + h + s := by ring
      rw [e2]
      push_cast
      ring
    simp_rw [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
  -- (D)
  have hD : ∀ s : ZMod p, (∑ u : ZMod p, ‖∑ h : ZMod p, e ((ξ h - ξ (h + s)) * (-u))‖ ^ 2)
      = ∑ h : ZMod p, ∑ h' : ZMod p,
          (p : ℝ) * (if ξ h - ξ (h + s) = ξ h' - ξ (h' + s) then (1 : ℝ) else 0) := by
    intro s
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum]
    simp_rw [nsq_sum1]
    rw [Finset.sum_comm, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_comm, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun h' _ => ?_
    have e1 : ∀ u : ZMod p, (ξ h - ξ (h + s)) * (-u) - (ξ h' - ξ (h' + s)) * (-u)
        = u * ((ξ h' - ξ (h' + s)) - (ξ h - ξ (h + s))) := by
      intro u
      ring
    simp_rw [e1]
    rw [e_sum]
    by_cases hc : ξ h - ξ (h + s) = ξ h' - ξ (h' + s)
    · simp [hc]
    · have hne : (ξ h' - ξ (h' + s)) - (ξ h - ξ (h + s)) ≠ 0 := sub_ne_zero.mpr (Ne.symm hc)
      simp [hc, hne]
  -- real inequalities
  set W : ℝ := ∑ h : ZMod p, ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) * e (x * ξ h)‖ ^ 2 with hW
  set W2 : ℝ := ∑ u : ZMod p, ∑ x : ZMod p,
    ‖∑ h : ZMod p, ((f (x + h) * f (x + h + u) : ℝ) : ℂ) * e (ξ h * (-u))‖ ^ 2 with hW2
  set W3 : ℝ := ∑ s : ZMod p, ∑ u : ZMod p, ‖∑ h : ZMod p, e ((ξ h - ξ (h + s)) * (-u))‖ ^ 2 with hW3
  have i1 : W ^ 2 ≤ (p : ℝ) ^ 2 * W2 := by
    have c1 := ccs (fun q : ZMod p × ZMod p => f q.2 * f (q.2 + q.1))
      (fun q => ∑ h : ZMod p, ((f (q.2 + h) * f (q.2 + h + q.1) : ℝ) : ℂ) * e (ξ h * (-q.1))) 1
      (fun q => abs_mul_le (hf _) (hf _))
    simp only [Fintype.sum_prod_type, Fintype.card_prod, ZMod.card, Nat.cast_mul] at c1
    rw [← hA, Complex.norm_real, Real.norm_eq_abs, sq_abs] at c1
    calc W ^ 2 ≤ 1 ^ 2 * ((p : ℝ) * p) * W2 := c1
      _ = (p : ℝ) ^ 2 * W2 := by ring
  have hcc : ∀ u s : ZMod p, |∑ z : ZMod p, (f z * f (z + u)) * (f (z + s) * f (z + s + u))| ≤ (p : ℝ) := by
    intro u s
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ z : ZMod p, |(f z * f (z + u)) * (f (z + s) * f (z + s + u))| ≤ ∑ _z : ZMod p, (1 : ℝ) :=
          Finset.sum_le_sum fun z _ => abs_mul_le (abs_mul_le (hf _) (hf _)) (abs_mul_le (hf _) (hf _))
      _ = p := by simp [ZMod.card]
  have i2 : W2 ^ 2 ≤ (p : ℝ) ^ 4 * W3 := by
    have hW2c : ((W2 : ℝ) : ℂ) = ∑ u : ZMod p, ∑ s : ZMod p,
        ((∑ z : ZMod p, (f z * f (z + u)) * (f (z + s) * f (z + s + u)) : ℝ) : ℂ) *
          ∑ h : ZMod p, e ((ξ h - ξ (h + s)) * (-u)) := by
      rw [hW2, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun u _ => hB u
    have c2 := ccs (fun q : ZMod p × ZMod p => ∑ z : ZMod p, (f z * f (z + q.1)) * (f (z + q.2) * f (z + q.2 + q.1)))
      (fun q => ∑ h : ZMod p, e ((ξ h - ξ (h + q.2)) * (-q.1))) (p : ℝ) (fun q => hcc q.1 q.2)
    simp only [Fintype.sum_prod_type, Fintype.card_prod, ZMod.card, Nat.cast_mul] at c2
    rw [← hW2c, Complex.norm_real, Real.norm_eq_abs, sq_abs, Finset.sum_comm] at c2
    calc W2 ^ 2 ≤ (p : ℝ) ^ 2 * ((p : ℝ) * p) * W3 := c2
      _ = (p : ℝ) ^ 4 * W3 := by ring
  have i3 : W3 = (p : ℝ) * ∑ s : ZMod p, ∑ h : ZMod p, ∑ h' : ZMod p,
        (if ξ h - ξ (h + s) = ξ h' - ξ (h' + s) then (1 : ℝ) else 0) := by
    rw [hW3]
    simp_rw [hD, ← Finset.mul_sum]
  calc W ^ 4 = (W ^ 2) ^ 2 := by ring
    _ ≤ ((p : ℝ) ^ 2 * W2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) i1 2
    _ = (p : ℝ) ^ 4 * W2 ^ 2 := by ring
    _ ≤ (p : ℝ) ^ 4 * ((p : ℝ) ^ 4 * W3) := mul_le_mul_of_nonneg_left i2 (pow_nonneg hp.le 4)
    _ = _ := by rw [i3]; ring

lemma rotR {Y : Type} [Fintype Y] (g : Y → Y → Y → ℝ) :
    ∑ c, ∑ a, ∑ b, g c a b = ∑ a, ∑ b, ∑ c, g c a b :=
  Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)

lemma count_eq {p : ℕ} [Fact p.Prime] (ξ : ZMod p → ZMod p) :
    ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
            (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
              ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)).card : ℕ) : ℝ)
      = ∑ s : ZMod p, ∑ h : ZMod p, ∑ h' : ZMod p,
        (if ξ h - ξ (h + s) = ξ h' - ξ (h' + s) then (1 : ℝ) else 0) := by
  rw [Finset.card_filter]
  push_cast
  simp only [Fintype.sum_prod_type]
  have hb : ∀ a c d : ZMod p, (∑ b : ZMod p, (if a + b = c + d ∧ ξ a + ξ b = ξ c + ξ d then (1 : ℝ) else 0))
      = if ξ a + ξ (c + d - a) = ξ c + ξ d then 1 else 0 := by
    intro a c d
    rw [Finset.sum_eq_single (c + d - a)]
    · have e1 : a + (c + d - a) = c + d := by ring
      simp [e1]
    · intro b _ hb
      have hne : ¬ (a + b = c + d) := fun h => hb (by rw [← h]; ring)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h1 : ∀ a : ZMod p, (∑ b : ZMod p, ∑ c : ZMod p, ∑ d : ZMod p,
        (if a + b = c + d ∧ ξ a + ξ b = ξ c + ξ d then (1 : ℝ) else 0))
      = ∑ c : ZMod p, ∑ s : ZMod p, (if ξ a - ξ (a + s) = ξ c - ξ (c + s) then (1 : ℝ) else 0) := by
    intro a
    rw [rotR]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp_rw [hb]
    rw [shiftR a]
    refine Finset.sum_congr rfl fun s _ => ?_
    have e2 : c + (a + s) - a = c + s := by ring
    rw [e2]
    exact if_congr ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩ rfl rfl
  simp_rw [h1]
  exact (rotR (fun s a c => if ξ a - ξ (a + s) = ξ c - ξ (c + s) then (1 : ℝ) else 0)).symm

-- End of the copied block. New material from here on.

/-- Spectrum mass of `g` along the one-parameter frequency function `ξ`. -/
noncomputable def mass {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) (ξ : ZMod p → ZMod p) : ℝ :=
  ∑ h : ZMod p, ‖∑ x : ZMod p, ((g x * g (x + h) : ℝ) : ℂ) * e (x * ξ h)‖ ^ 2

lemma mass_nonneg {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) (ξ : ZMod p → ZMod p) :
    0 ≤ mass g ξ := by
  unfold mass
  exact Finset.sum_nonneg fun h _ => sq_nonneg _

lemma mass_pow_le {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1)
    (ξ : ZMod p → ZMod p) :
    mass g ξ ^ 4 ≤ (p : ℝ) ^ 9 *
      ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
            (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
              ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)).card : ℕ) : ℝ) := by
  rw [count_eq]
  exact energy g hg ξ

lemma mass_le {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1)
    (ξ : ZMod p → ZMod p) : mass g ξ ≤ (p : ℝ) ^ 3 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : mass g ξ ^ 4 ≤ (p : ℝ) ^ 9 * ∑ s : ZMod p, ∑ h : ZMod p, ∑ h' : ZMod p,
        (if ξ h - ξ (h + s) = ξ h' - ξ (h' + s) then (1 : ℝ) else 0) := energy g hg ξ
  have h2 : ∑ s : ZMod p, ∑ h : ZMod p, ∑ h' : ZMod p,
      (if ξ h - ξ (h + s) = ξ h' - ξ (h' + s) then (1 : ℝ) else 0) ≤ (p : ℝ) ^ 3 := by
    calc ∑ s : ZMod p, ∑ h : ZMod p, ∑ h' : ZMod p,
          (if ξ h - ξ (h + s) = ξ h' - ξ (h' + s) then (1 : ℝ) else 0)
        ≤ ∑ _s : ZMod p, ∑ _h : ZMod p, ∑ _h' : ZMod p, (1 : ℝ) := by
          refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun h _ =>
            Finset.sum_le_sum fun h' _ => ?_
          split_ifs <;> norm_num
      _ = (p : ℝ) ^ 3 := by
          simp [ZMod.card]
          ring
  have h3 : mass g ξ ^ 4 ≤ ((p : ℝ) ^ 3) ^ 4 := by
    calc mass g ξ ^ 4 ≤ (p : ℝ) ^ 9 * ∑ s : ZMod p, ∑ h : ZMod p, ∑ h' : ZMod p,
          (if ξ h - ξ (h + s) = ξ h' - ξ (h' + s) then (1 : ℝ) else 0) := h1
      _ ≤ (p : ℝ) ^ 9 * (p : ℝ) ^ 3 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ((p : ℝ) ^ 3) ^ 4 := by ring
  by_contra hcon
  push_neg at hcon
  have h4 : ((p : ℝ) ^ 3) ^ 4 < mass g ξ ^ 4 :=
    pow_lt_pow_left₀ hcon (by positivity) (by norm_num)
  linarith

/-- Markov over the fibres. -/
lemma markov_core {p : ℕ} [Fact p.Prime] (T Qr : ZMod p → ℝ) (θ c : ℝ)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hc : c = (θ / 2) ^ 4)
    (hT0 : ∀ i, 0 ≤ T i) (hTB : ∀ i, T i ≤ (p : ℝ) ^ 3)
    (hTQ : ∀ i, T i ^ 4 ≤ (p : ℝ) ^ 9 * Qr i)
    (hmass : (p : ℝ) ^ 4 * θ ≤ ∑ i, T i) :
    c * (p : ℝ) ≤
      (((Finset.univ : Finset (ZMod p)).filter (fun i => c * (p : ℝ) ^ 3 ≤ Qr i)).card : ℝ) := by
  classical
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  generalize hS : (Finset.univ : Finset (ZMod p)).filter (fun i => c * (p : ℝ) ^ 3 ≤ Qr i) = S
  have hmem : ∀ i, i ∈ S ↔ c * (p : ℝ) ^ 3 ≤ Qr i := by
    intro i
    rw [← hS, Finset.mem_filter]
    simp
  have hpt : ∀ i, T i ≤ (if i ∈ S then (p : ℝ) ^ 3 else 0) + (p : ℝ) ^ 3 * (θ / 2) := by
    intro i
    have hpos : 0 ≤ (p : ℝ) ^ 3 * (θ / 2) := by positivity
    by_cases hi : i ∈ S
    · rw [if_pos hi]
      have := hTB i
      linarith
    · rw [if_neg hi, zero_add]
      have hlt : Qr i < c * (p : ℝ) ^ 3 := lt_of_not_ge fun hge => hi ((hmem i).mpr hge)
      by_contra hcon
      push_neg at hcon
      have h4 : ((p : ℝ) ^ 3 * (θ / 2)) ^ 4 ≤ T i ^ 4 := pow_le_pow_left₀ hpos hcon.le 4
      have h5 := hTQ i
      have h6 : (p : ℝ) ^ 9 * Qr i < (p : ℝ) ^ 9 * (c * (p : ℝ) ^ 3) :=
        mul_lt_mul_of_pos_left hlt (by positivity)
      have h7 : ((p : ℝ) ^ 3 * (θ / 2)) ^ 4 = (p : ℝ) ^ 9 * (c * (p : ℝ) ^ 3) := by
        rw [hc]
        ring
      linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (ZMod p))) => hpt i
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, nsmul_eq_mul] at hsum
  have h1 : (p : ℝ) ^ 3 * (θ / 2 * (p : ℝ)) ≤ (p : ℝ) ^ 3 * (S.card : ℝ) := by
    have e1 : (p : ℝ) ^ 3 * (θ / 2 * (p : ℝ)) =
        (p : ℝ) ^ 4 * θ - (p : ℝ) * ((p : ℝ) ^ 3 * (θ / 2)) := by ring
    rw [e1]
    linarith
  have h2 : θ / 2 * (p : ℝ) ≤ (S.card : ℝ) := le_of_mul_le_mul_left h1 (by positivity)
  have h0 : 0 ≤ θ / 2 := by positivity
  have h3 : c ≤ θ / 2 := by
    rw [hc]
    calc (θ / 2) ^ 4 = θ / 2 * (θ / 2) ^ 3 := by ring
      _ ≤ θ / 2 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ h0 (by linarith)) h0
      _ = θ / 2 := mul_one _
  calc c * (p : ℝ) ≤ θ / 2 * (p : ℝ) := mul_le_mul_of_nonneg_right h3 hp.le
    _ ≤ (S.card : ℝ) := h2

end OMA.S43F

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H2_R1_H1_R3_H2_R31.H1 := by
  intro p _ f α hf hα0 hα1 ξ hmass
  simp_rw [OMA.S43F.e_eq] at hmass
  have hterm : ∀ h₁ h₂ x : ZMod p, f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) =
      (f x * f (x + h₁)) * (f (x + h₂) * f (x + h₂ + h₁)) := by
    intro h₁ h₂ x
    rw [add_right_comm x h₁ h₂]
    ring
  simp_rw [hterm] at hmass
  have hg : ∀ h₁ x : ZMod p, |f x * f (x + h₁)| ≤ 1 := fun h₁ x =>
    OMA.S43F.abs_mul_le (hf x) (hf _)
  have hθ0 : 0 < (α ^ 5 / 10) ^ 16 := by positivity
  have hθ1 : (α ^ 5 / 10) ^ 16 ≤ 1 := by
    apply pow_le_one₀ (by positivity)
    have : α ^ 5 ≤ 1 := pow_le_one₀ hα0.le hα1
    linarith
  have hc : α ^ 320 / (16 * 10 ^ 64) = ((α ^ 5 / 10) ^ 16 / 2) ^ 4 := by ring
  have hmass' : (p : ℝ) ^ 4 * (α ^ 5 / 10) ^ 16 ≤
      ∑ h₁ : ZMod p, OMA.S43F.mass (fun x => f x * f (x + h₁)) (ξ h₁) := by
    unfold OMA.S43F.mass
    exact hmass
  exact OMA.S43F.markov_core
    (fun h₁ => OMA.S43F.mass (fun x => f x * f (x + h₁)) (ξ h₁))
    (fun h₁ => ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
      (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
        ξ h₁ r.1 + ξ h₁ r.2.1 = ξ h₁ r.2.2.1 + ξ h₁ r.2.2.2)).card : ℕ) : ℝ))
    ((α ^ 5 / 10) ^ 16) (α ^ 320 / (16 * 10 ^ 64)) hθ0 hθ1 hc
    (fun i => OMA.S43F.mass_nonneg _ _)
    (fun i => OMA.S43F.mass_le _ (hg i) _)
    (fun i => OMA.S43F.mass_pow_le _ (hg i) _)
    hmass'
