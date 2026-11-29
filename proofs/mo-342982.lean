import OMAStatements.S_mo_342982
import Mathlib

namespace OMA.P342982

open OMA.S_mo_342982

/-- The counterexample f(x, t) = x + t. -/
def f0 : ℝ × ℝ → ℝ := fun p => p.1 + p.2

theorem f0_analytic : AnalyticOnNhd ℝ f0 Set.univ :=
  (analyticOnNhd_fst (𝕜 := ℝ)).add analyticOnNhd_snd

theorem dx_pow (k : ℕ) (p : ℝ × ℝ) :
    px (f0 ^ k) p = (k : ℝ) * (p.1 + p.2) ^ (k - 1) := by
  have h : HasDerivAt (fun s : ℝ => (s + p.2) ^ k) ((k : ℝ) * (p.1 + p.2) ^ (k - 1) * 1) p.1 :=
    (hasDerivAt_id p.1 |>.add_const p.2).pow k
  simp only [mul_one] at h
  have e : (fun s => (f0 ^ k) (s, p.2)) = fun s => (s + p.2) ^ k := rfl
  unfold px
  rw [e]
  exact h.deriv

theorem dt_pow (k : ℕ) (p : ℝ × ℝ) :
    pt (f0 ^ k) p = (k : ℝ) * (p.1 + p.2) ^ (k - 1) := by
  have h : HasDerivAt (fun s : ℝ => (p.1 + s) ^ k) ((k : ℝ) * (p.1 + p.2) ^ (k - 1) * 1) p.2 :=
    (hasDerivAt_id p.2 |>.const_add p.1).pow k
  simp only [mul_one] at h
  have e : (fun s => (f0 ^ k) (p.1, s)) = fun s => (p.1 + s) ^ k := rfl
  unfold pt
  rw [e]
  exact h.deriv

/-- The enumeration F, D_x F, D_t F of the multi-indices of order at most 1. -/
def toMI : Fin 3 → MI 1 := fun r =>
  if r.val = 1 then ⟨(1, 0), by norm_num⟩ else if r.val = 2 then ⟨(0, 1), by norm_num⟩
  else ⟨(0, 0), by norm_num⟩

def ofMI : MI 1 → Fin 3 := fun α =>
  if α.1.1 = 1 then 1 else if α.1.2 = 1 then 2 else 0

def e1 : Fin (dim 1) ≃ MI 1 where
  toFun := toMI
  invFun := ofMI
  left_inv := by
    intro r
    fin_cases r <;> rfl
  right_inv := by
    rintro ⟨⟨a, b⟩, h⟩
    have : (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by simp only at h; omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

theorem W_zero (p : ℝ × ℝ) : W f0 1 e1 p = 0 := by
  unfold W
  apply Matrix.det_zero_of_row_eq (i := (1 : Fin 3)) (j := (2 : Fin 3)) (by decide)
  funext c
  show D (1, 0) (f0 ^ (c.val + 1)) p = D (0, 1) (f0 ^ (c.val + 1)) p
  simp only [D, Function.iterate_one, Function.iterate_zero, id]
  rw [dx_pow, dt_pow]

end OMA.P342982

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_342982.main) := by
  intro h
  obtain ⟨p, hp⟩ := h OMA.P342982.f0 OMA.P342982.f0_analytic (fun p => by
    have h1 := OMA.P342982.dx_pow 1 p
    have h2 := OMA.P342982.dt_pow 1 p
    simp only [pow_one, Nat.cast_one, one_mul, Nat.sub_self, pow_zero] at h1 h2
    rw [h1, h2]; norm_num) 1 OMA.P342982.e1
  exact hp (OMA.P342982.W_zero p)
