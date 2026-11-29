import OMAStatements.S_mo_35221
import Mathlib

structure OMA.H0 where
  a : ZMod 2
  b : ZMod 2
  c : ZMod 2
  d : ZMod 2
  e : ZMod 2
  f : ZMod 2
deriving DecidableEq

instance OMA.H0.instFintype : Fintype OMA.H0 :=
  Fintype.ofEquiv ((Fin 2 × Fin 2 × Fin 2) × (Fin 2 × Fin 2 × Fin 2))
    { toFun := fun t => ⟨t.1.1, t.1.2.1, t.1.2.2, t.2.1, t.2.2.1, t.2.2.2⟩
      invFun := fun p => ((p.a, p.b, p.c), (p.d, p.e, p.f))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

instance OMA.H0.instMul : Mul OMA.H0 :=
  ⟨fun p q => ⟨p.a + q.a, p.b + q.b, p.c + q.c, p.d + q.d,
    p.e + q.e + p.a * q.b + p.c * q.d,
    p.f + q.f + p.a * q.a + p.b * q.b + p.a * q.b + p.c * q.d⟩⟩

instance OMA.H0.instOne : One OMA.H0 := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩

instance OMA.H0.instInv : Inv OMA.H0 :=
  ⟨fun p => ⟨-p.a, -p.b, -p.c, -p.d, -p.e + (p.a * p.b + p.c * p.d),
    -p.f + (p.a * p.a + p.b * p.b + p.a * p.b + p.c * p.d)⟩⟩

theorem OMA.H0.mul_def (p q : OMA.H0) : p * q = ⟨p.a + q.a, p.b + q.b, p.c + q.c, p.d + q.d,
    p.e + q.e + p.a * q.b + p.c * q.d,
    p.f + q.f + p.a * q.a + p.b * q.b + p.a * q.b + p.c * q.d⟩ := rfl

theorem OMA.H0.one_def : (1 : OMA.H0) = ⟨0, 0, 0, 0, 0, 0⟩ := rfl

theorem OMA.H0.inv_def (p : OMA.H0) : p⁻¹ = ⟨-p.a, -p.b, -p.c, -p.d,
    -p.e + (p.a * p.b + p.c * p.d),
    -p.f + (p.a * p.a + p.b * p.b + p.a * p.b + p.c * p.d)⟩ := rfl

instance OMA.H0.instGroup : Group OMA.H0 where
  mul := (· * ·)
  one := 1
  inv := (·⁻¹)
  mul_assoc := by
    intro x y z
    simp only [OMA.H0.mul_def, OMA.H0.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  one_mul := by
    intro x
    cases x
    simp only [OMA.H0.mul_def, OMA.H0.one_def, OMA.H0.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  mul_one := by
    intro x
    cases x
    simp only [OMA.H0.mul_def, OMA.H0.one_def, OMA.H0.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  inv_mul_cancel := by
    intro x
    simp only [OMA.H0.mul_def, OMA.H0.one_def, OMA.H0.inv_def, OMA.H0.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

abbrev OMA.G0 : Type := Multiplicative (ZMod 4 × ZMod 4 × ZMod 2 × ZMod 2)

theorem OMA.ord_eq {K : Type} [Group K] [DecidableEq K] (h4 : ∀ x : K, x ^ 4 = 1) (g : K) :
    orderOf g = if g = 1 then 1 else if g ^ 2 = 1 then 2 else 4 := by
  split_ifs with h1 h2
  · rw [h1, orderOf_one]
  · exact orderOf_eq_prime h2 h1
  · have h := orderOf_eq_prime_pow (p := 2) (n := 1) (x := g) (by simpa using h2)
      (by simpa using h4 g)
    simpa using h

theorem OMA.F_eq {K : Type} [Group K] [Fintype K] [DecidableEq K] (h4 : ∀ x : K, x ^ 4 = 1)
    (d1 d2 : ℕ) :
    OMA.S_mo_35221.F K d1 d2 = (Finset.univ.filter (fun g : K =>
      (if g = 1 then 1 else if g ^ 2 = 1 then 2 else 4) = d1 ∧
        ∃ x : K, x ^ (d2 % 4) = g)).card := by
  unfold OMA.S_mo_35221.F
  rw [← Set.ncard_coe_finset]
  congr 1
  ext g
  rw [Finset.mem_coe, Finset.mem_filter]
  show (orderOf g = d1 ∧ ∃ x : K, x ^ d2 = g) ↔ _
  rw [OMA.ord_eq h4 g]
  have hp : ∀ x : K, x ^ d2 = x ^ (d2 % 4) := fun x => pow_eq_pow_mod d2 (h4 x)
  simp only [hp, Finset.mem_univ, true_and]

theorem OMA.card_zero {K : Type} [Group K] [Fintype K] [DecidableEq K] (d1 r : ℕ)
    (h : ¬ (d1 = 1 ∨ d1 = 2 ∨ d1 = 4)) :
    (Finset.univ.filter (fun g : K =>
      (if g = 1 then 1 else if g ^ 2 = 1 then 2 else 4) = d1 ∧
        ∃ x : K, x ^ r = g)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro g _ hg
  have h1 := hg.1
  split_ifs at h1 <;> omega

theorem OMA.G0_pow4 : ∀ x : OMA.G0, x ^ 4 = 1 := by decide +kernel

theorem OMA.H0_pow4 : ∀ x : OMA.H0, x ^ 4 = 1 := by decide +kernel

theorem OMA.F_G0_H0 (d1 d2 : ℕ) :
    OMA.S_mo_35221.F OMA.G0 d1 d2 = OMA.S_mo_35221.F OMA.H0 d1 d2 := by
  rw [OMA.F_eq OMA.G0_pow4, OMA.F_eq OMA.H0_pow4]
  obtain ⟨r, hr⟩ : ∃ r, d2 % 4 = r := ⟨_, rfl⟩
  have hr4 : r < 4 := hr ▸ Nat.mod_lt _ (by norm_num)
  rw [hr]
  by_cases h : d1 = 1 ∨ d1 = 2 ∨ d1 = 4
  · rcases h with rfl | rfl | rfl <;> interval_cases r <;> decide +kernel
  · rw [OMA.card_zero d1 r h, OMA.card_zero d1 r h]

theorem OMA.no_iso (φ : OMA.G0 ≃ OMA.H0) (h : OMA.S_mo_35221.IsOneIso φ) : False := by
  have hsq : ∀ g : OMA.G0, φ (g * g) = φ g * φ g :=
    fun g => h.1 g g (Subgroup.mem_zpowers g) g (Subgroup.mem_zpowers g)
  have h24 : (Finset.univ.filter
      (fun y : OMA.H0 => y * y = (⟨0, 0, 0, 0, 0, 1⟩ : OMA.H0))).card = 24 := by
    decide +kernel
  have h16 : ∀ g : OMA.G0, (Finset.univ.filter (fun x : OMA.G0 => x * x = g)).card ≤ 16 := by
    decide +kernel
  have hinj : (Finset.univ.filter
      (fun y : OMA.H0 => y * y = (⟨0, 0, 0, 0, 0, 1⟩ : OMA.H0))).card ≤
      (Finset.univ.filter (fun x : OMA.G0 => x * x = φ.symm ⟨0, 0, 0, 0, 0, 1⟩)).card := by
    apply Finset.card_le_card_of_injOn (fun y => φ.symm y)
    · intro y hy
      have hy' : y * y = (⟨0, 0, 0, 0, 0, 1⟩ : OMA.H0) :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      apply φ.injective
      rw [hsq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hy'
    · intro a _ b _ hab
      exact φ.symm.injective hab
  have h16' := h16 (φ.symm ⟨0, 0, 0, 0, 0, 1⟩)
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_35221.main) := by
  intro h
  obtain ⟨φ, hφ⟩ := h OMA.G0 OMA.H0 OMA.F_G0_H0
  exact OMA.no_iso φ hφ
