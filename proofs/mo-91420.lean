import OMAStatements.S_mo_91420
import Mathlib

open OMA.S_mo_91420

private theorem powerPrimitive {ℓ n : ℕ} [Fact ℓ.Prime] (a b : ℕ) (hn : 0 < n)
    (hb : (b : ZMod ℓ) ≠ 0) : Primitive ℓ n (fun k => (a : ℤ)^k - (b : ℤ)^k) ↔
      IsPrimitiveRoot ((a : ZMod ℓ) / b) n := by
  have hd (k : ℕ) : (ℓ : ℤ) ∣ (a : ℤ)^k - (b : ℤ)^k ↔
      ((a : ZMod ℓ) / b)^k = 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero, div_pow,
      div_eq_iff (pow_ne_zero _ hb), one_mul]
    push_cast
    rfl
  simp only [Primitive, hd, IsPrimitiveRoot.iff_orderOf, orderOf_eq_iff hn]

theorem OMA.solution : type_of% @OMA.S_mo_91420.main := by
  intro p q n _ _ _ _ _ hn ℓ hℓ
  let _ : Fact ℓ.Prime := ⟨hℓ⟩
  let _ : NeZero n := ⟨by omega⟩
  have hn' : 0 < n := by omega
  have base (a : ℕ) : Primitive ℓ n (fun k => (a : ℤ)^k - 1) ↔
      IsPrimitiveRoot (a : ZMod ℓ) n := by
    simpa using powerPrimitive (ℓ := ℓ) a 1 hn' (by simp)
  constructor
  · rw [base p, base q]
    unfold Classes
    simp only [Nat.add_zero]
    constructor
    · rintro ⟨hp, hq⟩
      exact ⟨hp.eq_orderOf.symm, hp.isPrimitiveRoot_iff.mp hq⟩
    · rintro ⟨hp, hq⟩
      have h := IsPrimitiveRoot.iff_orderOf.mpr hp
      exact ⟨h, h.isPrimitiveRoot_iff.mpr hq⟩
  · rw [base p]
    unfold Classes
    by_cases hp : IsPrimitiveRoot (p : ZMod ℓ) n
    · have hpn := hp.ne_zero hn'.ne'
      have mixed : Primitive ℓ n (fun k => (p : ℤ)^k - (q : ℤ)^k) ↔
          IsPrimitiveRoot ((q : ZMod ℓ) / p) n := by
        rw [← powerPrimitive q p hn' hpn]
        have swap (k : ℕ) : (ℓ : ℤ) ∣ (p : ℤ)^k - (q : ℤ)^k ↔
            (ℓ : ℤ) ∣ (q : ℤ)^k - (p : ℤ)^k := dvd_sub_comm
        simp only [Primitive, swap]
      simp only [mixed, hp, hp.eq_orderOf.symm, true_and]
      rw [hp.isPrimitiveRoot_iff]
      simp only [pow_succ, eq_div_iff hpn]
    · simp [hp, ← IsPrimitiveRoot.iff_orderOf]
