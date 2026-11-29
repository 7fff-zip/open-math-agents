import OMAStatements.S_mo_128181
import Mathlib

namespace OMA.P_mo_128181

open PowerSeries

/-- The ring `ℚ[[X]]`. -/
abbrev A : Type := PowerSeries ℚ

/-- The ideal `(X)`. -/
noncomputable abbrev I : Ideal A := Ideal.span {(X : A)}

/-- The module `M = A^ℕ` (all sequences). -/
abbrev M : Type := ℕ → A

/-- The finitely supported sequences. -/
noncomputable def K : Submodule A M where
  carrier := {f | ∃ n : ℕ, ∀ i, n ≤ i → f i = 0}
  add_mem' := by
    rintro f g ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨max n m, fun i hi => ?_⟩
    simp [hn i (le_of_max_le_left hi), hm i (le_of_max_le_right hi)]
  zero_mem' := ⟨0, fun i _ => rfl⟩
  smul_mem' := by
    rintro c f ⟨n, hn⟩
    exact ⟨n, fun i hi => by simp [hn i hi]⟩

lemma mem_pow_smul_top_A (n : ℕ) (x : A) :
    x ∈ (I ^ n • ⊤ : Submodule A A) ↔ ∃ y : A, x = X ^ n * y := by
  rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨y, hy⟩; exact ⟨y, by rw [← hy, mul_comm]⟩
  · rintro ⟨y, hy⟩; exact ⟨y, by rw [hy, mul_comm]⟩

lemma mem_pow_smul_top_M (n : ℕ) (x : M) :
    x ∈ (I ^ n • ⊤ : Submodule A M) ↔ ∀ i, x i ∈ (I ^ n • ⊤ : Submodule A A) := by
  constructor
  · intro hx i
    have h := Submodule.smul_top_le_comap_smul_top (I ^ n) (LinearMap.proj (R := A)
      (φ := fun _ : ℕ => A) i)
    exact h hx
  · intro hx
    choose y hy using fun i => (mem_pow_smul_top_A n (x i)).1 (hx i)
    have : x = (X ^ n : A) • y := by
      funext i; simp [hy i]
    rw [this]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n)
      Submodule.mem_top

lemma smodEq_M (n : ℕ) (x y : M) :
    x ≡ y [SMOD (I ^ n • ⊤ : Submodule A M)] ↔
      ∀ i, x i ≡ y i [SMOD (I ^ n • ⊤ : Submodule A A)] := by
  rw [SModEq.sub_mem, mem_pow_smul_top_M]
  simp only [SModEq.sub_mem, Pi.sub_apply]

lemma complete_M : IsAdicComplete I M := by
  have hA : IsAdicComplete I A := inferInstance
  refine { haus' := ?_, prec' := ?_ }
  · intro x hx
    funext i
    apply hA.haus' (x i)
    intro n
    exact (smodEq_M n x 0).1 (hx n) i
  · intro f hf
    have hc : ∀ i, ∃ L : A, ∀ n, f n i ≡ L [SMOD (I ^ n • ⊤ : Submodule A A)] := by
      intro i
      exact hA.prec' (fun n => f n i) (fun {m n} hmn => (smodEq_M m (f m) (f n)).1 (hf hmn) i)
    choose L hL using hc
    exact ⟨L, fun n => (smodEq_M n (f n) L).2 (fun i => hL i n)⟩

/-- The sequence `(X^i)_i`. -/
noncomputable def x0 : M := fun i => X ^ i

lemma x0_not_mem : x0 ∉ K := by
  rintro ⟨n, hn⟩
  have h := hn n le_rfl
  simp [x0] at h

lemma x0_mem (n : ℕ) :
    K.mkQ x0 ∈ (I ^ n • ⊤ : Submodule A (M ⧸ K)) := by
  let y : M := fun i => if i < n then X ^ i else 0
  let z : M := fun i => if i < n then 0 else X ^ (i - n)
  have hy : y ∈ K := ⟨n, fun i hi => by simp [y, not_lt.mpr hi]⟩
  have hxz : x0 = y + (X ^ n : A) • z := by
    funext i
    simp only [x0, y, z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i < n
    · simp [hi]
    · simp only [hi, if_false, zero_add]
      rw [← pow_add]
      congr 1
      omega
  have : K.mkQ x0 = (X ^ n : A) • K.mkQ z := by
    rw [hxz, map_add, map_smul, Submodule.mkQ_apply K y, (Submodule.Quotient.mk_eq_zero K).2 hy,
      zero_add]
  rw [this]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n)
    Submodule.mem_top

end OMA.P_mo_128181

open OMA.P_mo_128181 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_128181.main) := by
  intro h
  have hN := h A I M (M ⧸ K) K.mkQ (Submodule.mkQ_surjective K) complete_M
  have h0 : K.mkQ x0 = 0 := by
    apply hN.haus'
    intro n
    exact SModEq.zero.2 (x0_mem n)
  exact x0_not_mem ((Submodule.Quotient.mk_eq_zero K).1 h0)
