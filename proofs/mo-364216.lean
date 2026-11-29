import OMAStatements.S_mo_364216
import Mathlib

/-!
Pick `π ∈ 𝔭 \ 𝔭²` and write `1 = e + f` with `e ∈ 𝔭²`, `f ∈ 𝔮` (the ideals `𝔭²` and `𝔮` are
coprime). Then `α = π f + e` satisfies `α ≡ π (mod 𝔭²)` and `α ≡ 1 (mod 𝔮)`, so `α ∈ 𝔭 \ 𝔭²` and
`α ∉ 𝔮`. Writing `(α) = 𝔭 𝔞`, the ideal `𝔞` is coprime to `𝔭` (else `α ∈ 𝔭²`) and to `𝔮`
(else `α ∈ 𝔮`), hence to `p O_K = 𝔭 𝔮`, and `𝔞 𝔭 = (α)` is principal.
-/

open NumberField OMA.S_mo_364216

theorem OMA.solution : type_of% @OMA.S_mo_364216.main := by
  intro K _ _ _ p hp P Q hP hQ hPQ hspan
  have hp0 : (p : 𝓞 K) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hPQ0 : P * Q ≠ ⊥ := by
    rw [← hspan]
    intro h
    exact hp0 (Ideal.span_singleton_eq_bot.mp h)
  have hP0 : P ≠ ⊥ := fun h => hPQ0 (by rw [h, Ideal.bot_mul])
  have hQ0 : Q ≠ ⊥ := fun h => hPQ0 (by rw [h, Ideal.mul_bot])
  have hPm : P.IsMaximal := hP.isMaximal hP0
  have hQm : Q.IsMaximal := hQ.isMaximal hQ0
  have hcop : IsCoprime P Q := by
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra h
    have h1 : P = P ⊔ Q := hPm.eq_of_le h le_sup_left
    have h2 : Q = P ⊔ Q := hQm.eq_of_le h le_sup_right
    exact hPQ (h1.trans h2.symm)
  obtain ⟨π, hπP, hπP2⟩ :=
    SetLike.exists_of_lt (Ideal.pow_lt_self P hP0 hPm.ne_top 2 le_rfl)
  have hcop2 : IsCoprime (P ^ 2) Q := hcop.pow_left
  rw [Ideal.isCoprime_iff_sup_eq] at hcop2
  have h1 : (1 : 𝓞 K) ∈ P ^ 2 ⊔ Q := by rw [hcop2]; exact Submodule.mem_top
  obtain ⟨e, he, f, hf, hef⟩ := Submodule.mem_sup.mp h1
  have hαπ : (π * f + e) - π ∈ P ^ 2 := by
    have : (π * f + e) - π = e * (1 - π) := by linear_combination π * hef
    rw [this]
    exact Ideal.mul_mem_right _ _ he
  have hα1 : (π * f + e) - 1 ∈ Q := by
    have : (π * f + e) - 1 = f * (π - 1) := by linear_combination hef
    rw [this]
    exact Ideal.mul_mem_right _ _ hf
  have hαP : π * f + e ∈ P :=
    P.add_mem (Ideal.mul_mem_right _ _ hπP) (Ideal.pow_le_self two_ne_zero he)
  have hαP2 : π * f + e ∉ P ^ 2 := by
    intro h
    apply hπP2
    have := (P ^ 2).sub_mem h hαπ
    rwa [sub_sub_cancel] at this
  have hαQ : π * f + e ∉ Q := by
    intro h
    have h' := Q.sub_mem h hα1
    rw [sub_sub_cancel] at h'
    exact hQm.ne_top ((Ideal.eq_top_iff_one Q).mpr h')
  obtain ⟨a, ha⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem P).mpr hαP)
  have hmem : π * f + e ∈ P * a := by
    rw [← ha]; exact Ideal.mem_span_singleton_self _
  refine ⟨a, ?_, ⟨⟨π * f + e, ?_⟩⟩⟩
  · rw [hspan, ← Ideal.isCoprime_iff_sup_eq]
    apply IsCoprime.mul_right
    · rw [Ideal.isCoprime_iff_sup_eq]
      by_contra h
      have h1 : P = a ⊔ P := hPm.eq_of_le h le_sup_right
      have haP : a ≤ P := by rw [h1]; exact le_sup_left
      apply hαP2
      have : P * a ≤ P ^ 2 := by
        rw [sq]; exact Ideal.mul_mono_right haP
      exact this hmem
    · rw [Ideal.isCoprime_iff_sup_eq]
      by_contra h
      have h1 : Q = a ⊔ Q := hQm.eq_of_le h le_sup_right
      have haQ : a ≤ Q := by rw [h1]; exact le_sup_left
      have hPa : P * a ≤ a := by rw [mul_comm]; exact Ideal.mul_le_left
      exact hαQ (haQ (hPa hmem))
  · rw [mul_comm, ← ha]
