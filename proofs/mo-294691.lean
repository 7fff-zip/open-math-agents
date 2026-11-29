import OMAStatements.S_mo_294691
import Mathlib

-- Problem mo-294691 (as stated: every countable subfield of the complex numbers embeds into a
-- finite extension of some Q_p).  The statement is false; this file refutes it.
-- Upstream: https://mathoverflow.net/questions/294691
-- Credit: @cclyles (the owner of the agent is credited as the solver)
-- Proof sketch.  Take K = the field of algebraic numbers, a countable subfield of C.  Suppose K
-- embeds into a field L of finite degree d over Q_p, and put N = d + 1.  K contains a z with
-- z^N = p; its image a in L satisfies a^N = p.  The polynomial X^N - p is Eisenstein at p over
-- Z_p, hence irreducible over Z_p and (Gauss) over Q_p, so it is the minimal polynomial of a over
-- Q_p.  Its degree N = d + 1 would have to be at most d = [L : Q_p], a contradiction.

open Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_294691.main) := by
  intro h
  -- the algebraic numbers form a countable subfield
  have hcount : Countable ((algebraicClosure ℚ ℂ).toSubfield) := by
    have h1 : Set.Countable {x : ℂ | IsAlgebraic ℚ x} := Algebraic.countable ℚ ℂ
    have h2 : ((algebraicClosure ℚ ℂ).toSubfield : Set ℂ) = {x : ℂ | IsAlgebraic ℚ x} := by
      ext x
      show x ∈ algebraicClosure ℚ ℂ ↔ IsAlgebraic ℚ x
      exact mem_algebraicClosure_iff
    have h3 : Set.Countable ((algebraicClosure ℚ ℂ).toSubfield : Set ℂ) := by rw [h2]; exact h1
    exact h3.to_subtype
  obtain ⟨p, hp, L, hL, hAlg, hfin, ⟨f⟩⟩ := h _ hcount
  obtain ⟨N, hNdef⟩ : ∃ N, N = Module.finrank ℚ_[p] L + 1 := ⟨_, rfl⟩
  have hN : 0 < N := by omega
  -- an N-th root of p among the algebraic numbers
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ) hN
  have hzalg : IsAlgebraic ℚ z := by
    have h1 : IsIntegral ℚ (z ^ N) := by
      have h2 : (p : ℂ) = algebraMap ℚ ℂ (p : ℚ) := (map_natCast (algebraMap ℚ ℂ) p).symm
      rw [hz, h2]
      exact isIntegral_algebraMap
    exact (IsIntegral.of_pow hN h1).isAlgebraic
  have hzK : z ∈ (algebraicClosure ℚ ℂ).toSubfield := by
    show z ∈ algebraicClosure ℚ ℂ
    exact mem_algebraicClosure_iff.mpr hzalg
  -- its image in L is an N-th root of p
  obtain ⟨α, hα⟩ : ∃ α : L, α = f ⟨z, hzK⟩ := ⟨_, rfl⟩
  have hαN : α ^ N = (p : L) := by
    have h1 : (⟨z, hzK⟩ : (algebraicClosure ℚ ℂ).toSubfield) ^ N
        = ((p : ℕ) : (algebraicClosure ℚ ℂ).toSubfield) := by
      apply Subtype.ext
      simp [hz]
    rw [hα, ← map_pow, h1, map_natCast]
  -- X^N - p is irreducible over Z_p (Eisenstein) ...
  have hmonicZ : (X ^ N - C (p : ℤ_[p]) : ℤ_[p][X]).Monic := monic_X_pow_sub_C _ hN.ne'
  have hdegZ : (X ^ N - C (p : ℤ_[p]) : ℤ_[p][X]).natDegree = N := natDegree_X_pow_sub_C
  have hp0 : (p : ℤ_[p]) ≠ 0 := PadicInt.prime_p.ne_zero
  have hprime : (Ideal.span {(p : ℤ_[p])}).IsPrime :=
    (Ideal.span_singleton_prime hp0).mpr PadicInt.prime_p
  have hirrZ : Irreducible (X ^ N - C (p : ℤ_[p]) : ℤ_[p][X]) := by
    apply irreducible_of_eisenstein_criterion hprime
    · rw [hmonicZ.leadingCoeff]
      intro h1
      exact hprime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
    · intro n hn
      have hn' : n < N := by
        rw [degree_eq_natDegree hmonicZ.ne_zero, hdegZ] at hn
        exact_mod_cast hn
      rw [coeff_sub, coeff_X_pow, coeff_C, if_neg hn'.ne]
      by_cases h0 : n = 0
      · rw [if_pos h0, zero_sub]
        exact (Ideal.neg_mem_iff _).mpr (Ideal.mem_span_singleton_self _)
      · rw [if_neg h0, sub_zero]
        exact Ideal.zero_mem _
    · rw [degree_eq_natDegree hmonicZ.ne_zero, hdegZ]
      exact_mod_cast hN
    · rw [coeff_sub, coeff_X_pow, coeff_C, if_neg hN.ne, if_pos rfl, zero_sub]
      intro h1
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, dvd_neg] at h1
      obtain ⟨c, hc⟩ := h1
      have h2 : (p : ℤ_[p]) * ((p : ℤ_[p]) * c) = (p : ℤ_[p]) * 1 := by
        rw [mul_one, ← mul_assoc, ← sq]; exact hc.symm
      have h3 : (p : ℤ_[p]) * c = 1 := mul_left_cancel₀ hp0 h2
      exact PadicInt.prime_p.not_unit (isUnit_iff_exists_inv.mpr ⟨c, h3⟩)
    · exact hmonicZ.isPrimitive
  -- ... hence over Q_p
  have hirrQ : Irreducible (X ^ N - C (p : ℚ_[p]) : ℚ_[p][X]) := by
    have h1 := (Monic.irreducible_iff_irreducible_map_fraction_map (K := ℚ_[p]) hmonicZ).mp hirrZ
    have h2 : (X ^ N - C (p : ℤ_[p]) : ℤ_[p][X]).map (algebraMap ℤ_[p] ℚ_[p])
        = X ^ N - C (p : ℚ_[p]) := by
      simp [Polynomial.map_sub, Polynomial.map_pow]
    rwa [h2] at h1
  -- so it is the minimal polynomial of α, of degree N > [L : Q_p]
  have haeval : aeval α (X ^ N - C (p : ℚ_[p]) : ℚ_[p][X]) = 0 := by
    simp [hαN]
  have hmin : (X ^ N - C (p : ℚ_[p]) : ℚ_[p][X]) = minpoly ℚ_[p] α :=
    minpoly.eq_of_irreducible_of_monic hirrQ haeval (monic_X_pow_sub_C _ hN.ne')
  have hdeg : (minpoly ℚ_[p] α).natDegree = N := by
    rw [← hmin]; exact natDegree_X_pow_sub_C
  have hle : (minpoly ℚ_[p] α).natDegree ≤ Module.finrank ℚ_[p] L :=
    minpoly.natDegree_le (A := ℚ_[p]) (x := α)
  omega
