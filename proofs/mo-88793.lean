import OMAStatements.S_mo_88793
import Mathlib

namespace OMA.P88793

open Polynomial OMA.S_mo_88793

theorem decomp (P : ℂ[X]) (h : ∀ b : ℂ, b ≠ 0 → 3 ∣ P.rootMultiplicity b) :
    ∃ k : ℕ, ∃ c : ℂ, ∃ w : ℂ[X], P = C c * X ^ k * w ^ 3 := by
  classical
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := P))
  rw [Finset.prod_multiset_map_count] at hfac
  have hb : ∀ b ∈ P.roots.toFinset, (X - C b) ^ (P.roots.count b) =
      X ^ (if b = 0 then P.rootMultiplicity b else 0) *
        ((X - C b) ^ (if b = 0 then 0 else P.rootMultiplicity b / 3)) ^ 3 := by
    intro b _
    rw [count_roots]
    by_cases h0 : b = 0
    · subst h0; simp
    · simp only [h0, if_false, pow_zero, one_mul, ← pow_mul]
      rw [Nat.div_mul_cancel (h b h0)]
  rw [Finset.prod_congr rfl hb, Finset.prod_mul_distrib, Finset.prod_pow,
    Finset.prod_pow_eq_pow_sum] at hfac
  exact ⟨_, _, _, by rw [← mul_assoc] at hfac; exact hfac.symm⟩

theorem cube (P : ℂ[X]) (h : ∀ b : ℂ, b ≠ 0 → 3 ∣ P.rootMultiplicity b) :
    ∃ S : ℂ[X], P.comp (X ^ 3) = S ^ 3 := by
  obtain ⟨k, c, w, rfl⟩ := decomp P h
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq c (n := 3) (by norm_num)
  refine ⟨C γ * X ^ k * w.comp (X ^ 3), ?_⟩
  simp only [mul_comp, pow_comp, C_comp, X_comp]
  rw [← hγ, C_pow]
  ring

theorem key (P Q : ℂ[X]) (hP : P ≠ 0) (hP0 : P.eval 0 = 0) (hQ0 : Q.eval 0 ≠ 0)
    (hPm : ∀ b : ℂ, b ≠ 0 → 3 ∣ P.rootMultiplicity b)
    (hQm : ∀ b : ℂ, b ≠ 0 → 3 ∣ Q.rootMultiplicity b)
    (hRm : ∀ b : ℂ, b ≠ 0 → 3 ∣ (P + Q).rootMultiplicity b) : False := by
  obtain ⟨S, hS⟩ := cube P hPm
  obtain ⟨T, hT⟩ := cube Q hQm
  obtain ⟨U, hU⟩ := cube (P + Q) hRm
  have e0 : ∀ F : ℂ[X], (F.comp (X ^ 3)).eval 0 = F.eval 0 := by
    intro F; simp [eval_comp]
  have hS0 : S.eval 0 = 0 := by
    have := e0 P; rw [hS, eval_pow, hP0] at this; exact pow_eq_zero_iff (by norm_num) |>.mp this
  have hT0 : T.eval 0 ≠ 0 := by
    intro h0; have := e0 Q; rw [hT, eval_pow, h0] at this; exact hQ0 (by simpa using this.symm)
  have hSne : S ≠ 0 := by
    rintro rfl
    have h1 : (P.comp (X ^ 3)).natDegree = 0 := by rw [hS]; simp
    rw [natDegree_comp, natDegree_X_pow] at h1
    have h2 : P.natDegree = 0 := by omega
    apply hP; rw [eq_C_of_natDegree_eq_zero h2, coeff_zero_eq_eval_zero, hP0, C_0]
  have hTne : T ≠ 0 := by rintro rfl; simp at hT0
  have hUne : U ≠ 0 := by
    rintro rfl
    have := e0 (P + Q); rw [hU] at this; simp [hP0] at this; exact hQ0 this.symm
  have heq : S ^ 3 + T ^ 3 = U ^ 3 := by rw [← hS, ← hT, ← hU, add_comp]
  obtain ⟨d, a', b', c', ⟨ha, hb, -⟩, ua, ub, -⟩ :=
    fermatLastTheoremWith'_polynomial (k := ℂ) (n := 3) (by norm_num) (by norm_num) S T U
      hSne hTne hUne heq
  have ua0 : a'.eval 0 ≠ 0 := (ua.map (evalRingHom (0 : ℂ))).ne_zero
  have hd0 : d.eval 0 = 0 := by
    rw [ha, eval_mul] at hS0
    exact (mul_eq_zero.mp hS0).resolve_left ua0
  apply hT0; rw [hb, eval_mul, hd0, mul_zero]

end OMA.P88793

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_88793.main) := by
  intro hmain
  obtain ⟨f, h1, h2, h3⟩ := hmain 3 3 (by norm_num) (by norm_num) ![0, 0, 1]
  have e : (f 0 - f 1) + (f 2 - f 0) = f 2 - f 1 := by ring
  refine OMA.P88793.key (f 0 - f 1) (f 2 - f 0) (sub_ne_zero.mpr (h3 0 1 (by decide)))
    ?_ ?_ (fun b hb => h2 0 1 (by decide) b hb) (fun b hb => h2 2 0 (by decide) b hb) ?_
  · simp [Polynomial.eval_sub, h1]
  · simp [Polynomial.eval_sub, h1]
  · intro b hb; rw [e]; exact h2 2 1 (by decide) b hb
