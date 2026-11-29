import OMAStatements.S_mo_269929

open OMA.S_mo_269929

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_269929.main) := by
  intro H
  have hL : Nat.card (GaloisField 2 6) = 2 ^ 6 := GaloisField.card 2 6 (by norm_num)
  have hdvd : Module.finrank (ZMod 2) (GaloisField 2 3) ∣
      Module.finrank (ZMod 2) (GaloisField 2 6) := by
    rw [GaloisField.finrank 2 (by norm_num : (3 : ℕ) ≠ 0),
      GaloisField.finrank 2 (by norm_num : (6 : ℕ) ≠ 0)]
    norm_num
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hdvd
  let b := Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 3)
    (GaloisField.finrank 2 (by norm_num : (3 : ℕ) ≠ 0))
  have hind : LinearIndependent (ZMod 2) (fun i => φ (b i)) :=
    b.linearIndependent.map' φ.toLinearMap
      (LinearMap.ker_eq_bot.mpr (φ : GaloisField 2 3 →+* GaloisField 2 6).injective)
  have hpow : ∀ x : GaloisField 2 3, x ^ 2 ^ 3 = x := by
    intro x
    have : Fintype (GaloisField 2 3) := Fintype.ofFinite _
    have hc : Fintype.card (GaloisField 2 3) = 2 ^ 3 := by
      rw [Fintype.card_eq_nat_card]
      exact GaloisField.card 2 3 (by norm_num)
    rw [← hc]
    exact FiniteField.pow_card x
  have hinj : Function.Injective (fun j => colExp ![1, 3] j % 6) := by
    unfold colExp
    decide
  have hgcd : Nat.gcd 6 (Finset.univ.gcd ![1, 3]) = 1 :=
    Nat.dvd_one.mp ((Nat.gcd_dvd_right _ _).trans
      (Finset.gcd_dvd (f := ![1, 3]) (Finset.mem_univ (0 : Fin 2))))
  have hK : Nat.card (ZMod 2) = 2 ^ Nat.gcd 6 (Finset.univ.gcd ![1, 3]) := by
    rw [hgcd, Nat.card_zmod]
    norm_num
  have key := H 2 6 2 (GaloisField 2 6) hL (by norm_num) ![1, 3] hinj (ZMod 2) hK
    (fun i => φ (b i))
  apply key.mp _ hind
  apply Matrix.det_zero_of_column_eq (i := 0) (j := 2) (by decide)
  intro i
  simp only [frobMatrix, colExp, Matrix.of_apply]
  rw [show (Fin.cons 0 ![1, 3] : Fin 3 → ℕ) 0 = 0 from rfl,
    show (Fin.cons 0 ![1, 3] : Fin 3 → ℕ) 2 = 3 from rfl, pow_zero, pow_one, ← map_pow, hpow]
