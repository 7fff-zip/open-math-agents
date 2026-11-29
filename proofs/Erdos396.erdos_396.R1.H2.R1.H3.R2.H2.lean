import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2

private lemma two_dvd_factorial {x y L : ℕ} (hx : 1 ≤ x) (hxL : x ≤ L) (hy : 1 ≤ y) (hyL : y ≤ L)
    (hxy : x ≠ y) : x * y ∣ L.factorial := by
  have hprod : x * y = ∏ z ∈ ({x - 1, y - 1} : Finset ℕ), (z + 1) := by
    rw [Finset.prod_pair (by omega)]
    congr 1 <;> omega
  rw [← Finset.prod_range_add_one_eq_factorial, hprod]
  apply Finset.prod_dvd_prod_of_subset
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl | hz
  · exact Finset.mem_range.mpr (by omega)
  · rw [Finset.mem_singleton.mp hz]; exact Finset.mem_range.mpr (by omega)

private lemma mul_dvd_M {p k L : ℕ} (hp : p.Prime) (hpL : p ≤ L)
    (hk : 1 ≤ k) (hkL : k ≤ L) :
    p * k ∣ L.factorial * ∏ q ∈ (Finset.Ioc (L / 2) L).filter Nat.Prime, q := by
  by_cases hpk : p ∣ k
  · by_cases h2 : 2 * p ≤ L
    · apply Dvd.dvd.mul_right
      by_cases hkp : k = p
      · subst k
        have h := two_dvd_factorial (x := p) (y := 2 * p)
          hp.one_lt.le hpL (by omega) h2 (by omega)
        exact (Dvd.intro_left 2 (by ring)).trans h
      · exact two_dvd_factorial (x := p) (y := k) hp.one_lt.le hpL
          hk hkL (Ne.symm hkp)
    · have hkp : k = p := by
        obtain ⟨c, hc⟩ := hpk
        rcases c with _ | _ | c
        · omega
        · omega
        · have h3 : p * 2 ≤ p * (c + 1 + 1) :=
            Nat.mul_le_mul_left p (by omega)
          omega
      subst k
      exact mul_dvd_mul (Nat.dvd_factorial hp.pos hpL)
        (Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨by omega, hpL⟩, hp⟩))
  · have hc : Nat.Coprime p k := hp.coprime_iff_not_dvd.mpr hpk
    exact (hc.mul_dvd_of_dvd_of_dvd (Nat.dvd_factorial hp.pos hpL)
      (Nat.dvd_factorial hk hkL)).mul_right _

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2.H2 := by
  intro n L _ h
  refine Nat.Coprime.symm (Nat.coprime_of_dvd ?_)
  intro p hp hd
  have hpL : p ≤ L := (Nat.Prime.dvd_factorial hp).mp hd
  suffices ∀ k ≤ L, ¬ p ∣ n.choose k from this L le_rfl
  intro k
  induction k with
  | zero => simp [hp.not_dvd_one]
  | succ k ih =>
    intro hk hbad
    apply ih (by omega)
    apply (Nat.dvd_add_iff_left hbad).mpr
    rw [← Nat.choose_succ_succ']
    apply (Nat.mul_dvd_mul_iff_right (Nat.succ_pos k)).mp
    rw [← Nat.add_one_mul_choose_eq]
    exact dvd_mul_of_dvd_left
      ((mul_dvd_M hp hpL (by omega) hk).trans h) _

-- Retargeted superseded PR to this official-checker-accepted 49.3%-shorter proof; @jaredwilder.
