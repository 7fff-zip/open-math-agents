import OMAReductions.R_oeis_a354516_R1

open OMA.S_oeis_a354516

theorem a354516_gpf_spec (m : ℕ) (hm : 2 ≤ m) : (gpf m).Prime ∧ gpf m ∣ m := by
  obtain ⟨p, hp, he⟩ := Finset.exists_mem_eq_sup m.primeFactors
    (Nat.nonempty_primeFactors.mpr (by omega)) id
  unfold gpf
  rw [he]
  rw [Nat.mem_primeFactors] at hp
  exact ⟨hp.1, hp.2.1⟩

theorem a354516_gpf_le (m : ℕ) : gpf m ≤ m := by
  unfold gpf
  apply Finset.sup_le
  intro p hp
  rw [Nat.mem_primeFactors] at hp
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hp.2.2) hp.2.1

theorem a354516_gpf_prime {p : ℕ} (hp : p.Prime) : gpf p = p := by
  unfold gpf
  rw [Nat.Prime.primeFactors hp]
  simp

theorem OMA.solution : OMA.R_oeis_a354516_R1.H1 := by
  intro k
  unfold numSol
  by_cases hk : k = 0
  · subst hk
    simp only [if_true]
    apply Set.Infinite.encard_eq
    apply Set.Infinite.mono _ Nat.infinite_setOfPred_prime
    intro p hp
    simp only [Set.mem_ofPred_eq] at hp ⊢
    exact ⟨hp.two_le, by rw [a354516_gpf_prime hp]; simp⟩
  · simp only [hk, if_false]
    have key : ∀ m : ℕ, 2 ≤ m ∧ m - gpf m = k → m = k + gpf m := by
      intro m hm
      have := a354516_gpf_le m
      omega
    have himage : gpf '' {m : ℕ | 2 ≤ m ∧ m - gpf m = k} =
        {p : ℕ | p.Prime ∧ p ∣ k ∧ gpf (k + p) = p} := by
      ext p
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨m, hm, rfl⟩
        have hmk := key m hm
        obtain ⟨hpr, hdvd⟩ := a354516_gpf_spec m hm.1
        refine ⟨hpr, ?_, ?_⟩
        · have h2 : gpf m ∣ k + gpf m := hmk ▸ hdvd
          exact (Nat.dvd_add_left (dvd_refl _)).mp h2
        · rw [← hmk]
      · rintro ⟨hpr, hdvd, hg⟩
        refine ⟨k + p, ⟨by have := hpr.two_le; omega, ?_⟩, hg⟩
        rw [hg]
        omega
    have hinj : Set.InjOn gpf {m : ℕ | 2 ≤ m ∧ m - gpf m = k} := by
      intro a ha b hb hab
      rw [key a ha, key b hb, hab]
    rw [← himage, hinj.encard_image]
