import OMAReductions.R_BurningNumberConjecture_burning_number_conjecture_R2

-- Step BurningNumberConjecture.burning_number_conjecture.R2.H1: hypothesis H1 of reduction BurningNumberConjecture.burning_number_conjecture.R2
-- Credit: @dogaozden

open BurningNumberConjecture

/-- Along a Hamiltonian path, the graph distance is at most the distance along the path. -/
lemma OMA.BurnHP.dist_le {V : Type} {G : SimpleGraph V} (hc : G.Connected)
    {n : ℕ} (f : Fin n ≃ V) (hf : ∀ i j : Fin n, (i : ℕ) + 1 = j → G.Adj (f i) (f j)) :
    ∀ d : ℕ, ∀ a b : Fin n, (a : ℕ) + d = b → G.dist (f a) (f b) ≤ d := by
  intro d
  induction d with
  | zero =>
    intro a b hab
    have : a = b := Fin.ext (by simpa using hab)
    subst this
    simp
  | succ d ih =>
    intro a b hab
    have hc' : (a : ℕ) + d < n := by omega
    have h1 := ih a ⟨(a : ℕ) + d, hc'⟩ rfl
    have hadj : G.Adj (f ⟨(a : ℕ) + d, hc'⟩) (f b) :=
      hf ⟨(a : ℕ) + d, hc'⟩ b (by show (a : ℕ) + d + 1 = b; omega)
    have h2 : G.dist (f ⟨(a : ℕ) + d, hc'⟩) (f b) ≤ 1 := by
      have := SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil)
      simpa using this
    calc G.dist (f a) (f b)
        ≤ G.dist (f a) (f ⟨(a : ℕ) + d, hc'⟩) + G.dist (f ⟨(a : ℕ) + d, hc'⟩) (f b) :=
          hc.dist_triangle
      _ ≤ d + 1 := by omega

/-- Consecutive block boundaries: the block of round `i` has `2 (k - 1 - i) + 1` vertices. -/
lemma OMA.BurnHP.step (i k : ℕ) (hi : i < k) :
    (i + 1) * (2 * k - (i + 1)) = i * (2 * k - i) + 2 * (k - 1 - i) + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = i + 1 + m := ⟨k - (i + 1), by omega⟩
  rw [show 2 * (i + 1 + m) - (i + 1) = i + 1 + 2 * m by omega,
    show 2 * (i + 1 + m) - i = i + 2 + 2 * m by omega,
    show i + 1 + m - 1 - i = m by omega]
  ring

theorem OMA.solution : OMA.R_BurningNumberConjecture_burning_number_conjecture_R2.H1 := by
  intro V _ G hc hham
  obtain ⟨f, hf⟩ := hham
  have hn : 0 < Fintype.card V := by
    haveI := hc.nonempty
    exact Fintype.card_pos
  have hnk : Fintype.card V ≤ ⌈Real.sqrt (Fintype.card V)⌉₊ * ⌈Real.sqrt (Fintype.card V)⌉₊ := by
    have h1 : Real.sqrt (Fintype.card V) ≤ (⌈Real.sqrt (Fintype.card V)⌉₊ : ℝ) := Nat.le_ceil _
    have h0 := Real.sqrt_nonneg (Fintype.card V : ℝ)
    have h2 : ((Fintype.card V : ℕ) : ℝ) ≤
        (⌈Real.sqrt (Fintype.card V)⌉₊ : ℝ) * (⌈Real.sqrt (Fintype.card V)⌉₊ : ℝ) := by
      have hsq := Real.mul_self_sqrt (Nat.cast_nonneg (Fintype.card V) : (0 : ℝ) ≤ Fintype.card V)
      have := mul_le_mul h1 h1 h0 (h0.trans h1)
      linarith
    exact_mod_cast h2
  generalize ⌈Real.sqrt (Fintype.card V)⌉₊ = k at hnk ⊢
  generalize hN : Fintype.card V = n at f hf hn hnk
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h] at hnk; omega
    · exact h
  have hcn : ∀ i, min (n - 1) (i * (2 * k - i) + (k - 1 - i)) < n := fun i => by omega
  have hx : IsBurningSequence G
      (fun i : Fin k => f ⟨min (n - 1) ((i : ℕ) * (2 * k - i) + (k - 1 - i)), hcn i⟩) := by
    intro v
    have hp : ((f.symm v : Fin n) : ℕ) < n := (f.symm v).isLt
    generalize hpd : ((f.symm v : Fin n) : ℕ) = p at hp
    have hv : f ⟨p, hp⟩ = v := by
      have : (⟨p, hp⟩ : Fin n) = f.symm v := Fin.ext hpd.symm
      rw [this, Equiv.apply_symm_apply]
    have hex : ∃ i, p < (i + 1) * (2 * k - (i + 1)) := ⟨k - 1, by
      rw [show k - 1 + 1 = k by omega, show 2 * k - k = k by omega]; omega⟩
    have hpi : p < (Nat.find hex + 1) * (2 * k - (Nat.find hex + 1)) := Nat.find_spec hex
    have hik : Nat.find hex < k := by
      have := Nat.find_min' hex (show p < (k - 1 + 1) * (2 * k - (k - 1 + 1)) by
        rw [show k - 1 + 1 = k by omega, show 2 * k - k = k by omega]; omega)
      omega
    have hsi : Nat.find hex * (2 * k - Nat.find hex) ≤ p := by
      rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
      · rw [h0]; simp
      · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
        rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at this
        omega
    have hstep := OMA.BurnHP.step (Nat.find hex) k hik
    refine ⟨⟨Nat.find hex, hik⟩, hc.preconnected _ _, ?_⟩
    rw [← hv]
    show G.dist (f ⟨min (n - 1) (Nat.find hex * (2 * k - Nat.find hex) +
      (k - 1 - Nat.find hex)), hcn _⟩) (f ⟨p, hp⟩) + Nat.find hex < k
    generalize Nat.find hex = i at hpi hik hsi hstep ⊢
    rcases le_total (min (n - 1) (i * (2 * k - i) + (k - 1 - i))) p with hle | hle
    · have := OMA.BurnHP.dist_le hc f hf (p - min (n - 1) (i * (2 * k - i) + (k - 1 - i)))
        ⟨_, hcn i⟩ ⟨p, hp⟩ (by simp only; omega)
      omega
    · have := OMA.BurnHP.dist_le hc f hf (min (n - 1) (i * (2 * k - i) + (k - 1 - i)) - p)
        ⟨p, hp⟩ ⟨_, hcn i⟩ (by simp only; omega)
      rw [SimpleGraph.dist_comm] at this
      omega
  exact Nat.sInf_le ⟨_, hx⟩
