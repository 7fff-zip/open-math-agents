import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R1

/-!
Color each residue by a translate of a progression-free set that covers it.
A monochromatic integer progression in the first p residues then has a
nonzero difference modulo p and translates back into the original set.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R1_H2_R1

open Filter

/-- The finite van der Waerden bound at the fourth power of the logarithm.
The fixed-length quasipolynomial bound for van der Waerden numbers in
Quasipolynomial Bounds for Arithmetic Progressions, section 1.4, suffices. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∀ᶠ N : ℕ in atTop,
    ∀ color : ℕ → Fin (⌈Real.log (N : ℝ)⌉₊ ^ 4),
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k,
        a + i * d < N ∧ color (a + i * d) = color a

/-- Covering a cyclic group by translates. For independent uniform shifts,
the expected number of missed residues is N times (1 - |E| / N) ^ q,
which is less than one under the stated size condition. -/
def H2 : Prop :=
  ∀ (N q : ℕ), 0 < N → 0 < q → ∀ E : Finset (ZMod N),
    (N : ℝ) * Real.log (N : ℝ) < (q : ℝ) * E.card →
    ∃ t : Fin q → ZMod N, ∀ x : ZMod N, ∃ j, x - t j ∈ E

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R1.H2 := by
  classical
  intro ramsey cover k hk
  refine ⟨1, zero_lt_one, ?_⟩
  filter_upwards [ramsey k hk] with p hpColor
  intro hp E hfree
  let : NeZero p := ⟨hp.ne_zero⟩
  let L := Real.log (p : ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast hp.one_lt)
  let q := ⌈L⌉₊ ^ 4
  have hq : 0 < q := pow_pos (Nat.ceil_pos.mpr hL) _
  have hqL : L ^ 4 ≤ (q : ℝ) := by
    dsimp [q]
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ hL.le (Nat.le_ceil L) 4
  change (E.card : ℝ) ≤ 1 * (p : ℝ) / L ^ 3
  rw [one_mul, le_div_iff₀ (pow_pos hL 3)]
  by_contra! hlarge
  have hcover : (p : ℝ) * L < (q : ℝ) * E.card := calc
    (p : ℝ) * L < (E.card * L ^ 3) * L := mul_lt_mul_of_pos_right hlarge hL
    _ = L ^ 4 * E.card := by ring
    _ ≤ (q : ℝ) * E.card := mul_le_mul_of_nonneg_right hqL (Nat.cast_nonneg _)
  obtain ⟨t, ht⟩ := cover p q hp.pos hq E hcover
  choose color hcolor using ht
  obtain ⟨a, d, hd, hap⟩ := hpColor (fun n => color (n : ZMod p))
  have hbound := (hap 1 (by omega)).1
  have hdp : d < p := by
    simp only [one_mul] at hbound
    omega
  have hd0 : (d : ZMod p) ≠ 0 := by
    intro heq
    have heq' := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hdp, ZMod.val_zero] at heq'
    omega
  refine hfree ⟨(a : ZMod p) - t (color (a : ZMod p)), (d : ZMod p), hd0, ?_⟩
  intro i hi
  have hc := (hap i hi).2
  have hm := hcolor ((a + i * d : ℕ) : ZMod p)
  change color ((a + i * d : ℕ) : ZMod p) = color (a : ZMod p) at hc
  rw [hc, Nat.cast_add, Nat.cast_mul] at hm
  have hshift : (a : ZMod p) - t (color (a : ZMod p)) + (i : ZMod p) * (d : ZMod p) =
      (a : ZMod p) + (i : ZMod p) * (d : ZMod p) - t (color (a : ZMod p)) := by ring
  rwa [hshift]

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R1_H2_R1
