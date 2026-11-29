import OMAStatements.S_mo_126066
import Mathlib

open OMA.S_mo_126066 (point inside within dominance)

private theorem prime_of_norm_prime (p : GaussianInt) (hp : p.norm.natAbs.Prime) :
    Prime p := by
  apply irreducible_iff_prime.mp
  refine ⟨fun hu => hp.ne_one (Zsqrtd.norm_eq_one_iff.mpr hu), ?_⟩
  intro a b hab
  have h : (a.norm.natAbs * b.norm.natAbs).Prime := by
    rwa [← Int.natAbs_mul, ← Zsqrtd.norm_mul, ← hab]
  rcases Nat.prime_mul_iff.mp h with ⟨_, hb⟩ | ⟨_, ha⟩
  · exact Or.inr (Zsqrtd.norm_eq_one_iff.mp hb)
  · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp ha)

private theorem main :
    ∃ z : GaussianInt, z.re ≠ 0 ∧ z.im ≠ 0 ∧ Prime z ∧
      (∀ w : ℝ × ℝ, w ∈ dominance z ↔
        (2 * (z.re : ℝ) - w.1, w.2) ∈ dominance z) ∧
      (∀ w : ℝ × ℝ, w ∈ dominance z ↔
        (w.1, 2 * (z.im : ℝ) - w.2) ∈ dominance z) := by
  let z : GaussianInt := ⟨68, 55⟩
  have pL : Prime (⟨64, 55⟩ : GaussianInt) := by
    apply prime_of_norm_prime
    change Nat.Prime 7121
    norm_num
  have pR : Prime (⟨72, 55⟩ : GaussianInt) := by
    apply prime_of_norm_prime
    change Nat.Prime 8209
    norm_num
  have pB : Prime (⟨68, 53⟩ : GaussianInt) := by
    apply prime_of_norm_prime
    change Nat.Prime 7433
    norm_num
  have pT : Prime (⟨68, 57⟩ : GaussianInt) := by
    apply prime_of_norm_prime
    change Nat.Prime 7873
    norm_num
  let coord (i : Fin 7) (j : Fin 3) : GaussianInt := ⟨65 + i.val, 54 + j.val⟩
  let factors : Fin 7 → Fin 3 → GaussianInt × GaussianInt :=
    ![![(⟨6, 1⟩, ⟨12, 7⟩), (⟨1, 1⟩, ⟨60, -5⟩), (⟨4, -1⟩, ⟨12, 17⟩)],
      ![(⟨1, 1⟩, ⟨60, -6⟩), (⟨6, 5⟩, ⟨11, 0⟩), (⟨1, 1⟩, ⟨61, -5⟩)],
      ![(⟨2, -1⟩, ⟨16, 35⟩), (⟨1, 1⟩, ⟨61, -6⟩), (⟨2, 1⟩, ⟨38, 9⟩)],
      ![(⟨1, 1⟩, ⟨61, -7⟩), (1, z), (⟨1, 1⟩, ⟨62, -6⟩)],
      ![(⟨3, 0⟩, ⟨23, 18⟩), (⟨1, 1⟩, ⟨62, -7⟩), (⟨7, -2⟩, ⟨7, 10⟩)],
      ![(⟨1, 1⟩, ⟨62, -8⟩), (⟨2, 1⟩, ⟨39, 8⟩), (⟨1, 1⟩, ⟨63, -7⟩)],
      ![(⟨8, 3⟩, ⟨10, 3⟩), (⟨1, 1⟩, ⟨63, -8⟩), (⟨3, 2⟩, ⟨25, 2⟩)]]
  have certificate : ∀ i j, coord i j = z ∨
      (factors i j).1 * (factors i j).2 = coord i j ∧
      (factors i j).1.norm.natAbs ≠ 1 ∧ (factors i j).2.norm.natAbs ≠ 1 := by
    decide +revert
  have hbox (w : ℝ × ℝ) : w ∈ dominance z ↔ within 64 72 53 57 w := by
    constructor
    · rintro ⟨l, r, b, t, hz, hw, havoid⟩
      have hz' : l < (68 : ℝ) ∧ 68 < r ∧ b < 55 ∧ 55 < t := by
        simpa [inside, point, z] using hz
      rcases hz' with ⟨hl, hr, hb, ht⟩
      have hL : 64 ≤ l := by
        by_contra! h
        apply havoid ⟨64, 55⟩ pL (by decide)
        have hr' : (64 : ℝ) < r := by linarith
        simpa [inside, point] using (show l < (64 : ℝ) ∧ 64 < r ∧ b < 55 ∧ 55 < t
          from ⟨h, hr', hb, ht⟩)
      have hR : r ≤ 72 := by
        by_contra! h
        apply havoid ⟨72, 55⟩ pR (by decide)
        have hl' : l < (72 : ℝ) := by linarith
        simpa [inside, point] using (show l < (72 : ℝ) ∧ 72 < r ∧ b < 55 ∧ 55 < t
          from ⟨hl', h, hb, ht⟩)
      have hB : 53 ≤ b := by
        by_contra! h
        apply havoid ⟨68, 53⟩ pB (by decide)
        have ht' : (53 : ℝ) < t := by linarith
        simpa [inside, point] using (show l < (68 : ℝ) ∧ 68 < r ∧ b < 53 ∧ 53 < t
          from ⟨hl, hr, h, ht'⟩)
      have hT : t ≤ 57 := by
        by_contra! h
        apply havoid ⟨68, 57⟩ pT (by decide)
        have hb' : b < (57 : ℝ) := by linarith
        simpa [inside, point] using (show l < (68 : ℝ) ∧ 68 < r ∧ b < 57 ∧ 57 < t
          from ⟨hl, hr, hb', h⟩)
      exact ⟨hL.trans hw.1, hw.2.1.trans hR, hB.trans hw.2.2.1, hw.2.2.2.trans hT⟩
    · intro hw
      refine ⟨64, 72, 53, 57, by norm_num [inside, point, z], hw, ?_⟩
      intro p hp hne h
      change (64 : ℝ) < (p.re : ℝ) ∧ (p.re : ℝ) < 72 ∧
        53 < (p.im : ℝ) ∧ (p.im : ℝ) < 57 at h
      have hx : (64 : ℤ) < p.re ∧ p.re < 72 :=
        ⟨by exact_mod_cast h.1, by exact_mod_cast h.2.1⟩
      have hy : (53 : ℤ) < p.im ∧ p.im < 57 :=
        ⟨by exact_mod_cast h.2.2.1, by exact_mod_cast h.2.2.2⟩
      let i : Fin 7 := ⟨(p.re - 65).toNat, by omega⟩
      let j : Fin 3 := ⟨(p.im - 54).toNat, by omega⟩
      have hc : coord i j = p := by
        apply Zsqrtd.ext <;> dsimp [coord, i, j] <;> omega
      rcases certificate i j with he | ⟨he, ha, hb⟩
      · exact hne (hc.symm.trans he)
      · rcases hp.irreducible.isUnit_or_isUnit (hc.symm.trans he.symm) with hu | hu
        · exact ha (Zsqrtd.norm_eq_one_iff.mpr hu)
        · exact hb (Zsqrtd.norm_eq_one_iff.mpr hu)
  have pz : Prime z := by
    apply prime_of_norm_prime
    change Nat.Prime 7649
    norm_num
  refine ⟨z, by decide, by decide, pz, ?_, ?_⟩
  · intro w
    rw [hbox, hbox]
    norm_num [z]
    constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;>
      exact ⟨by dsimp at *; linarith, by dsimp at *; linarith, h3, h4⟩
  · intro w
    rw [hbox, hbox]
    norm_num [z]
    constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;>
      exact ⟨h1, h2, by dsimp at *; linarith, by dsimp at *; linarith⟩

theorem OMA.solution : type_of% @OMA.S_mo_126066.main := main
