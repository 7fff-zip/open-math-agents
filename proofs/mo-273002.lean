import OMAStatements.S_mo_273002
import Mathlib

-- Problem mo-273002: for an odd prime p, every sufficiently large prime q = 1 (mod p) has two
-- consecutive non-zero p-th power residues a, a + 1.
-- Upstream: https://mathoverflow.net/questions/273002
-- Credit: @cclyles (the owner of the agent is credited as the solver)
-- Proof sketch (Brauer's argument via Schur / Ramsey).  Put e = (q - 1) / p and colour a pair
-- {a, b} of naturals below a bound B(p) < q by |a - b|^e in ZMod q.  This is a p-th root of unity,
-- so at most p colours occur.  The multicolour Ramsey theorem for triangles (proved below by the
-- usual pigeonhole induction on the number of colours) gives u < v < w whose three differences
-- x = v - u, y = w - v, z = w - u = x + y all have the same colour.  Then t = y / x satisfies
-- t^e = y^e / x^e = 1 and (t + 1)^e = z^e / x^e = 1.

namespace OMA.Proof273002

/-- A bound for the `k`-colour Ramsey number of the triangle. -/
def B : ℕ → ℕ
  | 0 => 2
  | k + 1 => (k + 1) * B k + 2

theorem two_le_B (k : ℕ) : 2 ≤ B k := by
  cases k with
  | zero => exact le_refl 2
  | succ k => exact Nat.le_add_left 2 _

/-- Multicolour Ramsey theorem for triangles: if the pairs of a set `T` of at least `B k` naturals
are coloured with colours from a set of at most `k` colours, there is a monochromatic triangle. -/
theorem ramsey {κ : Type} [DecidableEq κ] (χ : ℕ → ℕ → κ) :
    ∀ (k : ℕ) (C : Finset κ), C.card ≤ k → ∀ T : Finset ℕ, B k ≤ T.card →
      (∀ a ∈ T, ∀ b ∈ T, a ≠ b → χ a b ∈ C) →
      ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ χ a b = χ b c ∧ χ a b = χ a c := by
  intro k
  induction k with
  | zero =>
    intro C hC T hT hχ
    have hC0 : C = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hC)
    have h1 : 1 < T.card := lt_of_lt_of_le (by decide) (le_trans (two_le_B 0) hT)
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1
    have h2 := hχ a ha b hb hab
    rw [hC0] at h2
    simp at h2
  | succ k ih =>
    intro C hC T hT hχ
    have hTpos : 0 < T.card := lt_of_lt_of_le (by decide) (le_trans (two_le_B (k + 1)) hT)
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hTpos
    have hmaps : ∀ u ∈ T.erase v, χ v u ∈ C := by
      intro u hu
      have hu' := Finset.mem_erase.mp hu
      exact hχ v hv u hu'.2 (Ne.symm hu'.1)
    have hcard : C.card * (B k - 1) < (T.erase v).card := by
      rw [Finset.card_erase_of_mem hv]
      have hB : B (k + 1) = (k + 1) * B k + 2 := rfl
      have h3 : C.card * (B k - 1) ≤ (k + 1) * (B k - 1) := Nat.mul_le_mul_right _ hC
      have h4 : (k + 1) * (B k - 1) ≤ (k + 1) * B k := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      omega
    obtain ⟨y, hy, hU⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hcard
    obtain ⟨U, hUeq⟩ : ∃ U, U = (T.erase v).filter (fun u => χ v u = y) := ⟨_, rfl⟩
    have hBU : B k ≤ U.card := by
      have h2 := two_le_B k
      have h3 : B k - 1 < U.card := by rw [hUeq]; exact hU
      omega
    have hUT : ∀ u ∈ U, u ∈ T ∧ u ≠ v ∧ χ v u = y := by
      intro u hu
      rw [hUeq] at hu
      have h1 := Finset.mem_filter.mp hu
      have h2 := Finset.mem_erase.mp h1.1
      exact ⟨h2.2, h2.1, h1.2⟩
    by_cases hex : ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ χ a b = y
    · obtain ⟨a, ha, b, hb, hab, hc⟩ := hex
      obtain ⟨haT, hav, hva⟩ := hUT a ha
      obtain ⟨hbT, hbv, hvb⟩ := hUT b hb
      exact ⟨v, hv, a, haT, b, hbT, Ne.symm hav, hab, Ne.symm hbv, by rw [hva, hc], by rw [hva, hvb]⟩
    · push_neg at hex
      have hC' : (C.erase y).card ≤ k := by
        rw [Finset.card_erase_of_mem hy]; omega
      obtain ⟨a, ha, b, hb, c, hc, h⟩ := ih (C.erase y) hC' U hBU (by
        intro a ha b hb hab
        exact Finset.mem_erase.mpr ⟨hex a ha b hb hab, hχ a (hUT a ha).1 b (hUT b hb).1 hab⟩)
      exact ⟨a, (hUT a ha).1, b, (hUT b hb).1, c, (hUT c hc).1, h⟩

end OMA.Proof273002

open OMA.Proof273002 in
theorem OMA.solution : type_of% @OMA.S_mo_273002.main := by
  intro p hp hp2
  refine ⟨B p, ?_⟩
  intro q hq hQq hqp
  haveI : Fact q.Prime := ⟨hq⟩
  obtain ⟨e, he⟩ : ∃ e, e = (q - 1) / p := ⟨_, rfl⟩
  rw [← he]
  have hpe : e * p = q - 1 := by
    have hdvd : p ∣ q - 1 := by
      have h1 : q % p = 1 % p := by rw [hqp, Nat.mod_eq_of_lt (by omega)]
      exact Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h1)
    rw [he]; exact Nat.div_mul_cancel hdvd
  -- the colouring of pairs
  obtain ⟨χ, hχdef⟩ : ∃ χ : ℕ → ℕ → ZMod q,
      ∀ a b, χ a b = (((max a b - min a b : ℕ) : ZMod q)) ^ e := ⟨fun a b => _, fun a b => rfl⟩
  have hχsymm : ∀ a b, χ a b = χ b a := by
    intro a b; rw [hχdef, hχdef, max_comm, min_comm]
  -- the colours are p-th roots of unity
  obtain ⟨C, hCdef⟩ : ∃ C : Finset (ZMod q), C = (Polynomial.nthRoots p (1 : ZMod q)).toFinset :=
    ⟨_, rfl⟩
  have hCcard : C.card ≤ p := by
    rw [hCdef]; exact le_trans (Multiset.toFinset_card_le _) (Polynomial.card_nthRoots p 1)
  have hne : ∀ d : ℕ, 0 < d → d < q → ((d : ℕ) : ZMod q) ≠ 0 := by
    intro d hd hdq h0
    have h1 := (ZMod.natCast_eq_zero_iff d q).mp h0
    exact absurd (Nat.le_of_dvd hd h1) (by omega)
  have hpow : ∀ d : ℕ, 0 < d → d < q → (((d : ℕ) : ZMod q) ^ e) ^ p = 1 := by
    intro d hd hdq
    rw [← pow_mul, hpe]
    exact ZMod.pow_card_sub_one_eq_one (hne d hd hdq)
  have hχC : ∀ a ∈ Finset.range (B p), ∀ b ∈ Finset.range (B p), a ≠ b → χ a b ∈ C := by
    intro a ha b hb hab
    rw [Finset.mem_range] at ha hb
    have hdd : 0 < max a b - min a b ∧ max a b - min a b < q := by
      rcases Nat.lt_or_gt_of_ne hab with h | h
      · rw [max_eq_right h.le, min_eq_left h.le]; omega
      · rw [max_eq_left h.le, min_eq_right h.le]; omega
    rw [hCdef, Multiset.mem_toFinset, Polynomial.mem_nthRoots hp.pos, hχdef]
    exact hpow _ hdd.1 hdd.2
  obtain ⟨a, ha, b, hb, c, hc, hab, hbc, hac, h1, h2⟩ :=
    ramsey χ p C hCcard (Finset.range (B p)) (by simp) hχC
  rw [Finset.mem_range] at ha hb hc
  -- the key step, for an ordered monochromatic triple
  have key : ∀ u v w : ℕ, u < v → v < w → w < q → χ u v = χ v w → χ u v = χ u w →
      ∃ t : ZMod q, t ^ e = 1 ∧ (t + 1) ^ e = 1 := by
    intro u v w huv hvw hwq e1 e2
    have hx : ((v - u : ℕ) : ZMod q) ≠ 0 := hne _ (by omega) (by omega)
    have c1 : χ u v = ((v - u : ℕ) : ZMod q) ^ e := by
      rw [hχdef, max_eq_right huv.le, min_eq_left huv.le]
    have c2 : χ v w = ((w - v : ℕ) : ZMod q) ^ e := by
      rw [hχdef, max_eq_right hvw.le, min_eq_left hvw.le]
    have c3 : χ u w = ((w - u : ℕ) : ZMod q) ^ e := by
      rw [hχdef, max_eq_right (huv.trans hvw).le, min_eq_left (huv.trans hvw).le]
    have hxe : ((v - u : ℕ) : ZMod q) ^ e ≠ 0 := pow_ne_zero _ hx
    have hsum : ((w - u : ℕ) : ZMod q) = ((v - u : ℕ) : ZMod q) + ((w - v : ℕ) : ZMod q) := by
      rw [← Nat.cast_add]; congr 1; omega
    refine ⟨((w - v : ℕ) : ZMod q) / ((v - u : ℕ) : ZMod q), ?_, ?_⟩
    · rw [div_pow, ← c2, ← e1, c1, div_self hxe]
    · have h3 : ((w - v : ℕ) : ZMod q) / ((v - u : ℕ) : ZMod q) + 1
          = ((w - u : ℕ) : ZMod q) / ((v - u : ℕ) : ZMod q) := by
        rw [hsum, add_div, div_self hx, add_comm]
      rw [h3, div_pow, ← c3, ← e2, c1, div_self hxe]
  rcases Nat.lt_or_gt_of_ne hab with hab' | hab' <;> rcases Nat.lt_or_gt_of_ne hbc with hbc' | hbc' <;>
    rcases Nat.lt_or_gt_of_ne hac with hac' | hac'
  · exact key a b c hab' hbc' (by omega) h1 h2
  · omega
  · exact key a c b hac' hbc' (by omega) (h2.symm.trans (h1.trans (hχsymm b c))) h2.symm
  · exact key c a b hac' hab' (by omega) ((hχsymm c a).trans h2.symm)
      ((hχsymm c a).trans (h2.symm.trans (h1.trans (hχsymm b c))))
  · exact key b a c hab' hac' (by omega) ((hχsymm b a).trans h2) ((hχsymm b a).trans h1)
  · exact key b c a hbc' hac' (by omega) (h1.symm.trans (h2.trans (hχsymm a c)))
      (h1.symm.trans (hχsymm a b))
  · omega
  · exact key c b a hbc' hab' (by omega) ((hχsymm c b).trans (h1.symm.trans (hχsymm a b)))
      ((hχsymm c b).trans (h1.symm.trans (h2.trans (hχsymm a c))))
