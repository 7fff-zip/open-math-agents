import FormalConjectures.GreensOpenProblems.«22»

/-!
# Moreira's theorem: monochromatic `{x, x + y, x * y}`

For every finite colouring of `ℕ` there are infinitely many pairs `(x, y)` such that `x`, `x + y`
and `x * y` have the same colour (J. Moreira, *Monochromatic sums and products in `ℕ`*,
Ann. of Math. 185 (2017), 1069–1090), via piecewise syndetic sets, see `main`.
-/

namespace OMA

open Combinatorics

/-- `S` is piecewise syndetic. -/
def PS (S : Set ℕ) : Prop := ∃ b, ∀ L, ∃ a, ∀ i < L, ∃ j < b, a + i + j ∈ S

lemma PS.gt {S : Set ℕ} (h : PS S) (N : ℕ) : ∃ z ∈ S, N < z :=
  have ⟨_, h⟩ := h
  have ⟨_, h⟩ := h (N + 2)
  have ⟨_, _, h⟩ := h (N + 1) (by omega)
  ⟨_, h, by omega⟩

/-- Piecewise syndeticity is partition regular. -/
lemma PS.mem {κ} {T : Finset κ} {E : κ → Set ℕ} (h : PS (⋃ t ∈ T, E t)) : ∃ t ∈ T, PS (E t) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using h.gt 0
  | insert t T _ ih =>
  rw [Finset.set_biUnion_insert] at h
  rw [Finset.exists_mem_insert]
  refine or_iff_not_imp_left.2 fun hA => ih ?_
  have ⟨b, hb⟩ := h
  have ⟨M, hM⟩ := not_forall.1 (not_exists.1 hA b)
  refine ⟨M + b, fun L => (hb (L + M)).imp fun a ha i hi => by_contra fun hc => hM ⟨a + i, fun k hk => ?_⟩⟩
  obtain ⟨j, hj, h | h⟩ := ha (i + k) (by omega)
  · exact ⟨j, hj, add_assoc a i k ▸ h⟩
  · cases hc ⟨k + j, by omega, by simpa [add_assoc] using h⟩

/-- A combinatorial line of `ι → Fin (K + 1)` has coordinate sums in arithmetic progression. -/
lemma line_sum {K} {ι : Type*} [Fintype ι] (l : Line (Fin (K + 1)) ι) :
    ∃ d ∈ Finset.Icc 1 (Fintype.card ι),
      ∀ x (hx : x < K + 1), ∑ k, (l ⟨x, hx⟩ k : ℕ) = ∑ k, (l 0 k : ℕ) + x * d := by
  refine ⟨(Finset.univ.filter (l.idxFun · = none)).card, Finset.mem_Icc.2
    ⟨Finset.card_pos.2 (l.proper.imp fun k hk => by simp [hk]), Finset.card_le_univ _⟩, fun x hx => ?_⟩
  rw [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by cases h : l.idxFun k <;> simp [h]

/-- Van der Waerden's theorem for piecewise syndetic sets, via Hales–Jewett. -/
lemma PS.vdw {B : Set ℕ} (hB : PS B) (K : ℕ) : ∃ y, 0 < y ∧ PS {z | ∀ i ≤ K, z + i * y ∈ B} := by
  have ⟨b, hb⟩ := hB
  have ⟨ι, _, hι⟩ := Line.exists_mono_in_high_dimension (Fin (K + 1)) (Fin b)
  have hs (v : ι → Fin (K + 1)) : ∑ k, (v k : ℕ) ≤ Fintype.card ι * K :=
    (Finset.sum_le_card_nsmul _ _ _ fun k _ => (v k).is_le).trans_eq (by simp)
  suffices h : PS (⋃ d ∈ Finset.Icc 1 (Fintype.card ι), {z | ∀ i ≤ K, z + i * d ∈ B}) from
    h.mem.imp fun d ⟨hd, h⟩ => ⟨(Finset.mem_Icc.1 hd).1, h⟩
  refine ⟨Fintype.card ι * K + b, fun L => (hb (L + Fintype.card ι * K)).imp fun a ha i hi => ?_⟩
  choose f hf h using fun v : ι → Fin (K + 1) => ha (i + ∑ k, (v k : ℕ)) (by linarith [hs v])
  obtain ⟨l, j, hl⟩ := hι fun v => ⟨f v, hf v⟩
  obtain ⟨d, hd, e⟩ := line_sum l
  simp only [Fin.ext_iff] at hl
  refine ⟨∑ k, (l 0 k : ℕ) + j, by have := hs (l 0); omega,
    Set.mem_iUnion₂.2 ⟨d, hd, fun x hx => ?_⟩⟩
  convert h (l ⟨x, by omega⟩) using 1
  rw [hl, e x]
  omega

/-- The induction on the set `U` of colours that have not been used yet. -/
lemma main {r} (c : ℕ → Fin r) (N) (U : Finset (Fin r)) :
    ∀ m B, 0 < m → PS B →
      (∀ t ∉ U, ∃ u Y, u * Y = m ∧ ∀ z ∈ B, c (u * z) = t ∧ c (u * z + Y) = t) →
      ∃ x y, N < x ∧ 0 < y ∧ c x = c (x * y) ∧ c x = c (x + y) := by
  induction U using Finset.strongInduction with | H U ih =>
  intro m B hm hB hU
  have ⟨t, _, h1⟩ := (show PS (⋃ t ∈ Finset.univ, {z | z ∈ B ∧ c (m * z) = t}) from
    hB.imp fun _ hb L => (hb L).imp fun _ ha i hi => (ha i hi).imp fun _ hj => ⟨hj.1, by simp [hj.2]⟩).mem
  by_cases ht : t ∈ U
  · have ⟨y, hy, hD⟩ := h1.vdw (m * m)
    refine ih _ (Finset.erase_ssubset ht) (m * (m * y)) _ (by positivity) hD fun s hs => ?_
    rcases eq_or_ne s t with rfl | hst
    · exact ⟨m, m * y, rfl, fun z hz => ⟨by simpa using (hz 0 (by omega)).2,
        by simpa [mul_add] using (hz 1 (mul_pos hm hm)).2⟩⟩
    · obtain ⟨u, Y, rfl, h⟩ := hU s (by simpa [hst] using hs)
      exact ⟨u, Y * (u * Y * y), by ring, fun z hz => ⟨(h z (by simpa using (hz 0 (by omega)).1)).1,
        by convert (h _ (hz (Y * Y) (Nat.mul_self_le_mul_self
          (Nat.le_of_dvd hm (dvd_mul_left _ _)))).1).1 using 2; ring⟩⟩
  · obtain ⟨u, Y, rfl, h⟩ := hU t ht
    have ⟨z, ⟨hz, e⟩, hN⟩ := h1.gt N
    have ⟨h3, h4⟩ := h z hz
    exact ⟨u * z, Y, hN.trans_le (Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right hm)),
      Nat.pos_of_mul_pos_left hm, by rw [h3, mul_right_comm, e], by rw [h3, h4]⟩

end OMA

theorem OMA.solution : type_of% @Green22.green_22.variants.moreira_infinite := by
  exact fun r c => .of_image Prod.fst <| Set.infinite_of_forall_exists_gt fun N =>
    have ⟨x, y, hx, h⟩ := main c N .univ 1 .univ one_pos ⟨1, by simp⟩ (by simp)
    ⟨x, ⟨(x, y), ⟨Nat.zero_lt_of_lt hx, h⟩, rfl⟩, hx⟩
