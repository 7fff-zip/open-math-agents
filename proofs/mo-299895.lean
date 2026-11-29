import OMAStatements.S_mo_299895

open Finset OMA.S_mo_299895

namespace OMA.P_mo_299895

def starEdge (d m : ℕ) (i : Fin d) : Finset (Option (Fin d × Fin m)) :=
  insert none ((univ : Finset (Fin m)).map ⟨fun j => some (i, j), fun a b h => by simpa using h⟩)

theorem star (d m : ℕ) (hd : 1 ≤ d) (hinj : Function.Injective (starEdge d m)) :
    IsRank (m + 1) ((univ : Finset (Fin d)).image (starEdge d m)) ∧
    lhs ((univ : Finset (Fin d)).image (starEdge d m)) = d + m ∧
    ∑ v, (deg ((univ : Finset (Fin d)).image (starEdge d m)) v : ℝ) = d * (m + 1) := by
  set E := (univ : Finset (Fin d)).image (starEdge d m) with hE
  have hcard : ∀ i, (starEdge d m i).card = m + 1 := by
    intro i; rw [starEdge, card_insert_of_notMem (by simp)]; simp
  have hdn : deg E none = d := by
    rw [deg, Finset.filter_true_of_mem (fun e he => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he; simp [starEdge]),
      Finset.card_image_of_injective _ hinj]
    simp
  have hds : ∀ i j, deg E (some (i, j)) = 1 := by
    intro i j
    rw [deg, Finset.card_eq_one]
    refine ⟨starEdge d m i, ?_⟩
    ext e
    simp only [hE, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨k, rfl⟩, hk⟩
      rw [starEdge, Finset.mem_insert, Finset.mem_map] at hk
      rcases hk with hk | ⟨a, -, ha⟩
      · exact absurd hk (by simp)
      · have h2 : (k, a) = (i, j) := Option.some.inj ha
        rw [(Prod.mk.inj h2).1]
    · rintro rfl
      exact ⟨⟨i, rfl⟩, Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ (Finset.mem_univ j))⟩
  have hdle : ∀ v, deg E v ≤ d := by
    intro v
    calc deg E v ≤ E.card := Finset.card_filter_le _ _
      _ = d := by rw [hE, Finset.card_image_of_injective _ hinj]; simp
  have hsup : ∀ i, (starEdge d m i).sup (deg E) = d := by
    intro i
    apply le_antisymm (Finset.sup_le fun v _ => hdle v)
    calc d = deg E none := hdn.symm
      _ ≤ _ := Finset.le_sup (f := deg E) (Finset.mem_insert_self _ _)
  have hsum : ∀ i, ∑ v ∈ starEdge d m i, (deg E v : ℝ) = d + m := by
    intro i
    rw [starEdge, Finset.sum_insert (by simp), Finset.sum_map]
    simp only [hdn]
    have h1 : ∀ x : Fin m, deg E ((⟨fun j => some (i, j), fun a b h => by simpa using h⟩ : Fin m ↪ Option (Fin d × Fin m)) x) = 1 := fun x => hds i x
    simp only [h1]
    simp
  refine ⟨fun e he => ?_, ?_, ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp he
    exact ⟨⟨none, Finset.mem_insert_self _ _⟩, (hcard i).le⟩
  · rw [lhs]
    nth_rewrite 1 [hE]
    rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    simp only [hsup, hsum]
    have : (d : ℝ) ≠ 0 := by positivity
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · rw [Fintype.sum_option, hdn]
    simp [hds]
    ring

end OMA.P_mo_299895

open OMA.P_mo_299895 in
theorem OMA.solution : type_of% @OMA.S_mo_299895.main := by
  intro r hr
  refine ⟨fun V _ _ E hE => ?_, fun c hc => ?_⟩
  · -- each edge term is at least 1, and the degree sum is the sum of edge sizes
    have hterm : ∀ e ∈ E, (1 : ℝ) ≤ (∑ v ∈ e, (deg E v : ℝ)) / ((e.sup (deg E) : ℕ) : ℝ) := by
      intro e he
      obtain ⟨v₀, hv₀, hsup⟩ := Finset.exists_mem_eq_sup e (hE e he).1 (deg E)
      have hpos : 0 < deg E v₀ := Finset.card_pos.mpr ⟨e, by simp [he, hv₀]⟩
      rw [hsup, le_div_iff₀ (by exact_mod_cast hpos), one_mul]
      exact Finset.single_le_sum (f := fun v => (deg E v : ℝ)) (fun _ _ => by positivity) hv₀
    have hdc : ∑ v, (deg E v : ℝ) = ∑ e ∈ E, (e.card : ℝ) := by
      simp only [deg, Finset.card_filter]
      push_cast
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_boole]
      simp
    have hle : ∑ e ∈ E, (e.card : ℝ) ≤ r * ∑ e ∈ E, (1 : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun e he => by simpa using (by exact_mod_cast (hE e he).2 : (e.card : ℝ) ≤ r)
    have hge : ∑ e ∈ E, (1 : ℝ) ≤ lhs E := Finset.sum_le_sum hterm
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    rw [hdc, div_mul_eq_mul_div, one_mul, div_le_iff₀ hr']
    nlinarith
  · obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hc' : 1 < c * ((m : ℝ) + 1) := by
      push_cast at hc
      rwa [div_lt_iff₀ hm1] at hc
    set t : ℝ := c * ((m : ℝ) + 1) - 1 with ht
    have htpos : 0 < t := by linarith
    set d : ℕ := ⌈(m : ℝ) / t⌉₊ + 1 with hd
    have hd1 : 1 ≤ d := by omega
    have hinj : Function.Injective (starEdge d m) := by
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · have : d = 1 := by rw [hd, h0]; simp
        intro a b _
        have ha := a.isLt; have hb := b.isLt
        ext; omega
      · intro a b hab
        have hmem : some (a, (⟨0, hpos⟩ : Fin m)) ∈ starEdge d m b := by
          rw [← hab]
          exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ (Finset.mem_univ _))
        rw [starEdge, Finset.mem_insert, Finset.mem_map] at hmem
        rcases hmem with h | ⟨x, -, hx⟩
        · exact absurd h (by simp)
        · have h2 : (b, x) = (a, ⟨0, hpos⟩) := Option.some.inj hx
          exact ((Prod.mk.inj h2).1).symm
    obtain ⟨hrank, hl, hs⟩ := star d m hd1 hinj
    refine ⟨Option (Fin d × Fin m), inferInstance, inferInstance, _, hrank, ?_⟩
    rw [hl, hs]
    have hceil : (m : ℝ) / t < d := by
      rw [hd]; push_cast
      exact lt_of_le_of_lt (Nat.le_ceil _) (by linarith)
    rw [div_lt_iff₀ htpos] at hceil
    nlinarith
