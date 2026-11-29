import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R1_H2_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R4.H1.R1.H2.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R4.H1.R1.H2.R1
-- Credit: @futurum-dev

/-! Greedy covering of ZMod N by translates of E. The row of x is the set of shifts t with x - t in E, of
size |E|. Among the points not yet covered some shift lies in at least a fraction |E| / N of their rows
(double counting), so after q shifts at most N (1 - |E| / N)^q <= N exp(-q |E| / N) < 1 points are uncovered. -/

namespace OMA142Hit

lemma hit_step {α β : Type*} [DecidableEq α] [DecidableEq β] (L : Finset β) (row : α → Finset β) (m : ℕ) (hL : L.Nonempty) (U : Finset α)
    (hrow : ∀ x ∈ U, row x ⊆ L ∧ m ≤ (row x).card) :
    ∃ l : β, ((U.filter (fun x => l ∉ row x)).card : ℝ) ≤ (U.card : ℝ) * (1 - (m : ℝ) / L.card) := by
  have hsum : ∑ l ∈ L, (U.filter (fun x => l ∈ row x)).card = ∑ x ∈ U, (row x).card := by
    calc ∑ l ∈ L, (U.filter (fun x => l ∈ row x)).card
        = ∑ l ∈ L, ∑ x ∈ U, if l ∈ row x then 1 else 0 :=
          Finset.sum_congr rfl (fun l _ => Finset.card_filter _ _)
      _ = ∑ x ∈ U, ∑ l ∈ L, if l ∈ row x then 1 else 0 := Finset.sum_comm
      _ = ∑ x ∈ U, (row x).card := by
          refine Finset.sum_congr rfl (fun x hx => ?_)
          rw [← Finset.card_filter]
          congr 1
          ext l
          simp only [Finset.mem_filter]
          exact ⟨fun h => h.2, fun h => ⟨(hrow x hx).1 h, h⟩⟩
  have hlow : U.card * m ≤ ∑ l ∈ L, (U.filter (fun x => l ∈ row x)).card := by
    rw [hsum]
    calc U.card * m = ∑ _x ∈ U, m := by simp
      _ ≤ ∑ x ∈ U, (row x).card := Finset.sum_le_sum (fun x hx => (hrow x hx).2)
  obtain ⟨l, -, hl⟩ := Finset.exists_max_image L (fun l => (U.filter (fun x => l ∈ row x)).card) hL
  have hmax : U.card * m ≤ L.card * (U.filter (fun x => l ∈ row x)).card := by
    refine hlow.trans ?_
    calc ∑ l' ∈ L, (U.filter (fun x => l' ∈ row x)).card
        ≤ ∑ _l' ∈ L, (U.filter (fun x => l ∈ row x)).card := Finset.sum_le_sum hl
      _ = L.card * (U.filter (fun x => l ∈ row x)).card := by simp
  refine ⟨l, ?_⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := U) (fun x => l ∈ row x)
  have hLpos : (0 : ℝ) < L.card := by exact_mod_cast hL.card_pos
  have h1 : ((U.filter (fun x => l ∈ row x)).card : ℝ) + ((U.filter (fun x => l ∉ row x)).card : ℝ)
      = (U.card : ℝ) := by exact_mod_cast hsplit
  have h2 : (U.card : ℝ) * m ≤ (L.card : ℝ) * ((U.filter (fun x => l ∈ row x)).card : ℝ) := by
    exact_mod_cast hmax
  have h3 : (U.card : ℝ) * ((m : ℝ) / L.card) ≤ ((U.filter (fun x => l ∈ row x)).card : ℝ) := by
    rw [← mul_div_assoc, div_le_iff₀ hLpos]
    linarith
  linarith

lemma hit_iter {α β : Type*} [DecidableEq α] [DecidableEq β] (L : Finset β) (row : α → Finset β) (m : ℕ) (hL : L.Nonempty) (hm : m ≤ L.card)
    (X : Finset α) (hrow : ∀ x ∈ X, row x ⊆ L ∧ m ≤ (row x).card) :
    ∀ q : ℕ, ∃ s : ℕ → β, ((X.filter (fun x => ∀ i < q, s i ∉ row x)).card : ℝ)
      ≤ (X.card : ℝ) * (1 - (m : ℝ) / L.card) ^ q := by
  have hLpos : (0 : ℝ) < L.card := by exact_mod_cast hL.card_pos
  have hδ : 0 ≤ 1 - (m : ℝ) / L.card := by
    rw [sub_nonneg, div_le_one hLpos]
    exact_mod_cast hm
  intro q
  induction q with
  | zero => exact ⟨fun _ => hL.choose, by simp⟩
  | succ q ih =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨l, hl⟩ := hit_step L row m hL (X.filter (fun x => ∀ i < q, s i ∉ row x))
      (fun x hx => hrow x (Finset.mem_filter.1 hx).1)
    refine ⟨Function.update s q l, ?_⟩
    have hsub : X.filter (fun x => ∀ i < q + 1, Function.update s q l i ∉ row x)
        ⊆ (X.filter (fun x => ∀ i < q, s i ∉ row x)).filter (fun x => l ∉ row x) := by
      intro x hx
      obtain ⟨hxX, hall⟩ := Finset.mem_filter.1 hx
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hxX, fun i hi => ?_⟩, ?_⟩
      · have := hall i (by omega)
        rwa [Function.update_of_ne (by omega)] at this
      · have := hall q (by omega)
        rwa [Function.update_self] at this
    calc ((X.filter (fun x => ∀ i < q + 1, Function.update s q l i ∉ row x)).card : ℝ)
        ≤ (((X.filter (fun x => ∀ i < q, s i ∉ row x)).filter (fun x => l ∉ row x)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ((X.filter (fun x => ∀ i < q, s i ∉ row x)).card : ℝ) * (1 - (m : ℝ) / L.card) := hl
      _ ≤ (X.card : ℝ) * (1 - (m : ℝ) / L.card) ^ q * (1 - (m : ℝ) / L.card) :=
          mul_le_mul_of_nonneg_right hs hδ
      _ = (X.card : ℝ) * (1 - (m : ℝ) / L.card) ^ (q + 1) := by ring

end OMA142Hit

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R1_H2_R1.H2 := by
  intro N q hN _ E hlt
  classical
  haveI : NeZero N := ⟨by omega⟩
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hcardL : (Finset.univ : Finset (ZMod N)).card = N := by rw [Finset.card_univ, ZMod.card]
  have hrowcard : ∀ x : ZMod N, ((Finset.univ : Finset (ZMod N)).filter (fun t => x - t ∈ E)).card = E.card := by
    intro x
    have himg : (Finset.univ : Finset (ZMod N)).filter (fun t => x - t ∈ E) = E.image (fun e => x - e) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h; exact ⟨x - t, h, by ring⟩
      · rintro ⟨e, he, rfl⟩
        have : x - (x - e) = e := by ring
        rw [this]; exact he
    rw [himg]
    exact Finset.card_image_of_injective _ (fun a b h => by simpa using h)
  have hm : E.card ≤ (Finset.univ : Finset (ZMod N)).card := Finset.card_le_univ E
  obtain ⟨s, hs⟩ := OMA142Hit.hit_iter (Finset.univ : Finset (ZMod N))
    (fun x : ZMod N => (Finset.univ : Finset (ZMod N)).filter (fun t => x - t ∈ E)) E.card
    Finset.univ_nonempty hm (Finset.univ : Finset (ZMod N))
    (fun x _ => ⟨Finset.subset_univ _, (hrowcard x).ge⟩) q
  rw [hcardL] at hs
  have hδ : 0 ≤ 1 - (E.card : ℝ) / N := by
    rw [sub_nonneg, div_le_one hNR]
    have := hm
    rw [hcardL] at this
    exact_mod_cast this
  have hexp : 1 - (E.card : ℝ) / N ≤ Real.exp (-((E.card : ℝ) / N)) := by
    have := Real.add_one_le_exp (-((E.card : ℝ) / N))
    linarith
  have hpow : (1 - (E.card : ℝ) / N) ^ q ≤ Real.exp (-((q : ℝ) * ((E.card : ℝ) / N))) := by
    calc (1 - (E.card : ℝ) / N) ^ q ≤ Real.exp (-((E.card : ℝ) / N)) ^ q :=
          pow_le_pow_left₀ hδ hexp q
      _ = Real.exp (-((q : ℝ) * ((E.card : ℝ) / N))) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  have hlog : Real.log (N : ℝ) < (q : ℝ) * ((E.card : ℝ) / N) := by
    rw [← mul_div_assoc, lt_div_iff₀ hNR]
    linarith
  have hsmall : (((Finset.univ : Finset (ZMod N)).filter
      (fun x => ∀ i < q, s i ∉ (Finset.univ : Finset (ZMod N)).filter (fun t => x - t ∈ E))).card : ℝ) < 1 := by
    calc (((Finset.univ : Finset (ZMod N)).filter
          (fun x => ∀ i < q, s i ∉ (Finset.univ : Finset (ZMod N)).filter (fun t => x - t ∈ E))).card : ℝ)
        ≤ (N : ℝ) * (1 - (E.card : ℝ) / N) ^ q := hs
      _ ≤ (N : ℝ) * Real.exp (-((q : ℝ) * ((E.card : ℝ) / N))) :=
          mul_le_mul_of_nonneg_left hpow hNR.le
      _ = Real.exp (Real.log (N : ℝ) - (q : ℝ) * ((E.card : ℝ) / N)) := by
          rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hNR]
      _ < 1 := by
          rw [← Real.exp_zero]
          exact Real.exp_lt_exp.2 (by linarith)
  have hempty : (Finset.univ : Finset (ZMod N)).filter
      (fun x => ∀ i < q, s i ∉ (Finset.univ : Finset (ZMod N)).filter (fun t => x - t ∈ E)) = ∅ := by
    rw [← Finset.card_eq_zero]
    have : ((Finset.univ : Finset (ZMod N)).filter
      (fun x => ∀ i < q, s i ∉ (Finset.univ : Finset (ZMod N)).filter (fun t => x - t ∈ E))).card < 1 := by
      exact_mod_cast hsmall
    omega
  refine ⟨fun t => s t.val, fun x => ?_⟩
  by_contra hcon
  push_neg at hcon
  have hmem : x ∈ (Finset.univ : Finset (ZMod N)).filter
      (fun x => ∀ i < q, s i ∉ (Finset.univ : Finset (ZMod N)).filter (fun t => x - t ∈ E)) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ x, fun i hi hin => hcon ⟨i, hi⟩ (Finset.mem_filter.1 hin).2⟩
  rw [hempty] at hmem
  exact absurd hmem (Finset.notMem_empty x)
