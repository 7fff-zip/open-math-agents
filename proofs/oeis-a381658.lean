import OMAStatements.S_oeis_a381658

namespace OMA.S_oeis_a381658

-- The two triples in the initial block have the same common difference.
private def initial (n : ℕ) : ℕ := if n ≤ 4 then 1 else n

private theorem initial_good : Good initial := by
  have step (n k : ℕ) (hk : 0 < k)
      (h₁ : initial n = initial (n + k))
      (h₂ : initial (n + k) = initial (n + 2 * k)) (hn : 1 ≤ n) : k = 1 := by
    have h := h₁.trans h₂
    unfold initial at h
    by_cases ht : n + 2 * k ≤ 4
    · omega
    · rw [if_neg ht] at h
      split at h <;> omega
  refine ⟨fun n hn => ?_, ?_⟩
  · unfold initial
    split <;> omega
  · intro n m k l hn hm hk hl h₁ h₂ h₃ h₄ _
    rw [step n k hk h₁ h₂ hn, step m l hl h₃ h₄ hm]

private def Achievable (b : ℕ → ℕ) (n t : ℕ) : Prop :=
  ∃ c : ℕ → ℕ, Good c ∧ (∀ i, i < n → c i = b i) ∧ c n = t

private theorem achievable_self (b : {b : ℕ → ℕ // Good b}) (n : ℕ) :
    ∃ t, Achievable b.val n t :=
  ⟨b.val n, b.val, b.property, fun _ _ => rfl, rfl⟩

open scoped Classical in
private noncomputable def advance (b : {b : ℕ → ℕ // Good b}) (n : ℕ) :
    {b : ℕ → ℕ // Good b} :=
  let h := Nat.find_spec (achievable_self b n)
  ⟨Classical.choose h, (Classical.choose_spec h).1⟩

open scoped Classical in
private theorem advance_spec (b : {b : ℕ → ℕ // Good b}) (n : ℕ) :
    (∀ i, i < n → (advance b n).val i = b.val i) ∧
      ∀ t, Achievable b.val n t → (advance b n).val n ≤ t := by
  have h := Classical.choose_spec (Nat.find_spec (achievable_self b n))
  exact ⟨h.2.1, fun t ht => h.2.2.trans_le (Nat.find_min' (achievable_self b n) ht)⟩

-- Each stage minimizes one more coordinate among globally valid extensions.
private noncomputable def stages : ℕ → {b : ℕ → ℕ // Good b}
  | 0 => ⟨initial, initial_good⟩
  | n + 1 => advance (stages n) (n + 1)

private noncomputable def earliest (n : ℕ) : ℕ := (stages n).val n

private theorem stable (i n : ℕ) (h : i ≤ n) : (stages n).val i = earliest i := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := by omega
    rfl
  | succ n ih =>
    rcases eq_or_lt_of_le h with rfl | hi
    · rfl
    · exact ((advance_spec (stages n) (n + 1)).1 i hi).trans (ih (by omega))

-- Every potential violation would already occur in a sufficiently long prefix.
private theorem earliest_good : Good earliest := by
  refine ⟨fun n hn => (stages n).property.1 n hn, ?_⟩
  intro n m k l hn hm hk hl h₁ h₂ h₃ h₄ he
  let N := n + 2 * k + (m + 2 * l)
  have hs (i : ℕ) (hi : i ≤ N) := stable i N hi
  exact (stages N).property.2 n m k l hn hm hk hl
    (by rw [hs n (by dsimp [N]; omega), hs (n + k) (by dsimp [N]; omega)]; exact h₁)
    (by rw [hs (n + k) (by dsimp [N]; omega), hs (n + 2*k) (by dsimp [N]; omega)]; exact h₂)
    (by rw [hs m (by dsimp [N]; omega), hs (m + l) (by dsimp [N]; omega)]; exact h₃)
    (by rw [hs (m + l) (by dsimp [N]; omega), hs (m + 2*l) (by dsimp [N]; omega)]; exact h₄)
    (by rw [hs n (by dsimp [N]; omega), hs m (by dsimp [N]; omega)]; exact he)

private theorem earliest_lex : LexEarliest earliest := by
  refine ⟨earliest_good, ?_⟩
  intro b hb n hn hp
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  let c (i : ℕ) := if i = 0 then (stages j).val 0 else b i
  have hc (i : ℕ) (hi : 1 ≤ i) : c i = b i := if_neg (by omega)
  have hgood : Good c := by
    refine ⟨fun i hi => (hc i hi).symm ▸ hb.1 i hi, ?_⟩
    intro x y k l hx hy hk hl h₁ h₂ h₃ h₄ he
    rw [hc x hx, hc (x+k) (by omega)] at h₁
    rw [hc (x+k) (by omega), hc (x+2*k) (by omega)] at h₂
    rw [hc y hy, hc (y+l) (by omega)] at h₃
    rw [hc (y+l) (by omega), hc (y+2*l) (by omega)] at h₄
    rw [hc x hx, hc y hy] at he
    exact hb.2 x y k l hx hy hk hl h₁ h₂ h₃ h₄ he
  exact (advance_spec (stages j) (j + 1)).2 (b (j + 1))
    ⟨c, hgood, fun i hi => by
      by_cases h : i = 0
      · simp [c, h]
      · rw [hc i (by omega), hp i (by omega) hi, stable i j (by omega)],
      hc _ (by omega)⟩

private theorem earliest_first (n : ℕ) (hn : 1 ≤ n) (h4 : n ≤ 4) :
    earliest n = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h := earliest_lex.2 initial initial_good n hn (fun i hi hin => by
      have h := ih i hin hi (by omega)
      simpa [initial, show i ≤ 4 by omega] using h.symm)
    have hp := earliest_good.1 n hn
    simp [initial, h4] at h
    omega

private def greedyRule (n : ℕ) (prev : ∀ i, i < n → Prop) : Prop :=
  1 ≤ n ∧ (n ≤ 3 ∨ ¬ ∃ (x y : ℕ) (hx : x < n) (hy : y < n),
    prev x hx ∧ prev y hy ∧ x < y ∧ x + n = 2 * y)

private def greedySet : Set ℕ := Nat.lt_wfRel.wf.fix greedyRule

private theorem greedy_spec : IsA092482 greedySet := by
  intro n
  change Nat.lt_wfRel.wf.fix greedyRule n ↔ _
  rw [WellFounded.fix_eq]
  change greedyRule n (fun i _ => i ∈ greedySet) ↔ _
  unfold greedyRule
  constructor
  · rintro ⟨hn, hsmall | h⟩
    · exact ⟨hn, Or.inl hsmall⟩
    · exact ⟨hn, Or.inr (by
        rintro ⟨x, y, hx, hy, hxy, hyn, he⟩
        exact h ⟨x, y, hxy.trans hyn, hyn, hx, hy, hxy, he⟩)⟩
  · rintro ⟨hn, hsmall | h⟩
    · exact ⟨hn, Or.inl hsmall⟩
    · exact ⟨hn, Or.inr (by
        rintro ⟨x, y, _, hyn, hx, hy, hxy, he⟩
        exact h ⟨x, y, hx, hy, hxy, hyn, he⟩)⟩

end OMA.S_oeis_a381658

open OMA.S_oeis_a381658 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a381658.main) := by
  intro h
  have hm := (h earliest greedySet earliest_lex greedy_spec 4 (by decide)).mp
    (earliest_first 4 (by decide) (by decide))
  have h₂ : 2 ∈ greedySet := (greedy_spec 2).mpr ⟨by decide, Or.inl (by decide)⟩
  have h₃ : 3 ∈ greedySet := (greedy_spec 3).mpr ⟨by decide, Or.inl (by decide)⟩
  rcases ((greedy_spec 4).mp hm).2 with hsmall | hno
  · omega
  · exact hno ⟨2, 3, h₂, h₃, by decide, by decide, by decide⟩
