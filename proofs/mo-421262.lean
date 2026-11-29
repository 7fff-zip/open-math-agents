import OMAStatements.S_mo_421262

namespace OMA.P_mo_421262

lemma core (x e : ℝ) (he : 0 < e) (he6 : e ≤ 1 / 6) :
    ∃ k : ℕ, (k : ℝ) ≤ 1 / e + 1 ∧ 1 / 3 < Int.fract (x + k * e) ∧
      Int.fract (x + k * e) < 2 / 3 := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = ⌈x - 1 / 2⌉ := ⟨_, rfl⟩
  have hm1 : x - 1 / 2 ≤ m := hm ▸ Int.le_ceil _
  have hm2 : (m : ℝ) < x - 1 / 2 + 1 := hm ▸ Int.ceil_lt_add_one _
  have hd : 0 ≤ ((m + 1 / 2) - x) / e := div_nonneg (by linarith) he.le
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌈((m + 1 / 2) - x) / e⌉₊ := ⟨_, rfl⟩
  have hk1 : ((m + 1 / 2) - x) / e ≤ (k : ℝ) := hk ▸ Nat.le_ceil _
  have hk2 : (k : ℝ) < ((m + 1 / 2) - x) / e + 1 := hk ▸ Nat.ceil_lt_add_one hd
  have h1 : (m + 1 / 2) - x ≤ k * e := by rwa [div_le_iff₀ he] at hk1
  have h2 : (k : ℝ) * e < (m + 1 / 2) - x + e := by
    have := mul_lt_mul_of_pos_right hk2 he
    rwa [add_mul, div_mul_cancel₀ _ he.ne', one_mul] at this
  have hlt : ((m + 1 / 2) - x) / e < 1 / e :=
    (div_lt_div_iff_of_pos_right he).2 (by linarith)
  have hfl : ⌊x + k * e⌋ = m := by
    rw [Int.floor_eq_iff]
    constructor <;> linarith
  have hfr : Int.fract (x + k * e) = x + k * e - m := by
    unfold Int.fract
    rw [hfl]
  refine ⟨k, by linarith, ?_, ?_⟩ <;> rw [hfr] <;> linarith

lemma neg_mem (y : ℝ) (h1 : 1 / 3 < Int.fract y) (h2 : Int.fract y < 2 / 3) :
    1 / 3 < Int.fract (-y) ∧ Int.fract (-y) < 2 / 3 := by
  have hne : Int.fract y ≠ 0 := by intro h; rw [h] at h1; norm_num at h1
  rw [Int.fract_neg hne]
  constructor <;> linarith

lemma synd (β : ℝ) (hβ : Irrational β) : ∃ T : ℕ, ∀ n : ℕ, ∃ s ≤ T,
    1 / 3 < Int.fract (β * ((n + s : ℕ) : ℝ)) ∧ Int.fract (β * ((n + s : ℕ) : ℝ)) < 2 / 3 := by
  obtain ⟨j, q, hq0, hq6, hjq⟩ := Real.exists_int_int_abs_mul_sub_le β (n := 6) (by norm_num)
  lift q to ℕ using hq0.le
  have hqne : (q : ℤ) ≠ 0 := hq0.ne'
  set e0 : ℝ := (q : ℝ) * β - j with he0
  have he0ne : e0 ≠ 0 := by
    intro h
    have hirr : Irrational ((q : ℤ) * β) := hβ.intCast_mul hqne
    apply hirr.ne_int j
    push_cast
    linarith
  have hjq' : |e0| ≤ 1 / 7 := by
    have : |((q : ℤ) : ℝ) * β - j| ≤ 1 / ((6 : ℕ) + 1) := hjq
    rw [he0]
    push_cast at this
    norm_num at this
    exact this
  have hepos : 0 < |e0| := abs_pos.2 he0ne
  refine ⟨q * (⌈1 / |e0|⌉₊ + 1), fun n => ?_⟩
  have hbound : ∀ k : ℕ, (k : ℝ) ≤ 1 / |e0| + 1 → q * k ≤ q * (⌈1 / |e0|⌉₊ + 1) := by
    intro k hk
    apply Nat.mul_le_mul_left
    have : (k : ℝ) < (⌈1 / |e0|⌉₊ + 1 : ℕ) + 1 := by
      push_cast
      linarith [Nat.le_ceil (1 / |e0|)]
    exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast this)
  have hexp : ∀ k : ℕ, β * ((n + q * k : ℕ) : ℝ) = β * n + k * e0 + ((k * j : ℤ) : ℝ) := by
    intro k
    rw [he0]
    push_cast
    ring
  rcases lt_or_gt_of_ne he0ne with hneg | hpos
  · obtain ⟨k, hk, hk1, hk2⟩ := core (-(β * n)) |e0| hepos (by linarith)
    refine ⟨q * k, hbound k hk, ?_⟩
    rw [hexp, Int.fract_add_intCast]
    have hab : |e0| = -e0 := abs_of_neg hneg
    have := neg_mem _ hk1 hk2
    have heq : -(-(β * n) + k * |e0|) = β * n + k * e0 := by rw [hab]; ring
    rw [heq] at this
    exact this
  · obtain ⟨k, hk, hk1, hk2⟩ := core (β * n) |e0| hepos (by linarith)
    refine ⟨q * k, hbound k hk, ?_⟩
    rw [hexp, Int.fract_add_intCast]
    rw [abs_of_pos hpos] at hk1 hk2
    exact ⟨hk1, hk2⟩

lemma infinite_of_synd (S : Set ℕ) (T : ℕ) (h : ∀ n, ∃ s ≤ T, n + s ∈ S) : S.Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  obtain ⟨s, -, hs⟩ := h (B + 1)
  have := hB hs
  omega

end OMA.P_mo_421262

open OMA.P_mo_421262 in
theorem OMA.solution : type_of% @OMA.S_mo_421262.main := by
  intro H
  let S : Set ℕ := {n | 1 / 3 < Int.fract (√2 * (n : ℝ)) ∧ Int.fract (√2 * (n : ℝ)) < 2 / 3}
  obtain ⟨T, hT⟩ := synd √2 irrational_sqrt_two
  have hsyn : ∀ n, ∃ s ≤ T, n + s ∈ S := hT
  have hSinf : S.Infinite := infinite_of_synd S T hsyn
  have hdiff : ∀ j₁ ∈ S, ∀ j₂ ∈ S, j₂ ≤ j₁ → j₁ - j₂ ∉ S := by
    intro j₁ h₁ j₂ h₂ hle hmem
    obtain ⟨a1, a2⟩ := h₁
    obtain ⟨b1, b2⟩ := h₂
    obtain ⟨c1, c2⟩ := hmem
    have hx : √2 * ((j₁ - j₂ : ℕ) : ℝ) = √2 * j₁ - √2 * j₂ := by
      rw [Nat.cast_sub hle]; ring
    rw [hx] at c1 c2
    set d := Int.fract (√2 * (j₁ : ℝ)) - Int.fract (√2 * (j₂ : ℝ)) with hd
    have hz : √2 * (j₁ : ℝ) - √2 * j₂ - d =
        ((⌊√2 * (j₁ : ℝ)⌋ - ⌊√2 * (j₂ : ℝ)⌋ : ℤ) : ℝ) := by
      rw [hd]; push_cast
      linarith [Int.floor_add_fract (√2 * (j₁ : ℝ)), Int.floor_add_fract (√2 * (j₂ : ℝ))]
    rcases le_or_gt 0 d with h0 | h0
    · have : Int.fract (√2 * (j₁ : ℝ) - √2 * j₂) = d := by
        rw [Int.fract_eq_iff]
        exact ⟨h0, by linarith, _, hz⟩
      rw [this] at c1
      linarith
    · have : Int.fract (√2 * (j₁ : ℝ) - √2 * j₂) = d + 1 := by
        rw [Int.fract_eq_iff]
        refine ⟨by linarith, by linarith, ⌊√2 * (j₁ : ℝ)⌋ - ⌊√2 * (j₂ : ℝ)⌋ - 1, ?_⟩
        push_cast
        push_cast at hz
        linarith
      rw [this] at c2
      linarith
  obtain ⟨a, AI, AJ, hAI, hAJ, hJfin, hIfin, hdisj⟩ := H T S S hsyn hsyn hdiff
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha
    apply hSinf
    refine hIfin.subset ?_
    intro n hn
    refine ⟨hn, ?_⟩
    rintro ⟨k, b, hb, -⟩
    exact absurd (hAI hb) (by simp)
  · obtain ⟨n, hnS, hnJ⟩ := (hSinf.sdiff hJfin).nonempty
    have hnJ' : ∃ k, ∃ b ∈ AJ, n = a * k + b := by
      by_contra hc
      exact hnJ ⟨hnS, hc⟩
    obtain ⟨-, b, hb, -⟩ := hnJ'
    have h0 : (0 : ℕ) ∉ AI := by
      intro h0
      exact hdisj b hb b hb le_rfl 0 h0 0 0 (by simp)
    obtain ⟨T', hT'⟩ := synd (√2 * a) (irrational_sqrt_two.mul_natCast ha.ne')
    let M : Set ℕ := {m | a * m ∈ S}
    have hMsyn : ∀ m, ∃ s ≤ T', m + s ∈ M := by
      intro m
      obtain ⟨s, hs, h1, h2⟩ := hT' m
      refine ⟨s, hs, ?_, ?_⟩
      · have : √2 * ((a * (m + s) : ℕ) : ℝ) = √2 * a * ((m + s : ℕ) : ℝ) := by push_cast; ring
        rw [this]; exact h1
      · have : √2 * ((a * (m + s) : ℕ) : ℝ) = √2 * a * ((m + s : ℕ) : ℝ) := by push_cast; ring
        rw [this]; exact h2
    have hMinf : M.Infinite := infinite_of_synd M T' hMsyn
    apply hMinf
    have hpre : ((a * ·) ⁻¹' (S \ {n | ∃ k, ∃ b ∈ AI, n = a * k + b})).Finite :=
      hIfin.preimage (Set.injOn_of_injective (mul_right_injective₀ ha.ne'))
    refine hpre.subset ?_
    intro m hm
    refine ⟨hm, ?_⟩
    rintro ⟨k, c, hc, hck⟩
    have hca : c < a := hAI hc
    have hck : a * m = a * k + c := hck
    rcases Nat.lt_or_ge k m with hkm | hkm
    · have : a * (k + 1) ≤ a * m := Nat.mul_le_mul_left a hkm
      rw [Nat.mul_succ] at this
      omega
    · have : a * m ≤ a * k := Nat.mul_le_mul_left a hkm
      have hc0 : c = 0 := by
        generalize a * m = P at this hck
        generalize a * k = Q at this hck
        omega
      exact h0 (hc0 ▸ hc)
