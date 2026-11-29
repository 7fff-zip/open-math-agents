import OMAStatements.S_oeis_a361747
import Mathlib

namespace OMA.S_oeis_a361747

open scoped Classical

private def M (d : ℕ) : ℕ := (3 ^ d - 1) / 2

private lemma two_mul_M (d : ℕ) : 2 * M d + 1 = 3 ^ d := by
  have h1 : 1 ≤ 3 ^ d := Nat.one_le_pow d 3 (by decide)
  have hodd : 3 ^ d % 2 = 1 := by
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [pow_succ]
      omega
  dsimp [M]
  omega

private lemma M_zero : M 0 = 0 := by decide
private lemma M_one : M 1 = 1 := by decide
private lemma M_two : M 2 = 4 := by decide
private lemma M_three : M 3 = 13 := by decide

private lemma M_succ (d : ℕ) : M (d + 1) = 3 * M d + 1 := by
  have h1 := two_mul_M d
  have h2 := two_mul_M (d + 1)
  rw [pow_succ] at h2
  omega

private lemma M_strictMono : StrictMono M :=
  strictMono_nat_of_lt_succ fun d => by rw [M_succ]; omega

private lemma M_ge_13 {d : ℕ} (hd : 3 ≤ d) : 13 ≤ M d := by
  have := M_strictMono.monotone hd
  rwa [M_three] at this

private lemma bt_zero : bt 0 = [] := by rw [bt]

private lemma bt_succ_eq (n : ℕ) :
    bt (n + 1) =
      if (n + 1) % 3 = 2 then -1 :: bt ((n + 2) / 3)
      else ((n + 1) % 3 : ℕ) :: bt ((n + 1) / 3) := by
  conv_lhs => rw [bt]

private lemma bt_M (d : ℕ) : bt (M d) = List.replicate d (1 : ℤ) := by
  induction d with
  | zero => simp [M_zero, bt_zero]
  | succ d ih =>
    have hM : M (d + 1) = 3 * M d + 1 := M_succ d
    rw [hM, bt_succ_eq]
    have hmod : (3 * M d + 1) % 3 = 1 := by omega
    have hdiv : (3 * M d + 1) / 3 = M d := by omega
    simp [hmod, hdiv, ih, List.replicate_succ]

private lemma bt_M_add_one (d : ℕ) :
    bt (M d + 1) = List.replicate d (-1 : ℤ) ++ [1] := by
  induction d with
  | zero =>
    rw [M_zero, bt_succ_eq]
    simp [bt_zero]
  | succ d ih =>
    have hM : M (d + 1) + 1 = (3 * M d + 1) + 1 := by rw [M_succ]
    rw [hM, bt_succ_eq]
    have hmod : (3 * M d + 1 + 1) % 3 = 2 := by omega
    have hdiv : (3 * M d + 1 + 2) / 3 = M d + 1 := by omega
    simp [hmod, hdiv, ih, List.replicate_succ]

private lemma bt_M_succ_add_two (d : ℕ) :
    bt (M (d + 1) + 2) = (0 : ℤ) :: bt (M d + 1) := by
  have hM : M (d + 1) + 2 = (3 * M d + 2) + 1 := by rw [M_succ]
  rw [hM, bt_succ_eq]
  have hmod : (3 * M d + 2 + 1) % 3 = 0 := by omega
  have hdiv : (3 * M d + 2 + 1) / 3 = M d + 1 := by omega
  simp [hmod, hdiv]

private lemma bt_M_succ_add_three (d : ℕ) :
    bt (M (d + 1) + 3) = (1 : ℤ) :: bt (M d + 1) := by
  have hM : M (d + 1) + 3 = (3 * M d + 3) + 1 := by rw [M_succ]
  rw [hM, bt_succ_eq]
  have hmod : (3 * M d + 3 + 1) % 3 = 1 := by omega
  have hdiv : (3 * M d + 3 + 1) / 3 = M d + 1 := by omega
  simp [hmod, hdiv]

private lemma bt_top_trit (d : ℕ) :
    ∀ k : ℕ, M d < k → k ≤ M (d + 1) → (bt k).length = d + 1 ∧ (bt k)[d]? = some (1 : ℤ) := by
  induction d with
  | zero =>
    intro k h1 h2
    rw [M_zero] at h1
    rw [M_one] at h2
    have hk : k = 1 := by omega
    subst hk
    rw [bt_succ_eq]
    simp [bt_zero]
  | succ d ih =>
    intro k h1 h2
    have hM1 : M (d + 1) = 3 * M d + 1 := M_succ d
    have hM2 : M (d + 1 + 1) = 3 * M (d + 1) + 1 := M_succ (d + 1)
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [bt_succ_eq]
    split_ifs with hmod
    · have hlt : M d < (m + 2) / 3 := by omega
      have hle : (m + 2) / 3 ≤ M (d + 1) := by omega
      obtain ⟨hlen, hget⟩ := ih ((m + 2) / 3) hlt hle
      exact ⟨by simp [hlen], by simp [hget]⟩
    · have hlt : M d < (m + 1) / 3 := by omega
      have hle : (m + 1) / 3 ≤ M (d + 1) := by omega
      obtain ⟨hlen, hget⟩ := ih ((m + 1) / 3) hlt hle
      exact ⟨by simp [hlen], by simp [hget]⟩

private lemma getElem?_zip_eq {α β : Type*} :
    ∀ (l₁ : List α) (l₂ : List β) (i : ℕ),
      (l₁.zip l₂)[i]? = match l₁[i]?, l₂[i]? with
        | some a, some b => some (a, b)
        | _, _ => none
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | _ :: _, _ :: _, 0 => rfl
  | _ :: t₁, _ :: t₂, i + 1 => getElem?_zip_eq t₁ t₂ i

private lemma share_of_getElem?_eq {x y : ℕ} {i : ℕ} {v : ℤ}
    (hx : (bt x)[i]? = some v) (hy : (bt y)[i]? = some v) : Share x y := by
  refine ⟨(v, v), ?_, rfl⟩
  rw [List.mem_iff_getElem?]
  exact ⟨i, by rw [getElem?_zip_eq, hx, hy]⟩

private lemma share_of_same_block {d x y : ℕ}
    (hx1 : M d < x) (hx2 : x ≤ M (d + 1))
    (hy1 : M d < y) (hy2 : y ≤ M (d + 1)) : Share x y :=
  share_of_getElem?_eq (bt_top_trit d x hx1 hx2).2 (bt_top_trit d y hy1 hy2).2

private lemma not_share_M_add_one {d : ℕ} : ¬ Share (M d) (M d + 1) := by
  rintro ⟨⟨u, v⟩, hmem, huv⟩
  rw [bt_M, bt_M_add_one] at hmem
  rw [List.mem_iff_getElem?] at hmem
  obtain ⟨i, hi⟩ := hmem
  rw [getElem?_zip_eq] at hi
  by_cases hid : i < d
  · have h1 : (List.replicate d (1 : ℤ))[i]? = some 1 := by simp [hid]
    have h2 : (List.replicate d (-1 : ℤ) ++ [1])[i]? = some (-1) := by
      rw [List.getElem?_append_left (by simp [hid])]
      simp [hid]
    rw [h1, h2] at hi
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    omega
  · have h1 : (List.replicate d (1 : ℤ))[i]? = none := by simp [hid]
    rw [h1] at hi
    simp at hi

private lemma not_share_M_add_two {d : ℕ} (hd : 1 ≤ d) : ¬ Share (M d) (M d + 2) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  rintro ⟨⟨u, v⟩, hmem, huv⟩
  rw [bt_M, bt_M_succ_add_two, bt_M_add_one] at hmem
  rw [List.mem_iff_getElem?] at hmem
  obtain ⟨i, hi⟩ := hmem
  rw [getElem?_zip_eq] at hi
  cases i with
  | zero =>
    simp [List.replicate_succ] at hi
    omega
  | succ j =>
    by_cases hje : j < e
    · have h1 : (List.replicate (e + 1) (1 : ℤ))[j + 1]? = some 1 := by simp [hje]
      have h2 : ((0 : ℤ) :: (List.replicate e (-1 : ℤ) ++ [1]))[j + 1]? = some (-1) := by
        simp only [List.getElem?_cons_succ]
        rw [List.getElem?_append_left (by simp [hje])]
        simp [hje]
      rw [h1, h2] at hi
      simp only [Option.some.injEq, Prod.mk.injEq] at hi
      omega
    · have h1 : (List.replicate (e + 1) (1 : ℤ))[j + 1]? = none := by
        simp [List.getElem?_replicate]
        omega
      rw [h1] at hi
      simp at hi

private lemma share_M_add_three {d : ℕ} (hd : 1 ≤ d) : Share (M d) (M d + 3) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  refine share_of_getElem?_eq (i := 0) (v := 1) ?_ ?_
  · rw [bt_M, List.replicate_succ]; rfl
  · rw [bt_M_succ_add_three]; rfl

private lemma next_eq_of_isLeast {l : List ℕ} {m : ℕ}
    (hpos : 0 < m) (hnot : m ∉ l) (hsh : Share (l.headD 0) m)
    (hmin : ∀ c : ℕ, 0 < c → c ∉ l → Share (l.headD 0) c → m ≤ c) :
    next l = m := by
  unfold next
  exact IsLeast.csInf_eq ⟨⟨hpos, hnot, hsh⟩, fun c ⟨hc1, hc2, hc3⟩ => hmin c hc1 hc2 hc3⟩

private lemma bt_1 : bt 1 = [1] := by rw [bt_succ_eq]; simp [bt_zero]
private lemma bt_2 : bt 2 = [-1, 1] := by rw [bt_succ_eq]; simp [bt_1]
private lemma bt_3 : bt 3 = [0, 1] := by rw [bt_succ_eq]; simp [bt_1]
private lemma bt_4 : bt 4 = [1, 1] := by rw [bt_succ_eq]; simp [bt_1]
private lemma bt_5 : bt 5 = [-1, -1, 1] := by rw [bt_succ_eq]; simp [bt_2]
private lemma bt_6 : bt 6 = [0, -1, 1] := by rw [bt_succ_eq]; simp [bt_2]
private lemma bt_7 : bt 7 = [1, -1, 1] := by rw [bt_succ_eq]; simp [bt_2]

private lemma next_base_0 : next [1] = 4 := by
  apply next_eq_of_isLeast (by decide) (by decide)
  · simp only [List.headD_cons, Share, bt_1, bt_4]; exact ⟨(1, 1), by simp, rfl⟩
  · intro c hc1 hc2 hc3
    by_contra hlt
    push Not at hlt
    interval_cases c
    · simp at hc2
    · simp only [List.headD_cons, Share, bt_1, bt_2] at hc3; rcases hc3 with ⟨p, hp, heq⟩; simp at hp; subst hp; omega
    · simp only [List.headD_cons, Share, bt_1, bt_3] at hc3; rcases hc3 with ⟨p, hp, heq⟩; simp at hp; subst hp; omega

private lemma next_base_1 : next [4, 1] = 2 := by
  apply next_eq_of_isLeast (by decide) (by decide)
  · simp only [List.headD_cons, Share, bt_4, bt_2]; exact ⟨(1, 1), by simp, rfl⟩
  · intro c hc1 hc2 _
    by_contra hlt; push Not at hlt; interval_cases c; simp at hc2

private lemma next_base_2 : next [2, 4, 1] = 3 := by
  apply next_eq_of_isLeast (by decide) (by decide)
  · simp only [List.headD_cons, Share, bt_2, bt_3]; exact ⟨(1, 1), by simp, rfl⟩
  · intro c hc1 hc2 _
    by_contra hlt; push Not at hlt; interval_cases c <;> simp at hc2

private lemma next_base_3 : next [3, 2, 4, 1] = 6 := by
  apply next_eq_of_isLeast (by decide) (by decide)
  · simp only [List.headD_cons, Share, bt_3, bt_6]; exact ⟨(0, 0), by simp, rfl⟩
  · intro c hc1 hc2 hc3
    by_contra hlt; push Not at hlt; interval_cases c
    · simp at hc2
    · simp at hc2
    · simp at hc2
    · simp at hc2
    · simp only [List.headD_cons, Share, bt_3, bt_5] at hc3
      rcases hc3 with ⟨p, hp, heq⟩; simp at hp
      rcases hp with rfl | rfl <;> omega

private lemma next_base_4 : next [6, 3, 2, 4, 1] = 5 := by
  apply next_eq_of_isLeast (by decide) (by decide)
  · simp only [List.headD_cons, Share, bt_6, bt_5]; exact ⟨(-1, -1), by simp, rfl⟩
  · intro c hc1 hc2 _
    by_contra hlt; push Not at hlt; interval_cases c <;> simp at hc2

private lemma next_base_5 : next [5, 6, 3, 2, 4, 1] = 7 := by
  apply next_eq_of_isLeast (by decide) (by decide)
  · simp only [List.headD_cons, Share, bt_5, bt_7]; exact ⟨(-1, -1), by simp, rfl⟩
  · intro c hc1 hc2 _
    by_contra hlt; push Not at hlt; interval_cases c <;> simp at hc2

private lemma terms_0 : terms 0 = [1] := rfl
private lemma terms_1 : terms 1 = [4, 1] := by rw [terms, terms_0, next_base_0]
private lemma terms_2 : terms 2 = [2, 4, 1] := by rw [terms, terms_1, next_base_1]
private lemma terms_3 : terms 3 = [3, 2, 4, 1] := by rw [terms, terms_2, next_base_2]
private lemma terms_4 : terms 4 = [6, 3, 2, 4, 1] := by rw [terms, terms_3, next_base_3]
private lemma terms_5 : terms 5 = [5, 6, 3, 2, 4, 1] := by rw [terms, terms_4, next_base_4]
private lemma terms_6 : terms 6 = [7, 5, 6, 3, 2, 4, 1] := by rw [terms, terms_5, next_base_5]

private lemma a_base_1 : a 1 = 1 := by simp [a, terms_0]
private lemma a_base_2 : a 2 = 4 := by simp [a, terms_1]
private lemma a_base_3 : a 3 = 2 := by simp [a, terms_2]
private lemma a_base_4 : a 4 = 3 := by simp [a, terms_3]
private lemma a_base_5 : a 5 = 6 := by simp [a, terms_4]
private lemma a_base_6 : a 6 = 5 := by simp [a, terms_5]
private lemma a_base_7 : a 7 = 7 := by simp [a, terms_6]

/-- Generic fixed-point run extension inside a single balanced-ternary block `(M d, M (d + 1)]`. -/
private lemma run_extend {d m0 : ℕ}
    (hm0_lo : M d + 1 ≤ m0)
    (hhead : M d < (terms (m0 - 1)).headD 0 ∧ (terms (m0 - 1)).headD 0 ≤ M (d + 1))
    (hmem : ∀ c : ℕ, c ∈ terms (m0 - 1) ↔ 1 ≤ c ∧ c ≤ m0) :
    ∀ t : ℕ, m0 + t ≤ M (d + 1) →
      (∀ c : ℕ, c ∈ terms (m0 + t - 1) ↔ 1 ≤ c ∧ c ≤ m0 + t) ∧
      (M d < (terms (m0 + t - 1)).headD 0 ∧ (terms (m0 + t - 1)).headD 0 ≤ M (d + 1)) ∧
      (1 ≤ t → a (m0 + t) = m0 + t) := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨by simpa using hmem, by simpa using hhead, fun h => by omega⟩
  | succ t ih =>
    intro hle
    obtain ⟨ih_mem, ih_head, _⟩ := ih (by omega)
    have hm_sub : m0 + (t + 1) - 1 = (m0 + t - 1) + 1 := by omega
    have hnext : next (terms (m0 + t - 1)) = m0 + t + 1 := by
      apply next_eq_of_isLeast (by omega)
      · rw [ih_mem]; omega
      · exact share_of_same_block ih_head.1 ih_head.2 (by omega) (by omega)
      · intro c hc1 hc2 _
        rw [ih_mem] at hc2
        omega
    have hterms : terms (m0 + (t + 1) - 1) = (m0 + t + 1) :: terms (m0 + t - 1) := by
      rw [hm_sub, terms, hnext]
    refine ⟨?_, ?_, ?_⟩
    · intro c
      rw [hterms, List.mem_cons, ih_mem]
      omega
    · rw [hterms]
      simp only [List.headD_cons]
      omega
    · intro _
      unfold a
      rw [hterms]
      simp only [List.headD_cons]
      omega

private lemma base_run_7_13 :
    (∀ k : ℕ, 7 ≤ k → k ≤ 13 → a k = k) ∧
    ((terms (M 3 - 1)).headD 0 = M 3) ∧
    (∀ c : ℕ, c ∈ terms (M 3 - 1) ↔ 1 ≤ c ∧ c ≤ M 3) := by
  have hmem6 : ∀ c : ℕ, c ∈ terms (7 - 1) ↔ 1 ≤ c ∧ c ≤ 7 := by
    intro c
    change c ∈ terms 6 ↔ 1 ≤ c ∧ c ≤ 7
    rw [terms_6]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hhead6 : M 2 < (terms (7 - 1)).headD 0 ∧ (terms (7 - 1)).headD 0 ≤ M 3 := by
    change M 2 < (terms 6).headD 0 ∧ (terms 6).headD 0 ≤ M 3
    rw [terms_6, M_two, M_three]
    decide
  have hrun := run_extend (d := 2) (m0 := 7) (by rw [M_two]; decide) hhead6 hmem6
  refine ⟨?_, ?_, ?_⟩
  · intro k hk1 hk2
    by_cases hk7 : k = 7
    · subst hk7; exact a_base_7
    · have h := (hrun (k - 7) (by rw [M_three]; omega)).2.2 (by omega)
      have hk_eq : 7 + (k - 7) = k := by omega
      rwa [hk_eq] at h
  · have h := (hrun 6 (by rw [M_three])).2.2 (by decide)
    simpa [a, M_three] using h
  · have h := (hrun 6 (by rw [M_three])).1
    simpa [M_three] using h

private lemma block_step {d : ℕ} (hd : 3 ≤ d)
    (hhead : (terms (M d - 1)).headD 0 = M d)
    (hmem : ∀ c : ℕ, c ∈ terms (M d - 1) ↔ 1 ≤ c ∧ c ≤ M d) :
    a (M d + 1) = M d + 3 ∧
    a (M d + 2) = M d + 1 ∧
    a (M d + 3) = M d + 2 ∧
    (∀ k : ℕ, M d + 4 ≤ k → k ≤ M (d + 1) → a k = k) ∧
    (terms (M (d + 1) - 1)).headD 0 = M (d + 1) ∧
    (∀ c : ℕ, c ∈ terms (M (d + 1) - 1) ↔ 1 ≤ c ∧ c ≤ M (d + 1)) := by
  have hM13 : 13 ≤ M d := M_ge_13 hd
  have hMsucc : M (d + 1) = 3 * M d + 1 := M_succ d
  have hnext1 : next (terms (M d - 1)) = M d + 3 := by
    apply next_eq_of_isLeast (by omega)
    · rw [hmem]; omega
    · rw [hhead]; exact share_M_add_three (by omega)
    · intro c hc1 hc2 hc3
      rw [hmem] at hc2
      rw [hhead] at hc3
      have hne1 : c ≠ M d + 1 := by rintro rfl; exact not_share_M_add_one hc3
      have hne2 : c ≠ M d + 2 := by rintro rfl; exact not_share_M_add_two (by omega) hc3
      omega
  have ht1 : terms (M d) = (M d + 3) :: terms (M d - 1) := by
    have hsub : M d = (M d - 1) + 1 := by omega
    conv_lhs => rw [hsub, terms]
    rw [hnext1]
  have hnext2 : next (terms (M d)) = M d + 1 := by
    apply next_eq_of_isLeast (by omega)
    · rw [ht1, List.mem_cons, hmem]; omega
    · rw [ht1, List.headD_cons]
      exact share_of_same_block (d := d) (by omega) (by omega) (by omega) (by omega)
    · intro c hc1 hc2 _
      rw [ht1, List.mem_cons, hmem] at hc2
      omega
  have ht2 : terms (M d + 1) = (M d + 1) :: (M d + 3) :: terms (M d - 1) := by
    rw [terms, hnext2, ht1]
  have hnext3 : next (terms (M d + 1)) = M d + 2 := by
    apply next_eq_of_isLeast (by omega)
    · rw [ht2, List.mem_cons, List.mem_cons, hmem]; omega
    · rw [ht2, List.headD_cons]
      exact share_of_same_block (d := d) (by omega) (by omega) (by omega) (by omega)
    · intro c hc1 hc2 _
      rw [ht2, List.mem_cons, List.mem_cons, hmem] at hc2
      omega
  have ht3 : terms (M d + 2) = (M d + 2) :: (M d + 1) :: (M d + 3) :: terms (M d - 1) := by
    rw [terms, hnext3, ht2]
  have hmem3 : ∀ c : ℕ, c ∈ terms (M d + 3 - 1) ↔ 1 ≤ c ∧ c ≤ M d + 3 := by
    intro c
    have : M d + 3 - 1 = M d + 2 := by omega
    rw [this, ht3, List.mem_cons, List.mem_cons, List.mem_cons, hmem]
    omega
  have hhead3 : M d < (terms (M d + 3 - 1)).headD 0 ∧ (terms (M d + 3 - 1)).headD 0 ≤ M (d + 1) := by
    have : M d + 3 - 1 = M d + 2 := by omega
    rw [this, ht3, List.headD_cons]
    omega
  have hrun := run_extend (d := d) (m0 := M d + 3) (by omega) hhead3 hmem3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold a; simp [ht1]
  · unfold a; simp [ht2]
  · unfold a; simp [ht3]
  · intro k hk1 hk2
    have h := (hrun (k - (M d + 3)) (by omega)).2.2 (by omega)
    have hk_eq : M d + 3 + (k - (M d + 3)) = k := by omega
    rwa [hk_eq] at h
  · have h := (hrun (M (d + 1) - (M d + 3)) (by omega)).2.2 (by omega)
    have hEq : M d + 3 + (M (d + 1) - (M d + 3)) = M (d + 1) := by omega
    rw [hEq] at h
    exact h
  · have h := (hrun (M (d + 1) - (M d + 3)) (by omega)).1
    have hEq : M d + 3 + (M (d + 1) - (M d + 3)) = M (d + 1) := by omega
    rwa [hEq] at h

private lemma block_invariant (d : ℕ) (hd : 3 ≤ d) :
    (terms (M d - 1)).headD 0 = M d ∧
    (∀ c : ℕ, c ∈ terms (M d - 1) ↔ 1 ≤ c ∧ c ≤ M d) := by
  induction d, hd using Nat.le_induction with
  | base => exact ⟨base_run_7_13.2.1, base_run_7_13.2.2⟩
  | succ d hd ih =>
    have hs := block_step hd ih.1 ih.2
    exact ⟨hs.2.2.2.2.1, hs.2.2.2.2.2⟩

private lemma block_values {d : ℕ} (hd : 3 ≤ d) :
    a (M d + 1) = M d + 3 ∧
    a (M d + 2) = M d + 1 ∧
    a (M d + 3) = M d + 2 ∧
    (∀ k : ℕ, M d + 4 ≤ k → k ≤ M (d + 1) → a k = k) := by
  have hi := block_invariant d hd
  have hs := block_step hd hi.1 hi.2
  exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩

private def startAt : ℕ → ℕ
  | 0 => 7
  | j + 1 => M (j + 3) + 4

private lemma startAt_strictMono : StrictMono startAt := by
  apply strictMono_nat_of_lt_succ
  intro j
  cases j with
  | zero => simp [startAt, M_three]
  | succ j =>
    simp only [startAt]
    have := M_strictMono (show j + 3 < j + 1 + 3 by omega)
    omega

private lemma le_M_succ (n : ℕ) : n ≤ M (n + 1) := by
  induction n with
  | zero => rw [M_one]; omega
  | succ n ih => rw [M_succ]; omega

private lemma exists_block {n : ℕ} (hn : 13 < n) :
    ∃ d : ℕ, 3 ≤ d ∧ M d < n ∧ n ≤ M (d + 1) := by
  have h1 : ∃ d : ℕ, n ≤ M (d + 1) := ⟨n, le_M_succ n⟩
  have hle : n ≤ M (Nat.find h1 + 1) := Nat.find_spec h1
  have hlt : M (Nat.find h1) < n := by
    match hfind : Nat.find h1 with
    | 0 => rw [M_zero]; omega
    | e + 1 =>
      have hmin := Nat.find_min h1 (show e < Nat.find h1 by omega)
      omega
  have hd3 : 3 ≤ Nat.find h1 := by
    by_contra hlt3
    push Not at hlt3
    have hle2 : Nat.find h1 + 1 ≤ 3 := by omega
    have := M_strictMono.monotone hle2
    rw [M_three] at this
    omega
  exact ⟨Nat.find h1, hd3, hlt, hle⟩

private lemma isStart_iff (n : ℕ) : IsStart n ↔ ∃ j : ℕ, n = startAt j := by
  constructor
  · intro ⟨hn2, hfix, hnotfix⟩
    by_cases hn13 : n ≤ 13
    · by_cases hn7 : n = 7
      · exact ⟨0, hn7⟩
      · exfalso
        by_cases hlt7 : n < 7
        · interval_cases n
          · exact absurd hfix.2 (by rw [a_base_2]; decide)
          · exact absurd hfix.2 (by rw [a_base_3]; decide)
          · exact absurd hfix.2 (by rw [a_base_4]; decide)
          · exact absurd hfix.2 (by rw [a_base_5]; decide)
          · exact absurd hfix.2 (by rw [a_base_6]; decide)
        · exact hnotfix ⟨by omega, base_run_7_13.1 (n - 1) (by omega) (by omega)⟩
    · obtain ⟨d, hd3, hlt, hle⟩ := exists_block (n := n) (by omega)
      have hbv := block_values hd3
      by_cases h1 : n = M d + 1
      · subst h1; exact absurd hfix.2 (by rw [hbv.1]; omega)
      · by_cases h2 : n = M d + 2
        · subst h2; exact absurd hfix.2 (by rw [hbv.2.1]; omega)
        · by_cases h3 : n = M d + 3
          · subst h3; exact absurd hfix.2 (by rw [hbv.2.2.1]; omega)
          · by_cases h4 : n = M d + 4
            · exact ⟨d - 2, by
                have hd_eq : d - 2 = (d - 3) + 1 := by omega
                rw [hd_eq, startAt]
                have : d - 3 + 3 = d := by omega
                rw [this]; exact h4⟩
            · exact absurd ⟨by omega, hbv.2.2.2 (n - 1) (by omega) (by omega)⟩ hnotfix
  · rintro ⟨j, rfl⟩
    cases j with
    | zero =>
      refine ⟨by decide, ⟨by decide, a_base_7⟩, ?_⟩
      rintro ⟨_, h⟩
      simp only [startAt] at h
      rw [show (7 - 1 : ℕ) = 6 from rfl, a_base_6] at h
      omega
    | succ j =>
      have hd3 : 3 ≤ j + 3 := by omega
      have hbv := block_values hd3
      have hM13 : 13 ≤ M (j + 3) := M_ge_13 hd3
      have hMsucc : M (j + 3 + 1) = 3 * M (j + 3) + 1 := M_succ (j + 3)
      refine ⟨by simp [startAt], ⟨by simp [startAt], ?_⟩, ?_⟩
      · exact hbv.2.2.2 (M (j + 3) + 4) (by omega) (by omega)
      · rintro ⟨_, h⟩
        have hsub : startAt (j + 1) - 1 = M (j + 3) + 3 := by simp [startAt]
        rw [hsub, hbv.2.2.1] at h
        omega

private lemma startCount_startAt (j : ℕ) : startCount (startAt j) = j + 1 := by
  unfold startCount
  have hEq : (Finset.range (startAt j + 1)).filter IsStart =
      (Finset.range (j + 1)).image startAt := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, isStart_iff]
    constructor
    · rintro ⟨hx, ⟨i, rfl⟩⟩
      refine ⟨i, ?_, rfl⟩
      by_contra hge
      push Not at hge
      have hlt : startAt j < startAt i := startAt_strictMono (by omega)
      omega
    · rintro ⟨i, hi, rfl⟩
      refine ⟨?_, ⟨i, rfl⟩⟩
      have := startAt_strictMono.monotone (show i ≤ j by omega)
      omega
  rw [hEq, Finset.card_image_of_injective _ startAt_strictMono.injective, Finset.card_range]

end OMA.S_oeis_a361747

open OMA.S_oeis_a361747 in
theorem OMA.solution : type_of% @OMA.S_oeis_a361747.main := by
  intro n k hn hnk hklt
  rw [isStart_iff] at hn
  obtain ⟨j, rfl⟩ := hn
  rw [startCount_startAt] at hklt
  have hpow : j + 1 + 2 = j + 3 := by omega
  rw [hpow] at hklt
  have hM := two_mul_M (j + 3)
  have hk_le : k ≤ M (j + 3) := by omega
  cases j with
  | zero =>
    simp only [startAt] at hnk
    rw [M_three] at hk_le
    exact ⟨by omega, base_run_7_13.1 k (by omega) hk_le⟩
  | succ j =>
    simp only [startAt] at hnk
    have hd3 : 3 ≤ j + 3 := by omega
    have hbv := block_values hd3
    exact ⟨by omega, hbv.2.2.2 k (by omega) hk_le⟩
