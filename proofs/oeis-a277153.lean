import OMAStatements.S_oeis_a277153
import Mathlib
namespace OMA.P_oeis_a277153

def PN : Nat := 0x441401015041041101005044040101105004054104104404014110100404414010150410411010050440401011050040541041044040141101004048441001048041141001044040481001055041041101005044040101105004054104104404014110100404414010150410411010050440401011050040541041044040141202044040141101004044140101504104110100504404010110500405410410440401411010040441401015041041101005044040101105004054104104404014110100404444000115101004044140101504104110100504404010110500405410410440401411010040484410010480411410010440484410010480404414010150410411010050440401011050040541041044040141101004048140101504104110100504404010110500405410410440401411010040441401015041041041041201005044040101105004054104104404014110100504404010120504450040541041044040141101004044140101504104110100504404010110500405410410440401411010040441401015041041101005048081101005044040101105004094104104404014110100404444000211141001044045540441401015041041101005044040101105004054104104404014110100404414010150410411010050440401021110000444444004114110101504104110100504404010121104004120104504004110101104004144115401015041041101005044040101105004054104104404014110100404414010150410411010050440401011050040541041044040141101004044140101504104110100504404010110500405410410440401411010040441401015041041101005044040101105004054104104404014110100404414010150410411010050440401011110000

def UN : Nat := 0x411020044480011210040

def PT (i : ℕ) : ℕ := (PN >>> (2*i)) % 4

def U (r : ℕ) : ℕ := (UN >>> (2*r)) % 4

def T (i : ℕ) : ℕ :=
  if i < 2658 then PT i else if (i - 2658) % 44 = 43 then PT ((i - 2658) / 44) + 2
  else U ((i - 2658) % 44)

def W (i : ℕ) : ℕ :=
  if i < 2658 then PT i else if (i - 2658) % 44 = 43 then W ((i - 2658) / 44) + 2
  else U ((i - 2658) % 44)
termination_by i
decreasing_by omega

def findD (m : ℕ) : ℕ → ℕ → Option ℕ
  | _, 0 => none
  | top, cnt+1 => if T top != T (top + 7*m) then some top else findD m (top-1) cnt

def scan (m B : ℕ) : ℕ → ℕ → Bool
  | 0, prev => decide (B < prev)
  | f+1, prev => if B < prev then true else
      match findD m (prev+2*m-1) (2*m) with
      | none => false
      | some i => scan m B f (i+1)

def allM : ℕ → ℕ → Bool
  | 0, _ => true
  | f+1, m => scan m (min 2657 (2701 - 2*m)) 2660 0 && allM f (m+1)

theorem K1 : allM 1350 1 = true := by decide +kernel

def eqr (m n : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => (T (n-(k+1)) == T (n-(k+1)-7*m)) && eqr m n k

def witOK (m n c : ℕ) : Bool := decide (9*m ≤ n+1) && (T (n-7*m) == c) && eqr m n (2*m-1)

def findW (n c : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f+1, m => witOK m n c || findW n c f (m+1)

def allC (n : ℕ) : ℕ → Bool
  | 0 => true
  | c+1 => findW n c ((n+1)/9) 1 && allC n c

def allN : ℕ → Bool
  | 0 => true
  | n+1 => allC n (T n) && allN n

theorem K3 : allN 2720 = true := by decide +kernel

def V (r : ℕ) : Option ℕ := if r % 44 = 43 then none else some (U (r % 44))

def dm (a b : ℕ) : Bool :=
  match V a, V b with
  | none, none => false
  | none, some y => decide (y < 2)
  | some x, none => decide (x < 2)
  | some x, some y => x != y

def de (a b : ℕ) : Bool :=
  match V a, V b with
  | some x, some y => x == y
  | _, _ => false

def chk1 : Bool := (List.range 44).all fun d => d == 0 || (List.range 44).any fun r => dm r (r+d)

def chk2 : Bool := (List.range 22).all fun m => (List.range 44).all fun ρ =>
  m == 0 || (List.range (2*m)).any fun j => dm (ρ+j) (ρ+j+7*m)

def loc (r c : ℕ) : Bool :=
  (V (r+81) == some c && de (r+87) (r+80)) ||
  (V (r+74) == some c && de (r+87) (r+73) && de (r+86) (r+72) && de (r+85) (r+71))

def chk4 : Bool := (List.range 44).all fun r =>
  if r = 43 then loc r 0 && loc r 1 else (List.range (U r)).all fun c => loc r c

theorem K2a : chk1 = true := by decide +kernel
theorem K2b : chk2 = true := by decide +kernel
theorem K4 : chk4 = true := by decide +kernel


theorem W_lt {i : ℕ} (h : i < 2658) : W i = PT i := by
  rw [W]; simp [h]

theorem W_spec (q : ℕ) : W (2658 + 44*q + 43) = W q + 2 := by
  rw [W]
  have h1 : ¬ (2658 + 44*q + 43 < 2658) := by omega
  have h2 : (2658 + 44*q + 43 - 2658) % 44 = 43 := by omega
  have h3 : (2658 + 44*q + 43 - 2658) / 44 = q := by omega
  simp only [h1, h2, h3, if_true, if_false]

theorem W_ns {i : ℕ} (h : 2658 ≤ i) (h2 : (i - 2658) % 44 ≠ 43) : W i = U ((i - 2658) % 44) := by
  rw [W]
  have h1 : ¬ (i < 2658) := by omega
  simp only [h1, h2, if_false]

theorem T_spec (q : ℕ) : T (2658 + 44*q + 43) = PT q + 2 := by
  unfold T
  have h1 : ¬ (2658 + 44*q + 43 < 2658) := by omega
  have h2 : (2658 + 44*q + 43 - 2658) % 44 = 43 := by omega
  have h3 : (2658 + 44*q + 43 - 2658) / 44 = q := by omega
  simp only [h1, h2, h3, if_true, if_false]

theorem W_eq_T : ∀ i, i < 119610 → W i = T i := by
  intro i hi
  by_cases h : i < 2658
  · rw [W_lt h]; simp [T, h]
  · by_cases h2 : (i - 2658) % 44 = 43
    · obtain ⟨q, hq, e⟩ : ∃ q, q < 2658 ∧ i = 2658 + 44*q + 43 := ⟨(i-2658)/44, by omega, by omega⟩
      subst e
      rw [W_spec, W_lt hq, T_spec]
    · rw [W_ns (by omega) h2]; simp [T, h, h2]

theorem findD_some (m : ℕ) : ∀ cnt top i, findD m top cnt = some i →
    i ≤ top ∧ top < i + cnt ∧ T i ≠ T (i + 7*m) := by
  intro cnt
  induction cnt with
  | zero => intro top i h; simp [findD] at h
  | succ cnt ih =>
    intro top i h
    unfold findD at h
    split_ifs at h with hc
    · have : top = i := by simpa using h
      subst this
      refine ⟨le_refl _, by omega, by simpa using hc⟩
    · obtain ⟨a, b, c⟩ := ih _ _ h
      exact ⟨by omega, by omega, c⟩

theorem scan_sound (m B : ℕ) : ∀ f prev, scan m B f prev = true → ∀ s, prev ≤ s → s ≤ B →
    ∃ j, j < 2*m ∧ T (s+j) ≠ T (s+j+7*m) := by
  intro f
  induction f with
  | zero => intro prev h s h1 h2; simp [scan] at h; omega
  | succ f ih =>
    intro prev h s h1 h2
    unfold scan at h
    have hB : ¬ (B < prev) := by omega
    simp only [hB, if_false] at h
    cases hf : findD m (prev+2*m-1) (2*m) with
    | none => rw [hf] at h; simp at h
    | some i =>
      rw [hf] at h
      simp only at h
      obtain ⟨a, b, c⟩ := findD_some m _ _ _ hf
      by_cases hs : s ≤ i
      · refine ⟨i - s, by omega, ?_⟩
        have : s + (i - s) = i := by omega
        rw [this]; exact c
      · exact ih _ h s (by omega) h2

theorem allM_sound : ∀ f m0, allM f m0 = true → ∀ m, m0 ≤ m → m < m0 + f →
    ∀ s, s ≤ min 2657 (2701 - 2*m) → ∃ j, j < 2*m ∧ T (s+j) ≠ T (s+j+7*m) := by
  intro f
  induction f with
  | zero => intro m0 _ m h1 h2; omega
  | succ f ih =>
    intro m0 h m h1 h2 s hs
    unfold allM at h
    rw [Bool.and_eq_true] at h
    by_cases hm : m = m0
    · subst hm
      exact scan_sound _ _ _ _ h.1 s (Nat.zero_le _) hs
    · exact ih _ h.2 m (by omega) (by omega) s hs

/-- finite region of (A) for T -/
theorem finT (m s : ℕ) (hm : 0 < m) (h1 : s < 2658) (h2 : s + 2*m ≤ 2701) :
    ∃ j, j < 2*m ∧ T (s+j) ≠ T (s+j+7*m) := by
  have := allM_sound 1350 1 K1 m (by omega) (by omega) s
  apply this
  simp only [le_min_iff]; omega

theorem finW (m s : ℕ) (hm : 0 < m) (h1 : s < 2658) (h2 : s + 2*m ≤ 2701) :
    ∃ j, j < 2*m ∧ W (s+j) ≠ W (s+j+7*m) := by
  obtain ⟨j, hj, h⟩ := finT m s hm h1 h2
  refine ⟨j, hj, ?_⟩
  rw [W_eq_T _ (by omega), W_eq_T _ (by omega)]; exact h

def Wit (f : ℕ → ℕ) (n c m : ℕ) : Prop :=
  0 < m ∧ 9*m ≤ n+1 ∧ f (n - 7*m) = c ∧ ∀ j, 1 ≤ j → j < 2*m → f (n-j) = f (n-j-7*m)

theorem eqr_sound (m n : ℕ) : ∀ k, eqr m n k = true → ∀ j, 1 ≤ j → j ≤ k →
    T (n-j) = T (n-j-7*m) := by
  intro k
  induction k with
  | zero => intro _ j h1 h2; omega
  | succ k ih =>
    intro h j h1 h2
    unfold eqr at h
    rw [Bool.and_eq_true] at h
    by_cases hj : j = k+1
    · subst hj; simpa using h.1
    · exact ih h.2 j h1 (by omega)

theorem findW_sound (n c : ℕ) : ∀ f m, findW n c f m = true → 1 ≤ m → ∃ m', Wit T n c m' := by
  intro f
  induction f with
  | zero => intro m h; simp [findW] at h
  | succ f ih =>
    intro m h hm
    unfold findW at h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · unfold witOK at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨⟨a, b⟩, c'⟩ := h
      exact ⟨m, hm, a, b, fun j h1 h2 => eqr_sound m n _ c' j h1 (by omega)⟩
    · exact ih _ h (by omega)

theorem allC_sound (n : ℕ) : ∀ k, allC n k = true → ∀ c, c < k → ∃ m, Wit T n c m := by
  intro k
  induction k with
  | zero => intro _ c h; omega
  | succ k ih =>
    intro h c hc
    unfold allC at h
    rw [Bool.and_eq_true] at h
    by_cases hk : c = k
    · subst hk; exact findW_sound n c _ _ h.1 (le_refl _)
    · exact ih h.2 c (by omega)

theorem allN_sound : ∀ N, allN N = true → ∀ n, n < N → ∀ c, c < T n → ∃ m, Wit T n c m := by
  intro N
  induction N with
  | zero => intro _ n h; omega
  | succ N ih =>
    intro h n hn c hc
    unfold allN at h
    rw [Bool.and_eq_true] at h
    by_cases hk : n = N
    · subst hk; exact allC_sound n _ h.1 c hc
    · exact ih h.2 n (by omega) c hc

theorem finB (n c : ℕ) (hn : n < 2720) (hc : c < W n) : ∃ m, Wit W n c m := by
  rw [W_eq_T _ (by omega)] at hc
  obtain ⟨m, h0, h1, h2, h3⟩ := allN_sound 2720 K3 n hn c hc
  refine ⟨m, h0, h1, ?_, ?_⟩
  · rw [W_eq_T _ (by omega)]; exact h2
  · intro j hj1 hj2
    rw [W_eq_T _ (by omega), W_eq_T _ (by omega)]; exact h3 j hj1 hj2

theorem W_of_V_some {i ρ x : ℕ} (hi : 2658 ≤ i) (hρ : ρ % 44 = (i - 2658) % 44)
    (h : V ρ = some x) : W i = x := by
  unfold V at h
  split_ifs at h with h1
  rw [W_ns hi (by omega), ← hρ]
  simpa using h

theorem W_of_V_none {i ρ : ℕ} (hi : 2658 ≤ i) (hρ : ρ % 44 = (i - 2658) % 44)
    (h : V ρ = none) : 2 ≤ W i := by
  unfold V at h
  split_ifs at h with h1
  have e : i = 2658 + 44*((i-2658)/44) + 43 := by omega
  rw [e, W_spec]; omega

theorem dm_sound {i1 i2 a b : ℕ} (h1 : 2658 ≤ i1) (h2 : 2658 ≤ i2)
    (ha : a % 44 = (i1 - 2658) % 44) (hb : b % 44 = (i2 - 2658) % 44)
    (h : dm a b = true) : W i1 ≠ W i2 := by
  unfold dm at h
  cases hA : V a with
  | none =>
    cases hB : V b with
    | none => rw [hA, hB] at h; simp at h
    | some y =>
      rw [hA, hB] at h
      have := W_of_V_none h1 ha hA
      have := W_of_V_some h2 hb hB
      simp at h; omega
  | some x =>
    cases hB : V b with
    | none =>
      rw [hA, hB] at h
      have := W_of_V_none h2 hb hB
      have := W_of_V_some h1 ha hA
      simp at h; omega
    | some y =>
      rw [hA, hB] at h
      have := W_of_V_some h2 hb hB
      have := W_of_V_some h1 ha hA
      simp at h; omega

theorem de_sound {i1 i2 a b : ℕ} (h1 : 2658 ≤ i1) (h2 : 2658 ≤ i2)
    (ha : a % 44 = (i1 - 2658) % 44) (hb : b % 44 = (i2 - 2658) % 44)
    (h : de a b = true) : W i1 = W i2 := by
  unfold de at h
  cases hA : V a with
  | none => rw [hA] at h; simp at h
  | some x =>
    cases hB : V b with
    | none => rw [hA, hB] at h; simp at h
    | some y =>
      rw [hA, hB] at h
      have := W_of_V_some h2 hb hB
      have := W_of_V_some h1 ha hA
      simp at h; omega

theorem chk1_spec (d : ℕ) (hd : d < 44) (hd0 : d ≠ 0) : ∃ r, r < 44 ∧ dm r (r+d) = true := by
  have h := K2a
  unfold chk1 at h
  rw [List.all_eq_true] at h
  have h' := h d (List.mem_range.mpr hd)
  simp only [Bool.or_eq_true, beq_iff_eq, hd0, false_or, List.any_eq_true, List.mem_range] at h'
  exact h'

theorem chk2_spec (m ρ : ℕ) (hm : m < 22) (hm0 : m ≠ 0) (hρ : ρ < 44) :
    ∃ j, j < 2*m ∧ dm (ρ+j) (ρ+j+7*m) = true := by
  have h := K2b
  unfold chk2 at h
  rw [List.all_eq_true] at h
  have h' := h m (List.mem_range.mpr hm)
  rw [List.all_eq_true] at h'
  have h'' := h' ρ (List.mem_range.mpr hρ)
  simp only [Bool.or_eq_true, beq_iff_eq, hm0, false_or, List.any_eq_true, List.mem_range] at h''
  exact h''

theorem chk4_spec (r : ℕ) (hr : r < 44) :
    (r = 43 → loc r 0 = true ∧ loc r 1 = true) ∧ (r ≠ 43 → ∀ c, c < U r → loc r c = true) := by
  have h := K4
  unfold chk4 at h
  rw [List.all_eq_true] at h
  have h' := h r (List.mem_range.mpr hr)
  constructor
  · intro e
    simp only [e, if_true, Bool.and_eq_true] at h'
    rw [e]; exact h'
  · intro e c hc
    simp only [e, if_false] at h'
    rw [List.all_eq_true] at h'
    exact h' c (List.mem_range.mpr hc)

theorem W2657 : W 2657 = 1 := by
  rw [W_eq_T _ (by norm_num)]; decide +kernel

/-- (A): W contains no 9/7-power. -/
theorem noPow : ∀ m, 0 < m → ∀ s, ∃ j, j < 2*m ∧ W (s+j) ≠ W (s+j+7*m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm s
  by_cases h44 : m % 44 = 0
  · obtain ⟨m', rfl⟩ : ∃ m', m = 44*m' := ⟨m/44, by omega⟩
    have hm' : 0 < m' := by omega
    by_cases hs : 2658 ≤ s
    · obtain ⟨q0, hq1, hq2⟩ : ∃ q0, 2658 + 44*q0 ≤ s ∧ s ≤ 2658 + 44*q0 + 43 :=
        ⟨(s-2658)/44, by omega, by omega⟩
      obtain ⟨j', hj', hne⟩ := ih m' (by omega) hm' q0
      refine ⟨2658 + 44*(q0 + j') + 43 - s, by omega, ?_⟩
      have e1 : s + (2658 + 44*(q0 + j') + 43 - s) = 2658 + 44*(q0 + j') + 43 := by omega
      have e2 : 2658 + 44*(q0 + j') + 43 + 7*(44*m') = 2658 + 44*(q0 + j' + 7*m') + 43 := by ring
      rw [e1, e2, W_spec, W_spec]
      omega
    · by_cases hs2 : 2658 ≤ s + 2*(44*m')
      · refine ⟨2657 - s, by omega, ?_⟩
        have e1 : s + (2657 - s) = 2657 := by omega
        have e2 : 2657 + 7*(44*m') = 2658 + 44*(7*m'-1) + 43 := by omega
        rw [e1, e2, W_spec, W2657]
        omega
      · exact finW _ s hm (by omega) (by omega)
  · have hd : (7*m) % 44 ≠ 0 := by omega
    by_cases hs : 2658 ≤ s
    · by_cases hbig : 22 ≤ m
      · obtain ⟨r, hr, hdm⟩ := chk1_spec ((7*m)%44) (Nat.mod_lt _ (by norm_num)) hd
        refine ⟨(r + 44 - (s-2658)%44) % 44, by omega,
          dm_sound (by omega) (by omega) ?_ ?_ hdm⟩
        · omega
        · omega
      · obtain ⟨j, hj, hdm⟩ := chk2_spec m ((s-2658)%44) (by omega) (by omega)
          (Nat.mod_lt _ (by norm_num))
        refine ⟨j, hj, dm_sound (by omega) (by omega) ?_ ?_ hdm⟩
        · omega
        · omega
    · by_cases hs2 : 2658 + 44 ≤ s + 2*m
      · obtain ⟨r, hr, hdm⟩ := chk1_spec ((7*m)%44) (Nat.mod_lt _ (by norm_num)) hd
        refine ⟨2658 - s + r, by omega, dm_sound (by omega) (by omega) ?_ ?_ hdm⟩
        · omega
        · omega
      · exact finW m s hm (by omega) (by omega)

theorem loc_wit (n c : ℕ) (hn : 2720 ≤ n) (h : loc ((n-2658)%44) c = true) :
    ∃ m, Wit W n c m := by
  unfold loc at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨hv, hd⟩ | ⟨⟨⟨hv, hd1⟩, hd2⟩, hd3⟩
  · refine ⟨1, by norm_num, by omega, W_of_V_some (by omega) (by omega) hv, ?_⟩
    intro j hj1 hj2
    have : j = 1 := by omega
    subst this
    exact de_sound (by omega) (by omega) (by omega) (by omega) hd
  · refine ⟨2, by norm_num, by omega, W_of_V_some (by omega) (by omega) hv, ?_⟩
    intro j hj1 hj2
    have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl
    · exact de_sound (by omega) (by omega) (by omega) (by omega) hd1
    · exact de_sound (by omega) (by omega) (by omega) (by omega) hd2
    · exact de_sound (by omega) (by omega) (by omega) (by omega) hd3

set_option maxRecDepth 8000 in
/-- (B): every smaller letter at position n closes a 9/7-power ending at n. -/
theorem wit_all : ∀ n c, c < W n → ∃ m, Wit W n c m := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro c hc
  by_cases hn : n < 2720
  · exact finB n c hn hc
  by_cases hr : (n-2658)%44 = 43
  · obtain ⟨q, e⟩ : ∃ q, n = 2658+44*q+43 := ⟨(n-2658)/44, by omega⟩
    subst e
    rw [W_spec] at hc
    by_cases hc2 : c < 2
    · have h43 := (chk4_spec 43 (by norm_num)).1 rfl
      have e43 : (2658+44*q+43-2658)%44 = 43 := by omega
      have hl : loc ((2658+44*q+43-2658)%44) c = true := by
        rw [e43]
        have : c = 0 ∨ c = 1 := by omega
        rcases this with rfl | rfl
        · exact h43.1
        · exact h43.2
      exact loc_wit _ c (by omega) hl
    · obtain ⟨m', h0, h1, h2, h3⟩ := ih q (by omega) (c-2) (by omega)
      refine ⟨44*m', by omega, by omega, ?_, ?_⟩
      · have e : 2658+44*q+43 - 7*(44*m') = 2658 + 44*(q-7*m') + 43 := by omega
        rw [e, W_spec, h2]; omega
      · intro j hj1 hj2
        by_cases hj : j % 44 = 0
        · obtain ⟨j', rfl⟩ : ∃ j', j = 44*j' := ⟨j/44, by omega⟩
          have e1 : 2658+44*q+43 - 44*j' = 2658+44*(q-j')+43 := by omega
          have e2 : 2658+44*q+43 - 44*j' - 7*(44*m') = 2658+44*(q-j'-7*m')+43 := by omega
          rw [e2, e1, W_spec, W_spec, h3 j' (by omega) (by omega)]
        · have ha := W_ns (i := 2658+44*q+43 - j) (by omega) (by omega)
          have hb := W_ns (i := 2658+44*q+43 - j - 7*(44*m')) (by omega) (by omega)
          have e : (2658+44*q+43 - j - 7*(44*m') - 2658) % 44 = (2658+44*q+43 - j - 2658) % 44 := by
            omega
          rw [ha, hb, e]
  · have hc' : c < U ((n-2658)%44) := by rwa [W_ns (by omega) hr] at hc
    have hl := (chk4_spec ((n-2658)%44) (Nat.mod_lt _ (by norm_num))).2 hr c hc'
    exact loc_wit n c (by omega) hl

theorem W_rec (n : ℕ) : W (44*n + 2701) = W n + 2 := by
  have : 44*n + 2701 = 2658 + 44*n + 43 := by omega
  rw [this, W_spec]

/-- Adapter: a power-free sequence that is never above W at the first difference equals W. -/
theorem eq_W_of (a : ℕ → ℕ)
    (ha : ∀ m, 0 < m → ∀ s, ∃ j, j < 2*m ∧ a (s+j) ≠ a (s+j+7*m))
    (hle : ∀ n, (∀ i, i < n → a i = W i) → a n ≤ W n) : a = W := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have h1 := hle n ih
  by_contra hne
  have hlt : a n < W n := by omega
  obtain ⟨m, h0, h9, hc, hrun⟩ := wit_all n (a n) hlt
  obtain ⟨j0, hj0, hbad⟩ := ha m h0 (n + 1 - 9*m)
  apply hbad
  by_cases hj : j0 = 2*m - 1
  · have e1 : n + 1 - 9*m + j0 = n - 7*m := by omega
    have e2 : n + 1 - 9*m + j0 + 7*m = n := by omega
    rw [e2, e1, ih _ (by omega), hc]
  · have e1 : n + 1 - 9*m + j0 = n - (2*m - 1 - j0) - 7*m := by omega
    have e2 : n + 1 - 9*m + j0 + 7*m = n - (2*m - 1 - j0) := by omega
    rw [e2, e1, ih _ (by omega), ih _ (by omega)]
    exact (hrun _ (by omega) (by omega)).symm

open OMA.S_oeis_a277153 in
theorem getD_lt (n c i : ℕ) (h : i < n) : ((List.range n).map W ++ [c]).getD i 0 = W i := by
  rw [List.getD_append _ _ _ _ (by simpa using h)]
  simp [List.getD_eq_getElem, h]

theorem getD_n (n c : ℕ) : ((List.range n).map W ++ [c]).getD n 0 = c := by
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp

open OMA.S_oeis_a277153 in
theorem noHas (n : ℕ) : ¬ HasPow ((List.range n).map W ++ [W n]) := by
  rintro ⟨k, i, hk, hlen, h⟩
  simp only [List.length_append, List.length_map, List.length_range, List.length_singleton] at hlen
  obtain ⟨j, hj, hne⟩ := noPow k (by omega) i
  have h' := h j hj
  have e : ∀ t, t < n + 1 → ((List.range n).map W ++ [W n]).getD t 0 = W t := by
    intro t ht
    by_cases htn : t < n
    · exact getD_lt n _ t htn
    · have : t = n := by omega
      subst this; exact getD_n _ _
  rw [e _ (by omega), e _ (by omega)] at h'
  exact hne h'

open OMA.S_oeis_a277153 in
theorem has_of_lt (n c : ℕ) (hc : c < W n) : HasPow ((List.range n).map W ++ [c]) := by
  obtain ⟨m, h0, h9, hw, hrun⟩ := wit_all n c hc
  refine ⟨m, n + 1 - 9*m, h0, by simp; omega, ?_⟩
  intro j hj
  rw [getD_lt n c _ (by omega)]
  by_cases hjl : j = 2*m - 1
  · have e2 : n + 1 - 9*m + j + 7*m = n := by omega
    have e1 : n + 1 - 9*m + j = n - 7*m := by omega
    rw [e2, getD_n, e1, hw]
  · rw [getD_lt n c _ (by omega)]
    have e2 : n + 1 - 9*m + j + 7*m = n - (2*m - 1 - j) := by omega
    have e1 : n + 1 - 9*m + j = n - (2*m - 1 - j) - 7*m := by omega
    rw [e2, e1]
    exact (hrun _ (by omega) (by omega)).symm

open OMA.S_oeis_a277153 in
theorem next_eq (n : ℕ) : next ((List.range n).map W) = W n := by
  unfold next
  apply le_antisymm
  · exact Nat.sInf_le (noHas n)
  · apply le_csInf ⟨W n, noHas n⟩
    intro c hc
    by_contra hlt
    exact hc (has_of_lt n c (by omega))

open OMA.S_oeis_a277153 in
theorem terms_eq : ∀ n, terms n = (List.range n).map W := by
  intro n
  induction n with
  | zero => simp [terms]
  | succ n ih =>
    rw [terms, ih, next_eq, List.range_succ, List.map_append]
    simp

open OMA.S_oeis_a277153 in
theorem a_eq (n : ℕ) : a n = W n := by
  unfold a
  rw [terms_eq, List.range_succ, List.map_append]
  simp

end OMA.P_oeis_a277153

theorem OMA.solution : type_of% @OMA.S_oeis_a277153.main := by
  intro n
  rw [OMA.P_oeis_a277153.a_eq, OMA.P_oeis_a277153.a_eq, OMA.P_oeis_a277153.W_rec]
