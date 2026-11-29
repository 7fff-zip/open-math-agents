import OMAStatements.S_oeis_a187679
import Mathlib

theorem OMA.seg_coord {P Q : ℝ × ℝ} {x y : ℝ} (hz : (x, y) ∈ segment ℝ P Q) :
    ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧ x = P.1 + b * (Q.1 - P.1) ∧ y = P.2 + b * (Q.2 - P.2) := by
  obtain ⟨a, b, ha, hb, hab, h⟩ := hz
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hx hy
  have haa : a = 1 - b := by linarith
  subst haa
  refine ⟨b, hb, by linarith, ?_, ?_⟩
  · rw [← hx]; ring
  · rw [← hy]; ring

theorem OMA.mem_seg {P Q : ℝ × ℝ} {x y : ℝ} (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hx : x = P.1 + b * (Q.1 - P.1)) (hy : y = P.2 + b * (Q.2 - P.2)) :
    (x, y) ∈ segment ℝ P Q := by
  refine ⟨1 - b, b, by linarith, hb0, by ring, ?_⟩
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; rw [hx]; ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; rw [hy]; ring

theorem OMA.hor_y {P Q : ℝ × ℝ} {x y : ℝ} (hz : (x, y) ∈ segment ℝ P Q) (h : P.2 = Q.2) :
    y = P.2 := by
  obtain ⟨b, -, -, -, hy⟩ := OMA.seg_coord hz
  rw [hy, h]; ring

theorem OMA.ver_x {P Q : ℝ × ℝ} {x y : ℝ} (hz : (x, y) ∈ segment ℝ P Q) (h : P.1 = Q.1) :
    x = P.1 := by
  obtain ⟨b, -, -, hx, -⟩ := OMA.seg_coord hz
  rw [hx, h]; ring

theorem OMA.obl_inj_x {P Q : ℝ × ℝ} {x y yy : ℝ} (hz : (x, y) ∈ segment ℝ P Q)
    (hzz : (x, yy) ∈ segment ℝ P Q) (hx : ¬ P.1 = Q.1) : y = yy := by
  obtain ⟨b, -, -, e, f⟩ := OMA.seg_coord hz
  obtain ⟨bb, -, -, ee, ff⟩ := OMA.seg_coord hzz
  have hd : Q.1 - P.1 ≠ 0 := sub_ne_zero.mpr (fun h => hx h.symm)
  have hb : b = bb := mul_right_cancel₀ hd (by linarith)
  rw [f, ff, hb]

theorem OMA.obl_inj_y {P Q : ℝ × ℝ} {x xx y : ℝ} (hz : (x, y) ∈ segment ℝ P Q)
    (hzz : (xx, y) ∈ segment ℝ P Q) (hy : ¬ P.2 = Q.2) : x = xx := by
  obtain ⟨b, -, -, e, f⟩ := OMA.seg_coord hz
  obtain ⟨bb, -, -, ee, ff⟩ := OMA.seg_coord hzz
  have hd : Q.2 - P.2 ≠ 0 := sub_ne_zero.mpr (fun h => hy h.symm)
  have hb : b = bb := mul_right_cancel₀ hd (by linarith)
  rw [e, ee, hb]

theorem OMA.mid1 (c d bl bm br lo hi : ℝ) (hd : d ≠ 0) (hlm : bl < bm) (hmr : bm < br)
    (l1 : lo ≤ c + bl * d) (l2 : c + bl * d ≤ hi) (r1 : lo ≤ c + br * d) (r2 : c + br * d ≤ hi)
    (m : c + bm * d = lo ∨ c + bm * d = hi) : False := by
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · have h1 := mul_lt_mul_of_neg_right hmr hneg
    have h2 := mul_lt_mul_of_neg_right hlm hneg
    rcases m with m | m <;> linarith
  · have h1 := mul_lt_mul_of_pos_right hlm hpos
    have h2 := mul_lt_mul_of_pos_right hmr hpos
    rcases m with m | m <;> linarith

theorem OMA.mid2 (c d cc dd lo hi loo hii bl bm br : ℝ) (hd : d ≠ 0) (hdd : dd ≠ 0)
    (hlm : bl < bm) (hmr : bm < br)
    (Bl : lo ≤ c + bl * d ∧ c + bl * d ≤ hi ∧ loo ≤ cc + bl * dd ∧ cc + bl * dd ≤ hii)
    (Br : lo ≤ c + br * d ∧ c + br * d ≤ hi ∧ loo ≤ cc + br * dd ∧ cc + br * dd ≤ hii)
    (Dm : c + bm * d = lo ∨ c + bm * d = hi ∨ cc + bm * dd = loo ∨ cc + bm * dd = hii) :
    False := by
  rcases Dm with m | m | m | m
  · exact OMA.mid1 c d bl bm br lo hi hd hlm hmr Bl.1 Bl.2.1 Br.1 Br.2.1 (Or.inl m)
  · exact OMA.mid1 c d bl bm br lo hi hd hlm hmr Bl.1 Bl.2.1 Br.1 Br.2.1 (Or.inr m)
  · exact OMA.mid1 cc dd bl bm br loo hii hdd hlm hmr Bl.2.2.1 Bl.2.2.2 Br.2.2.1 Br.2.2.2
      (Or.inl m)
  · exact OMA.mid1 cc dd bl bm br loo hii hdd hlm hmr Bl.2.2.1 Bl.2.2.2 Br.2.2.1 Br.2.2.2
      (Or.inr m)

theorem OMA.three_param (c d cc dd lo hi loo hii b1 b2 b3 : ℝ) (hd : d ≠ 0) (hdd : dd ≠ 0)
    (h12 : b1 ≠ b2) (h13 : b1 ≠ b3) (h23 : b2 ≠ b3)
    (B1 : lo ≤ c + b1 * d ∧ c + b1 * d ≤ hi ∧ loo ≤ cc + b1 * dd ∧ cc + b1 * dd ≤ hii)
    (B2 : lo ≤ c + b2 * d ∧ c + b2 * d ≤ hi ∧ loo ≤ cc + b2 * dd ∧ cc + b2 * dd ≤ hii)
    (B3 : lo ≤ c + b3 * d ∧ c + b3 * d ≤ hi ∧ loo ≤ cc + b3 * dd ∧ cc + b3 * dd ≤ hii)
    (D1 : c + b1 * d = lo ∨ c + b1 * d = hi ∨ cc + b1 * dd = loo ∨ cc + b1 * dd = hii)
    (D2 : c + b2 * d = lo ∨ c + b2 * d = hi ∨ cc + b2 * dd = loo ∨ cc + b2 * dd = hii)
    (D3 : c + b3 * d = lo ∨ c + b3 * d = hi ∨ cc + b3 * dd = loo ∨ cc + b3 * dd = hii) :
    False := by
  rcases lt_or_gt_of_ne h12 with a | a <;> rcases lt_or_gt_of_ne h13 with b | b <;>
    rcases lt_or_gt_of_ne h23 with e | e
  · exact OMA.mid2 c d cc dd lo hi loo hii b1 b2 b3 hd hdd a e B1 B3 D2
  · exact OMA.mid2 c d cc dd lo hi loo hii b1 b3 b2 hd hdd b e B1 B2 D3
  · linarith
  · exact OMA.mid2 c d cc dd lo hi loo hii b3 b1 b2 hd hdd b a B3 B2 D1
  · exact OMA.mid2 c d cc dd lo hi loo hii b2 b1 b3 hd hdd a b B2 B3 D1
  · linarith
  · exact OMA.mid2 c d cc dd lo hi loo hii b2 b3 b1 hd hdd e b B2 B1 D3
  · exact OMA.mid2 c d cc dd lo hi loo hii b3 b2 b1 hd hdd e a B3 B1 D2

theorem OMA.three_pts {P Q : ℝ × ℝ} (hx : ¬ P.1 = Q.1) (hy : ¬ P.2 = Q.2)
    (lo hi loo hii x1 y1 x2 y2 x3 y3 : ℝ)
    (h1 : (x1, y1) ∈ segment ℝ P Q) (h2 : (x2, y2) ∈ segment ℝ P Q)
    (h3 : (x3, y3) ∈ segment ℝ P Q)
    (n12 : ¬ (x1 = x2 ∧ y1 = y2)) (n13 : ¬ (x1 = x3 ∧ y1 = y3)) (n23 : ¬ (x2 = x3 ∧ y2 = y3))
    (B1 : lo ≤ x1 ∧ x1 ≤ hi ∧ loo ≤ y1 ∧ y1 ≤ hii)
    (B2 : lo ≤ x2 ∧ x2 ≤ hi ∧ loo ≤ y2 ∧ y2 ≤ hii)
    (B3 : lo ≤ x3 ∧ x3 ≤ hi ∧ loo ≤ y3 ∧ y3 ≤ hii)
    (D1 : x1 = lo ∨ x1 = hi ∨ y1 = loo ∨ y1 = hii)
    (D2 : x2 = lo ∨ x2 = hi ∨ y2 = loo ∨ y2 = hii)
    (D3 : x3 = lo ∨ x3 = hi ∨ y3 = loo ∨ y3 = hii) : False := by
  obtain ⟨b1, -, -, e1, f1⟩ := OMA.seg_coord h1
  obtain ⟨b2, -, -, e2, f2⟩ := OMA.seg_coord h2
  obtain ⟨b3, -, -, e3, f3⟩ := OMA.seg_coord h3
  have g12 : b1 ≠ b2 := by
    intro hb; apply n12; rw [e1, e2, f1, f2, hb]; exact ⟨rfl, rfl⟩
  have g13 : b1 ≠ b3 := by
    intro hb; apply n13; rw [e1, e3, f1, f3, hb]; exact ⟨rfl, rfl⟩
  have g23 : b2 ≠ b3 := by
    intro hb; apply n23; rw [e2, e3, f2, f3, hb]; exact ⟨rfl, rfl⟩
  subst e1 f1 e2 f2 e3 f3
  exact OMA.three_param P.1 (Q.1 - P.1) P.2 (Q.2 - P.2) lo hi loo hii b1 b2 b3
    (sub_ne_zero.mpr (fun h => hx h.symm)) (sub_ne_zero.mpr (fun h => hy h.symm))
    g12 g13 g23 B1 B2 B3 D1 D2 D3

theorem OMA.nonconsec (n k : ℕ) (w : Fin (k + 1) → ℝ) (f : Fin n → Fin k)
    (h1 : ∀ j, w (f j).castSucc = ((j : ℕ) : ℝ)) (h2 : ∀ j, w (f j).succ = ((j : ℕ) : ℝ)) :
    2 * n ≤ k + 1 := by
  have hcast : ∀ a b : Fin n, ((a : ℕ) : ℝ) = ((b : ℕ) : ℝ) → a = b :=
    fun a b h => Fin.ext (Nat.cast_injective h)
  have hinj : Function.Injective
      (Sum.elim (fun j : Fin n => (f j).castSucc) (fun j : Fin n => (f j).succ)) := by
    rintro (a | a) (b | b) h
    · simp only [Sum.elim_inl] at h
      have := congrArg w h
      rw [h1, h1] at this
      rw [hcast a b this]
    · simp only [Sum.elim_inl, Sum.elim_inr] at h
      have := congrArg w h
      rw [h1, h2] at this
      rw [hcast a b this] at h
      have hv := congrArg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_succ] at hv
      omega
    · simp only [Sum.elim_inl, Sum.elim_inr] at h
      have := congrArg w h
      rw [h2, h1] at this
      rw [hcast a b this] at h
      have hv := congrArg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_succ] at hv
      omega
    · simp only [Sum.elim_inr] at h
      have := congrArg w h
      rw [h2, h2] at this
      rw [hcast a b this]
  have := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_sum, Fintype.card_fin] at this
  omega

theorem OMA.upper_aux (m : ℕ) : ∃ q : ℕ → ℝ × ℝ,
    (q 0).1 = ((m + 3 : ℕ) : ℝ) ∧ (q 0).2 ≤ 0 ∧
    ∀ i j : ℕ, i < m + 3 → j < m + 3 → ∃ t : ℕ, t < 2 * m + 4 ∧
      (((i : ℕ) : ℝ), ((j : ℕ) : ℝ)) ∈ segment ℝ (q t) (q (t + 1)) := by
  induction m with
  | zero =>
    obtain ⟨q, h0, h1, h2, h3, h4⟩ : ∃ q : ℕ → ℝ × ℝ, q 0 = (3, -1) ∧ q 1 = (0, 2) ∧
        q 2 = (3, 2) ∧ q 3 = (0, -1) ∧ q 4 = (0, 2) :=
      ⟨fun t => match t with
        | 0 => (3, -1)
        | 1 => (0, 2)
        | 2 => (3, 2)
        | 3 => (0, -1)
        | _ => (0, 2), rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨q, by rw [h0]; norm_num, by rw [h0]; norm_num, ?_⟩
    intro i j hi hj
    have hi3 : i < 3 := hi
    have hj3 : j < 3 := hj
    interval_cases i <;> interval_cases j
    · exact ⟨3, by norm_num, OMA.mem_seg (1/3) (by norm_num) (by norm_num)
        (by norm_num [h0, h1, h2, h3, h4]) (by norm_num [h0, h1, h2, h3, h4])⟩
    · exact ⟨3, by norm_num, OMA.mem_seg (2/3) (by norm_num) (by norm_num)
        (by norm_num [h0, h1, h2, h3, h4]) (by norm_num [h0, h1, h2, h3, h4])⟩
    · exact ⟨3, by norm_num, OMA.mem_seg 1 (by norm_num) (by norm_num)
        (by norm_num [h0, h1, h2, h3, h4]) (by norm_num [h0, h1, h2, h3, h4])⟩
    · exact ⟨2, by norm_num, OMA.mem_seg (2/3) (by norm_num) (by norm_num)
        (by norm_num [h0, h1, h2, h3, h4]) (by norm_num [h0, h1, h2, h3, h4])⟩
    · exact ⟨0, by norm_num, OMA.mem_seg (2/3) (by norm_num) (by norm_num)
        (by norm_num [h0, h1, h2, h3, h4]) (by norm_num [h0, h1, h2, h3, h4])⟩
    · exact ⟨1, by norm_num, OMA.mem_seg (1/3) (by norm_num) (by norm_num)
        (by norm_num [h0, h1, h2, h3, h4]) (by norm_num [h0, h1, h2, h3, h4])⟩
    · exact ⟨0, by norm_num, OMA.mem_seg (1/3) (by norm_num) (by norm_num)
        (by norm_num [h0, h1, h2, h3, h4]) (by norm_num [h0, h1, h2, h3, h4])⟩
    · exact ⟨2, by norm_num, OMA.mem_seg (1/3) (by norm_num) (by norm_num)
        (by norm_num [h0, h1, h2, h3, h4]) (by norm_num [h0, h1, h2, h3, h4])⟩
    · exact ⟨1, by norm_num, OMA.mem_seg (2/3) (by norm_num) (by norm_num)
        (by norm_num [h0, h1, h2, h3, h4]) (by norm_num [h0, h1, h2, h3, h4])⟩
  | succ m ih =>
    obtain ⟨q, hq1, hq2, hq⟩ := ih
    obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ((m + 3 : ℕ) : ℝ) := ⟨_, rfl⟩
    rw [← hN] at hq1
    obtain ⟨qq, e0, e1, e2⟩ : ∃ qq : ℕ → ℝ × ℝ, qq 0 = (N + 1, 0) ∧ qq 1 = (0, 0) ∧
        ∀ t, qq (t + 2) = (N - (q t).1, N - (q t).2) :=
      ⟨fun t => match t with
        | 0 => (N + 1, 0)
        | 1 => (0, 0)
        | (t + 2) => (N - (q t).1, N - (q t).2), rfl, rfl, fun t => rfl⟩
    have hNpos : (3 : ℝ) ≤ N := by
      rw [hN]; push_cast; have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith
    have hN1 : N + 1 ≠ 0 := by linarith
    refine ⟨qq, ?_, ?_, ?_⟩
    · rw [e0, hN]; push_cast; ring
    · rw [e0]
    · intro i j hi hj
      have hiN : (i : ℝ) ≤ N := by
        rw [hN]; exact_mod_cast (by omega : i ≤ m + 3)
      have hjN : (j : ℝ) ≤ N := by
        rw [hN]; exact_mod_cast (by omega : j ≤ m + 3)
      have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      by_cases hjz : j = 0
      · subst hjz
        refine ⟨0, by omega, OMA.mem_seg (1 - (i : ℝ) / (N + 1)) ?_ ?_ ?_ ?_⟩
        · rw [sub_nonneg, div_le_one (by linarith)]; linarith
        · have : 0 ≤ (i : ℝ) / (N + 1) := div_nonneg hi0 (by linarith)
          linarith
        · rw [show (0 : ℕ) + 1 = 1 from rfl, e0, e1]
          field_simp
          ring
        · rw [show (0 : ℕ) + 1 = 1 from rfl, e0, e1]
          simp
      by_cases hiz : i = 0
      · subst hiz
        have e22 : qq 2 = (N - (q 0).1, N - (q 0).2) := e2 0
        have hden : 0 < N - (q 0).2 := by linarith
        refine ⟨1, by omega, OMA.mem_seg ((j : ℝ) / (N - (q 0).2)) ?_ ?_ ?_ ?_⟩
        · exact div_nonneg hj0 hden.le
        · rw [div_le_one hden]; linarith
        · rw [show (1 : ℕ) + 1 = 2 from rfl, e1, e22, hq1]
          simp
        · rw [show (1 : ℕ) + 1 = 2 from rfl, e1, e22]
          field_simp
          ring
      · obtain ⟨t, ht, hmem⟩ := hq (m + 3 - i) (m + 3 - j) (by omega) (by omega)
        obtain ⟨b, hb0, hb1, hx, hy⟩ := OMA.seg_coord hmem
        have hci : ((m + 3 - i : ℕ) : ℝ) = N - (i : ℝ) := by
          rw [hN]; exact Nat.cast_sub (by omega)
        have hcj : ((m + 3 - j : ℕ) : ℝ) = N - (j : ℝ) := by
          rw [hN]; exact Nat.cast_sub (by omega)
        rw [hci] at hx
        rw [hcj] at hy
        refine ⟨t + 2, by omega, ?_⟩
        rw [show t + 2 + 1 = (t + 1) + 2 from rfl, e2 t, e2 (t + 1)]
        refine OMA.mem_seg b hb0 hb1 ?_ ?_
        · show (i : ℝ) = (N - (q t).1) + b * ((N - (q (t + 1)).1) - (N - (q t).1))
          linarith
        · show (j : ℝ) = (N - (q t).2) + b * ((N - (q (t + 1)).2) - (N - (q t).2))
          linarith

theorem OMA.upper (n : ℕ) (hn : 3 ≤ n) : OMA.S_oeis_a187679.Coverable n (2 * n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  obtain ⟨q, -, -, hq⟩ := OMA.upper_aux m
  refine ⟨fun t => q t.val, fun i j => ?_⟩
  obtain ⟨t, ht, hmem⟩ := hq i j i.isLt j.isLt
  exact ⟨⟨t, by omega⟩, hmem⟩

theorem OMA.lower (n k : ℕ) (hn : 3 ≤ n) (h : OMA.S_oeis_a187679.Coverable n k) :
    2 * n - 2 ≤ k := by
  classical
  obtain ⟨p, hp⟩ := h
  choose g hg using hp
  obtain ⟨H, hH⟩ : ∃ H : Finset (Fin k),
      H = Finset.univ.filter (fun t : Fin k => (p t.castSucc).2 = (p t.succ).2) := ⟨_, rfl⟩
  obtain ⟨NH, hNH⟩ : ∃ NH : Finset (Fin k),
      NH = Finset.univ.filter (fun t : Fin k => ¬ (p t.castSucc).2 = (p t.succ).2) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : Finset (Fin k),
      V = NH.filter (fun t : Fin k => (p t.castSucc).1 = (p t.succ).1) := ⟨_, rfl⟩
  obtain ⟨O, hO⟩ : ∃ O : Finset (Fin k),
      O = NH.filter (fun t : Fin k => ¬ (p t.castSucc).1 = (p t.succ).1) := ⟨_, rfl⟩
  have c1 : H.card + NH.card = k := by
    rw [hH, hNH, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have c2 : V.card + O.card = NH.card := by
    rw [hV, hO, Finset.card_filter_add_card_filter_not]
  have memH : ∀ t, t ∈ H ↔ (p t.castSucc).2 = (p t.succ).2 := by
    intro t; rw [hH]; simp
  have memV : ∀ t, t ∈ V ↔
      (¬ (p t.castSucc).2 = (p t.succ).2) ∧ (p t.castSucc).1 = (p t.succ).1 := by
    intro t; rw [hV, hNH]; simp
  have memO : ∀ t, t ∈ O ↔
      (¬ (p t.castSucc).2 = (p t.succ).2) ∧ ¬ (p t.castSucc).1 = (p t.succ).1 := by
    intro t; rw [hO, hNH]; simp
  obtain ⟨Rows, hRows⟩ : ∃ Rows : Finset (Fin n), Rows = Finset.univ.filter
      (fun j : Fin n => ∃ t ∈ H, (p t.castSucc).2 = ((j : ℕ) : ℝ)) := ⟨_, rfl⟩
  obtain ⟨Rc, hRc⟩ : ∃ Rc : Finset (Fin n), Rc = Finset.univ.filter
      (fun j : Fin n => ¬ ∃ t ∈ H, (p t.castSucc).2 = ((j : ℕ) : ℝ)) := ⟨_, rfl⟩
  obtain ⟨Cols, hCols⟩ : ∃ Cols : Finset (Fin n), Cols = Finset.univ.filter
      (fun i : Fin n => ∃ t ∈ V, (p t.castSucc).1 = ((i : ℕ) : ℝ)) := ⟨_, rfl⟩
  obtain ⟨Cc, hCc⟩ : ∃ Cc : Finset (Fin n), Cc = Finset.univ.filter
      (fun i : Fin n => ¬ ∃ t ∈ V, (p t.castSucc).1 = ((i : ℕ) : ℝ)) := ⟨_, rfl⟩
  have c3 : Rows.card + Rc.card = n := by
    rw [hRows, hRc, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have c4 : Cols.card + Cc.card = n := by
    rw [hCols, hCc, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have memRc : ∀ j, j ∈ Rc ↔ ¬ ∃ t ∈ H, (p t.castSucc).2 = ((j : ℕ) : ℝ) := by
    intro j; rw [hRc]; simp
  have memCc : ∀ i, i ∈ Cc ↔ ¬ ∃ t ∈ V, (p t.castSucc).1 = ((i : ℕ) : ℝ) := by
    intro i; rw [hCc]; simp
  have c5 : Rows.card ≤ H.card := by
    calc Rows.card = (Rows.image (fun j : Fin n => ((j : ℕ) : ℝ))).card := by
          rw [Finset.card_image_of_injective]
          intro a b hab
          exact Fin.ext (Nat.cast_injective hab)
      _ ≤ (H.image (fun t : Fin k => (p t.castSucc).2)).card := by
          apply Finset.card_le_card
          intro x hx
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
          rw [hRows] at hj
          obtain ⟨t, ht, e⟩ := (Finset.mem_filter.mp hj).2
          exact Finset.mem_image.mpr ⟨t, ht, e⟩
      _ ≤ H.card := Finset.card_image_le
  have c6 : Cols.card ≤ V.card := by
    calc Cols.card = (Cols.image (fun j : Fin n => ((j : ℕ) : ℝ))).card := by
          rw [Finset.card_image_of_injective]
          intro a b hab
          exact Fin.ext (Nat.cast_injective hab)
      _ ≤ (V.image (fun t : Fin k => (p t.castSucc).1)).card := by
          apply Finset.card_le_card
          intro x hx
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
          rw [hCols] at hj
          obtain ⟨t, ht, e⟩ := (Finset.mem_filter.mp hj).2
          exact Finset.mem_image.mpr ⟨t, ht, e⟩
      _ ≤ V.card := Finset.card_image_le
  have key : ∀ i j, j ∈ Rc → i ∈ Cc → g i j ∈ O := by
    intro i j hj hi
    rw [memO]
    have hseg := hg i j
    have hnh : ¬ (p (g i j).castSucc).2 = (p (g i j).succ).2 := by
      intro hhor
      apply (memRc j).mp hj
      exact ⟨g i j, (memH _).mpr hhor, (OMA.hor_y hseg hhor).symm⟩
    refine ⟨hnh, fun hxe => ?_⟩
    apply (memCc i).mp hi
    exact ⟨g i j, (memV _).mpr ⟨hnh, hxe⟩, (OMA.ver_x hseg hxe).symm⟩
  by_cases hRe : Rc.card = 0
  · have hall : ∀ j : Fin n, ∃ t : Fin k,
        (p t.castSucc).2 = ((j : ℕ) : ℝ) ∧ (p t.succ).2 = ((j : ℕ) : ℝ) := by
      intro j
      have hj : j ∉ Rc := by rw [Finset.card_eq_zero.mp hRe]; simp
      rw [memRc] at hj
      obtain ⟨t, ht, e⟩ := not_not.mp hj
      exact ⟨t, e, by rw [← (memH t).mp ht]; exact e⟩
    choose f hf1 hf2 using hall
    have := OMA.nonconsec n k (fun s => (p s).2) f hf1 hf2
    omega
  by_cases hCe : Cc.card = 0
  · have hall : ∀ i : Fin n, ∃ t : Fin k,
        (p t.castSucc).1 = ((i : ℕ) : ℝ) ∧ (p t.succ).1 = ((i : ℕ) : ℝ) := by
      intro i
      have hi : i ∉ Cc := by rw [Finset.card_eq_zero.mp hCe]; simp
      rw [memCc] at hi
      obtain ⟨t, ht, e⟩ := not_not.mp hi
      exact ⟨t, e, by rw [← ((memV t).mp ht).2]; exact e⟩
    choose f hf1 hf2 using hall
    have := OMA.nonconsec n k (fun s => (p s).1) f hf1 hf2
    omega
  obtain ⟨i0, hi0⟩ : ∃ i0, i0 ∈ Cc := Finset.card_pos.mp (Nat.pos_of_ne_zero hCe)
  obtain ⟨j0, hj0⟩ : ∃ j0, j0 ∈ Rc := Finset.card_pos.mp (Nat.pos_of_ne_zero hRe)
  have b1 : Rc.card ≤ O.card := by
    apply Finset.card_le_card_of_injOn (fun j => g i0 j)
    · intro j hj
      exact key i0 j (by simpa using hj) hi0
    · intro j hj jj hjj e
      have ee : g i0 j = g i0 jj := e
      have h1 := hg i0 j
      have h2 := hg i0 jj
      rw [← ee] at h2
      have hOt := (memO _).mp (key i0 j (by simpa using hj) hi0)
      exact Fin.ext (Nat.cast_injective (OMA.obl_inj_x h1 h2 hOt.2))
  have b2 : Cc.card ≤ O.card := by
    apply Finset.card_le_card_of_injOn (fun i => g i j0)
    · intro i hi
      exact key i j0 hj0 (by simpa using hi)
    · intro i hi ii hii e
      have ee : g i j0 = g ii j0 := e
      have h1 := hg i j0
      have h2 := hg ii j0
      rw [← ee] at h2
      have hOt := (memO _).mp (key i j0 hj0 (by simpa using hi))
      exact Fin.ext (Nat.cast_injective (OMA.obl_inj_y h1 h2 hOt.1))
  by_cases hsmall : Cc.card ≤ 2 ∨ Rc.card ≤ 2
  · omega
  rw [not_or, not_le, not_le] at hsmall
  have hCne : Cc.Nonempty := ⟨i0, hi0⟩
  have hRne : Rc.Nonempty := ⟨j0, hj0⟩
  obtain ⟨xm, hxm⟩ : ∃ xm, xm = Cc.min' hCne := ⟨_, rfl⟩
  obtain ⟨xM, hxM⟩ : ∃ xM, xM = Cc.max' hCne := ⟨_, rfl⟩
  obtain ⟨ym, hym⟩ : ∃ ym, ym = Rc.min' hRne := ⟨_, rfl⟩
  obtain ⟨yM, hyM⟩ : ∃ yM, yM = Rc.max' hRne := ⟨_, rfl⟩
  have xm_mem : xm ∈ Cc := by rw [hxm]; exact Finset.min'_mem _ _
  have xM_mem : xM ∈ Cc := by rw [hxM]; exact Finset.max'_mem _ _
  have ym_mem : ym ∈ Rc := by rw [hym]; exact Finset.min'_mem _ _
  have yM_mem : yM ∈ Rc := by rw [hyM]; exact Finset.max'_mem _ _
  have xm_le : ∀ i ∈ Cc, xm ≤ i := by intro i hi; rw [hxm]; exact Finset.min'_le _ _ hi
  have le_xM : ∀ i ∈ Cc, i ≤ xM := by intro i hi; rw [hxM]; exact Finset.le_max' _ _ hi
  have ym_le : ∀ j ∈ Rc, ym ≤ j := by intro j hj; rw [hym]; exact Finset.min'_le _ _ hj
  have le_yM : ∀ j ∈ Rc, j ≤ yM := by intro j hj; rw [hyM]; exact Finset.le_max' _ _ hj
  have xne : xM ≠ xm := by
    rw [hxm, hxM]; exact (Finset.min'_lt_max'_of_card _ (by omega)).ne'
  have yne : yM ≠ ym := by
    rw [hym, hyM]; exact (Finset.min'_lt_max'_of_card _ (by omega)).ne'
  obtain ⟨B, hB⟩ : ∃ B : Finset (Fin n × Fin n), B = (Cc ×ˢ Rc).filter
      (fun z => z.1 = xm ∨ z.1 = xM ∨ z.2 = ym ∨ z.2 = yM) := ⟨_, rfl⟩
  obtain ⟨Bc, hBc⟩ : ∃ Bc : Finset (Fin n × Fin n), Bc = (Cc ×ˢ Rc).filter
      (fun z => ¬ (z.1 = xm ∨ z.1 = xM ∨ z.2 = ym ∨ z.2 = yM)) := ⟨_, rfl⟩
  have d1 : B.card + Bc.card = Cc.card * Rc.card := by
    rw [hB, hBc, Finset.card_filter_add_card_filter_not, Finset.card_product]
  have e1 : ((Cc.erase xm).erase xM).card = Cc.card - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨xne, xM_mem⟩),
      Finset.card_erase_of_mem xm_mem]
    omega
  have e2 : ((Rc.erase ym).erase yM).card = Rc.card - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨yne, yM_mem⟩),
      Finset.card_erase_of_mem ym_mem]
    omega
  have d2 : Bc.card ≤ (Cc.card - 2) * (Rc.card - 2) := by
    have hsub : Bc ⊆ ((Cc.erase xm).erase xM) ×ˢ ((Rc.erase ym).erase yM) := by
      intro z hz
      rw [hBc] at hz
      obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp hz
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hz1
      simp only [not_or] at hz2
      exact Finset.mem_product.mpr
        ⟨Finset.mem_erase.mpr ⟨hz2.2.1, Finset.mem_erase.mpr ⟨hz2.1, ha⟩⟩,
          Finset.mem_erase.mpr ⟨hz2.2.2.2, Finset.mem_erase.mpr ⟨hz2.2.2.1, hb⟩⟩⟩
    calc Bc.card ≤ (((Cc.erase xm).erase xM) ×ˢ ((Rc.erase ym).erase yM)).card :=
          Finset.card_le_card hsub
      _ = (Cc.card - 2) * (Rc.card - 2) := by rw [Finset.card_product, e1, e2]
  have d3 : 2 * Cc.card + 2 * Rc.card ≤ B.card + 4 := by
    obtain ⟨cc, hcc⟩ : ∃ cc : ℕ, Cc.card = cc + 2 := ⟨Cc.card - 2, by omega⟩
    obtain ⟨rr, hrr⟩ : ∃ rr : ℕ, Rc.card = rr + 2 := ⟨Rc.card - 2, by omega⟩
    rw [hcc, hrr] at d1 d2 ⊢
    simp only [Nat.add_sub_cancel] at d2
    have hmul : (cc + 2) * (rr + 2) = cc * rr + 2 * cc + 2 * rr + 4 := by ring
    omega
  have d4 : B.card ≤ 2 * O.card := by
    apply Finset.card_le_mul_card_image_of_maps_to (f := fun z : Fin n × Fin n => g z.1 z.2)
    · intro z hz
      rw [hB] at hz
      obtain ⟨hz1, -⟩ := Finset.mem_filter.mp hz
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hz1
      exact key z.1 z.2 hb ha
    · intro t ht
      by_contra hcon
      rw [not_le] at hcon
      obtain ⟨z1, m1, z2, m2, z3, m3, n12, n13, n23⟩ := Finset.two_lt_card.mp hcon
      have fact : ∀ z ∈ B.filter (fun z : Fin n × Fin n => g z.1 z.2 = t),
          (((z.1 : ℕ) : ℝ), ((z.2 : ℕ) : ℝ)) ∈ segment ℝ (p t.castSucc) (p t.succ) ∧
          (((xm : ℕ) : ℝ) ≤ ((z.1 : ℕ) : ℝ) ∧ ((z.1 : ℕ) : ℝ) ≤ ((xM : ℕ) : ℝ) ∧
            ((ym : ℕ) : ℝ) ≤ ((z.2 : ℕ) : ℝ) ∧ ((z.2 : ℕ) : ℝ) ≤ ((yM : ℕ) : ℝ)) ∧
          (((z.1 : ℕ) : ℝ) = ((xm : ℕ) : ℝ) ∨ ((z.1 : ℕ) : ℝ) = ((xM : ℕ) : ℝ) ∨
            ((z.2 : ℕ) : ℝ) = ((ym : ℕ) : ℝ) ∨ ((z.2 : ℕ) : ℝ) = ((yM : ℕ) : ℝ)) := by
        intro z hz
        obtain ⟨hzB, hzt⟩ := Finset.mem_filter.mp hz
        have hztt : g z.1 z.2 = t := hzt
        rw [hB] at hzB
        obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp hzB
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp hz1
        refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
        · have := hg z.1 z.2
          rw [hztt] at this
          exact this
        · exact Nat.cast_le.mpr (Fin.le_def.mp (xm_le _ ha))
        · exact Nat.cast_le.mpr (Fin.le_def.mp (le_xM _ ha))
        · exact Nat.cast_le.mpr (Fin.le_def.mp (ym_le _ hb))
        · exact Nat.cast_le.mpr (Fin.le_def.mp (le_yM _ hb))
        · rcases hz2 with h | h | h | h
          · left; rw [h]
          · right; left; rw [h]
          · right; right; left; rw [h]
          · right; right; right; rw [h]
      have dist : ∀ z zz : Fin n × Fin n, z ≠ zz →
          ¬ (((z.1 : ℕ) : ℝ) = ((zz.1 : ℕ) : ℝ) ∧ ((z.2 : ℕ) : ℝ) = ((zz.2 : ℕ) : ℝ)) := by
        intro z zz hne hh
        exact hne (Prod.ext (Fin.ext (Nat.cast_injective hh.1))
          (Fin.ext (Nat.cast_injective hh.2)))
      obtain ⟨s1, bx1, dd1⟩ := fact z1 m1
      obtain ⟨s2, bx2, dd2⟩ := fact z2 m2
      obtain ⟨s3, bx3, dd3⟩ := fact z3 m3
      have hOt := (memO t).mp ht
      exact OMA.three_pts hOt.2 hOt.1 _ _ _ _ _ _ _ _ _ _ s1 s2 s3
        (dist _ _ n12) (dist _ _ n13) (dist _ _ n23) bx1 bx2 bx3 dd1 dd2 dd3
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a187679.main := by
  intro n hn
  exact ⟨OMA.upper n hn, fun k hk => OMA.lower n k hn hk⟩
