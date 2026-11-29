import OMAStatements.S_oeis_a157616
import Mathlib

def OMA.Vs (a b : ℕ × ℕ) : Prop := (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1) ∧ a.2 = b.2

def OMA.Hs (a b : ℕ × ℕ) : Prop := (a.2 + 1 = b.2 ∨ b.2 + 1 = a.2) ∧ a.1 = b.1

def OMA.Good (n m : ℕ) : Prop :=
  ∃ p : ℕ → ℕ × ℕ, p 0 = (0, 0) ∧
    (∀ i, i < m → (p i).1 < n ∧ (p i).2 < n) ∧
    (∀ i j, i < m → j < m → (p i).1 = (p j).1 → (p i).2 = (p j).2 → i = j) ∧
    (∀ i, i + 1 < m →
      (i % 2 = 0 → OMA.Vs (p i) (p (i + 1))) ∧ (i % 2 = 1 → OMA.Hs (p i) (p (i + 1))))

theorem OMA.good_covers (n m : ℕ) (h : OMA.Good n m) :
    OMA.S_oeis_a157616.CoversFromCorner n m := by
  obtain ⟨p, h0, hb, hinj, hs⟩ := h
  refine ⟨p, h0, fun i hi => hb i hi,
    fun i hi j hj e => hinj i j hi hj (by rw [e]) (by rw [e]), fun i hi => ?_, fun i hi => ?_⟩
  · rcases Nat.mod_two_eq_zero_or_one i with h | h
    · exact Or.inl ((hs i hi).1 h)
    · exact Or.inr ((hs i hi).2 h)
  · rcases Nat.mod_two_eq_zero_or_one i with h | h
    · exact Or.inl ⟨(hs i (by omega)).1 h, (hs (i + 1) (by omega)).2 (by omega)⟩
    · exact Or.inr ⟨(hs i (by omega)).2 h, (hs (i + 1) (by omega)).1 (by omega)⟩

theorem OMA.good_band (n m : ℕ) (hn : 2 ≤ n) (hm : m ≤ 2 * n) : OMA.Good n m := by
  refine ⟨fun i => (((i + 1) / 2) % 2, i / 2), by simp, ?_, ?_, ?_⟩
  · intro i hi
    dsimp only
    omega
  · intro i j hi hj e1 e2
    dsimp only at e1 e2
    omega
  · intro i hi
    simp only [OMA.Vs, OMA.Hs]
    constructor <;> intro hpar <;> omega

theorem OMA.good_step (k e m : ℕ) (hk : 1 ≤ k) (he : e ≤ 1) (h : OMA.Good (2 * k + e) m) :
    OMA.Good (2 * k + 2 + e) (m + 8 * k + 2 + 2 * e) := by
  obtain ⟨q, q0, qb, qinj, qs⟩ := h
  simp only [OMA.Vs, OMA.Hs] at qs
  have z1 : (q 0).1 = 0 := by rw [q0]
  have z2 : (q 0).2 = 0 := by rw [q0]
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℕ × ℕ, P = fun i =>
      if i < 4 * k + 3 then (((i + 1) / 2) % 2, i / 2)
      else if i < 8 * k + 2 + 2 * e then
        (2 + (i - (4 * k + 3)) / 2, if (i / 2) % 2 = 0 then 2 * k + 2 * e else 2 * k + 1)
      else (2 * k + e + 1 - (q (i - (8 * k + 2 + 2 * e))).1,
            2 * k + e - 1 - (q (i - (8 * k + 2 + 2 * e))).2) := ⟨_, rfl⟩
  have T1 : ∀ i, i < 4 * k + 3 → (P i).1 = ((i + 1) / 2) % 2 ∧ (P i).2 = i / 2 := by
    intro i hi
    subst hP
    dsimp only
    rw [if_pos hi]
    exact ⟨rfl, rfl⟩
  have T2 : ∀ i, 4 * k + 3 ≤ i → i < 8 * k + 2 + 2 * e →
      (P i).1 = 2 + (i - (4 * k + 3)) / 2 ∧
      (((i / 2) % 2 = 0 ∧ (P i).2 = 2 * k + 2 * e) ∨ ((i / 2) % 2 = 1 ∧ (P i).2 = 2 * k + 1)) := by
    intro i h1 h2
    subst hP
    have h1n : ¬ i < 4 * k + 3 := by omega
    dsimp only
    rw [if_neg h1n, if_pos h2]
    refine ⟨rfl, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one (i / 2) with c | c
    · left; exact ⟨c, if_pos c⟩
    · right; exact ⟨c, if_neg (by omega)⟩
  have T3 : ∀ i, 8 * k + 2 + 2 * e ≤ i →
      (P i).1 = 2 * k + e + 1 - (q (i - (8 * k + 2 + 2 * e))).1 ∧
      (P i).2 = 2 * k + e - 1 - (q (i - (8 * k + 2 + 2 * e))).2 := by
    intro i h1
    subst hP
    have h1n : ¬ i < 4 * k + 3 := by omega
    have h2n : ¬ i < 8 * k + 2 + 2 * e := by omega
    dsimp only
    rw [if_neg h1n, if_neg h2n]
    exact ⟨rfl, rfl⟩
  have P0 : P 0 = (0, 0) := by
    have t := T1 0 (by omega)
    exact Prod.ext (by simpa using t.1) (by simpa using t.2)
  refine ⟨P, P0, ?_, ?_, ?_⟩
  · intro i hi
    rcases Nat.lt_or_ge i (4 * k + 3) with h1 | h1
    · obtain ⟨a1, a2⟩ := T1 i h1
      omega
    · rcases Nat.lt_or_ge i (8 * k + 2 + 2 * e) with h2 | h2
      · obtain ⟨a1, a2⟩ := T2 i h1 h2
        omega
      · obtain ⟨a1, a2⟩ := T3 i h2
        have := qb (i - (8 * k + 2 + 2 * e)) (by omega)
        omega
  · intro i j hi hj e1 e2
    rcases Nat.lt_or_ge i (4 * k + 3) with h1 | h1 <;>
      rcases Nat.lt_or_ge j (4 * k + 3) with g1 | g1
    · obtain ⟨a1, a2⟩ := T1 i h1
      obtain ⟨b1, b2⟩ := T1 j g1
      omega
    · obtain ⟨a1, a2⟩ := T1 i h1
      rcases Nat.lt_or_ge j (8 * k + 2 + 2 * e) with g2 | g2
      · obtain ⟨b1, b2⟩ := T2 j g1 g2
        omega
      · obtain ⟨b1, b2⟩ := T3 j g2
        have := qb (j - (8 * k + 2 + 2 * e)) (by omega)
        omega
    · obtain ⟨b1, b2⟩ := T1 j g1
      rcases Nat.lt_or_ge i (8 * k + 2 + 2 * e) with h2 | h2
      · obtain ⟨a1, a2⟩ := T2 i h1 h2
        omega
      · obtain ⟨a1, a2⟩ := T3 i h2
        have := qb (i - (8 * k + 2 + 2 * e)) (by omega)
        omega
    · rcases Nat.lt_or_ge i (8 * k + 2 + 2 * e) with h2 | h2 <;>
        rcases Nat.lt_or_ge j (8 * k + 2 + 2 * e) with g2 | g2
      · obtain ⟨a1, a2⟩ := T2 i h1 h2
        obtain ⟨b1, b2⟩ := T2 j g1 g2
        omega
      · obtain ⟨a1, a2⟩ := T2 i h1 h2
        obtain ⟨b1, b2⟩ := T3 j g2
        have := qb (j - (8 * k + 2 + 2 * e)) (by omega)
        omega
      · obtain ⟨a1, a2⟩ := T3 i h2
        obtain ⟨b1, b2⟩ := T2 j g1 g2
        have := qb (i - (8 * k + 2 + 2 * e)) (by omega)
        omega
      · obtain ⟨a1, a2⟩ := T3 i h2
        obtain ⟨b1, b2⟩ := T3 j g2
        have c1 := qb (i - (8 * k + 2 + 2 * e)) (by omega)
        have c2 := qb (j - (8 * k + 2 + 2 * e)) (by omega)
        have := qinj (i - (8 * k + 2 + 2 * e)) (j - (8 * k + 2 + 2 * e)) (by omega) (by omega)
          (by omega) (by omega)
        omega
  · intro i hi
    simp only [OMA.Vs, OMA.Hs]
    rcases Nat.lt_or_ge (i + 1) (4 * k + 3) with h1 | h1
    · obtain ⟨a1, a2⟩ := T1 i (by omega)
      obtain ⟨b1, b2⟩ := T1 (i + 1) h1
      constructor <;> intro hpar <;> omega
    · rcases Nat.lt_or_ge i (4 * k + 3) with h2 | h2
      · obtain ⟨a1, a2⟩ := T1 i h2
        obtain ⟨b1, b2⟩ := T2 (i + 1) h1 (by omega)
        constructor <;> intro hpar <;> omega
      · rcases Nat.lt_or_ge (i + 1) (8 * k + 2 + 2 * e) with h3 | h3
        · obtain ⟨a1, a2⟩ := T2 i h2 (by omega)
          obtain ⟨b1, b2⟩ := T2 (i + 1) h1 h3
          constructor <;> intro hpar <;> omega
        · rcases Nat.lt_or_ge i (8 * k + 2 + 2 * e) with h4 | h4
          · obtain ⟨a1, a2⟩ := T2 i h2 h4
            obtain ⟨b1, b2⟩ := T3 (i + 1) h3
            have e0 : i + 1 - (8 * k + 2 + 2 * e) = 0 := by omega
            rw [e0] at b1 b2
            constructor <;> intro hpar <;> omega
          · obtain ⟨a1, a2⟩ := T3 i h4
            obtain ⟨b1, b2⟩ := T3 (i + 1) h3
            have e1 : i + 1 - (8 * k + 2 + 2 * e) = i - (8 * k + 2 + 2 * e) + 1 := by omega
            rw [e1] at b1 b2
            have c1 := qb (i - (8 * k + 2 + 2 * e)) (by omega)
            have c2 := qb (i - (8 * k + 2 + 2 * e) + 1) (by omega)
            rcases Nat.mod_two_eq_zero_or_one (i - (8 * k + 2 + 2 * e)) with c | c
            · have s1 := (qs (i - (8 * k + 2 + 2 * e)) (by omega)).1 c
              constructor <;> intro hpar <;> omega
            · have s1 := (qs (i - (8 * k + 2 + 2 * e)) (by omega)).2 c
              constructor <;> intro hpar <;> omega

theorem OMA.good_even : ∀ k : ℕ, ∃ m, OMA.Good (2 * (k + 1)) m ∧
    m + 2 * (k + 1) = 4 * ((k + 1) * (k + 1)) + 2 := by
  intro k
  induction k with
  | zero => exact ⟨4, OMA.good_band 2 4 (by norm_num) (by norm_num), by norm_num⟩
  | succ k ih =>
    obtain ⟨m, hm, hmk⟩ := ih
    have h := OMA.good_step (k + 1) 0 m (by omega) (by omega) hm
    refine ⟨m + 8 * (k + 1) + 2 + 2 * 0, ?_, ?_⟩
    · have e : 2 * (k + 1 + 1) = 2 * (k + 1) + 2 + 0 := by ring
      rw [e]
      exact h
    · have : (k + 1 + 1) * (k + 1 + 1) = (k + 1) * (k + 1) + 2 * (k + 1) + 1 := by ring
      omega

theorem OMA.good_odd : ∀ k : ℕ, OMA.Good (2 * (k + 1) + 1) (4 * ((k + 1) * (k + 1)) + 2) := by
  intro k
  induction k with
  | zero => exact OMA.good_band 3 6 (by norm_num) (by norm_num)
  | succ k ih =>
    have h := OMA.good_step (k + 1) 1 _ (by omega) (by omega) ih
    have e1 : 2 * (k + 1 + 1) + 1 = 2 * (k + 1) + 2 + 1 := by ring
    have e2 : 4 * ((k + 1 + 1) * (k + 1 + 1)) + 2
        = 4 * ((k + 1) * (k + 1)) + 2 + 8 * (k + 1) + 2 + 2 * 1 := by ring
    rw [e1, e2]
    exact h

def OMA.EH (p : ℕ → ℕ × ℕ) (m r b : ℕ) : Prop :=
  ∃ i, i + 1 < m ∧ (p i).1 = r ∧ (p (i + 1)).1 = r ∧
    (((p i).2 = 2 * b ∧ (p (i + 1)).2 = 2 * b + 1) ∨
      ((p i).2 = 2 * b + 1 ∧ (p (i + 1)).2 = 2 * b))

theorem OMA.EH_idx {p : ℕ → ℕ × ℕ} {m r b : ℕ} (h : OMA.EH p m r b) :
    ∃ j jj, j < m ∧ jj < m ∧ (p j).1 = r ∧ (p j).2 = 2 * b ∧ (p jj).1 = r ∧
      (p jj).2 = 2 * b + 1 ∧ (j + 1 = jj ∨ jj + 1 = j) := by
  obtain ⟨i, hi, r1, r2, ⟨c1, c2⟩ | ⟨c1, c2⟩⟩ := h
  · exact ⟨i, i + 1, by omega, hi, r1, c1, r2, c2, Or.inl rfl⟩
  · exact ⟨i + 1, i, hi, by omega, r2, c2, r1, c1, Or.inr rfl⟩

theorem OMA.types (m : ℕ) (p : ℕ → ℕ × ℕ) (hm : 3 ≤ m)
    (halt : ∀ i, i + 2 < m →
      (OMA.Vs (p i) (p (i + 1)) ∧ OMA.Hs (p (i + 1)) (p (i + 1 + 1))) ∨
      (OMA.Hs (p i) (p (i + 1)) ∧ OMA.Vs (p (i + 1)) (p (i + 1 + 1)))) :
    ∃ ε, ε ≤ 1 ∧ (∀ i, i + 1 < m → i % 2 = ε → OMA.Hs (p i) (p (i + 1))) ∧
      (∀ i, i + 1 < m → i % 2 ≠ ε → OMA.Vs (p i) (p (i + 1))) := by
  have excl : ∀ a b : ℕ × ℕ, OMA.Vs a b → OMA.Hs a b → False := by
    intro a b h1 h2
    simp only [OMA.Vs, OMA.Hs] at h1 h2
    omega
  rcases halt 0 (by omega) with ⟨v0, _⟩ | ⟨h0, _⟩
  · refine ⟨1, le_refl _, ?_⟩
    have key : ∀ i, i + 1 < m → (i % 2 = 1 → OMA.Hs (p i) (p (i + 1))) ∧
        (i % 2 ≠ 1 → OMA.Vs (p i) (p (i + 1))) := by
      intro i
      induction i with
      | zero => intro _; exact ⟨fun h => absurd h (by norm_num), fun _ => v0⟩
      | succ i ih =>
        intro hi
        have ihh := ih (by omega)
        rcases halt i (by omega) with ⟨v, h⟩ | ⟨h, v⟩
        · exact ⟨fun _ => h, fun hne => absurd (ihh.1 (by omega)) (fun hh => excl _ _ v hh)⟩
        · exact ⟨fun he => absurd (ihh.2 (by omega)) (fun vv => excl _ _ vv h), fun _ => v⟩
    exact ⟨fun i hi he => (key i hi).1 he, fun i hi he => (key i hi).2 he⟩
  · refine ⟨0, Nat.zero_le _, ?_⟩
    have key : ∀ i, i + 1 < m → (i % 2 = 0 → OMA.Hs (p i) (p (i + 1))) ∧
        (i % 2 ≠ 0 → OMA.Vs (p i) (p (i + 1))) := by
      intro i
      induction i with
      | zero => intro _; exact ⟨fun _ => h0, fun h => absurd rfl h⟩
      | succ i ih =>
        intro hi
        have ihh := ih (by omega)
        rcases halt i (by omega) with ⟨v, h⟩ | ⟨h, v⟩
        · exact ⟨fun _ => h, fun hne => absurd (ihh.1 (by omega)) (fun hh => excl _ _ v hh)⟩
        · exact ⟨fun he => absurd (ihh.2 (by omega)) (fun vv => excl _ _ vv h), fun _ => v⟩
    exact ⟨fun i hi he => (key i hi).1 he, fun i hi he => (key i hi).2 he⟩

theorem OMA.lemB (k m : ℕ) (p : ℕ → ℕ × ℕ)
    (hinj : ∀ i j, i < m → j < m → (p i).1 = (p j).1 → (p i).2 = (p j).2 → i = j) :
    (∀ a, a < k → ∃ r b, r / 2 = a ∧ b < k ∧ ¬ OMA.EH p m r b) ∨
    (∀ a, a < k → ∃ r b, r / 2 = a ∧ b < k ∧
      ¬ OMA.EH (fun i => ((p i).2, (p i).1)) m r b) := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  push Not at h1 h2
  obtain ⟨a, ha, hA⟩ := h1
  obtain ⟨b, hb, hB⟩ := h2
  obtain ⟨jw, jx, hjw, hjx, w1, w2, x1, x2, e1⟩ := OMA.EH_idx (hA (2 * a) b (by omega) hb)
  obtain ⟨jz, jy, hjz, hjy, z1, z2, y1, y2, e2⟩ := OMA.EH_idx (hA (2 * a + 1) b (by omega) hb)
  obtain ⟨kw, kz, hkw, hkz, w3, w4, z3, z4, e3⟩ := OMA.EH_idx (hB (2 * b) a (by omega) ha)
  obtain ⟨kx, ky, hkx, hky, x3, x4, y3, y4, e4⟩ := OMA.EH_idx (hB (2 * b + 1) a (by omega) ha)
  dsimp only at w3 w4 z3 z4 x3 x4 y3 y4
  have q1 : jw = kw := hinj _ _ hjw hkw (by omega) (by omega)
  have q2 : jx = kx := hinj _ _ hjx hkx (by omega) (by omega)
  have q3 : jz = kz := hinj _ _ hjz hkz (by omega) (by omega)
  have q4 : jy = ky := hinj _ _ hjy hky (by omega) (by omega)
  have d1 : jw ≠ jy := by
    rintro rfl
    omega
  have d2 : jx ≠ jz := by
    rintro rfl
    omega
  omega

theorem OMA.lemA (k m : ℕ) (p : ℕ → ℕ × ℕ) (ε : ℕ) (hε : ε ≤ 1)
    (hb : ∀ i, i < m → (p i).1 < 2 * k ∧ (p i).2 < 2 * k)
    (hinj : ∀ i j, i < m → j < m → (p i).1 = (p j).1 → (p i).2 = (p j).2 → i = j)
    (hH : ∀ i, i + 1 < m → i % 2 = ε → OMA.Hs (p i) (p (i + 1)))
    (hV : ∀ i, i + 1 < m → i % 2 ≠ ε → OMA.Vs (p i) (p (i + 1)))
    (hR : ∀ a, a < k → ∃ r b, r / 2 = a ∧ b < k ∧ ¬ OMA.EH p m r b) :
    m + 2 * k ≤ 4 * (k * k) + 2 := by
  classical
  have hR2 : ∀ a, a < k → ∃ r b, r / 2 = a ∧ b < k ∧ ¬ OMA.EH p m r b ∧
      ∀ c, c < b → OMA.EH p m r c := by
    intro a ha
    obtain ⟨r, b, h1, h2, h3⟩ := hR a ha
    have hex : ∃ b, ¬ OMA.EH p m r b := ⟨b, h3⟩
    refine ⟨r, Nat.find hex, h1, lt_of_le_of_lt (Nat.find_le h3) h2, Nat.find_spec hex, ?_⟩
    intro c hc
    exact not_not.mp (Nat.find_min hex hc)
  choose! R B hRB using hR2
  simp only [OMA.Hs, OMA.Vs] at hH hV
  obtain ⟨h, hh⟩ : ∃ h, h = (m - ε) / 2 := ⟨_, rfl⟩
  obtain ⟨jt, hjt⟩ : ∃ jt : ℕ → ℕ, jt = fun t =>
      if (p (2 * t + ε)).2 % 2 = 0 then 2 * t + ε else 2 * t + ε + 1 := ⟨_, rfl⟩
  have hj : ∀ t, t < h → (jt t = 2 * t + ε ∨ jt t = 2 * t + ε + 1) ∧ (p (jt t)).2 % 2 = 0 := by
    intro t ht
    have hs := hH (2 * t + ε) (by omega) (by omega)
    subst hjt
    dsimp only
    by_cases hc : (p (2 * t + ε)).2 % 2 = 0
    · rw [if_pos hc]
      exact ⟨Or.inl rfl, hc⟩
    · rw [if_neg hc]
      exact ⟨Or.inr rfl, by omega⟩
  have K2 : ∀ a, a < k → ∀ t, t < h → ¬ ((p (jt t)).1 = R a ∧ (p (jt t)).2 = 2 * B a) := by
    rintro a ha t ht ⟨g1, g2⟩
    obtain ⟨_, hBa, hno, hmin⟩ := hRB a ha
    have hi : 2 * t + ε + 1 < m := by omega
    have hs := hH (2 * t + ε) hi (by omega)
    rcases (hj t ht).1 with e | e
    · rw [e] at g1 g2
      rcases hs.1 with s | s
      · exact hno ⟨2 * t + ε, hi, g1, by omega, Or.inl ⟨g2, by omega⟩⟩
      · obtain ⟨u, hu, r1, r2, c⟩ := hmin (B a - 1) (by omega)
        rcases c with ⟨c1, c2⟩ | ⟨c1, c2⟩
        · have eu := hinj (u + 1) (2 * t + ε + 1) hu hi (by omega) (by omega)
          have eu2 : u = 2 * t + ε := by omega
          subst eu2
          omega
        · have eu := hinj u (2 * t + ε + 1) (by omega) hi (by omega) (by omega)
          have hv := hV u hu (by omega)
          omega
    · rw [e] at g1 g2
      rcases hs.1 with s | s
      · obtain ⟨u, hu, r1, r2, c⟩ := hmin (B a - 1) (by omega)
        rcases c with ⟨c1, c2⟩ | ⟨c1, c2⟩
        · have eu := hinj (u + 1) (2 * t + ε) hu (by omega) (by omega) (by omega)
          have hv := hV u hu (by omega)
          omega
        · have eu := hinj u (2 * t + ε) (by omega) (by omega) (by omega) (by omega)
          subst eu
          omega
      · exact hno ⟨2 * t + ε, hi, by omega, g1, Or.inr ⟨by omega, g2⟩⟩
  have jlt : ∀ t, t < h → jt t < m := by
    intro t ht
    have := (hj t ht).1
    omega
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℕ × ℕ, F = fun s =>
      if s < h then ((p (jt s)).1, (p (jt s)).2 / 2) else (R (s - h), B (s - h)) := ⟨_, rfl⟩
  have F1 : ∀ s, s < h → (F s).1 = (p (jt s)).1 ∧ (F s).2 = (p (jt s)).2 / 2 := by
    intro s hs
    subst hF
    dsimp only
    rw [if_pos hs]
    exact ⟨rfl, rfl⟩
  have F2 : ∀ s, h ≤ s → (F s).1 = R (s - h) ∧ (F s).2 = B (s - h) := by
    intro s hs
    subst hF
    have hn : ¬ s < h := by omega
    dsimp only
    rw [if_neg hn]
    exact ⟨rfl, rfl⟩
  have hmaps : ∀ s ∈ Finset.range (h + k),
      F s ∈ (Finset.range (2 * k)) ×ˢ (Finset.range k) := by
    intro s hs
    rw [Finset.mem_range] at hs
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    rcases Nat.lt_or_ge s h with c | c
    · obtain ⟨f1, f2⟩ := F1 s c
      have := hb (jt s) (jlt s c)
      omega
    · obtain ⟨f1, f2⟩ := F2 s c
      obtain ⟨hr, hBa, _, _⟩ := hRB (s - h) (by omega)
      omega
  have hinjF : Set.InjOn F (Finset.range (h + k) : Set ℕ) := by
    intro s hs u hu heq
    rw [Finset.mem_coe, Finset.mem_range] at hs hu
    have q1 : (F s).1 = (F u).1 := by rw [heq]
    have q2 : (F s).2 = (F u).2 := by rw [heq]
    rcases Nat.lt_or_ge s h with c | c <;> rcases Nat.lt_or_ge u h with d | d
    · obtain ⟨f1, f2⟩ := F1 s c
      obtain ⟨g1, g2⟩ := F1 u d
      have a1 := hj s c
      have a2 := hj u d
      have := hinj (jt s) (jt u) (jlt s c) (jlt u d) (by omega) (by omega)
      omega
    · obtain ⟨f1, f2⟩ := F1 s c
      obtain ⟨g1, g2⟩ := F2 u d
      have a1 := hj s c
      exact (K2 (u - h) (by omega) s c ⟨by omega, by omega⟩).elim
    · obtain ⟨f1, f2⟩ := F2 s c
      obtain ⟨g1, g2⟩ := F1 u d
      have a2 := hj u d
      exact (K2 (s - h) (by omega) u d ⟨by omega, by omega⟩).elim
    · obtain ⟨f1, f2⟩ := F2 s c
      obtain ⟨g1, g2⟩ := F2 u d
      have r1 := (hRB (s - h) (by omega)).1
      have r2 := (hRB (u - h) (by omega)).1
      omega
  have hcard := Finset.card_le_card_of_injOn F hmaps hinjF
  rw [Finset.card_range, Finset.card_product, Finset.card_range, Finset.card_range] at hcard
  have e2 : 2 * k * k = 2 * (k * k) := by ring
  rw [e2] at hcard
  omega

theorem OMA.even_ub (k m : ℕ) (p : ℕ → ℕ × ℕ)
    (hb : ∀ i, i < m → (p i).1 < 2 * k ∧ (p i).2 < 2 * k)
    (hinj : ∀ i j, i < m → j < m → (p i).1 = (p j).1 → (p i).2 = (p j).2 → i = j)
    (halt : ∀ i, i + 2 < m →
      (OMA.Vs (p i) (p (i + 1)) ∧ OMA.Hs (p (i + 1)) (p (i + 1 + 1))) ∨
      (OMA.Hs (p i) (p (i + 1)) ∧ OMA.Vs (p (i + 1)) (p (i + 1 + 1)))) :
    m + 2 * k ≤ 4 * (k * k) + 2 := by
  rcases Nat.lt_or_ge m 3 with hm | hm
  · have := Nat.le_mul_self k
    omega
  · obtain ⟨ε, hε, hH, hV⟩ := OMA.types m p hm halt
    rcases OMA.lemB k m p hinj with hR | hR
    · exact OMA.lemA k m p ε hε hb hinj hH hV hR
    · refine OMA.lemA k m (fun i => ((p i).2, (p i).1)) (1 - ε) (by omega) ?_ ?_ ?_ ?_ hR
      · intro i hi
        exact ⟨(hb i hi).2, (hb i hi).1⟩
      · intro i j hi hj h1 h2
        exact hinj i j hi hj h2 h1
      · intro i hi he
        exact hV i hi (by omega)
      · intro i hi he
        exact hH i hi (by omega)

theorem OMA.odd_ub (k m : ℕ) (p : ℕ → ℕ × ℕ) (h0 : p 0 = (0, 0))
    (hb : ∀ i, i < m → (p i).1 < 2 * k + 1 ∧ (p i).2 < 2 * k + 1)
    (hinj : ∀ i j, i < m → j < m → (p i).1 = (p j).1 → (p i).2 = (p j).2 → i = j)
    (halt : ∀ i, i + 2 < m →
      (OMA.Vs (p i) (p (i + 1)) ∧ OMA.Hs (p (i + 1)) (p (i + 1 + 1))) ∨
      (OMA.Hs (p i) (p (i + 1)) ∧ OMA.Vs (p (i + 1)) (p (i + 1 + 1)))) :
    m ≤ 4 * (k * k) + 2 := by
  by_contra hlt
  have hlt2 : 4 * (k * k) + 2 < m := by omega
  have par : ∀ s, 2 * s < m → (p (2 * s)).1 % 2 = s % 2 ∧ (p (2 * s)).2 % 2 = s % 2 := by
    intro s
    induction s with
    | zero => intro _; simp [h0]
    | succ s ih =>
      intro hs
      have ihh := ih (by omega)
      have a := halt (2 * s) (by omega)
      simp only [OMA.Vs, OMA.Hs] at a
      have e : 2 * (s + 1) = 2 * s + 1 + 1 := by ring
      rw [e]
      omega
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ × ℕ, f = fun t =>
      ((p (4 * t + 2)).1 / 2, (p (4 * t + 2)).2 / 2) := ⟨_, rfl⟩
  have f1 : ∀ t, (f t).1 = (p (4 * t + 2)).1 / 2 ∧ (f t).2 = (p (4 * t + 2)).2 / 2 := by
    intro t
    subst hf
    exact ⟨rfl, rfl⟩
  have podd : ∀ t, t < k * k + 1 → 4 * t + 2 < m ∧ (p (4 * t + 2)).1 % 2 = 1 ∧
      (p (4 * t + 2)).2 % 2 = 1 := by
    intro t ht
    have h1 := par (2 * t + 1) (by omega)
    have e : 2 * (2 * t + 1) = 4 * t + 2 := by ring
    rw [e] at h1
    omega
  have hmaps : ∀ t ∈ Finset.range (k * k + 1),
      f t ∈ (Finset.range k) ×ˢ (Finset.range k) := by
    intro t ht
    rw [Finset.mem_range] at ht
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    obtain ⟨g1, g2⟩ := f1 t
    obtain ⟨o1, o2, o3⟩ := podd t ht
    have h2 := hb (4 * t + 2) o1
    omega
  have hinjF : Set.InjOn f (Finset.range (k * k + 1) : Set ℕ) := by
    intro t ht u hu heq
    rw [Finset.mem_coe, Finset.mem_range] at ht hu
    have q1 : (f t).1 = (f u).1 := by rw [heq]
    have q2 : (f t).2 = (f u).2 := by rw [heq]
    obtain ⟨g1, g2⟩ := f1 t
    obtain ⟨g3, g4⟩ := f1 u
    obtain ⟨o1, o2, o3⟩ := podd t ht
    obtain ⟨o4, o5, o6⟩ := podd u hu
    have := hinj (4 * t + 2) (4 * u + 2) o1 o4 (by omega) (by omega)
    omega
  have hcard := Finset.card_le_card_of_injOn f hmaps hinjF
  rw [Finset.card_range, Finset.card_product, Finset.card_range] at hcard
  omega

theorem OMA.one_ub (m : ℕ) (p : ℕ → ℕ × ℕ)
    (hb : ∀ i, i < m → (p i).1 < 1 ∧ (p i).2 < 1)
    (hinj : ∀ i j, i < m → j < m → (p i).1 = (p j).1 → (p i).2 = (p j).2 → i = j) :
    m ≤ 1 := by
  by_contra h
  have h0 := hb 0 (by omega)
  have h1 := hb 1 (by omega)
  have := hinj 0 1 (by omega) (by omega) (by omega) (by omega)
  omega

theorem OMA.good_one : OMA.Good 1 1 :=
  ⟨fun _ => (0, 0), rfl, fun i hi => ⟨by norm_num, by norm_num⟩,
    fun i j hi hj _ _ => by omega, fun i hi => absurd hi (by omega)⟩

theorem OMA.wf_even (k : ℕ) (_hk : 1 ≤ k) :
    OMA.S_oeis_a157616.wf (2 * k) + 2 * k = 4 * (k * k) + 2 := by
  unfold OMA.S_oeis_a157616.wf
  rw [if_neg (by omega), if_pos (by omega)]
  have h1 : (2 * k) ^ 2 = 4 * (k * k) := by ring
  have h2 : k ≤ k * k := Nat.le_mul_self k
  rw [h1]
  omega

theorem OMA.wf_odd (k : ℕ) (_hk : 1 ≤ k) :
    OMA.S_oeis_a157616.wf (2 * k + 1) = 4 * (k * k) + 2 := by
  unfold OMA.S_oeis_a157616.wf
  rw [if_neg (by omega), if_neg (by omega)]
  have h1 : (2 * k + 1) ^ 2 = 4 * (k * k) + 4 * k + 1 := by ring
  have h2 : k ≤ k * k := Nat.le_mul_self k
  rw [h1]
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a157616.main := by
  intro n hn
  obtain ⟨k, hk⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  rcases hk with rfl | rfl
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hw := OMA.wf_even (j + 1) (by omega)
    constructor
    · obtain ⟨m, hm, hmk⟩ := OMA.good_even j
      have e : OMA.S_oeis_a157616.wf (2 * (j + 1)) = m := by omega
      show OMA.S_oeis_a157616.CoversFromCorner (2 * (j + 1))
        (OMA.S_oeis_a157616.wf (2 * (j + 1)))
      rw [e]
      exact OMA.good_covers _ _ hm
    · rintro m ⟨p, h0, hb, hinj, hstep, halt⟩
      have := OMA.even_ub (j + 1) m p (fun i hi => hb i hi)
        (fun i i2 hi hi2 h1 h2 => hinj i hi i2 hi2 (Prod.ext h1 h2)) (fun i hi => halt i hi)
      omega
  · rcases Nat.eq_zero_or_pos k with rfl | hk1
    · have e1 : OMA.S_oeis_a157616.wf (2 * 0 + 1) = 1 := by
        norm_num [OMA.S_oeis_a157616.wf]
      constructor
      · show OMA.S_oeis_a157616.CoversFromCorner (2 * 0 + 1)
          (OMA.S_oeis_a157616.wf (2 * 0 + 1))
        rw [e1]
        exact OMA.good_covers _ _ OMA.good_one
      · rintro m ⟨p, h0, hb, hinj, hstep, halt⟩
        rw [e1]
        exact OMA.one_ub m p (fun i hi => hb i hi)
          (fun i i2 hi hi2 h1 h2 => hinj i hi i2 hi2 (Prod.ext h1 h2))
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hw := OMA.wf_odd (j + 1) (by omega)
      constructor
      · show OMA.S_oeis_a157616.CoversFromCorner (2 * (j + 1) + 1)
          (OMA.S_oeis_a157616.wf (2 * (j + 1) + 1))
        rw [hw]
        exact OMA.good_covers _ _ (OMA.good_odd j)
      · rintro m ⟨p, h0, hb, hinj, hstep, halt⟩
        have := OMA.odd_ub (j + 1) m p h0 (fun i hi => hb i hi)
          (fun i i2 hi hi2 h1 h2 => hinj i hi i2 hi2 (Prod.ext h1 h2)) (fun i hi => halt i hi)
        rw [hw]
        exact this
