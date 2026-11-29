import OMAStatements.S_oeis_a194263
import Mathlib

namespace OMA.P_oeis_a194263
open OMA.S_oeis_a194263

/-- trial division: true when some e with d ≤ e, e * e ≤ m divides m (searching fuel steps). -/
def fd (m : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | d, fuel + 1 => if m < d * d then false else if m % d = 0 then true else fd m (d + 1) fuel

theorem fd_true (m : ℕ) : ∀ fuel d, fd m d fuel = true → ∃ e, d ≤ e ∧ e * e ≤ m ∧ m % e = 0 := by
  intro fuel
  induction fuel with
  | zero => intro d h; simp [fd] at h
  | succ f ih =>
    intro d h
    simp only [fd] at h
    split_ifs at h with h1 h2
    · exact ⟨d, le_rfl, by omega, h2⟩
    · obtain ⟨e, he, he2, he3⟩ := ih (d + 1) h
      exact ⟨e, by omega, he2, he3⟩

theorem fd_false (m : ℕ) : ∀ fuel d, fd m d fuel = false → m < (d + fuel) * (d + fuel) →
    ∀ e, d ≤ e → e * e ≤ m → m % e ≠ 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro d _ hm e he he2
    have : d * d ≤ e * e := Nat.mul_le_mul he he
    simp at hm; omega
  | succ f ih =>
    intro d h hm e he he2
    simp only [fd] at h
    split_ifs at h with h1 h2
    · have : d * d ≤ e * e := Nat.mul_le_mul he he
      omega
    · rcases Nat.eq_or_lt_of_le he with h3 | h3
      · subst h3; exact h2
      · exact ih (d + 1) h (by rw [show d + 1 + f = d + (f + 1) by omega]; exact hm) e h3 he2

def isP (m : ℕ) : Bool := decide (2 ≤ m) && !fd m 2 m

theorem isP_iff (m : ℕ) : isP m = true ↔ m.Prime := by
  unfold isP
  constructor
  · intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨h1, h2⟩ := h
    by_contra hp
    have hsq := Nat.minFac_sq_le_self (by omega) hp
    have hmp : (Nat.minFac m).Prime := Nat.minFac_prime (by omega)
    have h2le := hmp.two_le
    have hlt : m < (2 + m) * (2 + m) := by nlinarith
    exact fd_false m m 2 h2 hlt (Nat.minFac m) h2le (by nlinarith)
      (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m))
  · intro hp
    have h2 := hp.two_le
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
    refine ⟨h2, ?_⟩
    cases hf : fd m 2 m
    · rfl
    · obtain ⟨e, he, he2, he3⟩ := fd_true m m 2 hf
      have hd : e ∣ m := Nat.dvd_of_mod_eq_zero he3
      rcases hp.eq_one_or_self_of_dvd e hd with h | h
      · omega
      · subst h; nlinarith

/-- membership predicate: prime of the form n*k+1 -/
def F (n p : ℕ) : Prop := p.Prime ∧ ∃ k, p = n * k + 1

def isF (n p : ℕ) : Bool := isP p && (p - 1) % n == 0

theorem isF_sound (n p : ℕ) (h : isF n p = true) : F n p := by
  unfold isF at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  have hp := (isP_iff p).mp h1
  refine ⟨hp, (p - 1) / n, ?_⟩
  have := Nat.div_add_mod (p - 1) n
  have := hp.two_le
  omega

theorem A_le {n p q r : ℕ} (hp : F n p) (hq : F n q) (hr : F n r) (hpq : p < q) (hqr : q < r) :
    A n ≤ p * q * r :=
  Nat.sInf_le ⟨p, q, r, hp.1, hq.1, hr.1, hpq, hqr, hp.2, hq.2, hr.2, rfl⟩

theorem A_le3 {n p q r : ℕ} (hp : F n p) (hq : F n q) (hr : F n r) (hpq : p ≠ q) (hqr : q ≠ r)
    (hpr : p ≠ r) : A n ≤ p * q * r := by
  rcases Nat.lt_or_gt_of_ne hpq with h1 | h1 <;> rcases Nat.lt_or_gt_of_ne hqr with h2 | h2 <;>
    rcases Nat.lt_or_gt_of_ne hpr with h3 | h3
  · exact A_le hp hq hr h1 h2
  · omega
  · calc A n ≤ p * r * q := A_le hp hr hq h3 h2
      _ = p * q * r := by ring
  · calc A n ≤ r * p * q := A_le hr hp hq h3 h1
      _ = p * q * r := by ring
  · calc A n ≤ q * p * r := A_le hq hp hr h1 h3
      _ = p * q * r := by ring
  · calc A n ≤ q * r * p := A_le hq hr hp h2 h3
      _ = p * q * r := by ring
  · omega
  · calc A n ≤ r * q * p := A_le hr hq hp h2 h1
      _ = p * q * r := by ring

theorem exists_F (n m : ℕ) (hn : 0 < n) : ∃ p, F n p ∧ m < p := by
  obtain ⟨p, hp, hmp, hmod⟩ := Nat.exists_prime_gt_modEq_one m (Nat.pos_iff_ne_zero.mp hn)
  have hd : n ∣ p - 1 := (Nat.modEq_iff_dvd' (by have := hp.two_le; omega)).mp hmod.symm
  obtain ⟨c, hc⟩ := hd
  exact ⟨p, ⟨hp, c, by have := hp.two_le; omega⟩, hmp⟩

theorem A_mem (n : ℕ) (hn : 0 < n) :
    ∃ p q r, F n p ∧ F n q ∧ F n r ∧ p < q ∧ q < r ∧ A n = p * q * r := by
  obtain ⟨p, hp, -⟩ := exists_F n 0 hn
  obtain ⟨q, hq, hpq⟩ := exists_F n p hn
  obtain ⟨r, hr, hqr⟩ := exists_F n q hn
  have hne : {m : ℕ | ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧
      (∃ k, p = n * k + 1) ∧ (∃ k, q = n * k + 1) ∧ (∃ k, r = n * k + 1) ∧ m = p * q * r}.Nonempty :=
    ⟨p * q * r, p, q, r, hp.1, hq.1, hr.1, hpq, hqr, hp.2, hq.2, hr.2, rfl⟩
  obtain ⟨p', q', r', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := Nat.sInf_mem hne
  exact ⟨p', q', r', ⟨h1, h6⟩, ⟨h2, h7⟩, ⟨h3, h8⟩, h4, h5, h9⟩

theorem mem3 {p x y z : ℕ} (hp : p.Prime) (hx : x.Prime) (hy : y.Prime) (hz : z.Prime)
    (h : p ∣ x * y * z) : p = x ∨ p = y ∨ p = z := by
  rcases (Nat.Prime.dvd_mul hp).mp h with h1 | h1
  · rcases (Nat.Prime.dvd_mul hp).mp h1 with h2 | h2
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp hx).mp h2)
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp hy).mp h2))
  · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp hz).mp h1))

theorem A_factor {n p : ℕ} (hn : 0 < n) (h : p ∣ A n) (hp : p.Prime) :
    F n p := by
  obtain ⟨p', q', r', h1, h2, h3, -, -, h6⟩ := A_mem n hn
  have hd : p ∣ p' * q' * r' := by rw [← h6]; exact h
  rcases mem3 hp h1.1 h2.1 h3.1 hd with e | e | e <;> subst e <;> assumption

theorem A_exact {n p q r : ℕ} (hn : 0 < n) (hp : F n p) (hq : F n q) (hr : F n r) (hpq : p < q)
    (hqr : q < r) (hgap : ∀ m, F n m → m < r → m = p ∨ m = q) : A n = p * q * r := by
  apply le_antisymm (A_le hp hq hr hpq hqr)
  obtain ⟨p', q', r', h1, h2, h3, h4, h5, h6⟩ := A_mem n hn
  rw [h6]
  have hr' : r ≤ r' := by
    by_contra hc
    rcases hgap p' h1 (by omega) with e1 | e1 <;> rcases hgap q' h2 (by omega) with e2 | e2 <;>
      rcases hgap r' h3 (by omega) with e3 | e3 <;> omega
  have hq' : q ≤ q' := by
    by_contra hc
    rcases hgap p' h1 (by omega) with e1 | e1 <;> rcases hgap q' h2 (by omega) with e2 | e2 <;> omega
  have hp' : p ≤ p' := by
    by_contra hc
    rcases hgap p' h1 (by omega) with e1 | e1 <;> omega
  exact Nat.mul_le_mul (Nat.mul_le_mul hp' hq') hr'

def gapOK (n p q r : ℕ) : Bool :=
  (List.range ((r - 1) / n + 1)).all
    (fun k => decide (r ≤ n * k + 1) || n * k + 1 == p || n * k + 1 == q || !isP (n * k + 1))

theorem gapOK_sound {n p q r : ℕ} (hn : 0 < n) (h : gapOK n p q r = true) :
    ∀ m, F n m → m < r → m = p ∨ m = q := by
  intro m ⟨hm, k, hk⟩ hmr
  unfold gapOK at h
  rw [List.all_eq_true] at h
  have hkr : k < (r - 1) / n + 1 := by
    have : k ≤ (r - 1) / n := by
      rw [Nat.le_div_iff_mul_le hn]; rw [Nat.mul_comm]; omega
    omega
  have := h k (List.mem_range.mpr hkr)
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at this
  rw [← hk] at this
  rcases this with ((h1 | h1) | h1) | h1
  · omega
  · exact Or.inl h1
  · exact Or.inr h1
  · rw [← Bool.not_eq_true, isP_iff] at h1; exact absurd hm h1

def exactOK (n p q r : ℕ) : Bool :=
  isF n p && isF n q && isF n r && decide (p < q) && decide (q < r) && gapOK n p q r

theorem exactOK_sound {n p q r : ℕ} (hn : 0 < n) (h : exactOK n p q r = true) :
    A n = p * q * r ∧ F n p ∧ F n q ∧ F n r ∧ p < q ∧ q < r := by
  unfold exactOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have hp := isF_sound n p h1
  have hq := isF_sound n q h2
  have hr := isF_sound n r h3
  exact ⟨A_exact hn hp hq hr h4 h5 (gapOK_sound hn h6), hp, hq, hr, h4, h5⟩

def existsT (i p q r : ℕ) : Bool :=
  (List.range ((r - 1) / i + 1)).any
    (fun k => decide (i * k + 1 < r) && i * k + 1 != p && i * k + 1 != q && isP (i * k + 1))

theorem existsT_sound {i p q r : ℕ} (h : existsT i p q r = true) :
    ∃ t, F i t ∧ t < r ∧ t ≠ p ∧ t ≠ q := by
  unfold existsT at h
  rw [List.any_eq_true] at h
  obtain ⟨k, -, hk⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hk
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hk
  exact ⟨i * k + 1, ⟨(isP_iff _).mp h4, k, rfl⟩, h1, h2, h3⟩

def gg (p q r : ℕ) : ℕ := Nat.gcd (Nat.gcd (p - 1) (q - 1)) (r - 1)

theorem ne_cert {i j p q r : ℕ} (hi : 0 < i) (hj : 0 < j) (he : exactOK j p q r = true)
    (hc : gg p q r % i ≠ 0 ∨ existsT i p q r = true) : A i ≠ A j := by
  obtain ⟨hA, hp, hq, hr, hpq, hqr⟩ := exactOK_sound hj he
  intro hij
  rw [hA] at hij
  have fp := A_factor hi (by rw [hij]; exact ⟨q * r, by ring⟩) hp.1
  have fq := A_factor hi (by rw [hij]; exact ⟨p * r, by ring⟩) hq.1
  have fr := A_factor hi (by rw [hij]; exact ⟨p * q, by ring⟩) hr.1
  rcases hc with hc | hc
  · apply hc
    apply Nat.mod_eq_zero_of_dvd
    obtain ⟨_, a1, e1⟩ := fp
    obtain ⟨_, a2, e2⟩ := fq
    obtain ⟨_, a3, e3⟩ := fr
    unfold gg
    refine Nat.dvd_gcd (Nat.dvd_gcd ⟨a1, by omega⟩ ⟨a2, by omega⟩) ⟨a3, by omega⟩
  · obtain ⟨t, ht, htr, htp, htq⟩ := existsT_sound hc
    have h1 := A_le3 fp fq ht (by omega) (Ne.symm htq) (Ne.symm htp)
    have hpq0 : 0 < p * q := Nat.mul_pos (by have := hp.1.two_le; omega) (by have := hq.1.two_le; omega)
    have : p * q * t < p * q * r := Nat.mul_lt_mul_of_pos_left htr hpq0
    omega

def noEarlier (j p q r : ℕ) : Bool :=
  (List.range j).all (fun i => i == 0 || gg p q r % i != 0 || existsT i p q r)

def noOther (j p q r : ℕ) : Bool :=
  (List.range (gg p q r + 1)).all (fun i => i == 0 || i == j || gg p q r % i != 0 || existsT i p q r)

theorem noEarlier_sound {j p q r : ℕ} (hj : 0 < j) (he : exactOK j p q r = true)
    (h : noEarlier j p q r = true) : ∀ i, 0 < i → i < j → A i ≠ A j := by
  intro i hi hij
  unfold noEarlier at h
  rw [List.all_eq_true] at h
  have := h i (List.mem_range.mpr hij)
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at this
  rcases this with (h1 | h1) | h1
  · omega
  · exact ne_cert hi hj he (Or.inl h1)
  · exact ne_cert hi hj he (Or.inr h1)

theorem noOther_sound {j p q r : ℕ} (hj : 0 < j) (he : exactOK j p q r = true)
    (h : noOther j p q r = true) : ∀ i, 0 < i → i ≠ j → A i ≠ A j := by
  intro i hi hij
  obtain ⟨-, hp, -⟩ := exactOK_sound hj he
  by_cases hig : i < gg p q r + 1
  · unfold noOther at h
    rw [List.all_eq_true] at h
    have := h i (List.mem_range.mpr hig)
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at this
    rcases this with ((h1 | h1) | h1) | h1
    · omega
    · exact absurd h1 hij
    · exact ne_cert hi hj he (Or.inl h1)
    · exact ne_cert hi hj he (Or.inr h1)
  · apply ne_cert hi hj he (Or.inl _)
    have hg : 0 < gg p q r := by
      unfold gg
      apply Nat.gcd_pos_of_pos_left
      apply Nat.gcd_pos_of_pos_left
      have := hp.1.two_le; omega
    rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem F_odd {j p : ℕ} (hj : j % 2 = 1) (hj3 : 3 ≤ j) : F (2 * j) p ↔ F j p := by
  constructor
  · rintro ⟨hp, k, hk⟩
    exact ⟨hp, 2 * k, by rw [hk]; ring⟩
  · rintro ⟨hp, k, hk⟩
    refine ⟨hp, ?_⟩
    obtain ⟨c, hc | hc⟩ := Nat.even_or_odd' k
    · exact ⟨c, by rw [hk, hc]; ring⟩
    · exfalso
      have h2 : 2 ∣ p := by
        obtain ⟨d, hd⟩ : ∃ d, j = 2 * d + 1 := ⟨j / 2, by omega⟩
        exact ⟨d * (2 * c + 1) + c + 1, by rw [hk, hc, hd]; ring⟩
      rcases hp.eq_one_or_self_of_dvd 2 h2 with h | h
      · omega
      · have : j * k = 1 := by omega
        have : j ≤ j * k := Nat.le_mul_of_pos_right j (by omega)
        omega

theorem A_odd {j : ℕ} (hj : j % 2 = 1) (hj3 : 3 ≤ j) : A (2 * j) = A j := by
  unfold A
  congr 1
  ext m
  constructor
  · rintro ⟨p, q, r, hp, hq, hr, h1, h2, kp, kq, kr, hm⟩
    exact ⟨p, q, r, hp, hq, hr, h1, h2, ((F_odd hj hj3).mp ⟨hp, kp⟩).2,
      ((F_odd hj hj3).mp ⟨hq, kq⟩).2, ((F_odd hj hj3).mp ⟨hr, kr⟩).2, hm⟩
  · rintro ⟨p, q, r, hp, hq, hr, h1, h2, kp, kq, kr, hm⟩
    exact ⟨p, q, r, hp, hq, hr, h1, h2, ((F_odd hj hj3).mpr ⟨hp, kp⟩).2,
      ((F_odd hj hj3).mpr ⟨hq, kq⟩).2, ((F_odd hj hj3).mpr ⟨hr, kr⟩).2, hm⟩

def L : List (ℕ × ℕ × ℕ × ℕ) :=
  [(1, 2, 3, 5),
  (2, 3, 5, 7),
  (3, 7, 13, 19),
  (4, 5, 13, 17),
  (5, 11, 31, 41),
  (6, 7, 13, 19),
  (7, 29, 43, 71),
  (8, 17, 41, 73),
  (9, 19, 37, 73),
  (10, 11, 31, 41),
  (11, 23, 67, 89),
  (12, 13, 37, 61),
  (13, 53, 79, 131),
  (14, 29, 43, 71),
  (15, 31, 61, 151),
  (16, 17, 97, 113),
  (17, 103, 137, 239),
  (18, 19, 37, 73),
  (19, 191, 229, 419),
  (20, 41, 61, 101),
  (21, 43, 127, 211),
  (22, 23, 67, 89),
  (23, 47, 139, 277),
  (24, 73, 97, 193),
  (25, 101, 151, 251),
  (26, 53, 79, 131),
  (27, 109, 163, 271),
  (28, 29, 113, 197),
  (29, 59, 233, 349),
  (30, 31, 61, 151),
  (31, 311, 373, 683),
  (32, 97, 193, 257),
  (33, 67, 199, 331),
  (34, 103, 137, 239),
  (35, 71, 211, 281),
  (36, 37, 73, 109),
  (37, 149, 223, 593),
  (38, 191, 229, 419),
  (39, 79, 157, 313),
  (40, 41, 241, 281),
  (41, 83, 739, 821),
  (42, 43, 127, 211),
  (43, 173, 431, 947),
  (44, 89, 353, 397),
  (45, 181, 271, 541),
  (46, 47, 139, 277),
  (47, 283, 659, 941),
  (48, 97, 193, 241),
  (49, 197, 491, 883),
  (50, 101, 151, 251),
  (51, 103, 307, 409),
  (52, 53, 157, 313),
  (53, 107, 743, 1061),
  (54, 109, 163, 271),
  (55, 331, 661, 881),
  (56, 113, 281, 337),
  (57, 229, 457, 571),
  (58, 59, 233, 349),
  (59, 709, 827, 1063),
  (60, 61, 181, 241),
  (61, 367, 733, 977),
  (62, 311, 373, 683),
  (63, 127, 379, 631),
  (64, 193, 257, 449),
  (65, 131, 521, 911),
  (66, 67, 199, 331),
  (67, 269, 1609, 1877),
  (68, 137, 409, 613),
  (69, 139, 277, 691),
  (70, 71, 211, 281),
  (71, 569, 853, 1279),
  (72, 73, 433, 577),
  (73, 293, 439, 877),
  (74, 149, 223, 593),
  (75, 151, 601, 751),
  (76, 229, 457, 761),
  (77, 463, 617, 2003),
  (78, 79, 157, 313),
  (79, 317, 1423, 2213),
  (80, 241, 401, 641),
  (81, 163, 487, 811),
  (82, 83, 739, 821),
  (83, 167, 499, 997),
  (84, 337, 421, 673),
  (85, 1021, 1361, 1531),
  (86, 173, 431, 947),
  (87, 349, 523, 1567),
  (88, 89, 353, 617),
  (89, 179, 1069, 2137),
  (90, 181, 271, 541),
  (91, 547, 911, 1093),
  (92, 277, 461, 829),
  (93, 373, 1117, 1303),
  (94, 283, 659, 941),
  (95, 191, 571, 761),
  (96, 97, 193, 577),
  (97, 389, 971, 1553),
  (98, 197, 491, 883),
  (99, 199, 397, 991),
  (100, 101, 401, 601),
  (101, 607, 809, 1213),
  (102, 103, 307, 409),
  (103, 619, 1031, 1237),
  (104, 313, 521, 937),
  (105, 211, 421, 631),
  (106, 107, 743, 1061),
  (107, 643, 857, 1499),
  (108, 109, 433, 541),
  (109, 1091, 2399, 2617),
  (110, 331, 661, 881),
  (111, 223, 1777, 1999),
  (112, 113, 337, 449),
  (113, 227, 1583, 2713),
  (114, 229, 457, 571),
  (115, 461, 691, 1151),
  (116, 233, 349, 929),
  (117, 937, 1171, 1873),
  (118, 709, 827, 1063),
  (119, 239, 953, 1429),
  (120, 241, 601, 1201),
  (121, 727, 1453, 2179),
  (122, 367, 733, 977),
  (123, 739, 1231, 1723),
  (124, 373, 1117, 1489),
  (125, 251, 751, 2251),
  (372, 373, 1117, 1489)]

def tri (j : ℕ) : ℕ × ℕ × ℕ := (L.lookup j).getD (0, 0, 0)

def cls (j : ℕ) : Bool :=
  if j % 2 = 1 ∧ 3 ≤ j then
    exactOK j (tri j).1 (tri j).2.1 (tri j).2.2 && noEarlier j (tri j).1 (tri j).2.1 (tri j).2.2
  else if j % 4 = 2 ∧ 6 ≤ j then true
  else exactOK j (tri j).1 (tri j).2.1 (tri j).2.2 && noOther j (tri j).1 (tri j).2.1 (tri j).2.2

theorem bigcheck : (List.range 124).all (fun j => j == 0 || cls j) = true ∧ exactOK 124 373 1117 1489 = true ∧
    noEarlier 124 373 1117 1489 = true ∧ exactOK 372 373 1117 1489 = true ∧
    exactOK 125 251 751 2251 = true := by
  decide +kernel

theorem S_iff (j : ℕ) (hj : j < 124) : IsFirstRepeat j ↔ (j % 2 = 1 ∧ 3 ≤ j) := by
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · subst h0; simp [IsFirstRepeat]
  have hc : cls j = true := by
    have := bigcheck.1
    rw [List.all_eq_true] at this
    have h := this j (List.mem_range.mpr hj)
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · omega
    · exact h
  unfold cls at hc
  split_ifs at hc with h1 h2
  · simp only [Bool.and_eq_true] at hc
    refine ⟨fun _ => h1, fun _ => ⟨hpos, ⟨2 * j, by omega, A_odd h1.1 h1.2⟩, ?_⟩⟩
    have ha := (exactOK_sound hpos hc.1).1
    exact noEarlier_sound hpos hc.1 hc.2
  · refine ⟨fun h => ?_, fun h => absurd h h1⟩
    exfalso
    obtain ⟨-, -, h3⟩ := h
    have e : j = 2 * (j / 2) := by omega
    apply h3 (j / 2) (by omega) (by omega)
    conv_rhs => rw [e]
    exact (A_odd (by omega) (by omega)).symm
  · simp only [Bool.and_eq_true] at hc
    refine ⟨fun h => ?_, fun h => absurd h h1⟩
    exfalso
    obtain ⟨-, ⟨i, hi, hA⟩, -⟩ := h
    exact noOther_sound hpos hc.1 hc.2 i (by omega) (by omega) hA

theorem S124 : IsFirstRepeat 124 := by
  obtain ⟨-, h1, h2, h3, h4⟩ := bigcheck
  refine ⟨by norm_num, ⟨372, by norm_num, ?_⟩, noEarlier_sound (by norm_num) h1 h2⟩
  rw [(exactOK_sound (by norm_num) h3).1, (exactOK_sound (by norm_num) h1).1]

open Classical in
theorem count124 : Nat.count IsFirstRepeat 124 = 61 := by
  rw [Nat.count_eq_card_filter_range]
  rw [Finset.filter_congr (fun x hx => S_iff x (Finset.mem_range.mp hx))]
  decide

theorem nth61 : Nat.nth IsFirstRepeat 61 = 124 := by
  classical
  have h := Nat.nth_count S124
  rw [count124] at h
  exact h

end OMA.P_oeis_a194263

open OMA.P_oeis_a194263 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a194263.main) := by
  intro h
  have h62 := h 62 (by norm_num)
  unfold OMA.S_oeis_a194263.a at h62
  rw [show (62 : ℕ) - 1 = 61 from rfl, nth61, show 2 * 62 + 1 = 125 from rfl] at h62
  obtain ⟨-, h1, -, -, h4⟩ := bigcheck
  rw [(exactOK_sound (by norm_num) h1).1, (exactOK_sound (by norm_num) h4).1] at h62
  norm_num at h62
