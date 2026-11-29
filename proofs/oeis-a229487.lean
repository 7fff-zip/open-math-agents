import OMAStatements.S_oeis_a229487
import Mathlib

namespace OMA.P_oeis_a229487
open OMA.S_oeis_a229487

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


def dl (m : ℕ) : ℕ → ℕ → List ℕ
  | _, 0 => []
  | d, fuel + 1 => if m < d * d then [] else
      (if m % d = 0 then [d, m / d] else []) ++ dl m (d + 1) fuel

theorem dl_mem (m : ℕ) : ∀ fuel a t, a ≤ t → t * t ≤ m → t < a + fuel → m % t = 0 →
    t ∈ dl m a fuel ∧ m / t ∈ dl m a fuel := by
  intro fuel
  induction fuel with
  | zero => intro a t h1 _ h3; omega
  | succ f ih =>
    intro a t h1 h2 h3 h4
    have hle : a * a ≤ t * t := Nat.mul_le_mul h1 h1
    simp only [dl]
    rw [if_neg (by omega)]
    rcases Nat.eq_or_lt_of_le h1 with h5 | h5
    · subst h5
      rw [if_pos h4]
      simp
    · obtain ⟨i1, i2⟩ := ih (a + 1) t (by omega) h2 (by omega) h4
      exact ⟨List.mem_append_right _ i1, List.mem_append_right _ i2⟩

def divL (m : ℕ) : List ℕ := dl m 1 m

theorem divL_mem {m d : ℕ} (hm : 0 < m) (hd : d ∣ m) : d ∈ divL m := by
  obtain ⟨e, he⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at he; omega)
  have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at he; omega)
  by_cases h : d * d ≤ m
  · have hdl : d ≤ d * d := Nat.le_mul_of_pos_right d hd0
    exact (dl_mem m m 1 d (by omega) h (by omega) (by rw [he]; simp)).1
  · have h2 : e * e ≤ m := by
      by_contra h3
      have : m * m < (d * d) * (e * e) := Nat.mul_lt_mul'' (by omega) (by omega)
      rw [he] at this
      nlinarith
    have hel : e ≤ e * e := Nat.le_mul_of_pos_right e he0
    have h5 := (dl_mem m m 1 e (by omega) h2 (by omega) (by rw [he]; simp)).2
    have h6 : m / e = d := by rw [he, Nat.mul_div_cancel _ he0]
    rw [h6] at h5
    exact h5

def Q (m : ℕ) : List ℕ := (((divL m).filter (fun d => isP (d + 1))).map (· + 1)).dedup

theorem Q_mem {m q : ℕ} (hm : 0 < m) (hq : q.Prime) (hd : q - 1 ∣ m) : q ∈ Q m := by
  unfold Q
  rw [List.mem_dedup, List.mem_map]
  refine ⟨q - 1, ?_, by have := hq.two_le; omega⟩
  rw [List.mem_filter]
  refine ⟨divL_mem hm hd, ?_⟩
  rw [show q - 1 + 1 = q by have := hq.two_le; omega, isP_iff]
  exact hq

theorem Q_prime {m q : ℕ} (h : q ∈ Q m) : q.Prime := by
  unfold Q at h
  rw [List.mem_dedup, List.mem_map] at h
  obtain ⟨d, hd, rfl⟩ := h
  rw [List.mem_filter] at hd
  exact (isP_iff _).mp hd.2

def loopE (g : ℕ → List ℕ) (q r : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | _, _, 0 => []
  | qe, c, fuel + 1 =>
    if r % c = 0 then (g (r / c)).map (qe * ·) ++ loopE g q r (qe * q) (c * q) fuel else []

def srch : List ℕ → ℕ → List ℕ
  | [], r => if r = 1 then [1] else []
  | q :: L, r => srch L r ++ loopE (srch L) q r q (q - 1) r

theorem loopE_mem (g : ℕ → List ℕ) (q r e y : ℕ) (hy : y ∈ g (r / ((q - 1) * q ^ (e - 1))))
    (hd : (q - 1) * q ^ (e - 1) ∣ r) :
    ∀ fuel j, 1 ≤ j → j ≤ e → e < j + fuel →
      q ^ e * y ∈ loopE g q r (q ^ j) ((q - 1) * q ^ (j - 1)) fuel := by
  intro fuel
  induction fuel with
  | zero => intro j _ _ h; omega
  | succ f ih =>
    intro j h1 h2 h3
    simp only [loopE]
    have hdj : (q - 1) * q ^ (j - 1) ∣ r :=
      dvd_trans (Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow q (by omega))) hd
    rw [if_pos (Nat.mod_eq_zero_of_dvd hdj)]
    rcases Nat.eq_or_lt_of_le h2 with h4 | h4
    · subst h4
      exact List.mem_append_left _ (List.mem_map.mpr ⟨y, hy, rfl⟩)
    · apply List.mem_append_right
      have := ih (j + 1) (by omega) (by omega) (by omega)
      rwa [show q ^ (j + 1) = q ^ j * q by ring, show j + 1 - 1 = (j - 1) + 1 by omega,
        pow_succ, ← mul_assoc] at this

theorem loopE_sound (g : ℕ → List ℕ) (q r x : ℕ) : ∀ fuel j, 1 ≤ j →
    x ∈ loopE g q r (q ^ j) ((q - 1) * q ^ (j - 1)) fuel →
    ∃ e, 1 ≤ e ∧ (q - 1) * q ^ (e - 1) ∣ r ∧ ∃ y ∈ g (r / ((q - 1) * q ^ (e - 1))), x = q ^ e * y := by
  intro fuel
  induction fuel with
  | zero => intro j _ h; simp [loopE] at h
  | succ f ih =>
    intro j h1 h
    simp only [loopE] at h
    split_ifs at h with hr
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
        exact ⟨j, h1, Nat.dvd_of_mod_eq_zero hr, y, hy, rfl⟩
      · apply ih (j + 1) (by omega)
        rwa [show q ^ (j + 1) = q ^ j * q by ring, show j + 1 - 1 = (j - 1) + 1 by omega,
          pow_succ, ← mul_assoc]
    · simp at h

theorem totient_split {q e y : ℕ} (hq : q.Prime) (he : 1 ≤ e) (hy : ¬ q ∣ y) :
    Nat.totient (q ^ e * y) = (q - 1) * q ^ (e - 1) * Nat.totient y := by
  have hc : Nat.Coprime (q ^ e) y := Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hq).mpr hy)
  rw [Nat.totient_mul hc, Nat.totient_prime_pow hq (by omega)]
  ring

theorem srch_complete : ∀ (L : List ℕ) (x : ℕ), x ≠ 0 → (∀ q ∈ L, q.Prime) →
    (∀ p, p.Prime → p ∣ x → p ∈ L) → x ∈ srch L (Nat.totient x) := by
  intro L
  induction L with
  | nil =>
    intro x hx _ hp
    have : x = 1 := by
      by_contra h1
      exact absurd (hp _ (Nat.minFac_prime h1) (Nat.minFac_dvd x)) (by simp)
    subst this
    simp [srch]
  | cons q L ih =>
    intro x hx hL hp
    have hq : q.Prime := hL q (by simp)
    simp only [srch]
    by_cases hqx : q ∣ x
    · apply List.mem_append_right
      obtain ⟨e, y, hy, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hx q hq.one_lt.ne'
      have he : 1 ≤ e := by
        rcases Nat.eq_zero_or_pos e with h | h
        · subst h; simp at hqx; exact absurd hqx hy
        · exact h
      have hy0 : y ≠ 0 := by rintro rfl; simp at hx
      have hyL : y ∈ srch L (Nat.totient y) := by
        apply ih y hy0 (fun q' hq' => hL q' (by simp [hq']))
        intro p hpp hpy
        have := hp p hpp (dvd_mul_of_dvd_right hpy _)
        rcases List.mem_cons.mp this with h | h
        · subst h; exact absurd hpy hy
        · exact h
      rw [totient_split hq he hy]
      have hpos : 0 < (q - 1) * q ^ (e - 1) := Nat.mul_pos (by have := hq.two_le; omega)
        (pow_pos hq.pos _)
      have hdiv : (q - 1) * q ^ (e - 1) * Nat.totient y / ((q - 1) * q ^ (e - 1)) = Nat.totient y :=
        Nat.mul_div_cancel_left _ hpos
      have hm := loopE_mem (srch L) q ((q - 1) * q ^ (e - 1) * Nat.totient y) e y (by rw [hdiv]; exact hyL)
        (Dvd.intro _ rfl) ((q - 1) * q ^ (e - 1) * Nat.totient y) 1 le_rfl he (by
          have h1 : q ^ (e - 1) ≤ (q - 1) * q ^ (e - 1) * Nat.totient y := by
            have := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hy0)
            have h2 : 1 ≤ q - 1 := by have := hq.two_le; omega
            calc q ^ (e - 1) = 1 * q ^ (e - 1) * 1 := by ring
              _ ≤ (q - 1) * q ^ (e - 1) * Nat.totient y := Nat.mul_le_mul (Nat.mul_le_mul h2 le_rfl) this
          have h3 : e - 1 < q ^ (e - 1) := Nat.lt_pow_self hq.one_lt
          omega)
      simpa using hm
    · apply List.mem_append_left
      apply ih x hx (fun q' hq' => hL q' (by simp [hq']))
      intro p hpp hpx
      rcases List.mem_cons.mp (hp p hpp hpx) with h | h
      · subst h; exact absurd hpx hqx
      · exact h

theorem srch_sound : ∀ (L : List ℕ) (r x : ℕ), L.Nodup → (∀ q ∈ L, q.Prime) →
    x ∈ srch L r → Nat.totient x = r ∧ x ≠ 0 ∧ ∀ p, p.Prime → p ∣ x → p ∈ L := by
  intro L
  induction L with
  | nil =>
    intro r x _ _ h
    simp only [srch] at h
    split_ifs at h with hr
    · simp at h; subst h; subst hr
      refine ⟨by simp, by simp, fun p hp hd => ?_⟩
      exact absurd (Nat.le_of_dvd one_pos hd) (by have := hp.two_le; omega)
    · simp at h
  | cons q L ih =>
    intro r x hnd hL h
    have hq : q.Prime := hL q (by simp)
    have hqL : q ∉ L := (List.nodup_cons.mp hnd).1
    have hL' : ∀ q' ∈ L, q'.Prime := fun q' hq' => hL q' (by simp [hq'])
    simp only [srch] at h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨h1, h2, h3⟩ := ih r x (List.nodup_cons.mp hnd).2 hL' h
      exact ⟨h1, h2, fun p hp hd => List.mem_cons_of_mem _ (h3 p hp hd)⟩
    · have h' : x ∈ loopE (srch L) q r (q ^ 1) ((q - 1) * q ^ (1 - 1)) r := by simpa using h
      obtain ⟨e, he, hd, y, hy, rfl⟩ := loopE_sound (srch L) q r x r 1 le_rfl h'
      obtain ⟨h1, h2, h3⟩ := ih _ y (List.nodup_cons.mp hnd).2 hL' hy
      have hqy : ¬ q ∣ y := fun hd' => hqL (h3 q hq hd')
      refine ⟨?_, mul_ne_zero (pow_ne_zero _ hq.ne_zero) h2, ?_⟩
      · rw [totient_split hq he hqy, h1, Nat.mul_div_cancel' hd]
      · intro p hp hd'
        rcases (Nat.Prime.dvd_mul hp).mp hd' with h4 | h4
        · rw [(Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h4)]; simp
        · exact List.mem_cons_of_mem _ (h3 p hp h4)

theorem f_pre {x y : ℕ} (hy : 2 ≤ y) (h : f x = y) : x ∈ srch (Q (y - 1)) (y - 1) := by
  unfold f at h
  have hx : x ≠ 0 := by rintro rfl; simp at h; omega
  have ht : Nat.totient x = y - 1 := by omega
  rw [← ht]
  apply srch_complete _ x hx (fun q hq => Q_prime hq)
  intro p hp hpx
  apply Q_mem (by omega) hp
  rw [← Nat.totient_prime hp]
  exact Nat.totient_dvd_of_dvd hpx

def chainOK : List ℕ → Bool
  | [] => false
  | [_] => true
  | a :: b :: rest => decide (2 ≤ b) && (srch (Q (b - 1)) (b - 1)).contains a && chainOK (b :: rest)

theorem chainOK_sound : ∀ (c : List ℕ) (a : ℕ), chainOK (a :: c) = true →
    ∃ k, f^[k] a = (a :: c).getLast (by simp) := by
  intro c
  induction c with
  | nil => intro a _; exact ⟨0, rfl⟩
  | cons b rest ih =>
    intro a h
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
    obtain ⟨⟨h1, h3⟩, h4⟩ := h
    have hfa : f a = b := by
      obtain ⟨t, -, -⟩ := srch_sound _ _ _ (List.nodup_dedup _) (fun q hq => Q_prime hq) h3
      unfold f; omega
    obtain ⟨k, hk⟩ := ih b h4
    refine ⟨k + 1, ?_⟩
    rw [Function.iterate_succ_apply, hfa, hk]
    simp

def cntP (n : ℕ) : ℕ := ((List.range n).filter isP).length

theorem count_eq (n : ℕ) : Nat.count Nat.Prime n = cntP n := by
  induction n with
  | zero => simp [cntP]
  | succ n ih =>
    rw [Nat.count_succ, ih, cntP, cntP, List.range_succ, List.filter_append, List.length_append]
    congr 1
    by_cases h : n.Prime
    · have h' := (isP_iff n).mpr h
      simp [h, h']
    · have h' : isP n = false := by
        cases hh : isP n
        · rfl
        · exact absurd ((isP_iff n).mp hh) h
      simp [h, h']

def D : List (ℕ × ℕ × List ℕ × List ℕ) :=
  [(2, 2, [0, 1, 2], [2]),
   (3, 6, [3, 4, 6], [6, 3]),
   (5, 12, [5, 8, 10, 12], [12, 5]),
   (7, 30, [7, 9, 14, 15, 16, 18, 20, 24, 30], [30, 9, 7]),
   (11, 22, [11, 22], [22, 11]),
   (13, 138, [13, 21, 25, 26, 28, 33, 35, 36, 39, 42, 44, 45, 50, 51, 52, 56, 64, 66, 68, 69, 70, 72, 78, 80, 84, 90, 92, 96, 102, 120, 138], [138, 45, 25, 21, 13]),
   (17, 60, [17, 32, 34, 40, 48, 60], [60, 17]),
   (19, 54, [19, 27, 38, 54], [54, 19]),
   (23, 46, [23, 46], [46, 23]),
   (29, 58, [29, 58], [58, 29]),
   (31, 62, [31, 62], [62, 31]),
   (37, 174, [37, 57, 63, 74, 76, 87, 108, 114, 116, 126, 174], [174, 57, 37]),
   (41, 498, [41, 55, 75, 81, 82, 88, 100, 110, 123, 132, 150, 162, 164, 165, 176, 200, 220, 246, 249, 264, 300, 330, 332, 498], [498, 165, 81, 55, 41]),
   (43, 510, [43, 49, 65, 85, 86, 98, 104, 105, 112, 128, 129, 130, 136, 140, 144, 147, 156, 159, 160, 168, 170, 172, 180, 192, 196, 204, 210, 212, 240, 255, 256, 258, 272, 294, 318, 320, 340, 384, 408, 480, 510], [510, 129, 85, 65, 49, 43]),
   (47, 94, [47, 94], [94, 47]),
   (53, 106, [53, 106], [106, 53]),
   (59, 118, [59, 118], [118, 59]),
   (61, 4314, [61, 77, 93, 99, 122, 124, 141, 154, 186, 188, 198, 213, 282, 284, 321, 425, 426, 428, 535, 561, 615, 642, 656, 704, 725, 748, 800, 820, 843, 850, 856, 880, 957, 984, 1056, 1065, 1070, 1122, 1124, 1136, 1200, 1230, 1276, 1284, 1320, 1420, 1437, 1450, 1686, 1704, 1914, 1916, 2130, 2157, 2874, 2876, 4314], [4314, 1437, 957, 561, 321, 213, 141, 93, 61]),
   (67, 134, [67, 134], [134, 67]),
   (71, 142, [71, 142], [142, 71]),
   (73, 1038, [73, 91, 95, 111, 117, 121, 135, 143, 146, 148, 152, 155, 175, 177, 182, 183, 190, 216, 222, 225, 228, 231, 234, 236, 242, 244, 248, 252, 267, 270, 286, 308, 310, 339, 345, 350, 354, 356, 366, 368, 372, 396, 435, 450, 452, 460, 462, 464, 519, 534, 552, 580, 678, 690, 692, 696, 870, 1038], [1038, 345, 177, 117, 73]),
   (79, 158, [79, 158], [158, 79]),
   (83, 166, [83, 166], [166, 83]),
   (89, 276, [89, 115, 178, 184, 230, 276], [276, 89]),
   (97, 420, [97, 119, 153, 194, 195, 208, 224, 238, 260, 280, 288, 306, 312, 336, 360, 390, 420], [420, 97]),
   (101, 250, [101, 125, 202, 250], [250, 101]),
   (103, 206, [103, 206], [206, 103]),
   (107, 214, [107, 214], [214, 107]),
   (109, 750, [109, 133, 161, 171, 187, 189, 201, 205, 207, 218, 266, 268, 275, 303, 309, 322, 324, 328, 342, 352, 374, 375, 378, 400, 402, 404, 410, 412, 414, 440, 492, 500, 528, 550, 600, 606, 618, 660, 750], [750, 201, 133, 109]),
   (113, 1758, [113, 145, 185, 219, 226, 232, 235, 273, 285, 289, 290, 292, 296, 304, 315, 323, 348, 364, 365, 370, 376, 380, 411, 432, 438, 444, 455, 456, 459, 468, 470, 504, 540, 546, 548, 555, 564, 570, 578, 584, 585, 592, 608, 630, 646, 728, 730, 740, 760, 822, 864, 876, 879, 888, 910, 912, 918, 936, 1008, 1080, 1092, 1110, 1140, 1170, 1172, 1260, 1758], [1758, 585, 289, 273, 145, 113]),
   (127, 254, [127, 254], [254, 127]),
   (131, 262, [131, 262], [262, 131]),
   (137, 274, [137, 274], [274, 137]),
   (139, 278, [139, 278], [278, 139]),
   (149, 298, [149, 298], [298, 149]),
   (151, 302, [151, 302], [302, 151]),
   (157, 1182, [157, 169, 203, 215, 237, 245, 261, 314, 316, 338, 344, 392, 393, 406, 430, 474, 490, 516, 522, 524, 588, 591, 786, 788, 1182], [1182, 393, 261, 169, 157]),
   (163, 486, [163, 243, 326, 486], [486, 163]),
   (167, 334, [167, 334], [334, 167]),
   (173, 346, [173, 346], [346, 173]),
   (179, 358, [179, 358], [358, 179]),
   (181, 6360, [181, 209, 217, 247, 259, 265, 279, 297, 299, 327, 333, 335, 351, 362, 399, 405, 418, 424, 434, 436, 447, 483, 494, 501, 518, 530, 532, 536, 558, 594, 596, 598, 625, 636, 644, 648, 654, 666, 668, 670, 684, 689, 702, 753, 756, 785, 798, 804, 810, 828, 845, 865, 894, 939, 949, 966, 985, 1002, 1004, 1079, 1113, 1185, 1235, 1250, 1252, 1256, 1264, 1295, 1299, 1352, 1377, 1378, 1384, 1443, 1484, 1506, 1533, 1570, 1576, 1580, 1635, 1665, 1671, 1690, 1730, 1732, 1743, 1744, 1755, 1779, 1878, 1884, 1896, 1898, 1908, 1924, 1970, 1976, 1995, 2028, 2044, 2072, 2076, 2128, 2158, 2180, 2226, 2228, 2235, 2324, 2364, 2370, 2372, 2384, 2470, 2590, 2592, 2595, 2598, 2616, 2628, 2660, 2664, 2703, 2736, 2754, 2768, 2808, 2886, 2964, 2980, 2988, 3024, 3066, 3108, 3192, 3240, 3270, 3276, 3330, 3342, 3392, 3420, 3460, 3486, 3510, 3558, 3576, 3604, 3780, 3990, 4152, 4240, 4470, 5088, 5190, 5406, 6360], [6360, 1665, 865, 689, 625, 501, 333, 217, 181]),
   (191, 382, [191, 382], [382, 191]),
   (193, 1614, [193, 221, 253, 291, 301, 341, 357, 363, 381, 386, 387, 388, 416, 441, 442, 448, 453, 476, 484, 506, 508, 520, 537, 560, 573, 575, 576, 582, 602, 604, 605, 612, 624, 672, 681, 682, 714, 716, 720, 726, 759, 762, 764, 774, 780, 807, 840, 882, 906, 908, 968, 1012, 1074, 1076, 1146, 1150, 1210, 1362, 1452, 1518, 1614], [1614, 537, 357, 193]),
   (197, 394, [197, 394], [394, 197]),
   (199, 398, [199, 398], [398, 199]),
   (211, 422, [211, 422], [422, 211]),
   (223, 446, [223, 446], [446, 223]),
   (227, 454, [227, 454], [454, 227]),
   (229, 458, [229, 458], [458, 229]),
   (233, 5898, [233, 295, 343, 361, 403, 407, 427, 466, 472, 475, 543, 549, 590, 627, 651, 675, 686, 693, 708, 722, 724, 806, 814, 836, 854, 868, 950, 1041, 1086, 1098, 1116, 1188, 1254, 1302, 1325, 1350, 1386, 1388, 1563, 1749, 1965, 2082, 2084, 2096, 2332, 2620, 2650, 2949, 3126, 3144, 3498, 3930, 3932, 5898], [5898, 1965, 1041, 693, 361, 343, 295, 233]),
   (239, 478, [239, 478], [478, 239]),
   (241, 54582, [241, 287, 305, 325, 369, 385, 429, 465, 482, 485, 488, 489, 495, 496, 513, 525, 567, 572, 574, 579, 595, 610, 616, 620, 650, 652, 663, 699, 700, 705, 732, 738, 744, 752, 765, 770, 771, 772, 776, 789, 792, 832, 858, 884, 885, 896, 900, 924, 930, 932, 940, 944, 952, 970, 972, 978, 990, 1024, 1026, 1028, 1040, 1050, 1052, 1059, 1088, 1120, 1128, 1134, 1149, 1152, 1158, 1164, 1173, 1180, 1190, 1224, 1248, 1280, 1326, 1329, 1335, 1344, 1360, 1398, 1410, 1412, 1416, 1424, 1428, 1440, 1472, 1530, 1532, 1536, 1542, 1560, 1564, 1578, 1632, 1680, 1761, 1770, 1772, 1780, 1840, 1920, 2040, 2057, 2118, 2136, 2208, 2225, 2298, 2346, 2348, 2505, 2643, 2658, 2670, 2672, 2760, 2785, 2829, 2937, 3029, 3340, 3522, 3524, 3772, 3795, 3835, 3872, 3916, 4008, 4048, 4114, 4450, 4456, 4600, 4840, 4893, 5010, 5060, 5235, 5286, 5570, 5584, 5658, 5808, 5874, 6058, 6072, 6136, 6195, 6524, 6608, 6684, 6900, 6980, 7260, 7341, 7590, 7670, 8260, 8376, 8388, 8496, 9204, 9786, 9788, 9912, 10470, 10620, 11013, 12390, 14682, 14684, 16521, 20675, 22026, 22028, 27291, 33042, 36388, 41350, 54582], [54582, 16521, 11013, 7341, 4893, 2785, 2225, 1761, 1173, 705, 369, 241])]

def okTree (p v : ℕ) (T c : List ℕ) : Bool :=
  T.contains p && T.all (fun x => decide (x ≤ v)) &&
    T.all (fun y => if y = 0 then true else if y = 1 then T.contains 0 else
      (srch (Q (y - 1)) (y - 1)).all (fun x => T.contains x)) &&
    (c.head? == some v) && (c.getLast? == some p) && chainOK c

def okAll : Bool :=
  D.length == 53 && (List.range 53).all (fun i =>
    let e := D.getD i (0, 0, [], [])
    okTree e.1 e.2.1 e.2.2.1 e.2.2.2 && e.2.1 == vals.getD i 0 && isP e.1 && cntP e.1 == i)

theorem okAll_true : okAll = true := by decide +kernel

end OMA.P_oeis_a229487

namespace OMA.P_oeis_a229487
open OMA.S_oeis_a229487

theorem closure_mem (p v : ℕ) (T c : List ℕ) (h : okTree p v T c = true) :
    ∀ k x, f^[k] x = p → x ∈ T := by
  unfold okTree at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, -⟩, h3⟩, -⟩, -⟩, -⟩ := h
  intro k
  induction k with
  | zero => intro x hx; simp at hx; rw [hx]; exact h1
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply] at hx
    have hy := ih (f x) hx
    have hc := h3 (f x) hy
    have hf1 : f x ≠ 0 := by unfold f; omega
    rw [if_neg hf1] at hc
    by_cases h1x : f x = 1
    · rw [if_pos h1x] at hc
      have : x = 0 := by
        unfold f at h1x
        exact Nat.totient_eq_zero.mp (by omega)
      rw [this]; simpa using hc
    · rw [if_neg h1x, List.all_eq_true] at hc
      have := hc x (f_pre (by omega) rfl)
      simpa using this

end OMA.P_oeis_a229487

open OMA.P_oeis_a229487 in
theorem OMA.solution : type_of% @OMA.S_oeis_a229487.main := by
  intro i hi
  have hi' : i < 53 := by simpa [OMA.S_oeis_a229487.vals] using hi
  have h := okAll_true
  unfold okAll at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨-, h⟩ := h
  obtain ⟨⟨⟨hok, hv⟩, hpr⟩, hcnt⟩ := h i hi'
  set e := D.getD i (0, 0, [], [])
  have hp : e.1.Prime := (isP_iff _).mp hpr
  have hnth : Nat.nth Nat.Prime i = e.1 := by
    have hc : Nat.count Nat.Prime e.1 = i := by rw [count_eq]; exact hcnt
    rw [← hc]; exact Nat.nth_count hp
  rw [hnth, ← hv]
  have hcl := closure_mem _ _ _ _ hok
  unfold okTree at hok
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, decide_eq_true_eq,
    beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨-, h2⟩, -⟩, h4⟩, h5⟩, h6⟩ := hok
  refine ⟨?_, ?_⟩
  · obtain ⟨a, rest, hc⟩ : ∃ a rest, e.2.2.2 = a :: rest := by
      cases hh : e.2.2.2 with
      | nil => rw [hh] at h4; simp at h4
      | cons a rest => exact ⟨a, rest, rfl⟩
    rw [hc] at h4 h5 h6
    simp only [List.head?_cons, Option.some.injEq] at h4
    subst h4
    obtain ⟨k, hk⟩ := chainOK_sound rest _ h6
    refine ⟨k, ?_⟩
    rw [hk]
    rw [List.getLast?_eq_some_getLast (by simp)] at h5
    simpa using h5
  · rintro x ⟨k, hk⟩
    exact h2 x (hcl k x hk)
