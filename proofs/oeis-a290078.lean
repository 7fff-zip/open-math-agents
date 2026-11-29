import OMAStatements.S_oeis_a290078
import Mathlib

open OMA.S_oeis_a290078

theorem OMA.F_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    A235027 (a * b) = A235027 a * A235027 b := by
  unfold OMA.S_oeis_a290078.A235027
  rw [((Nat.perm_primeFactorsList_mul ha hb).map revP).prod_eq, List.map_append, List.prod_append]

theorem OMA.F_prime {q : ℕ} (hq : q.Prime) : A235027 q = revP q := by
  unfold OMA.S_oeis_a290078.A235027
  rw [Nat.primeFactorsList_prime hq]
  simp

theorem OMA.F_one : A235027 1 = 1 := by
  simp [OMA.S_oeis_a290078.A235027]

theorem OMA.revP_lt {q : ℕ} (hq : q ≠ 0) : revP q < 2 * q := by
  unfold OMA.S_oeis_a290078.revP
  split_ifs with h
  · omega
  · calc Nat.ofDigits 2 (Nat.digits 2 q).reverse
        < 2 ^ (Nat.digits 2 q).reverse.length :=
          Nat.ofDigits_lt_base_pow_length (by norm_num)
            (fun x hx => Nat.digits_lt_base (by norm_num) (List.mem_reverse.mp hx))
      _ = 2 ^ (Nat.digits 2 q).length := by rw [List.length_reverse]
      _ ≤ 2 * q := Nat.base_pow_length_digits_le 2 q (by norm_num) hq

theorem OMA.small_check : ∀ q < 1350, 2 ≤ q →
    (([2,3,5,7,11,13,17,19,23,29,31,37].any fun l => decide (q % l = 0) && decide (l ≠ q)) ||
     ([11,19,67,71,263,271].contains q) ||
     ([((1:ℕ),(1:ℕ)),(19,25),(71,113),(263,449),(781,1469)].any
        fun m => decide (m.1 < q) && decide (revP q * m.1 ≤ m.2 * q))) = true := by
  decide +kernel

theorem OMA.wit :
    ([((1:ℕ),(1:ℕ)),(19,25),(71,113),(263,449),(781,1469),(1349,2825)].all
      fun m => decide (1 ≤ m.1) && decide (A235027 m.1 = m.2)) = true := by
  decide +kernel

theorem OMA.dom {q : ℕ} (hq : q.Prime) (h6 : q ∉ ({11, 19, 67, 71, 263, 271} : Set ℕ)) :
    ∃ m, 1 ≤ m ∧ m < q ∧ revP q * m ≤ A235027 m * q := by
  have hw := OMA.wit
  rw [List.all_eq_true] at hw
  by_cases hbig : 1350 ≤ q
  · have h1 := hw (1349, 2825) (by simp)
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h1
    refine ⟨1349, by norm_num, by omega, ?_⟩
    rw [h1.2]
    have := OMA.revP_lt hq.ne_zero
    omega
  · have hc := OMA.small_check q (by omega) hq.two_le
    rw [Bool.or_eq_true, Bool.or_eq_true] at hc
    rcases hc with (h1 | h2) | h3
    · rw [List.any_eq_true] at h1
      obtain ⟨l, hl, hl2⟩ := h1
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hl2
      rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero hl2.1) with h | h
      · subst h
        exact absurd hl (by decide)
      · exact absurd h hl2.2
    · exact absurd (by simpa using h2) h6
    · rw [List.any_eq_true] at h3
      obtain ⟨m, hm, hm2⟩ := h3
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hm2
      have h1 := hw m (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
        tauto)
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h1
      exact ⟨m.1, h1.1, hm2.1, by rw [h1.2]; exact hm2.2⟩

theorem OMA.rec_factors {n : ℕ} (hn : IsRec n) {q : ℕ} (hq : q.Prime) (hqn : q ∣ n) :
    q ∈ ({11, 19, 67, 71, 263, 271} : Set ℕ) := by
  by_contra h6
  obtain ⟨m, hm1, hmq, hle⟩ := OMA.dom hq h6
  obtain ⟨t, rfl⟩ := hqn
  have ht : t ≠ 0 := by
    rintro rfl
    have := hn.1
    simp at this
  have hm0 : m ≠ 0 := by omega
  have hlt : m * t < q * t := Nat.mul_lt_mul_of_pos_right hmq (Nat.pos_of_ne_zero ht)
  have h1 : 1 ≤ m * t := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hm0 ht)
  have key := hn.2 (m * t) h1 hlt
  rw [OMA.F_mul hm0 ht, OMA.F_mul hq.ne_zero ht, OMA.F_prime hq] at key
  have p1 : (0:ℚ) < ((m * t : ℕ) : ℚ) := by exact_mod_cast h1
  have p2 : (0:ℚ) < ((q * t : ℕ) : ℚ) := by
    have : 0 < q * t := Nat.mul_pos hq.pos (Nat.pos_of_ne_zero ht)
    exact_mod_cast this
  rw [div_lt_div_iff₀ p1 p2] at key
  have h2 : A235027 m * A235027 t * (q * t) < revP q * A235027 t * (m * t) := by
    exact_mod_cast key
  have h3 : revP q * A235027 t * (m * t) ≤ A235027 m * A235027 t * (q * t) := by
    calc revP q * A235027 t * (m * t) = (revP q * m) * (A235027 t * t) := by ring
      _ ≤ (A235027 m * q) * (A235027 t * t) := Nat.mul_le_mul_right _ hle
      _ = A235027 m * A235027 t * (q * t) := by ring
  omega

theorem OMA.rec_one : IsRec 1 := ⟨le_refl 1, fun m h1 h2 => by omega⟩

theorem OMA.exists_rec_ge : ∀ n0 : ℕ, 1 ≤ n0 →
    ∃ r, IsRec r ∧ (A235027 n0 : ℚ) / n0 ≤ (A235027 r : ℚ) / r := by
  intro n0
  induction n0 using Nat.strong_induction_on with
  | _ n0 ih =>
    intro h1
    by_cases hr : IsRec n0
    · exact ⟨n0, hr, le_refl _⟩
    · unfold OMA.S_oeis_a290078.IsRec at hr
      push Not at hr
      obtain ⟨m, hm1, hmn, hle⟩ := hr h1
      obtain ⟨r, hr1, hr2⟩ := ih m hmn hm1
      exact ⟨r, hr1, le_trans hle hr2⟩

theorem OMA.rec_infinite : Set.Infinite {n : ℕ | IsRec n} := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨N, hN⟩
  classical
  have h1N : 1 ≤ N := hN OMA.rec_one
  have hrec : IsRec (Nat.findGreatest IsRec N) := Nat.findGreatest_spec h1N OMA.rec_one
  have hmax : ∀ s, IsRec s → s ≤ Nat.findGreatest IsRec N :=
    fun s hs => Nat.le_findGreatest (hN hs) hs
  generalize Nat.findGreatest IsRec N = r at hrec hmax
  have hr1 : 1 ≤ r := hrec.1
  have hrq : (0:ℚ) < (r:ℚ) := by exact_mod_cast hr1
  have hfpos : (0:ℚ) < (A235027 r : ℚ) / r := by
    rcases Nat.eq_or_lt_of_le hr1 with h | h
    · rw [← h, OMA.F_one]; norm_num
    · have := hrec.2 1 le_rfl h
      rw [OMA.F_one] at this
      have h0 : (0:ℚ) < ((1:ℕ):ℚ) / ((1:ℕ):ℚ) := by norm_num
      exact lt_trans h0 this
  have hFr : (0:ℚ) < (A235027 r : ℚ) := by
    by_contra hneg
    push Not at hneg
    have : (A235027 r : ℚ) / r ≤ 0 := div_nonpos_of_nonpos_of_nonneg hneg hrq.le
    linarith
  obtain ⟨s, hs, hsle⟩ := OMA.exists_rec_ge (r * 11) (by omega)
  have h13 : revP 11 = 13 := by decide +kernel
  have hF : A235027 (r * 11) = A235027 r * 13 := by
    rw [OMA.F_mul (by omega) (by norm_num), OMA.F_prime (q := 11) (by norm_num), h13]
  have hsr : s ≤ r := hmax s hs
  have hfs : (A235027 s : ℚ) / s ≤ (A235027 r : ℚ) / r := by
    rcases Nat.eq_or_lt_of_le hsr with h | h
    · rw [h]
    · exact le_of_lt (hrec.2 s hs.1 h)
  have hbig : (A235027 r : ℚ) / r < (A235027 (r * 11) : ℚ) / ((r * 11 : ℕ) : ℚ) := by
    rw [hF]
    push_cast
    rw [div_lt_div_iff₀ hrq (by positivity)]
    nlinarith [mul_pos hFr hrq]
  linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a290078.main := by
  intro k _
  have hrec : IsRec (a k) := Nat.nth_mem_of_infinite OMA.rec_infinite (k - 1)
  have hn : a k ≠ 0 := by have := hrec.1; omega
  rw [← Nat.prod_primeFactorsList hn]
  apply Submonoid.list_prod_mem
  intro q hq
  apply Submonoid.subset_closure
  exact OMA.rec_factors hrec (Nat.prime_of_mem_primeFactorsList hq)
    (Nat.dvd_of_mem_primeFactorsList hq)
