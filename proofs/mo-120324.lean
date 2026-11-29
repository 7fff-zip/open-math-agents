import OMAStatements.S_mo_120324
import Mathlib

def OMA.sg (s : ℤ) : ℤ := if s % 2 = 0 then 1 else -1

theorem OMA.sg_nat (s : ℕ) : OMA.sg (s : ℤ) = (-1 : ℤ) ^ s := by
  unfold OMA.sg
  rcases Nat.even_or_odd s with h | h
  · rw [h.neg_one_pow, if_pos]
    obtain ⟨r, rfl⟩ := h
    omega
  · rw [h.neg_one_pow, if_neg]
    obtain ⟨r, rfl⟩ := h
    omega

theorem OMA.even_of_eq (n d l s : ℤ)
    (he : 4 * n - 2 * (l * d) - d * d = 2 * (s * (s + 1))) : d % 2 = 0 := by
  have h := Int.mul_emod d d 2
  rcases Int.emod_two_eq_zero_or_one d with h0 | h1
  · exact h0
  · rw [h1] at h
    omega

theorem OMA.bound1 (n d l s : ℤ) (hn : 0 ≤ n) (hd : 1 ≤ d)
    (he : 4 * n - 2 * (l * d) - d * d = 2 * (s * (s + 1))) (hw : -l ≤ s) :
    -(4 * n + 2) ≤ s ∧ s ≤ 4 * n + 2 ∧ -(4 * n + 2) ≤ l ∧ l ≤ 4 * n + 2 := by
  have h1 : 0 ≤ d * (l + s) := mul_nonneg (by linarith) (by linarith)
  have key : s * s + 2 * s ≤ 4 * n := by nlinarith [sq_nonneg (s - d)]
  have hs2 : 0 ≤ s * (s + 1) := by
    rcases le_or_gt 0 s with h | h
    · exact mul_nonneg h (by linarith)
    · nlinarith
  have hl : 2 * (l * d) ≤ 4 * n := by nlinarith [mul_self_nonneg d]
  have a1 := Int.le_self_sq (s + 1)
  have a2 := Int.le_self_sq (-(s + 1))
  have hslo : -(4 * n + 2) ≤ s := by nlinarith
  have hshi : s ≤ 4 * n + 2 := by nlinarith
  refine ⟨hslo, hshi, by linarith, ?_⟩
  by_contra hcon
  rw [not_le] at hcon
  nlinarith [mul_nonneg (show (0 : ℤ) ≤ l by linarith) (show (0 : ℤ) ≤ d - 1 by linarith)]

theorem OMA.cancel_pos_prod (n d B : ℤ) (hn : 0 ≤ n) (hd : 1 ≤ d) (hB : 4 * n + 2 ≤ B) :
    ∑ x ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
      (if 4 * n - 2 * (x.1 * d) - d * d = 2 * (x.2 * (x.2 + 1)) ∧ -x.1 ≤ x.2 ∧ x.1 ≤ x.2
        then OMA.sg x.2 else 0) = 0 := by
  have e1 : ∑ x ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
      (if 4 * n - 2 * (x.1 * d) - d * d = 2 * (x.2 * (x.2 + 1)) ∧ -x.1 ≤ x.2
        then OMA.sg x.2 else 0) = 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_involution (fun x _ => (x.1 + 2 * x.2 + 1 - d, d - 1 - x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx
      have hev := OMA.even_of_eq n d x.1 x.2 hx.2.1
      simp only [OMA.sg]
      split_ifs <;> omega
    · intro x hx _ heq
      rw [Finset.mem_filter] at hx
      have hev := OMA.even_of_eq n d x.1 x.2 hx.2.1
      have h2 := congrArg Prod.snd heq
      simp only at h2
      omega
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      obtain ⟨hbox, he, hw⟩ := hx
      have he' : 4 * n - 2 * ((x.1 + 2 * x.2 + 1 - d) * d) - d * d
          = 2 * ((d - 1 - x.2) * (d - 1 - x.2 + 1)) := by
        linear_combination he
      have hw' : -(x.1 + 2 * x.2 + 1 - d) ≤ d - 1 - x.2 := by linarith
      have hb := OMA.bound1 n d _ _ hn hd he' hw'
      refine ⟨?_, he', hw'⟩
      simp only [Finset.mem_product, Finset.mem_Icc]
      omega
    · intro x hx
      ext
      · simp only
        ring
      · simp
  have e2 : ∑ x ∈ Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B,
      (if 4 * n - 2 * (x.1 * d) - d * d = 2 * (x.2 * (x.2 + 1)) ∧ -x.1 ≤ x.2 ∧ x.2 < x.1
        then OMA.sg x.2 else 0) = 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_involution (fun x _ => (x.1, -1 - x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [OMA.sg]
      split_ifs <;> omega
    · intro x hx _ heq
      have h2 := congrArg Prod.snd heq
      simp only at h2
      omega
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      obtain ⟨hbox, he, hw, hw2⟩ := hx
      have he' : 4 * n - 2 * (x.1 * d) - d * d
          = 2 * ((-1 - x.2) * (-1 - x.2 + 1)) := by
        linear_combination he
      have hw' : -x.1 ≤ -1 - x.2 := by linarith
      have hb := OMA.bound1 n d _ _ hn hd he' hw'
      refine ⟨?_, he', hw', by linarith⟩
      simp only [Finset.mem_product, Finset.mem_Icc] at hbox ⊢
      omega
    · intro x hx
      ext <;> simp
  have e3 : ∀ x : ℤ × ℤ,
      (if 4 * n - 2 * (x.1 * d) - d * d = 2 * (x.2 * (x.2 + 1)) ∧ -x.1 ≤ x.2 ∧ x.1 ≤ x.2
        then OMA.sg x.2 else 0)
      = (if 4 * n - 2 * (x.1 * d) - d * d = 2 * (x.2 * (x.2 + 1)) ∧ -x.1 ≤ x.2
        then OMA.sg x.2 else 0)
      - (if 4 * n - 2 * (x.1 * d) - d * d = 2 * (x.2 * (x.2 + 1)) ∧ -x.1 ≤ x.2 ∧ x.2 < x.1
        then OMA.sg x.2 else 0) := by
    intro x
    split_ifs <;> omega
  rw [Finset.sum_congr rfl (fun x _ => e3 x), Finset.sum_sub_distrib, e1, e2, sub_zero]

theorem OMA.cancel_pos (n d B : ℤ) (hn : 0 ≤ n) (hd : 1 ≤ d) (hB : 4 * n + 2 ≤ B) :
    ∑ l ∈ Finset.Icc (-B) B, ∑ s ∈ Finset.Icc (-B) B,
      (if 4 * n - 2 * (l * d) - d * d = 2 * (s * (s + 1)) ∧ -l ≤ s ∧ l ≤ s
        then OMA.sg s else 0) = 0 := by
  have h := OMA.cancel_pos_prod n d B hn hd hB
  rw [Finset.sum_product] at h
  exact h

theorem OMA.cancel_neg (n d B : ℤ) (hn : 0 ≤ n) (hd : d ≤ -1) (hB : 4 * n + 2 ≤ B) :
    ∑ l ∈ Finset.Icc (-B) B, ∑ s ∈ Finset.Icc (-B) B,
      (if 4 * n - 2 * (l * d) - d * d = 2 * (s * (s + 1)) ∧ -l ≤ s ∧ l ≤ s
        then OMA.sg s else 0) = 0 := by
  refine Eq.trans ?_ (OMA.cancel_pos n (-d) B hn (by omega) hB)
  apply Finset.sum_nbij' (fun l => -l) (fun l => -l)
  · intro l hl; simp only [Finset.mem_Icc] at hl ⊢; omega
  · intro l hl; simp only [Finset.mem_Icc] at hl ⊢; omega
  · intro l _; simp
  · intro l _; simp
  · intro l _
    apply Finset.sum_congr rfl
    intro s _
    apply if_congr _ rfl rfl
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨by linear_combination h1, by linarith, h2⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨by linear_combination h1, h3, by linarith⟩

theorem OMA.c_mul (n : ℕ) (m l : ℤ) :
    OMA.S_mo_120324.c n m l * (-1 : ℤ) ^ l.natAbs =
      ∑ s ∈ Finset.range (4 * n + 2),
        if m ^ 2 + l ^ 2 ≤ 4 * (n : ℤ) ∧
            4 * (n : ℤ) - m ^ 2 + l ^ 2 = 2 * (s : ℤ) * ((s : ℤ) + 1)
          then (-1 : ℤ) ^ s else 0 := by
  unfold OMA.S_mo_120324.c
  by_cases h : m ^ 2 + l ^ 2 ≤ 4 * (n : ℤ)
  · rw [if_pos h, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    by_cases h2 : 4 * (n : ℤ) - m ^ 2 + l ^ 2 = 2 * (s : ℤ) * ((s : ℤ) + 1)
    · rw [if_pos h2, if_pos ⟨h, h2⟩, pow_add, mul_assoc, ← pow_add]
      have h3 : (-1 : ℤ) ^ (l.natAbs + l.natAbs) = 1 := Even.neg_one_pow ⟨_, rfl⟩
      rw [h3, mul_one]
    · rw [if_neg h2, if_neg (fun hh => h2 hh.2), zero_mul]
  · rw [if_neg h, zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro s _
    rw [if_neg (fun hh => h hh.1)]

theorem OMA.c_out (n : ℕ) (m l : ℤ) (h : ¬ (m ^ 2 + l ^ 2 ≤ 4 * (n : ℤ))) :
    OMA.S_mo_120324.c n m l * (-1 : ℤ) ^ l.natAbs = 0 := by
  unfold OMA.S_mo_120324.c
  rw [if_neg h, zero_mul]

theorem OMA.c_mul2 (n : ℕ) (l d B : ℤ) (hB : 4 * (n : ℤ) + 2 ≤ B) :
    OMA.S_mo_120324.c n (l + d) l * (-1 : ℤ) ^ l.natAbs =
      ∑ s ∈ Finset.Icc (-B) B,
        (if 4 * (n : ℤ) - 2 * (l * d) - d * d = 2 * (s * (s + 1)) ∧ -l ≤ s ∧ l ≤ s
          then OMA.sg s else 0) := by
  rw [OMA.c_mul]
  have hsub : Finset.Icc (0 : ℤ) (4 * (n : ℤ) + 1) ⊆ Finset.Icc (-B) B := by
    intro s hs
    simp only [Finset.mem_Icc] at hs ⊢
    omega
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_nbij' (fun s : ℕ => (s : ℤ)) (fun s : ℤ => s.toNat)
    · intro s hs
      simp only [Finset.mem_range, Finset.mem_Icc] at hs ⊢
      omega
    · intro s hs
      simp only [Finset.mem_range, Finset.mem_Icc] at hs ⊢
      omega
    · intro s _
      simp
    · intro s hs
      simp only [Finset.mem_Icc] at hs
      simp only [Int.toNat_of_nonneg hs.1]
    · intro s _
      rw [OMA.sg_nat]
      apply if_congr _ rfl rfl
      have hs0 : (0 : ℤ) ≤ s := Int.natCast_nonneg s
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨by linear_combination h2, ?_, ?_⟩
        · nlinarith
        · nlinarith
      · rintro ⟨h1, h2, h3⟩
        refine ⟨?_, by linear_combination h1⟩
        nlinarith [mul_nonneg (sub_nonneg.2 h3) (show (0 : ℤ) ≤ s + l by linarith)]
  · intro s hs hns
    simp only [Finset.mem_Icc] at hs hns
    rw [if_neg]
    rintro ⟨h1, h2, h3⟩
    apply hns
    refine ⟨by omega, ?_⟩
    nlinarith [sq_nonneg (l + d), mul_nonneg (sub_nonneg.2 h3) (show (0 : ℤ) ≤ s + l by linarith),
      sq_nonneg s]

theorem OMA.solution : type_of% @OMA.S_mo_120324.main := by
  intro n
  unfold OMA.S_mo_120324.fCoeff
  have hn0 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  have hG0 : ∀ m l : ℤ, m ∉ Finset.Icc (-(2 * (n : ℤ))) (2 * n) →
      OMA.S_mo_120324.c n m l * (-1 : ℤ) ^ l.natAbs = 0 := by
    intro m l hm
    apply OMA.c_out
    simp only [Finset.mem_Icc, not_and_or, not_le] at hm
    intro h
    rcases hm with hm | hm <;> nlinarith [sq_nonneg l]
  have hG1 : ∀ m l : ℤ, l ∉ Finset.Icc (-(2 * (n : ℤ))) (2 * n) →
      OMA.S_mo_120324.c n m l * (-1 : ℤ) ^ l.natAbs = 0 := by
    intro m l hl
    apply OMA.c_out
    simp only [Finset.mem_Icc, not_and_or, not_le] at hl
    intro h
    rcases hl with hl | hl <;> nlinarith [sq_nonneg m]
  have step1 : ∀ l : ℤ, l ∈ Finset.Icc (-(2 * (n : ℤ))) (2 * n) →
      ∑ m ∈ Finset.Icc (-(2 * (n : ℤ))) (2 * n),
        OMA.S_mo_120324.c n m l * (-1 : ℤ) ^ l.natAbs =
      ∑ d ∈ Finset.Icc (-(4 * (n : ℤ))) (4 * n),
        OMA.S_mo_120324.c n (l + d) l * (-1 : ℤ) ^ l.natAbs := by
    intro l hl
    simp only [Finset.mem_Icc] at hl
    have hsub : Finset.Icc (-(2 * (n : ℤ))) (2 * n) ⊆
        Finset.Icc (l + -(4 * (n : ℤ))) (l + 4 * n) := by
      intro m hm
      simp only [Finset.mem_Icc] at hm ⊢
      omega
    rw [Finset.sum_subset (f := fun m => OMA.S_mo_120324.c n m l * (-1 : ℤ) ^ l.natAbs) hsub
      (fun m _ hm => hG0 m l hm), ← Finset.map_add_left_Icc, Finset.sum_map]
    rfl
  have step2 : ∀ d ∈ Finset.Icc (-(4 * (n : ℤ))) (4 * n), d ≠ 0 →
      ∑ l ∈ Finset.Icc (-(2 * (n : ℤ))) (2 * n),
        OMA.S_mo_120324.c n (l + d) l * (-1 : ℤ) ^ l.natAbs = 0 := by
    intro d _ hd
    have hsub : Finset.Icc (-(2 * (n : ℤ))) (2 * n) ⊆
        Finset.Icc (-(4 * (n : ℤ) + 2)) (4 * (n : ℤ) + 2) := by
      intro m hm
      simp only [Finset.mem_Icc] at hm ⊢
      omega
    rw [Finset.sum_subset
      (f := fun l => OMA.S_mo_120324.c n (l + d) l * (-1 : ℤ) ^ l.natAbs) hsub
      (fun l _ hl => hG1 (l + d) l hl)]
    rw [Finset.sum_congr rfl (fun l _ => OMA.c_mul2 n l d (4 * (n : ℤ) + 2) le_rfl)]
    rcases lt_or_gt_of_ne hd with h | h
    · exact OMA.cancel_neg n d _ hn0 (by omega) le_rfl
    · exact OMA.cancel_pos n d _ hn0 (by omega) le_rfl
  rw [Finset.sum_comm, Finset.sum_congr rfl step1, Finset.sum_comm]
  rw [Finset.sum_eq_single_of_mem 0 (by simp) step2]
  simp only [add_zero]
  rw [Finset.sum_congr rfl (fun l _ => OMA.c_mul n l l), Finset.sum_comm]
  have hsub : Finset.range (n + 1) ⊆ Finset.range (4 * n + 2) := by
    intro k hk
    simp only [Finset.mem_range] at hk ⊢
    omega
  rw [← Finset.sum_subset hsub]
  · apply Finset.sum_congr rfl
    intro k hk
    have hk0 : (0 : ℤ) ≤ k := Int.natCast_nonneg k
    by_cases h : k * (k + 1) / 2 = n
    · rw [if_pos h]
      have h2 : k * (k + 1) = 2 * n := by
        obtain ⟨r, hr⟩ := Nat.even_mul_succ_self k
        omega
      have h2' : (4 : ℤ) * n = 2 * (k : ℤ) * ((k : ℤ) + 1) := by
        have h3 : ((k * (k + 1) : ℕ) : ℤ) = ((2 * n : ℕ) : ℤ) := by rw [h2]
        push_cast at h3
        linarith
      have hfil : ∀ l : ℤ, (l ^ 2 + l ^ 2 ≤ 4 * (n : ℤ) ∧
          4 * (n : ℤ) - l ^ 2 + l ^ 2 = 2 * (k : ℤ) * ((k : ℤ) + 1)) ↔
          (-(k : ℤ) ≤ l ∧ l ≤ k) := by
        intro l
        constructor
        · rintro ⟨a1, _⟩
          constructor <;> nlinarith
        · rintro ⟨a1, a2⟩
          refine ⟨?_, by linarith⟩
          nlinarith [mul_nonneg (sub_nonneg.2 a2) (show (0 : ℤ) ≤ k + l by linarith)]
      simp only [hfil]
      rw [← Finset.sum_filter]
      have hset : (Finset.Icc (-(2 * (n : ℤ))) (2 * n)).filter
          (fun l => -(k : ℤ) ≤ l ∧ l ≤ k) = Finset.Icc (-(k : ℤ)) k := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨_, a⟩
          exact a
        · rintro ⟨a1, a2⟩
          have h4 : (k : ℤ) ≤ 2 * n := by nlinarith
          exact ⟨⟨by linarith, by linarith⟩, a1, a2⟩
      rw [hset, Finset.sum_const, Int.card_Icc]
      have hc : ((k : ℤ) + 1 - -(k : ℤ)).toNat = 2 * k + 1 := by omega
      rw [hc, nsmul_eq_mul]
      push_cast
      ring
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro l _
      rw [if_neg]
      rintro ⟨_, a2⟩
      apply h
      have h3 : (2 : ℤ) * n = k * (k + 1) := by linarith
      have h4 : 2 * n = k * (k + 1) := by exact_mod_cast h3
      omega
  · intro k hk hnk
    apply Finset.sum_eq_zero
    intro l _
    rw [if_neg]
    rintro ⟨_, a2⟩
    simp only [Finset.mem_range] at hnk
    have h5 : (n : ℤ) + 1 ≤ k := by omega
    nlinarith
