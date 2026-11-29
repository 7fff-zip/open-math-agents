import OMAStatements.S_oeis_a165234
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a165234.main := by
  intro hP n hn
  obtain ⟨q, hqn, hq⟩ := Nat.exists_infinite_primes (2 * n ^ 2 + 1)
  haveI := Fact.mk hq
  have hq1 : q - 1 ≠ 0 := by
    have := hq.two_le
    omega
  obtain ⟨M, hM0, hMd⟩ : ∃ M : ℕ, (M : ZMod q) ≠ 0 ∧
      ∀ l : ℕ, l.Prime → l ≤ n + q → l ≠ q → l ∣ M := by
    refine ⟨∏ l ∈ ((Finset.range (n + q + 1)).filter Nat.Prime).erase q, l, ?_, ?_⟩
    · intro h0
      rw [CharP.cast_eq_zero_iff (ZMod q) q] at h0
      obtain ⟨l, hl, hd⟩ := Prime.exists_mem_finset_dvd hq.prime h0
      rw [Finset.mem_erase, Finset.mem_filter] at hl
      exact hl.1 ((Nat.prime_dvd_prime_iff_eq hq hl.2.2).1 hd).symm
    · intro l hl hle hne
      apply Finset.dvd_prod_of_mem (fun x : ℕ => x)
      rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
      exact ⟨hne, by omega, hl⟩
  have hy : ∀ c : ℕ, ((c * M ^ (q - 1) : ℕ) : ZMod q) = (c : ZMod q) := by
    intro c
    rw [Nat.cast_mul, Nat.cast_pow, ZMod.pow_card_sub_one_eq_one hM0, mul_one]
  have inj : ∀ a b : ℕ, a < q → b < q → (a : ZMod q) = (b : ZMod q) → a = b := by
    intro a b ha hb h
    have := congrArg ZMod.val h
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  obtain ⟨H, hH⟩ : ∃ H : Finset ℕ, H = (Finset.range n).image (fun x => 2 * x ^ 2) ∪
      ((Finset.range q).erase (2 * n ^ 2)).image (fun c => c * M ^ (q - 1)) := ⟨_, rfl⟩
  have hmem : ∀ z ∈ H, (∃ x < n, z = 2 * x ^ 2) ∨
      (∃ c < q, c ≠ 2 * n ^ 2 ∧ z = c * M ^ (q - 1)) := by
    intro z hz
    simp only [hH, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_erase] at hz
    rcases hz with ⟨x, hx, rfl⟩ | ⟨c, ⟨hc, hcq⟩, rfl⟩
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr ⟨c, hcq, hc, rfl⟩
  have hcard : H.card ≤ n + q := by
    rw [hH]
    refine (Finset.card_union_le _ _).trans (add_le_add ?_ ?_)
    · exact Finset.card_image_le.trans (Finset.card_range n).le
    · exact Finset.card_image_le.trans (Finset.card_erase_le.trans (Finset.card_range q).le)
  have key : ∀ l : ℕ, l.Prime → ∃ a : ZMod l, ∀ z ∈ H, a + (z : ZMod l) ≠ 0 := by
    intro l hl
    haveI := Fact.mk hl
    by_cases hlq : l = q
    · subst l
      refine ⟨-((2 * n ^ 2 : ℕ) : ZMod q), fun z hz h0 => ?_⟩
      rcases hmem z hz with ⟨x, hx, rfl⟩ | ⟨c, hcq, hc, rfl⟩
      · have h1 : 2 * x ^ 2 < 2 * n ^ 2 := by
          have := Nat.pow_lt_pow_left hx two_ne_zero
          omega
        have := inj (2 * x ^ 2) (2 * n ^ 2) (by omega) (by omega) (by linear_combination h0)
        omega
      · rw [hy] at h0
        exact hc (inj c (2 * n ^ 2) hcq (by omega) (by linear_combination h0))
    by_cases hle : l ≤ n + q
    · have hz2 : ∀ z ∈ H, ∃ x : ℕ, (z : ZMod l) = 2 * (x : ZMod l) ^ 2 := by
        intro z hz
        rcases hmem z hz with ⟨x, _, rfl⟩ | ⟨c, _, _, rfl⟩
        · exact ⟨x, by push_cast; ring⟩
        · refine ⟨0, ?_⟩
          have h0 : ((c * M ^ (q - 1) : ℕ) : ZMod l) = 0 :=
            (CharP.cast_eq_zero_iff (ZMod l) l _).2
              (dvd_mul_of_dvd_right (dvd_pow (hMd l hl hle hlq) hq1) c)
          rw [h0]
          simp
      by_cases h2 : l = 2
      · subst l
        refine ⟨1, fun z hz h0 => ?_⟩
        obtain ⟨x, hx⟩ := hz2 z hz
        have two0 : (2 : ZMod 2) = 0 := by exact_mod_cast ZMod.natCast_self 2
        rw [hx, two0, zero_mul, add_zero] at h0
        exact one_ne_zero h0
      · have hchar : ringChar (ZMod l) ≠ 2 := by
          rw [ZMod.ringChar_zmod_n]
          exact h2
        obtain ⟨d, hd⟩ := FiniteField.exists_nonsquare hchar
        refine ⟨-(2 * d), fun z hz h0 => ?_⟩
        obtain ⟨x, hx⟩ := hz2 z hz
        rw [hx] at h0
        have h3 : (2 : ZMod l) * (d - (x : ZMod l) ^ 2) = 0 := by linear_combination -h0
        rcases mul_eq_zero.1 h3 with h4 | h4
        · exact Ring.two_ne_zero hchar h4
        · exact hd ⟨(x : ZMod l), by rw [sub_eq_zero.1 h4, sq]⟩
    · have : ∃ a : ZMod l, a ∉ H.image (fun z : ℕ => -(z : ZMod l)) := by
        by_contra hc
        push_neg at hc
        have h1 := Finset.card_le_card (s := Finset.univ) (fun a _ => hc a)
        rw [Finset.card_univ, ZMod.card] at h1
        have h2 := h1.trans Finset.card_image_le
        omega
      obtain ⟨a, ha⟩ := this
      exact ⟨a, fun z hz h0 =>
        ha (Finset.mem_image.2 ⟨z, hz, (eq_neg_of_add_eq_zero_left h0).symm⟩)⟩
  have adm : ∀ l : ℕ, l.Prime → ∃ r : ℕ, ∀ x ∈ H, ¬ l ∣ r + x := by
    intro l hl
    haveI := Fact.mk hl
    obtain ⟨a, ha⟩ := key l hl
    refine ⟨a.val, fun z hz hd => ha z hz ?_⟩
    have := (CharP.cast_eq_zero_iff (ZMod l) l _).2 hd
    rwa [Nat.cast_add, ZMod.natCast_zmod_val] at this
  obtain ⟨p, hp, hqp⟩ := (hP H adm).exists_gt q
  have hx : ∀ x < n, (2 * x ^ 2 + p).Prime := by
    intro x hx
    rw [add_comm]
    apply hp
    rw [hH]
    exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨x, Finset.mem_range.2 hx, rfl⟩)
  unfold OMA.S_oeis_a165234.Good
  refine ⟨p, by simpa using hx 0 (by omega), hx, fun hpr => ?_⟩
  obtain ⟨c, hcq, hc0⟩ : ∃ c < q, ((p + c : ℕ) : ZMod q) = 0 := by
    refine ⟨(q - p % q) % q, Nat.mod_lt _ hq.pos, ?_⟩
    rw [Nat.cast_add, ZMod.natCast_mod, Nat.cast_sub (Nat.mod_lt p hq.pos).le,
      ZMod.natCast_self, ZMod.natCast_mod]
    ring
  by_cases hc : c = 2 * n ^ 2
  · have hd : q ∣ 2 * n ^ 2 + p := by
      rw [add_comm, ← hc]
      exact (CharP.cast_eq_zero_iff (ZMod q) q _).1 hc0
    have := (Nat.prime_dvd_prime_iff_eq hq hpr).1 hd
    omega
  · have hyH : c * M ^ (q - 1) ∈ H := by
      rw [hH]
      exact Finset.mem_union_right _ (Finset.mem_image.2
        ⟨c, Finset.mem_erase.2 ⟨hc, Finset.mem_range.2 hcq⟩, rfl⟩)
    have hd : q ∣ p + c * M ^ (q - 1) := by
      apply (CharP.cast_eq_zero_iff (ZMod q) q _).1
      rw [Nat.cast_add, hy, ← Nat.cast_add]
      exact hc0
    have := (Nat.prime_dvd_prime_iff_eq hq (hp _ hyH)).1 hd
    omega
