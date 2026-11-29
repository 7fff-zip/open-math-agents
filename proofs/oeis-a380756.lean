import OMAStatements.S_oeis_a380756

namespace ZerosProof

open OMA.S_oeis_a380756

theorem zeros_bit1 (n : ℕ) : zeros (2 * n + 1) = zeros n := by
  unfold zeros
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have e1 : (2 * n + 1) % 2 = 1 := by omega
  have e2 : (2 * n + 1) / 2 = n := by omega
  rw [e1, e2, List.count_cons_of_ne (by norm_num)]

theorem zeros_bit0 (n : ℕ) (hn : 0 < n) : zeros (2 * n) = zeros n + 1 := by
  unfold zeros
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have e1 : (2 * n) % 2 = 0 := by omega
  have e2 : (2 * n) / 2 = n := by omega
  rw [e1, e2, List.count_cons_self]

theorem zeros_ones (t : ℕ) : zeros (2 ^ t - 1) = 0 := by
  induction t with
  | zero => simp [zeros]
  | succ t ih =>
    have h1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    have e : 2 ^ (t + 1) - 1 = 2 * (2 ^ t - 1) + 1 := by omega
    rw [e, zeros_bit1, ih]

theorem zeros_shift (c : ℕ) (hc : 0 < c) (z : ℕ) : zeros (c * 2 ^ z) = zeros c + z := by
  induction z with
  | zero => simp
  | succ z ih =>
    have e : c * 2 ^ (z + 1) = 2 * (c * 2 ^ z) := by grind
    rw [e, zeros_bit0 _ (by positivity), ih]
    ring

/-- The numbers `(2^t - 1) 2^(z+1) + 1`: `t` ones, `z` zeros, a final one. -/
def fam (h z k : ℕ) : ℕ := (2 ^ (h * (k + 1)) - 1) * 2 ^ (z + 1) + 1

theorem fam_zeros (h z k : ℕ) (hh : 0 < h) : zeros (fam h z k) = z := by
  unfold fam
  have h1 : 2 ≤ 2 ^ (h * (k + 1)) := by
    have : 2 ^ 1 ≤ 2 ^ (h * (k + 1)) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.mul_pos hh (Nat.succ_pos k))
    simpa using this
  have e : (2 ^ (h * (k + 1)) - 1) * 2 ^ (z + 1) + 1
      = 2 * ((2 ^ (h * (k + 1)) - 1) * 2 ^ z) + 1 := by
    rw [pow_succ]
    ring
  rw [e, zeros_bit1, zeros_shift _ (by omega), zeros_ones]
  omega

theorem fam_lt (h z k : ℕ) (hh : 0 < h) : fam h z k < fam h z (k + 1) := by
  unfold fam
  have h1 : 2 ^ (h * (k + 1)) < 2 ^ (h * (k + 1 + 1)) :=
    Nat.pow_lt_pow_right (by norm_num) (by nlinarith)
  have h0 : 1 ≤ 2 ^ (h * (k + 1)) := Nat.one_le_two_pow
  have h2 : 2 ^ (h * (k + 1)) - 1 < 2 ^ (h * (k + 1 + 1)) - 1 := by omega
  have h3 := Nat.mul_lt_mul_of_pos_right h2 (show 0 < 2 ^ (z + 1) by positivity)
  omega

theorem fam_mono (h z : ℕ) (hh : 0 < h) : StrictMono (fam h z) :=
  strictMono_nat_of_lt_succ (fun k => fam_lt h z k hh)

theorem cop_succ_mul (u c : ℕ) : Nat.Coprime (u * c + 1) u := by simp

/-- For every positive `m` there is a strictly increasing family of numbers coprime to `m` with
the same number of binary zeros. -/
theorem exists_fam (m : ℕ) (hm : 0 < m) : ∃ f : ℕ → ℕ, StrictMono f ∧
    ∀ k, 0 < f k ∧ Nat.Coprime (f k) m ∧ zeros (f k) = zeros m := by
  obtain ⟨e, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.pos_iff_ne_zero.1 hm)
  have hupos : 0 < u := hu.pos
  have hcop2 : Nat.Coprime 2 u := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro hd
    obtain ⟨w, hw⟩ := hu
    omega
  have hphi : 0 < Nat.totient u := Nat.totient_pos.2 hupos
  refine ⟨fam (Nat.totient u) (zeros (2 ^ e * u)), fam_mono _ _ hphi, fun k => ⟨?_, ?_, ?_⟩⟩
  · unfold fam
    omega
  · have hmod : 2 ^ (Nat.totient u * (k + 1)) ≡ 1 [MOD u] := by
      have h1 := (Nat.ModEq.pow_totient hcop2).pow (k + 1)
      rw [← pow_mul, one_pow] at h1
      exact h1
    have hge : 1 ≤ 2 ^ (Nat.totient u * (k + 1)) := Nat.one_le_two_pow
    have hdvd : u ∣ 2 ^ (Nat.totient u * (k + 1)) - 1 :=
      (Nat.modEq_iff_dvd' hge).1 hmod.symm
    obtain ⟨c, hc⟩ := hdvd
    apply Nat.Coprime.mul_right
    · apply Nat.Coprime.pow_right
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      unfold fam
      have e2 : (2 ^ (Nat.totient u * (k + 1)) - 1) * 2 ^ (zeros (2 ^ e * u) + 1) + 1
          = 2 * ((2 ^ (Nat.totient u * (k + 1)) - 1) * 2 ^ zeros (2 ^ e * u)) + 1 := by
        rw [pow_succ]
        ring
      rw [e2]
      omega
    · unfold fam
      rw [hc]
      have e3 : u * c * 2 ^ (zeros (2 ^ e * u) + 1) + 1
          = u * (c * 2 ^ (zeros (2 ^ e * u) + 1)) + 1 := by ring
      rw [e3]
      exact cop_succ_mul _ _
  · exact fam_zeros _ _ k hphi

def Sset (n : ℕ) : Set ℕ :=
  {x : ℕ | 0 < x ∧ (∀ i : Fin n, 0 < (i : ℕ) → a i ≠ x) ∧ Nat.Coprime n x ∧ zeros n = zeros x}

theorem a_def (n : ℕ) : a n = sInf (Sset n) := by
  rw [a]
  rfl

theorem Sset_nonempty (n : ℕ) (hn : 0 < n) : (Sset n).Nonempty := by
  obtain ⟨f, hf, hprop⟩ := exists_fam n hn
  obtain ⟨M, hM⟩ : ∃ M, M = ∑ t ∈ Finset.range n, a t := ⟨_, rfl⟩
  obtain ⟨h1, h2, h3⟩ := hprop (M + 1)
  refine ⟨f (M + 1), h1, ?_, h2.symm, h3.symm⟩
  intro i _ hi
  have h4 : a i ≤ M := by
    rw [hM]
    exact Finset.single_le_sum (f := fun t => a t) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 i.isLt)
  have h5 := hf.id_le (M + 1)
  have h6 : M + 1 ≤ f (M + 1) := h5
  omega

theorem a_mem (n : ℕ) (hn : 0 < n) : a n ∈ Sset n := by
  rw [a_def]
  exact Nat.sInf_mem (Sset_nonempty n hn)

theorem a_ne {i n : ℕ} (hi : 0 < i) (h : i < n) : a i ≠ a n :=
  (a_mem n (by omega)).2.1 ⟨i, h⟩ hi

theorem a_inj (i j : ℕ) (hi : 0 < i) (hj : 0 < j) (h : a i = a j) : i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h1 | h1
  · exact a_ne hi h1 h
  · exact a_ne hj h1 h.symm

theorem a_min (n x : ℕ) (hx : 0 < x) (hnew : ∀ i, 0 < i → i < n → a i ≠ x)
    (hc : Nat.Coprime n x) (hz : zeros n = zeros x) : a n ≤ x := by
  rw [a_def]
  exact Nat.sInf_le ⟨hx, fun i hi => hnew i hi i.isLt, hc, hz⟩

theorem surj (m : ℕ) (hm : 0 < m) : ∃ n, 0 < n ∧ a n = m := by
  by_contra hcon
  push Not at hcon
  obtain ⟨f, hf, hprop⟩ := exists_fam m hm
  have hlt : ∀ k, a (f k) < m := by
    intro k
    obtain ⟨h1, h2, h3⟩ := hprop k
    have h4 := a_min (f k) m hm (fun i hi _ => hcon i hi) h2 h3
    have h5 := hcon (f k) h1
    omega
  have hinj : Function.Injective (fun k => a (f k)) := by
    intro k k' hkk
    have h1 := a_inj (f k) (f k') (hprop k).1 (hprop k').1 hkk
    exact hf.injective h1
  have hsub : (Finset.range (m + 1)).image (fun k => a (f k)) ⊆ Finset.range m := by grind
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range, Finset.card_range] at h1
  omega

end ZerosProof

theorem OMA.solution : type_of% @OMA.S_oeis_a380756.main :=
  ⟨ZerosProof.surj, ZerosProof.a_inj⟩
