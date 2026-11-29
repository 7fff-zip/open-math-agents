import OMAStatements.S_oeis_a369046

namespace OMA.P_oeis_a369046

open OMA.S_oeis_a369046

private theorem deriv_mul (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    deriv (a * b) = b * deriv a + a * deriv b := by
  have term (x y p : ℕ) :
      x.factorization p * (x * y / p) = y * (x.factorization p * (x / p)) := by
    by_cases h : p ∣ x
    · rw [mul_comm x y, Nat.mul_div_assoc _ h]
      ring
    · simp [Nat.factorization_eq_zero_of_not_dvd h]
  have extend (x : ℕ) (s : Finset ℕ) (hs : x.primeFactors ⊆ s) :
      deriv x = ∑ p ∈ s, x.factorization p * (x / p) := by
    unfold S_oeis_a369046.deriv
    apply Finset.sum_subset hs
    intro p _ hp
    have hz : x.factorization p = 0 := by
      simpa [← Nat.support_factorization, Finsupp.mem_support_iff] using hp
    simp [hz]
  conv_lhs => unfold S_oeis_a369046.deriv
  rw [Nat.primeFactors_mul ha hb, Nat.factorization_mul ha hb,
    extend a _ Finset.subset_union_left, extend b _ Finset.subset_union_right,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finsupp.add_apply, add_mul, term a b p, mul_comm a b, term b a p]

private theorem deriv_pos {n : ℕ} (hn : 1 < n) : 0 < deriv n := by
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have h0 : n ≠ 0 := by omega
  have hfactor := (hp.dvd_iff_one_le_factorization h0).mp hpn
  have hdiv : 0 < n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hp.pos
  unfold S_oeis_a369046.deriv
  exact lt_of_lt_of_le (Nat.mul_pos (by omega : 0 < n.factorization p) hdiv)
    (Finset.single_le_sum (f := fun q => n.factorization q * (n / q))
      (fun _ _ => Nat.zero_le _) (Nat.mem_primeFactors.mpr ⟨hp, hpn, h0⟩))

private theorem coprime_of_lt {i j : ℕ} (hi : 0 < i) (hij : i < j)
    (hd : deriv i = deriv j) (hm : i ≡ j [MOD deriv i]) : i.Coprime j := by
  let c := i.gcd j
  let a := i / c
  let b := j / c
  have hc : 0 < c := Nat.gcd_pos_of_pos_left _ hi
  have hia : a * c = i := Nat.div_mul_cancel (Nat.gcd_dvd_left i j)
  have hjb : b * c = j := Nat.div_mul_cancel (Nat.gcd_dvd_right i j)
  have hab : a.Coprime b := Nat.coprime_div_gcd_div_gcd hc
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hij.le).mp hm
  have hgap : 0 < deriv i * k := by omega
  have hkd : c ∣ deriv i * k := by
    rw [← hk]
    exact Nat.dvd_sub (Nat.gcd_dvd_right i j) (Nat.gcd_dvd_left i j)
  have scaled (x n : ℕ) (hx : x * c = n) (hn : 0 < n) (hdn : deriv n = deriv i) :
      deriv i * k = c * (deriv x * k) + (deriv c * k) * x := by
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
      omega
    rw [← hdn, ← hx, deriv_mul x c hx0 hc.ne']
    ring
  have ha := scaled a i hia hi rfl
  have hb := scaled b j hjb (by omega) hd.symm
  have dvd_term (x : ℕ)
      (hx : deriv i * k = c * (deriv x * k) + (deriv c * k) * x) :
      c ∣ (deriv c * k) * x :=
    (Nat.dvd_add_iff_right (Nat.dvd_mul_right _ _)).mpr (hx ▸ hkd)
  -- The two quotients are coprime, so the shared factor divides the coefficient itself.
  have hcommon := Nat.dvd_gcd (dvd_term a ha) (dvd_term b hb)
  rw [Nat.gcd_mul_left, show a.gcd b = 1 from hab, mul_one] at hcommon
  by_contra h
  have hc1 : 1 < c := by
    have : c ≠ 1 := h
    omega
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun hz => by simp [hz] at hgap
  have hle := Nat.le_of_dvd (Nat.mul_pos (deriv_pos hc1) hk0) hcommon
  -- A nontrivial gcd would make the gap at least as large as the larger input.
  have hbound : j ≤ deriv i * k := calc
    j = b * c := hjb.symm
    _ ≤ b * (deriv c * k) := Nat.mul_le_mul_left _ hle
    _ ≤ c * (deriv b * k) + (deriv c * k) * b := by
      rw [mul_comm b]
      exact Nat.le_add_left _ _
    _ = deriv i * k := hb.symm
  omega

private theorem squarefree_of_match {i j : ℕ} (hi : 0 < i) (hcop : i.Coprime j)
    (hm : i ≡ j [MOD deriv i]) : Squarefree i := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hs
  have hpi : p ∣ i := dvd_trans (Nat.dvd_mul_right p p) hs
  obtain ⟨q, hq⟩ := hs
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp at hq
    omega
  have hpd : p ∣ deriv i := by
    rw [hq, deriv_mul (p * p) q (mul_ne_zero hp.ne_zero hp.ne_zero) hq0,
      deriv_mul p p hp.ne_zero hp.ne_zero]
    exact dvd_add (dvd_mul_of_dvd_right
      (dvd_add (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)) _)
      (dvd_mul_of_dvd_left (Nat.dvd_mul_right _ _) _)
  have hpj : p ∣ j := Nat.modEq_zero_iff_dvd.mp
    ((hm.of_dvd hpd).symm.trans (Nat.modEq_zero_iff_dvd.mpr hpi))
  have h := Nat.dvd_gcd hpi hpj
  rw [show i.gcd j = 1 from hcop] at h
  exact hp.ne_one (Nat.dvd_one.mp h)

private theorem deriv_eq_g {n : ℕ} (hn : Squarefree n) : deriv n = g n := by
  unfold S_oeis_a369046.deriv g
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
  rw [Nat.factorization_eq_one_of_squarefree hn hprime hdvd, one_mul]

end OMA.P_oeis_a369046

open OMA.S_oeis_a369046 OMA.P_oeis_a369046 in
theorem OMA.solution : type_of% @OMA.S_oeis_a369046.main := by
  intro i j hi hj hf
  by_cases he : i = j
  · subst j
    exact ⟨rfl, rfl⟩
  have hni : i ≠ 1 := by
    intro h
    have hj' : j ≠ 1 := by omega
    simp [f, h, hj'] at hf
  have hnj : j ≠ 1 := by
    intro h
    simp [f, h, hni] at hf
  have hpair : (deriv i, i % deriv i) = (deriv j, j % deriv j) := by
    simpa [f, hni, hnj] using hf
  have hd : deriv i = deriv j := congrArg Prod.fst hpair
  have hm : i ≡ j [MOD deriv i] := by
    change i % deriv i = j % deriv i
    have hr : i % deriv i = j % deriv j := congrArg Prod.snd hpair
    simpa only [hd] using hr
  have hm' : j ≡ i [MOD deriv j] := hd ▸ hm.symm
  have hcop : i.Coprime j := by
    rcases lt_or_gt_of_ne he with h | h
    · exact coprime_of_lt (by omega) h hd hm
    · exact (coprime_of_lt (by omega) h hd.symm hm').symm
  exact ⟨hd, (deriv_eq_g (squarefree_of_match (by omega) hcop hm)).symm.trans
    (hd.trans (deriv_eq_g (squarefree_of_match (by omega) hcop.symm hm')))⟩
