import OMAStatements.S_oeis_a400974

open OMA.S_oeis_a400974

private lemma odd_iff_not_two_dvd (d : ℕ) : Odd d ↔ ¬ 2 ∣ d := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]

private lemma dyadic_mem {n d j : ℕ} (hd : d ∈ n.divisors.filter Odd)
    (hj : j ≤ n.factorization 2) : 2 ^ j * d ∈ n.divisors := by
  obtain ⟨hd, ho⟩ := Finset.mem_filter.mp hd
  obtain ⟨hdvd, hn⟩ := Nat.mem_divisors.mp hd
  have hcop : (2 ^ j).Coprime d :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr ((odd_iff_not_two_dvd d).mp ho)).pow_left j
  exact Nat.mem_divisors.mpr
    ⟨hcop.mul_dvd_of_dvd_of_dvd
      ((Nat.prime_two.pow_dvd_iff_le_factorization hn).mpr hj) hdvd, hn⟩

private lemma divisor_decomposition {n x : ℕ} (hx : x ∈ n.divisors) :
    ∃ d ∈ n.divisors.filter Odd, ∃ j ≤ n.factorization 2, x = 2 ^ j * d := by
  obtain ⟨hxn, hn⟩ := Nat.mem_divisors.mp hx
  have hx0 : x ≠ 0 := by
    intro h
    subst x
    exact hn (zero_dvd_iff.mp hxn)
  let d := x / 2 ^ x.factorization 2
  refine ⟨d, Finset.mem_filter.mpr ⟨?_, ?_⟩, x.factorization 2, ?_, ?_⟩
  · exact Nat.mem_divisors.mpr ⟨(Nat.ordCompl_dvd x 2).trans hxn, hn⟩
  · exact (odd_iff_not_two_dvd d).mpr (Nat.not_dvd_ordCompl Nat.prime_two hx0)
  · exact (Nat.prime_two.pow_dvd_iff_le_factorization hn).mp
      ((Nat.ordProj_dvd x 2).trans hxn)
  · exact (Nat.ordProj_mul_ordCompl_eq_self x 2).symm

private lemma scale_le {j m : ℕ} (h : j ≤ m) (d : ℕ) :
    2 ^ j * d ≤ 2 ^ m * d :=
  Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by decide) h)

private lemma exists_in_double_interval {x d m : ℕ}
    (hstart : d ≤ 2 * x) (hlast : x < 2 ^ m * d) :
    ∃ j ≤ m, x < 2 ^ j * d ∧ 2 ^ j * d ≤ 2 * x := by
  induction m with
  | zero => exact ⟨0, le_rfl, by simpa using hlast, by simpa using hstart⟩
  | succ m ih =>
      by_cases hm : x < 2 ^ m * d
      · obtain ⟨j, hj, h₁, h₂⟩ := ih hm
        exact ⟨j, Nat.le_succ_of_le hj, h₁, h₂⟩
      · refine ⟨m + 1, le_rfl, hlast, ?_⟩
        simpa only [pow_succ, mul_assoc, mul_left_comm] using
          Nat.mul_le_mul_left 2 (Nat.le_of_not_gt hm)

private lemma end_iff {n d : ℕ} (hd : d ∈ n.divisors.filter Odd) :
    2 ^ n.factorization 2 * d ∈ blockEnds n.divisors 2 ↔
      d ∈ blockEnds (n.divisors.filter Odd) (2 ^ A001511 n) := by
  let m := n.factorization 2
  have hscale (d : ℕ) : 2 ^ A001511 n * d = 2 * (2 ^ m * d) := by
    simp only [A001511, m, pow_succ]
    ac_rfl
  simp only [blockEnds, Finset.mem_filter]
  constructor
  · intro ⟨_, hend⟩
    refine ⟨Finset.mem_filter.mp hd, ?_⟩
    intro e he hde
    by_contra! hle
    rw [hscale] at hle
    have hlast : 2 ^ m * d < 2 ^ m * e :=
      Nat.mul_lt_mul_of_pos_left hde (by positivity)
    obtain ⟨j, hj, hx, hy⟩ := exists_in_double_interval hle hlast
    exact (not_lt_of_ge hy) (hend _ (dyadic_mem (Finset.mem_filter.mpr he) hj) hx)
  · intro ⟨_, hend⟩
    refine ⟨dyadic_mem hd le_rfl, ?_⟩
    intro x hx hdx
    obtain ⟨e, he, j, hj, rfl⟩ := divisor_decomposition hx
    have hde : d < e := by
      by_contra! hed
      exact (not_lt_of_ge
        ((scale_le hj e).trans (Nat.mul_le_mul_left (2 ^ m) hed))) hdx
    have hgap := hend e (Finset.mem_filter.mp he) hde
    rw [hscale] at hgap
    exact hgap.trans_le (by simpa using scale_le (Nat.zero_le j) e)

private lemma ends_image (n : ℕ) :
    blockEnds n.divisors 2 =
      (blockEnds (n.divisors.filter Odd) (2 ^ A001511 n)).image
        (fun d => 2 ^ n.factorization 2 * d) := by
  ext x
  constructor
  · intro hx
    have hxd := (Finset.mem_filter.mp hx).1
    obtain ⟨d, hd, j, hj, rfl⟩ := divisor_decomposition hxd
    have htop : j = n.factorization 2 := by
      by_contra hne
      have hj' : j + 1 ≤ n.factorization 2 := Nat.lt_of_le_of_ne hj hne
      have hy := dyadic_mem hd hj'
      have heq : 2 ^ (j + 1) * d = 2 * (2 ^ j * d) := by rw [pow_succ]; ac_rfl
      rw [heq] at hy
      have hd0 : 0 < d := (Finset.mem_filter.mp hd).2.pos
      have hx0 : 0 < 2 ^ j * d := by positivity
      exact (lt_irrefl _) ((Finset.mem_filter.mp hx).2 _ hy (by omega))
    subst j
    exact Finset.mem_image.mpr ⟨d, (end_iff hd).mp hx, rfl⟩
  · intro hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
    exact (end_iff (Finset.mem_filter.mp hd).1).mpr hd

private lemma end_before {n d e j : ℕ}
    (hd : d ∈ blockEnds (n.divisors.filter Odd) (2 ^ A001511 n))
    (he : e ∈ n.divisors.filter Odd) (hj : j ≤ n.factorization 2) :
    2 ^ n.factorization 2 * d < 2 ^ j * e ↔ d < e := by
  constructor
  · intro h
    by_contra! hed
    exact (not_lt_of_ge
      ((scale_le hj e).trans (Nat.mul_le_mul_left _ hed))) h
  · intro h
    have hgap := (Finset.mem_filter.mp hd).2 e he h
    have hscale : 2 ^ A001511 n * d = 2 * (2 ^ n.factorization 2 * d) := by
      rw [A001511, pow_succ]
      ac_rfl
    rw [hscale] at hgap
    have he' : e ≤ 2 ^ j * e := by simpa using scale_le (Nat.zero_le j) e
    omega

private lemma scale_injective (m : ℕ) :
    Function.Injective (fun d : ℕ => 2 ^ m * d) :=
  fun _ _ h => Nat.mul_left_cancel (by positivity) h

private lemma block_index_dyadic {n e j : ℕ} (he : e ∈ n.divisors.filter Odd)
    (hj : j ≤ n.factorization 2) :
    blockIndex n.divisors 2 (2 ^ j * e) =
      blockIndex (n.divisors.filter Odd) (2 ^ A001511 n) e := by
  unfold blockIndex
  rw [ends_image]
  have h :
      ((blockEnds (n.divisors.filter Odd) (2 ^ A001511 n)).image
        (fun d => 2 ^ n.factorization 2 * d)).filter (fun x => x < 2 ^ j * e) =
      ((blockEnds (n.divisors.filter Odd) (2 ^ A001511 n)).filter
        (fun d => d < e)).image (fun d => 2 ^ n.factorization 2 * d) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨d, hd, rfl⟩, h⟩
      exact ⟨d, ⟨hd, (end_before hd he hj).mp h⟩, rfl⟩
    · rintro ⟨d, ⟨hd, h⟩, rfl⟩
      exact ⟨⟨d, hd, rfl⟩, (end_before hd he hj).mpr h⟩
  rw [h, Finset.card_image_of_injective _ (scale_injective _)]

private lemma middle_mem_dyadic {n d j : ℕ} (hd : d ∈ n.divisors.filter Odd)
    (hj : j ≤ n.factorization 2) :
    2 ^ j * d ∈ middleBlock n.divisors 2 ↔
      d ∈ middleBlock (n.divisors.filter Odd) (2 ^ A001511 n) := by
  have hcard : (blockEnds n.divisors 2).card =
      (blockEnds (n.divisors.filter Odd) (2 ^ A001511 n)).card := by
    rw [ends_image, Finset.card_image_of_injective _ (scale_injective _)]
  unfold middleBlock
  rw [hcard]
  split <;> simp [hd, dyadic_mem hd hj, block_index_dyadic hd hj]

private lemma factorization_dyadic {d : ℕ} (hd : Odd d) (j : ℕ) :
    (2 ^ j * d).factorization 2 = j := by
  have hd0 : d ≠ 0 := hd.pos.ne'
  rw [Nat.factorization_mul (by positivity) hd0, Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd ((odd_iff_not_two_dvd d).mp hd), add_zero]

private lemma middle_subset {s : Finset ℕ} {c : ℕ} : middleBlock s c ⊆ s := by
  intro x hx
  unfold middleBlock at hx
  split at hx
  · exact (Finset.mem_filter.mp hx).1
  · simp at hx

theorem OMA.solution : type_of% @OMA.S_oeis_a400974.main := by
  intro n _
  unfold a A384230
  let s := middleBlock (n.divisors.filter Odd) (2 ^ A001511 n)
  change (middleBlock n.divisors 2).card = A001511 n * s.card
  rw [← Finset.card_range (A001511 n), ← Finset.card_product]
  symm
  apply Finset.card_bij (fun p _ => 2 ^ p.1 * p.2)
  · intro ⟨j, d⟩ hp
    obtain ⟨hj, hd⟩ := Finset.mem_product.mp hp
    have hj' : j ≤ n.factorization 2 :=
      Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    exact (middle_mem_dyadic (middle_subset hd) hj').mpr hd
  · intro ⟨i, d⟩ hp ⟨j, e⟩ hq h
    have hd := (Finset.mem_filter.mp (middle_subset (Finset.mem_product.mp hp).2)).2
    have he := (Finset.mem_filter.mp (middle_subset (Finset.mem_product.mp hq).2)).2
    change 2 ^ i * d = 2 ^ j * e at h
    have heq : i = j := by
      rw [← factorization_dyadic hd i, h, factorization_dyadic he j]
    subst j
    exact Prod.ext rfl (scale_injective i h)
  · intro x hx
    obtain ⟨d, hd, j, hj, rfl⟩ := divisor_decomposition (middle_subset hx)
    exact ⟨(j, d), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), (middle_mem_dyadic hd hj).mp hx⟩, rfl⟩
