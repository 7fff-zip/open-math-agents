import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1

/-!
Write e for the exponent of p in n. Each level from two through the valuation
of e at three occurs as the valuation of the order of -p modulo a prime of n
dividing 1 + p^e. Counting the levels separately at simple and repeated
prime factors gives the exponent bound. Conversely, every order counted
divides e, so the two counting hypotheses also follow from the target.
-/

-- Credit: @bennybuoy
namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H3_R1

/-- Bound the number of distinct order valuations seen at primes dividing n exactly once. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors, p % 3 = 2 → Odd (n.factorization p) →
      ((n.primeFactors.filter (fun q => q % 9 = 1 ∧ q ∣ 1 + p ^ n.factorization p ∧
        n.factorization q = 1)).image
        (fun q => padicValNat 3 (orderOf (-(p : ZMod q))))).card ≤ A

/-- Bound the number of distinct order valuations seen at repeated primes of n. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors, p % 3 = 2 → Odd (n.factorization p) →
      ((n.primeFactors.filter (fun q => q % 9 = 1 ∧ q ∣ 1 + p ^ n.factorization p ∧
        2 ≤ n.factorization q)).image
        (fun q => padicValNat 3 (orderOf (-(p : ZMod q))))).card ≤ C

/-- For j at least two the cubic factor has a prime of exact order 3^j,
including when p is two. The discarded factor of three is the only prime
which could also divide the preceding power plus one. -/
lemma prime_at_level {p : ℕ} (hp : 2 ≤ p) (hres : p % 3 = 2) (i : ℕ) :
    ∃ q : ℕ, q.Prime ∧ q % 9 = 1 ∧ q ∣ 1 + p ^ (3 ^ (i + 2)) ∧
      orderOf (-(p : ZMod q)) = 3 ^ (i + 2) := by
  let x := p ^ (3 ^ (i + 1))
  have oddPower : Odd (3 ^ (i + 1) : ℕ) := (by decide : Odd (3 : ℕ)).pow
  have hx3 : 3 ∣ x + 1 := (by omega : 3 ∣ p + 1).trans
    (by simpa [x] using oddPower.nat_add_dvd_pow_add_pow p 1)
  have hxLarge : 8 ≤ x := by
    have hpow : 3 ≤ 3 ^ (i + 1) := by
      rw [pow_succ]
      have := Nat.pow_pos (by decide : 0 < 3) (n := i)
      omega
    exact (Nat.pow_le_pow_left hp 3).trans (Nat.pow_le_pow_right (by omega) hpow)
  let t := x / 3
  have hxt : x = 3 * t + 2 := by dsimp [t]; omega
  let u := 3 * (t * (t + 1)) + 1
  have hu : 1 < u := by
    have ht : 0 < t := by omega
    dsimp [u]
    nlinarith
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd (by omega : u ≠ 1)
  have hq3 : q ≠ 3 := by
    rintro rfl
    dsimp [u] at hd
    omega
  let : Fact q.Prime := ⟨hq⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hfac : 1 + x ^ 3 = (x + 1) * (3 * u) := by rw [hxt]; dsimp [u]; ring
  have htop : q ∣ 1 + p ^ (3 ^ (i + 2)) := by
    change q ∣ 1 + p ^ (3 ^ ((i + 1) + 1))
    rw [pow_succ 3 (i + 1), pow_mul, ← show x = p ^ (3 ^ (i + 1)) from rfl, hfac]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd _) _
  let y := -(p : ZMod q)
  have top : y ^ (3 ^ (i + 2)) = 1 := by
    have hz := (ZMod.natCast_eq_zero_iff ..).mpr htop
    push_cast at hz
    dsimp [y]
    rw [((by decide : Odd (3 : ℕ)).pow : Odd (3 ^ (i + 2) : ℕ)).neg_pow]
    linear_combination -hz
  have low : y ^ (3 ^ (i + 1)) ≠ 1 := by
    intro hy
    dsimp [y] at hy
    rw [oddPower.neg_pow] at hy
    have hx : (x : ZMod q) = -1 := by
      dsimp [x]
      push_cast
      linear_combination -hy
    have hnat : x ^ 2 + 1 = 3 * u + x := by rw [hxt]; dsimp [u]; ring
    have hz := congrArg (fun z : ℕ => (z : ZMod q)) hnat
    push_cast at hz
    rw [hx, (ZMod.natCast_eq_zero_iff ..).mpr hd] at hz
    have hd3 : q ∣ 3 := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast; linear_combination hz)
    exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hd3)
  have ho : orderOf y = 3 ^ (i + 2) := orderOf_eq_prime_pow low top
  have hy : y ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by positivity : (3 : ℕ) ^ (i + 2) ≠ 0)] at top
    exact zero_ne_one top
  have hdiv := ZMod.orderOf_dvd_card_sub_one hy
  rw [ho] at hdiv
  have hnine : 9 ∣ q - 1 := (pow_dvd_pow 3 (by omega : 2 ≤ i + 2)).trans hdiv
  have := hq.two_le
  exact ⟨q, hq, by omega, htop, ho⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1.H3 := by
  rintro ⟨A, hA⟩ ⟨C, hC⟩
  refine ⟨A + C + 1, ?_⟩
  intro n hn p hp hr he
  let e := n.factorization p
  let v := padicValNat 3 e
  let f := fun q : ℕ => padicValNat 3 (orderOf (-(p : ZMod q)))
  let simple := (n.primeFactors.filter (fun q => q % 9 = 1 ∧ q ∣ 1 + p ^ e ∧
    n.factorization q = 1)).image f
  let repeated := (n.primeFactors.filter (fun q => q % 9 = 1 ∧ q ∣ 1 + p ^ e ∧
    2 ≤ n.factorization q)).image f
  have hsub : Finset.Icc 2 v ⊆ simple ∪ repeated := by
    intro j hj
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
    obtain ⟨q, hq, hres, hd, ho⟩ := prime_at_level (Nat.prime_of_mem_primeFactors hp).two_le hr i
    obtain ⟨m, hm⟩ : 3 ^ (i + 2) ∣ e := (pow_dvd_pow 3 hhi).trans pow_padicValNat_dvd
    have he' : Odd e := he
    have hmOdd := (Nat.odd_mul.mp (hm ▸ he')).2
    have hshift : q ∣ 1 + p ^ e := hd.trans (by
      rw [hm, pow_mul]
      simpa [add_comm] using hmOdd.nat_add_dvd_pow_add_pow (p ^ (3 ^ (i + 2))) 1)
    have hbal : 1 + p ^ e ∣ 2 * n := OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn ▸
      Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hp
    have hnq : q ∣ n := (hq.dvd_mul.mp (hshift.trans hbal)).resolve_left (fun h =>
      (by omega : q ≠ 2) ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))
    have hmem := Nat.mem_primeFactors.mpr ⟨hq, hnq, hn.2.ne'⟩
    have hpos : n.factorization q ≠ 0 :=
      Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
    have hf : f q = i + 2 := by
      let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      simp [f, ho]
    apply Finset.mem_union.mpr
    by_cases hs : n.factorization q = 1
    · exact Or.inl (Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hmem, hres, hshift, hs⟩, hf⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hmem, hres, hshift, by omega⟩, hf⟩)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le simple repeated)
  rw [Nat.card_Icc] at hcard
  have ha : simple.card ≤ A := hA n hn p hp hr he
  have hc : repeated.card ≤ C := hC n hn p hp hr he
  change v ≤ A + C + 1
  omega

/-- Every order counted divides the odd exponent. In particular, a bound
on that exponent's valuation also bounds both cardinalities. -/
theorem counts_of_bound (h : OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1.H3) : H1 ∧ H2 := by
  obtain ⟨B, hB⟩ := h
  have bound (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (p : ℕ) (hp : p ∈ n.primeFactors)
      (hr : p % 3 = 2) (he : Odd (n.factorization p)) (s : Finset ℕ)
      (hs : ∀ q ∈ s, q ∣ 1 + p ^ n.factorization p) :
      (s.image (fun q => padicValNat 3 (orderOf (-(p : ZMod q))))).card ≤ B + 1 := by
    rw [← Finset.card_range (B + 1)]
    apply Finset.card_le_card
    rintro j hj
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
    have hz := (ZMod.natCast_eq_zero_iff ..).mpr (hs q hq)
    push_cast at hz
    have hpow : (-(p : ZMod q)) ^ n.factorization p = 1 := by
      rw [he.neg_pow]
      linear_combination -hz
    have hd := orderOf_dvd_of_pow_eq_one hpow
    have hv := (padicValNat_dvd_iff_le_of_ne_one (by decide : 3 ≠ 1) he.pos.ne').mp
      (pow_padicValNat_dvd.trans hd)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hv.trans (hB n hn p hp hr he)))
  constructor <;> refine ⟨B + 1, ?_⟩ <;> intro n hn p hp hr he <;>
    exact bound n hn p hp hr he _ fun q hq => (Finset.mem_filter.mp hq).2.2.1

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H3_R1
