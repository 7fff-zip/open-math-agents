import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1

/-! Cancelling the prime expansions gives a product of reciprocal shifts at
distinct odd primes and a correction from a divisor of the multiplicity
budget. Fixing that divisor and the excess binary exponent fixes the
rational product once the extra factor at the binary denominator is included. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H1_R1

/- Expand every odd prime p into the factors of p+1. The internal factors
cancel. Keep one copy of each odd label in S and collect the remaining
copies in c. The multiplicity budget makes c a divisor of max B 1. -/
def H1 : Prop :=
  ∀ (T : ℕ →* ℕ), T 2 = 2 →
    (∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1+p)) →
    ∀ n B : ℕ, 0 < n →
    (∀ p, Nat.Prime p → p ≠ 2 → (T n).factorization p ≤ 1 + B.factorization p) →
    let t := (T n).factorization 2
    n ≤ 2^t ∧ ∃ (c : ℕ) (S : Finset ℕ), Odd c ∧ c ∣ max B 1 ∧
      c.primeFactors ⊆ S ∧ (∀ p ∈ S, Nat.Prime p ∧ 3 ≤ p) ∧
      n * (∏ p ∈ c.primeFactors, ((p+1)^c.factorization p)) * (∏ p ∈ S, (p+1)) =
        2^t * c * ∏ p ∈ S, p

/- After fixing the repeated labels and the excess binary exponent,
only the number of distinct odd primes in this exact equation needs
to be bounded. The argument below turns this cardinality bound into
a bound on the binary denominator. -/
def H2 : Prop :=
  ∀ c j : ℕ, Odd c → ∃ L : ℕ, ∀ (k : ℕ) (S : Finset ℕ),
    Nat.Prime (2^(2^k : ℕ)+1) → c.primeFactors ⊆ S →
    (∀ p ∈ S, Nat.Prime p ∧ 3 ≤ p) →
    let z := 2^(2^k-1 : ℕ)
    (z+1) * (∏ p ∈ c.primeFactors, ((p+1)^c.factorization p)) * (∏ p ∈ S, (p+1)) =
      (2^j*c) * z * ∏ p ∈ S, p → S.card ≤ L

/- The fixed-length and bounded-support arguments below are adapted from
the Dickson lemma proof in Erdos1052.erdos_1052.R2.H2.R1.H3.R2. -/
lemma finite_fixed_length_ratios (k : ℕ) {f : ℕ → ℚ} (hf : StrictMono f) :
    {a : ℕ | ∃ v : Fin k → ℕ, (∀ j, 0 < v j) ∧
      f a = ∏ j, (1 + 1 / (v j : ℚ))}.Finite := by
  classical
  by_contra hi
  obtain ⟨g, hg, h⟩ := Nat.exists_strictMono_subsequence (fun N => by
    obtain ⟨a, ha, hNa⟩ := (Set.Infinite.exists_gt hi N)
    exact ⟨a, hNa, ha⟩)
  choose v hv heq using h
  obtain ⟨i, j, hij, hle⟩ := wellQuasiOrdered_le v
  have hprod : (∏ t, (1 + 1 / (v j t : ℚ))) ≤ ∏ t, (1 + 1 / (v i t : ℚ)) := by
    refine Finset.prod_le_prod (fun t _ => by positivity) fun t _ => ?_
    have hpos : 0 < (v i t : ℚ) := by exact_mod_cast hv i t
    have hden : (v i t : ℚ) ≤ (v j t : ℚ) := by exact_mod_cast hle t
    exact add_le_add_right (one_div_le_one_div_of_le hpos hden) _
  exact (hf (hg hij)).not_ge (by simpa only [heq] using hprod)

/-- A fixed upper bound on the number of positive terms suffices.
The values of individual denominators may grow without bound. -/
lemma finite_bounded_support_ratios (B : ℕ) {f : ℕ → ℚ} (hf : StrictMono f) :
    {a : ℕ | ∃ S : Finset ℕ, S.card ≤ B ∧ (∀ p ∈ S, 0 < p) ∧
      f a = ∏ p ∈ S, (1 + 1 / (p : ℚ))}.Finite := by
  classical
  apply (Set.finite_iUnion (fun k : Fin (B+1) => finite_fixed_length_ratios k.val hf)).subset
  rintro a ⟨S, hcard, hpos, heq⟩
  let k : Fin (B+1) := ⟨S.card, by omega⟩
  apply Set.mem_iUnion.mpr
  refine ⟨k, S.orderEmbOfFin rfl, fun j => hpos _ (S.orderEmbOfFin_mem rfl j), ?_⟩
  rw [heq]
  conv_lhs => rw [← S.map_orderEmbOfFin_univ (k := S.card) rfl, Finset.prod_map]
  rfl

lemma denominator_bound (u v L : ℕ) (hu : 0 < u) (hv : 0 < v) :
    ∃ M : ℕ, ∀ (z : ℕ) (S : Finset ℕ), 0 < z → (∀ p ∈ S, 0 < p) → S.card ≤ L →
      (z+1) * v * (∏ p ∈ S, (p+1)) = u * z * ∏ p ∈ S, p → z ≤ M := by
  let f (z : ℕ) : ℚ := (u : ℚ) / v * z / (z+1)
  have hcoef : 0 < (u : ℚ) / v := by positivity
  have hf : StrictMono f := by
    intro i j hij
    have hij' : (i : ℚ) < j := by exact_mod_cast hij
    dsimp [f]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_lt_mul_of_pos_left hij' hcoef]
  obtain ⟨M,hM⟩ := (finite_bounded_support_ratios L hf).bddAbove
  refine ⟨M,?_⟩
  intro z S _ hS hL he
  apply hM
  refine ⟨S,hL,hS,?_⟩
  have hd : (∏ p ∈ S, (p : ℚ)) ≠ 0 := (Finset.prod_pos (s := S)
    (fun p hp => show 0 < (p : ℚ) by exact_mod_cast hS p hp)).ne'
  have hr : (∏ p ∈ S, (1 + 1 / (p : ℚ))) =
      (∏ p ∈ S, ((p : ℚ)+1)) / (∏ p ∈ S, (p : ℚ)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpos : (0 : ℚ) < p := by exact_mod_cast hS p hp
    field_simp
  rw [hr]
  have eqn : ((z : ℚ)+1) * v * (∏ p ∈ S, ((p : ℚ)+1)) =
      u * (z : ℚ) * ∏ p ∈ S, (p : ℚ) := by
    simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add, Nat.cast_one] using
      congrArg (fun n : ℕ => (n : ℚ)) he
  have hv' : (v : ℚ) ≠ 0 := by positivity
  dsimp [f]
  field_simp
  linear_combination -eqn

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1.H1 := by
  classical
  intro hforest hcard T htwo hs A B
  let Z (k : ℕ) := 2^(2^k-1 : ℕ)
  let V (c : ℕ) := ∏ p ∈ c.primeFactors, ((p+1)^c.factorization p)
  let K (c j : ℕ) := {k : ℕ | Odd c ∧ Nat.Prime (2^(2^k : ℕ)+1) ∧
    ∃ S : Finset ℕ, c.primeFactors ⊆ S ∧ (∀ p ∈ S, Nat.Prime p ∧ 3 ≤ p) ∧
      (Z k + 1) * V c * (∏ p ∈ S, (p+1)) = (2^j*c) * Z k * ∏ p ∈ S, p}
  have finiteK (c j : ℕ) : (K c j).Finite := by
    by_cases hc : Odd c
    · obtain ⟨L,hL⟩ := hcard c j hc
      have hv : 0 < V c := Finset.prod_pos (fun p _ => by positivity)
      obtain ⟨M,hM⟩ := denominator_bound (2^j*c) (V c) L (Nat.mul_pos (by positivity) hc.pos) hv
      apply (Set.finite_Iic M).subset
      intro k hk
      obtain ⟨_,hp,S,hsub,hpS,he⟩ := hk
      have hsize := hL k S hp hsub hpS he
      have hz : 0 < Z k := Nat.two_pow_pos _
      have hb := hM (Z k) S hz (fun p h => (hpS p h).1.pos) hsize he
      have hsmall := k.lt_two_pow_self
      have hlarge := (2^k-1).lt_two_pow_self
      change k ≤ M
      dsimp [Z] at hb
      omega
    · apply Set.finite_empty.subset
      intro k hk
      exact (hc hk.1).elim
  apply ((Set.finite_Iic (max B 1)).biUnion fun c _ =>
    (Set.finite_Iic (3*A)).biUnion fun j _ => finiteK c j).subset
  intro k hk
  obtain ⟨hp,ht,hm⟩ := hk
  let m := 2^k-1
  let t := (T (Z k+1)).factorization 2
  obtain ⟨hdom,c,S,hodd,hdiv,hsub,hS,he⟩ :=
    hforest (T := T) htwo hs (Z k+1) B (by omega) hm
  have hz : 0 < Z k := Nat.two_pow_pos _
  have hmt : m ≤ t := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    change Z k ≤ 2^t
    exact (Nat.le_succ _).trans hdom
  let j := t-m
  have split : 2^t = 2^j * Z k := by
    change 2^t = 2^(t-m) * 2^m
    rw [← pow_add, Nat.sub_add_cancel hmt]
  have hx : (2:ℕ)^(2^k : ℕ)+1 = 2*Z k+1 := by
    have h : 2^k = m+1 := (Nat.sub_add_cancel Nat.one_le_two_pow).symm
    conv_lhs => rw [h, pow_succ']
  have ht' : 2^t ≤ A * (2 * Z k+1) := hx ▸ ht
  have hj : j ≤ 3*A := by
    have bound : 2^j * Z k ≤ (3*A) * Z k := calc
      _ = 2^t := split.symm
      _ ≤ A*(2*Z k+1) := ht'
      _ ≤ A*(3*Z k) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
    exact j.lt_two_pow_self.le.trans (Nat.le_of_mul_le_mul_right bound hz)
  refine Set.mem_iUnion.mpr ⟨c,Set.mem_iUnion.mpr ⟨Nat.le_of_dvd (by omega) hdiv,?_⟩⟩
  refine Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨hj,?_⟩⟩
  refine ⟨hodd,hp,S,hsub,hS,?_⟩
  change (Z k+1) * V c * _ = 2^t * c * _ at he
  rw [split] at he
  convert he using 1
  ring

end OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H1_R1
