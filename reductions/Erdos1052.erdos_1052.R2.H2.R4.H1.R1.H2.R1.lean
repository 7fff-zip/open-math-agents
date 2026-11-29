import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1
import Mathlib.Order.WellQuasiOrder
import Mathlib.Data.Nat.Nth

/-! Reduce the composite Fermat case to counting distinct primes at fixed rational
unitary abundancy. The bounded-cardinality finiteness argument uses Dickson's lemma. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H2_R1

/- In the expansion of n, replacing p by p+1 multiplies its value by
(p+1)/p. The terminal value is a power of two. Keep one copy of each
odd label in S. All remaining copies have multiplicities bounded by the
factorization of B, so their reciprocal product has finitely many values. -/
def H1 : Prop :=
  ∀ (T : ℕ →* ℕ), T 2 = 2 →
    (∀ p, p.Prime → 3 ≤ p → T p = p * T (1+p)) →
    ∀ B : ℕ, ∃ C : Finset ℚ, ∀ n : ℕ, 0 < n →
      (∀ r, r.Prime → r ≠ 2 → (T n).factorization r ≤ 1 + B.factorization r) →
      n ≤ 2 ^ (T n).factorization 2 ∧
      ∃ c ∈ C, 0 < c ∧ ∃ S : Finset ℕ,
        n.primeFactors.erase 2 ⊆ S ∧
        (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≤ n) ∧
        (n : ℚ) * (∏ p ∈ S, (1 + 1 / (p : ℚ))) = c * 2 ^ (T n).factorization 2

/- Bound the number of distinct primes in a squarefree product of prescribed
rational abundancy after adjoining the component 2^(2^k). -/
def H2 : Prop :=
  ∀ q : ℚ, 0 < q → ∃ M : ℕ, ∀ (k : ℕ) (S : Finset ℕ),
    let x := 2 ^ (2 ^ k : ℕ) + 1
    ¬ x.Prime → Squarefree x → x.primeFactors.erase 2 ⊆ S →
    (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≤ x) →
    (∏ p ∈ S, (1 + 1 / (p : ℚ))) = q * (2 : ℚ) ^ (2 ^ k : ℕ) / x →
    S.card ≤ M

/- A strictly increasing sequence can hit only finitely many products of
a fixed length. Dickson's lemma gives two componentwise ordered tuples
of denominators, putting their products in the opposite order. -/
lemma fixed_length (m : ℕ) (g : ℕ → ℚ) (hg : StrictMono g) :
    {k : ℕ | ∃ f : Fin m → ℕ, (∀ i, 0 < f i) ∧
      (∏ i, (1 + 1 / (f i : ℚ))) = g k}.Finite := by
  classical
  let P (k : ℕ) := ∃ f : Fin m → ℕ, (∀ i, 0 < f i) ∧
    (∏ i, (1 + 1 / (f i : ℚ))) = g k
  change (Set.ofPred P).Finite
  by_contra h
  have hi : (Set.ofPred P).Infinite := h
  choose f hpos heq using (fun n => Nat.nth_mem_of_infinite hi n : ∀ n, P (Nat.nth P n))
  obtain ⟨a,b,hab,hle⟩ := wellQuasiOrdered_le f
  have hprod : (∏ i, (1 + 1 / (f b i : ℚ))) ≤ ∏ i, (1 + 1 / (f a i : ℚ)) := by
    apply Finset.prod_le_prod
    · intro i _
      positivity
    · intro i _
      apply add_le_add_right
      exact one_div_le_one_div_of_le (by exact_mod_cast hpos a i) (by exact_mod_cast hle i)
  rw [heq, heq] at hprod
  exact (hg (Nat.nth_strictMono hi hab)).not_ge hprod

lemma fermat_ratio_mono (q : ℚ) (hq : 0 < q) :
    StrictMono (fun k : ℕ =>
      q * (2 : ℚ) ^ (2 ^ k : ℕ) / ((2 : ℚ) ^ (2 ^ k : ℕ) + 1)) := by
  intro a b hab
  have hexp : (2 : ℕ)^a < 2^b := Nat.pow_lt_pow_right (by decide) hab
  have hv : (2 : ℚ)^(2^a : ℕ) < 2^(2^b : ℕ) := pow_lt_pow_right₀ (by norm_num) hexp
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_lt_mul_of_pos_left hv hq]

lemma finite_for_ratio (bounds : H2) (q : ℚ) (hq : 0 < q) :
    {k : ℕ | let x := 2 ^ (2 ^ k : ℕ) + 1
      ¬ x.Prime ∧ Squarefree x ∧ ∃ S : Finset ℕ, x.primeFactors.erase 2 ⊆ S ∧
        (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≤ x) ∧
        (∏ p ∈ S, (1 + 1 / (p : ℚ))) = q * (2 : ℚ) ^ (2 ^ k : ℕ) / x}.Finite := by
  obtain ⟨M,hM⟩ := bounds q hq
  let g (k : ℕ) := q * (2 : ℚ) ^ (2 ^ k : ℕ) / ((2 : ℚ) ^ (2 ^ k : ℕ) + 1)
  apply ((Finset.range (M+1)).finite_toSet.biUnion
    (fun m _ => fixed_length m g (fermat_ratio_mono q hq))).subset
  rintro k ⟨hc,hs,S,hroot,hp,he⟩
  have hcard := hM k S hc hs hroot hp he
  refine Set.mem_iUnion.mpr ⟨S.card, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
  refine ⟨S.orderEmbOfFin rfl, fun i => (hp _ (S.orderEmbOfFin_mem rfl i)).1.pos, ?_⟩
  calc
    _ = ∏ p ∈ S, (1 + 1 / (p : ℚ)) := by
      conv_rhs => rw [← S.map_orderEmbOfFin_univ rfl]
      rw [Finset.prod_map]
      rfl
    _ = g k := by simpa [g] using he

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1.H2 := by
  intro expand bounds T htwo hstep A B
  obtain ⟨C,hC⟩ := expand T htwo hstep B
  classical
  apply ((C.filter (0 < ·)).finite_toSet.biUnion (fun c hc =>
    (Finset.range (2*A+1)).finite_toSet.biUnion (fun j _ =>
      finite_for_ratio bounds (c * 2^j) (mul_pos (Finset.mem_filter.mp hc).2 (by positivity))))).subset
  rintro k ⟨hc,hs,hA,hB⟩
  let a := 2^k
  let x : ℕ := 2^a + 1
  let e := (T x).factorization 2
  obtain ⟨hl,c,hm,hcpos,S,hroot,hpr,he⟩ := hC x (by dsimp [x]; positivity) hB
  change x ≤ 2^e at hl
  change 2^e ≤ A*x at hA
  have ha : a ≤ e := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    exact (Nat.le_succ _).trans hl
  let j := e-a
  have hej : e = a+j := by dsimp [j]; omega
  have hx : x ≤ 2^a * 2 := by
    dsimp [x]
    have := Nat.two_pow_pos a
    omega
  have hj : 2^j ≤ 2*A := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos a)
    calc 2^a * 2^j = 2^e := by rw [hej,pow_add]
         _ ≤ A*x := hA
         _ ≤ A*(2^a*2) := Nat.mul_le_mul_left _ hx
         _ = 2^a * (2*A) := by ring
  have hj' : j < 2*A+1 := by have := Nat.lt_two_pow_self (n := j); omega
  refine Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨hm,hcpos⟩, ?_⟩⟩
  refine Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr hj', ?_⟩⟩
  refine ⟨hc,hs,S,hroot,hpr,?_⟩
  change _ = c * 2^j * (2 : ℚ)^a / (x : ℚ)
  apply (eq_div_iff (by dsimp [x]; positivity)).mpr
  change (x : ℚ) * _ = c * 2^e at he
  rw [hej,pow_add] at he
  linarith only [he, mul_comm (x : ℚ) (∏ p ∈ S, (1 + 1 / (p : ℚ)))]

end OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H2_R1
