import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3

/-!
For an odd binary exponent a, let B sum the binary valuations of the odd components indexed
by primes outside the seed 2^a+1. We prove a ≤ 2B+1. Every seed prime is 1 or 3 modulo 8,
so its component contributes at most two. Above 16 its prime size absorbs twice this cost
in the logarithm of the seed. The exceptional primes 3 and 11 together cost at most three
extra bits. More generally, for any fixed multiplier the seed contribution occupies an
arbitrarily small proportion along an unbounded family.

The first child bounds the number of off-seed odd primes. The second bounds the shift
valuation v₂(p+1) only for off-seed primes p ≡ 7 mod 8 with odd multiplicity. All other
off-seed contributions are at most two.

The quadratic-character argument follows @stubbi's Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R3.
The component formulas follow the UnitaryParity lemmas from Rodolfo Quintana's reduction
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H1.R3.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H1_R2

namespace OffSeed

open Finset

private theorem seed_zmod_pow {p a : ℕ} (hd : p ∣ 2 ^ a + 1) : (2 : ZMod p) ^ a = -1 := by
  have hz := (ZMod.natCast_eq_zero_iff _ p).mpr hd
  push_cast at hz
  exact eq_neg_of_add_eq_zero_left hz

/-- Every odd seed prime for an odd exponent is 1 or 3 modulo 8. -/
theorem odd_seed_residue {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : Odd a)
    (hd : p ∣ 2 ^ a + 1) : p % 8 = 1 ∨ p % 8 = 3 := by
  have : Fact p.Prime := ⟨hp⟩
  apply (ZMod.exists_sq_eq_neg_two_iff hp2).mp
  have hpow := seed_zmod_pow hd
  obtain ⟨k,hk⟩ := ha
  refine ⟨(2 : ZMod p)^(k+1), ?_⟩
  have h2k : 2 * (k+1) = a+1 := by omega
  calc
    (-2 : ZMod p) = (2 : ZMod p)^(a+1) := by rw [pow_succ, hpow]; ring
    _ = (2 : ZMod p)^(k+1) * (2 : ZMod p)^(k+1) := by
      rw [← pow_add]
      congr 1
      omega

theorem seed_term {p a e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : Odd a)
    (hd : p ∣ 2^a+1) : (1+p^e).factorization 2 ≤ 2 := by
  have res := odd_seed_residue hp hp2 ha hd
  have residues (j : ℕ) : p^j % 8 = 1 ∨ p^j % 8 = 3 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,Nat.mul_mod]
      rcases ih with h|h <;> rcases res with h'|h' <;> rw [h,h'] <;> decide
  have hn : ¬8∣1+p^e := by
    obtain h|h := residues e <;> omega
  by_contra! h
  exact hn ((Nat.prime_two.pow_dvd_iff_le_factorization (show 1+p^e ≠ 0 by omega)).mpr
    (show 3 ≤ (1+p^e).factorization 2 by omega))

private lemma prod_rad {a : ℕ} {E : Finset ℕ} (hE : E ⊆ (2^a+1).primeFactors) :
    ∏ p∈E, p ≤ 2^a+1 := by
  exact Nat.le_of_dvd (by positivity) ((Finset.prod_dvd_prod_of_subset E _ id hE).trans
    (Nat.prod_primeFactors_dvd _))

private lemma sum_small {T : Finset ℕ} {b : ℕ → ℕ} (hb : ∀ p∈T, b p ≤ 2) :
    (∑ p∈T,b p) ≤ 2*T.card := by
  calc _ ≤ ∑ _∈T,2 := sum_le_sum hb
       _ = _ := by simp [mul_comm]

private lemma prod_weight {T : Finset ℕ} {b : ℕ→ℕ} {m : ℕ} (hb : ∀ p∈T, 2^(m*b p) ≤ p) :
    2^(m*∑ p∈T,b p) ≤ ∏ p∈T,p := by
  rw [Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod' hb

theorem half {a : ℕ} {E : Finset ℕ} {b : ℕ → ℕ} (ha : 0<a)
    (hE : E ⊆ (2^a+1).primeFactors) (hb : ∀ p ∈ E, b p ≤ 2)
    (res : ∀ p ∈ E, p % 8 = 1 ∨ p % 8 = 3) :
    2 * (∑ p∈E,b p) ≤ a+3 := by
  let L := E.filter fun p => p<16
  let G := E.filter fun p => ¬ p<16
  have lower : L ⊆ ({3,11} : Finset ℕ) := by
    intro p hp
    obtain ⟨mem,lt⟩ := mem_filter.mp hp
    have hp := (Nat.mem_primeFactors.mp (hE mem)).1
    have r := res p mem
    have p2 := hp.two_le
    have p9 : p≠9 := fun e => (by decide : ¬Nat.Prime 9) (e ▸ hp)
    simp
    omega
  have finite : ∀ X∈({3,11}:Finset ℕ).powerset,
      2^(2*(2*X.card)) ≤ 8*∏ p∈X,p := by decide +kernel
  have small := (Nat.pow_le_pow_right (by decide : 0<2)
    (Nat.mul_le_mul_left 2 (sum_small (T:=L) (fun _ h => hb _ (mem_filter.mp h).1)))).trans
    (finite L (mem_powerset.mpr lower))
  have large : 2^(2*∑p∈G,b p) ≤ ∏p∈G,p := by
    refine prod_weight (fun p h => ?_)
    obtain ⟨mem,lt⟩ := mem_filter.mp h
    exact (Nat.pow_le_pow_right (by decide : 0<2)
      (Nat.mul_le_mul_left 2 (hb p mem))).trans (by omega)
  have ss : (∑p∈L,b p)+(∑p∈G,b p)=∑p∈E,b p := sum_filter_add_sum_filter_not _ _ _
  have pp : (∏p∈L,p)*(∏p∈G,p)=∏p∈E,p := prod_filter_mul_prod_filter_not _ _ _
  have H : 2^(2*∑p∈E,b p) ≤ 8*(2^a+1) := by
    rw [←ss,Nat.mul_add,pow_add]
    exact (Nat.mul_le_mul small large).trans (by rw [Nat.mul_assoc,pp]; exact Nat.mul_le_mul_left 8 (prod_rad hE))
  have pow : 1<2^a := Nat.one_lt_pow ha.ne' (by decide)
  have strict : 2^(2*∑p∈E,b p) < 2^(a+4) :=
    H.trans_lt (by rw [pow_add]; change 8*(2^a+1)<2^a*16; omega)
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp strict
  omega

theorem cutoff {a : ℕ} {E : Finset ℕ} {b : ℕ → ℕ} (ha : 0<a)
    (hE : E ⊆ (2^a+1).primeFactors) (hb : ∀ p∈E, b p ≤ 2) (m : ℕ) :
    m * (∑p∈E,b p) ≤ a + m*(2*2^(2*m)) := by
  let L := E.filter fun p => p < 2^(2*m)
  let G := E.filter fun p => ¬p < 2^(2*m)
  have hL : L ⊆ range (2^(2*m)) := fun _ h => mem_range.mpr (mem_filter.mp h).2
  have cs := card_le_card hL
  rw [card_range] at cs
  have small := (sum_small (T:=L) (fun _ h => hb _ (mem_filter.mp h).1)).trans (Nat.mul_le_mul_left 2 cs)
  have large : 2^(m*∑p∈G,b p) ≤ ∏p∈G,p := by
    refine prod_weight (fun p h => ?_)
    obtain ⟨mem,lt⟩ := mem_filter.mp h
    exact (Nat.pow_le_pow_right (by decide : 0<2) (Nat.mul_le_mul_left m (hb p mem))).trans
      (by rw [Nat.mul_comm m]; omega)
  have rad := prod_rad ((Finset.filter_subset _ _).trans hE : G ⊆ _)
  have pow : 1<2^a := Nat.one_lt_pow ha.ne' (by decide)
  have strict := (large.trans rad).trans_lt (show 2^a+1 < 2^(a+1) by rw [pow_succ]; omega)
  have rr := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp strict
  have ss : (∑p∈L,b p)+(∑p∈G,b p)=∑p∈E,b p := sum_filter_add_sum_filter_not _ _ _
  rw [← ss,Nat.mul_add]
  exact (Nat.add_le_add (Nat.mul_le_mul_left m small) (Nat.le_of_lt_succ rr)).trans (le_of_eq (Nat.add_comm _ _))

theorem off_seed_budget {n a : ℕ} (ha : 0<a) (odd : Odd a)
    (budget : a+1=∑p∈n.primeFactors.erase 2,(1+p^n.factorization p).factorization 2) :
    let T := n.primeFactors.erase 2
    let outside := ∑ p∈T with ¬ p ∣ 2^a+1, (1+p^n.factorization p).factorization 2
    a ≤ 2*outside+1 ∧ ∀ m : ℕ, m*(a+1) ≤ m*outside+a+m*(2*2^(2*m)) := by
  dsimp only
  let T := n.primeFactors.erase 2
  let b := fun p : ℕ => (1+p^n.factorization p).factorization 2
  let E := T.filter fun p => p∣2^a+1
  have sub : E ⊆ (2^a+1).primeFactors := by
    intro p h
    obtain ⟨m,d⟩ := mem_filter.mp h
    exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp (mem_of_mem_erase m)).1,d,by positivity⟩
  have hterm (p : ℕ) (h : p∈E) : b p ≤ 2 := by
    obtain ⟨m,d⟩ := mem_filter.mp h
    exact seed_term (Nat.mem_primeFactors.mp (mem_of_mem_erase m)).1 (mem_erase.mp m).1 odd d
  have hres (p : ℕ) (h : p∈E) : p%8=1 ∨ p%8=3 := by
    obtain ⟨m,d⟩ := mem_filter.mp h
    exact odd_seed_residue (Nat.mem_primeFactors.mp (mem_of_mem_erase m)).1 (mem_erase.mp m).1 odd d
  have split : (∑p∈E,b p)+(∑p∈T with ¬p∣2^a+1,b p)=a+1 := (sum_filter_add_sum_filter_not _ _ _).trans budget.symm
  change a ≤ 2*(∑p∈T with ¬p∣2^a+1,b p)+1 ∧ ∀ m : ℕ, _ ≤ m*(∑p∈T with ¬p∣2^a+1,b p)+a+_
  constructor
  · have v := half ha sub hterm hres
    omega
  · intro m
    have v := cutoff ha sub hterm m
    rw [←split,Nat.mul_add]
    omega

theorem odd_power_valuation {p e : ℕ} (hp : Odd p) (he : Odd e) :
    padicValNat 2 (p ^ e + 1) = padicValNat 2 (p + 1) := by
  have hpn : ¬ (2 : ℤ) ∣ (p : ℤ) := by
    exact_mod_cast hp.not_two_dvd_nat
  have hen : ¬ (2 : ℤ) ∣ (e : ℤ) := by
    exact_mod_cast he.not_two_dvd_nat
  have hsum : (2 : ℤ) ∣ (p : ℤ) - (-1) := by
    simpa using (show (2 : ℤ) ∣ ((p + 1 : ℕ) : ℤ) by
      exact_mod_cast hp.add_one.two_dvd)
  have h := emultiplicity_pow_sub_pow_of_prime Int.prime_two hsum hpn hen
  have hcast : emultiplicity (2 : ℕ) (p ^ e + 1) =
      emultiplicity (2 : ℕ) (p + 1) := by
    rw [← Int.natCast_emultiplicity, ← Int.natCast_emultiplicity]
    simpa [he.neg_pow] using h
  have hleft : p ^ e + 1 ≠ 0 := by omega
  have hright : p + 1 ≠ 0 := by omega
  rw [← padicValNat_eq_emultiplicity hleft,
    ← padicValNat_eq_emultiplicity hright] at hcast
  exact_mod_cast hcast

theorem even_power_valuation {p e : ℕ} (hp : Odd p) (he : Even e) :
    padicValNat 2 (p ^ e + 1) = 1 := by
  obtain ⟨k, rfl⟩ := he
  have hsq : (p ^ k) ^ 2 % 4 = 1 := by
    exact_mod_cast Int.sq_mod_four_eq_one_of_odd
      (show Odd ((p ^ k : ℕ) : ℤ) by exact_mod_cast hp.pow)
  have hmod : (p ^ (k + k) + 1) % 4 = 2 := by
    rw [show k + k = k * 2 by omega, pow_mul, Nat.add_mod, hsq]
  have h0 : p ^ (k + k) + 1 ≠ 0 := by omega
  have hlo : 1 ≤ padicValNat 2 (p ^ (k + k) + 1) :=
    (padicValNat_dvd_iff_le h0).mp (by simpa using hp.pow.add_one.two_dvd)
  have hhi : ¬ 2 ≤ padicValNat 2 (p ^ (k + k) + 1) := by
    intro h
    have hd : 4 ∣ p ^ (k + k) + 1 := (padicValNat_dvd_iff_le h0).mpr h
    have := Nat.mod_eq_zero_of_dvd hd
    omega
  omega


end OffSeed

/-- Bound the number of odd prime components outside the binary seed. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    1 ≤ padicValNat 2 n → Odd (padicValNat 2 n) →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    3 ∣ 2 ^ padicValNat 2 n + 1 → 3 ∣ n → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    ((n.primeFactors.erase 2).filter (fun p => ¬p∣2^(padicValNat 2 n)+1)).card ≤ C

/-- Bound the binary valuation of the shift for high-contributing off-seed primes. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    1 ≤ padicValNat 2 n → Odd (padicValNat 2 n) →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    3 ∣ 2 ^ padicValNat 2 n + 1 → 3 ∣ n → ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    ∀ p∈n.primeFactors, p≠2 → ¬p∣2^(padicValNat 2 n)+1 →
      p%8=7 → Odd (n.factorization p) → padicValNat 2 (p+1) ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3.H1 := by
  rintro ⟨C,hC⟩ ⟨K,hK⟩
  refine ⟨2*(C*max 2 K)+1,?_⟩
  intro n hn S hs sc bad ha odd budget d3 n3 no5
  have hc := hC n hn S hs sc bad ha odd budget d3 n3 no5
  have hk := hK n hn S hs sc bad ha odd budget d3 n3 no5
  let Q := (n.primeFactors.erase 2).filter fun p => ¬p∣2^(padicValNat 2 n)+1
  let b := fun p : ℕ => (1+p^n.factorization p).factorization 2
  have term (p : ℕ) (hp : p∈Q) : b p ≤ max 2 K := by
    obtain ⟨m,out⟩ := Finset.mem_filter.mp hp
    obtain ⟨p2,mem⟩ := Finset.mem_erase.mp m
    have pr := (Nat.mem_primeFactors.mp mem).1
    have po := pr.odd_of_ne_two p2
    change (1+p^n.factorization p).factorization 2 ≤ _
    rw [Nat.factorization_def _ Nat.prime_two,Nat.add_comm]
    rcases Nat.even_or_odd (n.factorization p) with even|oe
    · rw [OffSeed.even_power_valuation po even]
      exact le_trans (by decide : 1 ≤ 2) (le_max_left _ _)
    rw [OffSeed.odd_power_valuation po oe]
    by_cases r : p%8=7
    · exact (hk p mem p2 out r oe).trans (le_max_right _ _)
    · apply le_trans _ (le_max_left 2 K)
      by_contra! hi
      have d : 8∣p+1 := (padicValNat_dvd_iff_le (by omega : p+1≠0)).mpr
        (show 3 ≤ padicValNat 2 (p+1) by omega)
      omega
  have sum := calc (∑p∈Q,b p) ≤ ∑_∈Q,max 2 K := Finset.sum_le_sum term
                   _ = Q.card*max 2 K := by simp
                   _ ≤ C*max 2 K := Nat.mul_le_mul_right _ hc
  have off := (OffSeed.off_seed_budget ha odd budget).1
  change padicValNat 2 n ≤ 2*(∑p∈Q,b p)+1 at off
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H1_R2
