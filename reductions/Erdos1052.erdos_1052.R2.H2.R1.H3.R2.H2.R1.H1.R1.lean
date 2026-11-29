import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H2_R1

/-!
For a simple-prime chain starting at r and ending at P = 2^k(r-1)+1,
extend it until its next term leaves the support. The fixed odd core
can supply P only when k is bounded by its unitary-divisor sum.
A binary supplier forces P+(r-1) ≤ 2^(a-k). Otherwise another
simple prime q must supply P, with 6P ≤ q+1. The two hypotheses
bound these remaining endpoint mechanisms separately.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H2_R1_H1_R1

/-- Every prescribed block extends to one whose next term is outside the support. -/
theorem maximal {S : Finset ℕ} {r k : ℕ} (h : (3 ≤ r ∧ r % 3 = 1 ∧ k < r-1 ∧
      ∀ i ≤ k, (2^i * (r-1) + 1) ∈ S))
    (sieve : ∀ j, 2 ≤ j → (∀ i ≤ j, (2^i * (r-1) + 1) ∈ S) → j < r-1) :
    ∃ j, k ≤ j ∧ (3 ≤ r ∧ r % 3 = 1 ∧ j < r-1 ∧
      ∀ i ≤ j, (2^i * (r-1) + 1) ∈ S) ∧ (2^(j+1) * (r-1) + 1) ∉ S := by
  classical
  obtain ⟨hr, hmod, hk, hchain⟩ := h
  let X := (Finset.range (r-1)).filter (fun j => ∀ i ≤ j, (2^i * (r-1) + 1) ∈ S)
  have kX : k ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk,hchain⟩
  have nonempty : X.Nonempty := ⟨k,kX⟩
  let j := X.max' nonempty
  have jX : j ∈ X := X.max'_mem nonempty
  have hparts := Finset.mem_filter.mp jX
  have next : (2^(j+1) * (r-1) + 1) ∉ S := by
    intro hn
    have extend (i : ℕ) (hi : i ≤ j+1) : (2^i * (r-1) + 1) ∈ S := by
      rcases Nat.lt_or_eq_of_le hi with hlt|rfl
      · exact hparts.2 _ (by omega)
      · exact hn
    have bound : j+1 < r-1 := by
      by_cases big : 2 ≤ j+1
      · exact sieve _ big extend
      · omega
    have mem : j+1 ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr bound,extend⟩
    have := X.le_max' _ mem
    change j+1 ≤ j at this
    omega
  exact ⟨j,X.le_max' _ kX,⟨hr,hmod,Finset.mem_range.mp hparts.1,hparts.2⟩,next⟩

/-- Fixed odd core factors, the binary shift, and simple shifts account for the endpoint. -/
theorem suppliers {S : Finset ℕ} {a c P : ℕ} (hP : P.Prime) (hmem : P ∈ S)
    (bal : ((2^a+1)*(∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)))*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*∏ p ∈ S,p) :
    P ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) ∨ P ∣ 2^a+1 ∨ ∃ q ∈ S, P ∣ 1+q := by
  have dv : P ∣ ∏ p ∈ S,p := Finset.dvd_prod_of_mem (fun p : ℕ => p) hmem
  have total := dvd_mul_of_dvd_right dv (2*(2^a*c))
  rw [← bal] at total
  rcases hP.dvd_mul.mp total with h|h
  · rcases hP.dvd_mul.mp h with h|h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
  · exact Or.inr (Or.inr ((hP.prime.dvd_finsetProd_iff _).mp h))

theorem other_multiplier {S : Finset ℕ} {r j q : ℕ}
    (hr : 3 ≤ r) (hm : r % 3 = 1) (hq : q.Prime) (hqS : q ∈ S)
    (hPprime : ((2^j * (r-1) + 1)).Prime) (hq2 : q ≠ 2)
    (hdiv : (2^j * (r-1) + 1) ∣ 1+q) (maximal : (2^(j+1) * (r-1) + 1) ∉ S) :
    6 * (2^j * (r-1) + 1) ≤ q+1 := by
  have hpos : 0 < 2^j := pow_pos (by decide) _
  have hP : 3 ≤ (2^j * (r-1) + 1) := by
    nlinarith [Nat.mul_le_mul_right (r-1) (show 1 ≤ 2^j by omega),
      Nat.sub_add_cancel (show 1 ≤ r by omega)]
  have h3 : ((2^j * (r-1) + 1)) % 3 = 1 := by
    have h' : (r-1)%3 = 0 := by omega
    simp [Nat.add_mod, Nat.mul_mod, h']
  have hodd := hPprime.odd_of_ne_two (show (2^j * (r-1) + 1) ≠ 2 by omega)
  obtain ⟨m,h⟩ := hdiv
  have hmod := hq.odd_of_ne_two hq2
  have hm2 : Even m := by
    have he : Even ((2^j * (r-1) + 1)*m) := by
      rw [←h]
      obtain ⟨u,hu⟩ := hmod
      exact ⟨u+1,by omega⟩
    exact (Nat.even_mul.mp he).resolve_left (Nat.not_even_iff_odd.mpr hodd)
  have hn2 : m ≠ 2 := by
    rintro rfl
    apply maximal
    have : (2^(j+1) * (r-1) + 1) = q := by
      simp only [pow_succ] at h ⊢
      nlinarith only [h]
    simpa [this] using hqS
  have hn4 : m ≠ 4 := by
    rintro rfl
    have dvd3 : 3 ∣ q := by omega
    have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hq).mp dvd3
    omega
  have bound : 6 ≤ m := by
    obtain ⟨v,hv⟩ := hm2
    by_contra! bad
    have : m=0 ∨ m=2 ∨ m=4 := by omega
    rcases this with h0|h2|h4
    · simp [h0] at h
    · contradiction
    · contradiction
  calc 6 * (2^j * (r-1) + 1) = (2^j * (r-1) + 1) * 6 := Nat.mul_comm _ _
       _ ≤ (2^j * (r-1) + 1) * m := Nat.mul_le_mul_left _ bound
       _ = q+1 := h.symm.trans (Nat.add_comm _ _)

private theorem sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) (hc0 : c ≠ 0) :
    (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) = (2^a+1)*(∏ p ∈ c.primeFactors, (1+p^c.factorization p)) := by
  have hb : (2:ℕ)^a ≠ 0 := pow_ne_zero _ (by decide)
  have h2c : ¬2 ∣ c := by obtain ⟨i,hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2^a*c).factorization p =
      (if 2=p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0,Nat.prime_two.factorization_pow]
    simp [Finsupp.single_apply,eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0,Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union,Finset.prod_insert h2,hfac]
  simp only [if_true,h2val,add_zero,Nat.add_comm 1 (2^a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]

theorem seed_gap {P k d a : ℕ} (hP : P = 2^k * d + 1)
    (hcop : P.Coprime 2) (hd : 0 < d) (hthree : 3 ∣ d)
    (hseed : P ∣ 2^a + 1) :
    k ≤ a ∧ P + d ≤ 2^(a-k) ∧ 2*k < a := by
  have hkpos : 0 < 2^k := by positivity
  have hpower : 2^k ≤ 2^a := by
    have hdvd := Nat.le_of_dvd (by positivity : 0 < 2^a + 1) hseed
    nlinarith
  have hka : k ≤ a := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpower
  have hsplit : 2^k * 2^(a-k) = 2^a := by rw [← pow_add, Nat.add_sub_of_le hka]
  have hself : P ∣ 2^k*d+1 := hP ▸ dvd_refl _
  have hcong : 2^(a-k) ≡ d [MOD P] := by
    apply Nat.ModEq.cancel_left_of_coprime (hcop.pow_right k)
    apply Nat.ModEq.add_right_cancel' 1
    rw [hsplit]
    exact (Nat.modEq_zero_iff_dvd.mpr hseed).trans (Nat.modEq_zero_iff_dvd.mpr hself).symm
  have hne : 2^(a-k) ≠ d := by
    intro he
    have hthreePow : 3 ∣ 2^(a-k) := he ▸ hthree
    exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hthreePow)
  have hgap : P+d ≤ 2^(a-k) := by
    by_contra! hshort
    apply hne
    apply hcong.eq_of_abs_lt
    have hdp : d < P := by nlinarith
    have H₁ : (2^(a-k) : ℕ) < P + d := hshort
    have H₂ : (d : ℤ) < (P : ℤ) := Int.ofNat_lt.mpr hdp
    have H₃ : ((2^(a-k) : ℕ) : ℤ) < (P : ℤ) + (d : ℤ) := Int.ofNat_lt.mpr H₁
    have H₄ : 0 ≤ ((2^(a-k) : ℕ) : ℤ) := Int.natCast_nonneg _
    exact abs_lt.mpr ⟨by linarith only [H₃], by linarith only [H₂,H₄]⟩
  have hpowlt : 2^k < 2^(a-k) := by nlinarith
  have hklt : k < a-k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpowlt
  exact ⟨hka,hgap,by omega⟩

/-- Bound maximal chains whose endpoint divides the binary shift. The gap includes
the chain's base as well as its terminal prime. -/
def H1 : Prop :=
  ∀ (c : ℕ), (Odd c ∧ (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) ∧
    2 ≤ c.primeFactors.card ∧ ¬ (¬ 7 ∣ c ∧ ¬ 13 ∣ c ∧
      91 ∣ ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p))) →
    ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      (5 ≤ a ∧ 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧ u * (∏ p ∈ S, (1+p)) = (2*b) * ∏ p ∈ S, p) →
      ∀ r k : ℕ, (3 ≤ r ∧ r % 3 = 1 ∧ k < r-1 ∧ ∀ i ≤ k, 2^i * (r-1) + 1 ∈ S) →
      let P := 2^k * (r-1) + 1
      2^(k+1) * (r-1) + 1 ∉ S → (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) < P →
      P ∣ 2^a+1 → P + (r-1) ≤ 2^(a-k) → 2*k < a → k ≤ B

/-- Bound maximal chains whose endpoint is supplied by a simple prime outside
the chain. Its shift is a multiple of the endpoint at least six times as large. -/
def H2 : Prop :=
  ∀ (c : ℕ), (Odd c ∧ (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) ∧
    2 ≤ c.primeFactors.card ∧ ¬ (¬ 7 ∣ c ∧ ¬ 13 ∣ c ∧
      91 ∣ ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p))) →
    ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      (5 ≤ a ∧ 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧ u * (∏ p ∈ S, (1+p)) = (2*b) * ∏ p ∈ S, p) →
      ∀ r k : ℕ, (3 ≤ r ∧ r % 3 = 1 ∧ k < r-1 ∧ ∀ i ≤ k, 2^i * (r-1) + 1 ∈ S) →
      let P := 2^k * (r-1) + 1
      2^(k+1) * (r-1) + 1 ∉ S → (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) < P →
      ¬ P ∣ 2^a+1 → ∀ q ∈ S, P ∣ q+1 → 6*P ≤ q+1 → k ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H2_R1.H1 := by
  intro h1 h2 c hc hfactor hcard hex
  have hcore : (Odd c ∧ (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) ∧ 2 ≤ c.primeFactors.card ∧
      ¬ (¬ 7 ∣ c ∧ ¬ 13 ∣ c ∧ 91 ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)))) := ⟨hc,hfactor,hcard,hex⟩
  obtain ⟨B1,hB1⟩ := h1 c hcore
  obtain ⟨B2,hB2⟩ := h2 c hcore
  refine ⟨max ((∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p))) (max B1 B2),?_⟩
  intro a S
  dsimp only
  intro ha size interval primes bal r k hr hmod hk hchain
  have hS : (5 ≤ a ∧ 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 (∏ p ∈ (2^a*c).primeFactors, (1 + p ^ (2^a*c).factorization p)) ∧
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c) ∧
      (∏ p ∈ (2^a*c).primeFactors, (1 + p ^ (2^a*c).factorization p)) * (∏ p ∈ S, (1+p)) = 2*(2^a*c)*∏ p ∈ S, p) := ⟨ha,size,interval,primes,bal⟩
  have hblock : (3 ≤ r ∧ r % 3 = 1 ∧ k < r-1 ∧
      ∀ i ≤ k, (2^i * (r-1) + 1) ∈ S) := ⟨hr,hmod,hk,hchain⟩
  have sieve (j : ℕ) (hj : 2 ≤ j) (ch : ∀ i ≤ j, (2^i * (r-1) + 1) ∈ S) : j < r-1 :=
    (OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H2_R1.sieve
      (fun p hp => (primes p hp).1) hr hj ch).2
  obtain ⟨j,hkj,hj,hmax⟩ := maximal hblock sieve
  have hPmem : (2^j * (r-1) + 1) ∈ S := hj.2.2.2 _ le_rfl
  have hprime := (primes _ hPmem).1
  have hP3 : 3 ≤ (2^j * (r-1) + 1) := (Finset.mem_Icc.mp (interval hPmem)).1
  have hbig : j ≤ (2^j * (r-1) + 1) := by
    have h1 : j < 2^j := Nat.lt_two_pow_self
    nlinarith [Nat.mul_le_mul_left (2^j) (show 1 ≤ r-1 by omega)]
  by_cases small : (2^j * (r-1) + 1) ≤ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p))
  · exact le_trans (by omega : k ≤ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p))) (le_max_left _ _)
  have large : (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) < (2^j * (r-1) + 1) := by omega
  by_cases hd : (2^j * (r-1) + 1) ∣ 2^a+1
  · have cop := (Nat.coprime_primes hprime Nat.prime_two).mpr (show (2^j * (r-1) + 1) ≠ 2 by omega)
    have three : 3 ∣ r-1 := by omega
    have g := seed_gap (show (2^j * (r-1) + 1) = 2^j*(r-1)+1 from rfl)
      cop (show 0 < r-1 by omega) three hd
    exact (hkj.trans (hB1 a S hS r j hj hmax large hd g.2.1 g.2.2)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · have normalized : ((2^a+1)*(∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)))*(∏ p ∈ S, (1+p)) = 2*(2^a*c)*∏ p ∈ S,p := by
      rw [← sigma_power_two_times (by omega : 0<a) hc hc.pos.ne']
      exact bal
    rcases suppliers hprime hPmem normalized with hcoreDiv|hseed|⟨q,hq,hshift⟩
    · have pos : 0 < (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) := Finset.prod_pos (fun p _ => by positivity)
      exact (small (Nat.le_of_dvd pos hcoreDiv)).elim
    · exact (hd hseed).elim
    · have q3 : 3 ≤ q := (Finset.mem_Icc.mp (interval hq)).1
      have big := other_multiplier hr hmod (primes q hq).1 hq hprime (by omega) hshift hmax
      exact (hkj.trans (hB2 a S hS r j hj hmax large hd q hq (by simpa [Nat.add_comm] using hshift) big)).trans
        ((le_max_right _ _).trans (le_max_right _ _))

theorem steps_necessary :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H2_R1.H1 → H1 ∧ H2 := by
  intro original
  have bounded (c : ℕ) (good : (Odd c ∧ (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) ∧ 2 ≤ c.primeFactors.card ∧
      ¬ (¬ 7 ∣ c ∧ ¬ 13 ∣ c ∧ 91 ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p))))) :
      ∃ B : ℕ, ∀ a S, (5 ≤ a ∧ 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 (∏ p ∈ (2^a*c).primeFactors, (1 + p ^ (2^a*c).factorization p)) ∧
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c) ∧
      (∏ p ∈ (2^a*c).primeFactors, (1 + p ^ (2^a*c).factorization p)) * (∏ p ∈ S, (1+p)) = 2*(2^a*c)*∏ p ∈ S, p) → ∀ r k, (3 ≤ r ∧ r % 3 = 1 ∧ k < r-1 ∧
      ∀ i ≤ k, (2^i * (r-1) + 1) ∈ S) → k ≤ B := by
    obtain ⟨hc,hpow,hcard,hex⟩ := good
    obtain ⟨B,hB⟩ := original c hc hpow hcard hex
    refine ⟨B,?_⟩
    rintro a S ⟨ha,hcard,hsub,hpr,hbal⟩ r k ⟨hr,hm,hk,hchain⟩
    exact hB a S ha hcard hsub hpr hbal r k hr hm hk hchain
  constructor
  · intro c good
    obtain ⟨B,hB⟩ := bounded c good
    exact ⟨B,fun a S hS r k hk _ _ _ _ _ => hB a S hS r k hk⟩
  · intro c good
    obtain ⟨B,hB⟩ := bounded c good
    exact ⟨B,fun a S hS r k hk _ _ _ _ _ _ _ => hB a S hS r k hk⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H2_R1_H1_R1

