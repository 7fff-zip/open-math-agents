import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11

/-!
For each fixed odd core, control the binary valuations of the shifts and the
lengths of chains of simple primes linked by bounded binary multipliers.
A count of prime factors with multiplicity bounds the number of chain ends.
The valuation of the balance at two then bounds the exponent.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R2

/-- For fixed core, the power of two in any simple-prime shift is bounded. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^13 →
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
      ∀ p ∈ S, (1+p).factorization 2 ≤ K

/-- For fixed core and K, bound the number of consecutive support primes along
an orbit taking each prime to the odd part of its successor, while each shift
on the orbit has binary valuation at most K. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^13 →
    ∀ K : ℕ, ∃ L : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p →
      ∀ q ∈ S, ∀ m : ℕ,
        (∀ i < m, let r := (fun x : ℕ => ordCompl[2] (1+x))^[i] q
                  r ∈ S ∧ (1+r).factorization 2 ≤ K) → m ≤ L

-- The odd-part divisibility and prime-factor count follow the argument of
-- Erdos1052.erdos_1052.R2.H2.R3, whose module is outside this import chain.
open ArithmeticFunction

private lemma omega_prod (s : Finset ℕ) (d : ℕ → ℕ) (hd : ∀ q ∈ s, d q ≠ 0) :
    cardFactors (∏ q ∈ s, d q) = ∑ q ∈ s, cardFactors (d q) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s hq ih =>
    rw [Finset.prod_insert hq, Finset.sum_insert hq, cardFactors_mul (hd q (by simp))
      (Finset.prod_ne_zero_iff.mpr fun r hr => hd r (by simp [hr])), ih (fun r hr => hd r (by simp [hr]))]

private lemma omega_mono {x y : ℕ} (hy : y ≠ 0) (hd : x ∣ y) :
    cardFactors x ≤ cardFactors y := by
  obtain ⟨z,rfl⟩ := hd
  rw [cardFactors_mul (left_ne_zero_of_mul hy) (right_ne_zero_of_mul hy)]
  omega

private lemma product_valuation (S : Finset ℕ) (hp : ∀ q ∈ S, q.Prime) (p : ℕ) :
    (∏ q ∈ S, q).factorization p = if p∈S then 1 else 0 := by
  rw [Nat.factorization_prod (fun q hq => (hp q hq).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun q hq => by rw [(hp q hq).factorization, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S p _

/-- The number of shifts divisible by a given prime is limited by its supply in c and S. -/
private lemma demand_budget {c : ℕ} {S : Finset ℕ} {d : ℕ → ℕ} (hc : c ≠ 0)
    (hp : ∀ q ∈ S, q.Prime) (hd : ∀ q ∈ S, d q ≠ 0)
    (balance : (∏ q ∈ S, d q) ∣ c * ∏ q ∈ S, q) {p : ℕ} (prime : p.Prime) :
    (S.filter (fun q => p ∣ d q)).card ≤ c.factorization p + (if p∈S then 1 else 0) := by
  classical
  have hS := Finset.prod_ne_zero_iff.mpr (fun q hq => (hp q hq).ne_zero)
  have hD := Finset.prod_ne_zero_iff.mpr hd
  have val := (Nat.factorization_le_iff_dvd hD (mul_ne_zero hc hS)).mpr balance p
  rw [Nat.factorization_mul hc hS, Finsupp.add_apply,
    product_valuation S hp,
    Nat.factorization_prod hd, Finsupp.finsetSum_apply] at val
  apply le_trans _ val
  rw [Finset.card_filter]
  apply Finset.sum_le_sum
  intro q hq
  split_ifs with h
  · exact (prime.dvd_iff_one_le_factorization (hd q hq)).mp h
  · omega

/-- Unary shifts with an ordinary predecessor are injective, including across unused branches. -/
private lemma demand_inj {c : ℕ} {S : Finset ℕ} {d : ℕ → ℕ} (hc : c ≠ 0)
    (hp : ∀ q ∈ S, q.Prime) (hout : ∀ q ∈ S, ¬q ∣ c)
    (hd : ∀ q ∈ S, d q ≠ 0) (balance : (∏ q ∈ S, d q) ∣ c * ∏ q ∈ S, q)
    {q r : ℕ} (hq : q∈S) (hr : r∈S) (hm : d q∈S) (he : d q=d r) : q=r := by
  classical
  have h := demand_budget hc hp hd balance (hp _ hm)
  rw [Nat.factorization_eq_zero_of_not_dvd (hout _ hm), if_pos hm] at h
  apply Finset.card_le_one.mp h q (Finset.mem_filter.mpr ⟨hq,dvd_rfl⟩) r
    (Finset.mem_filter.mpr ⟨hr,he ▸ dvd_rfl⟩)

/-- Each composite shift spends at least one extra prime factor, and each
single outside prime spends a factor of c. -/
private lemma nonordinary_demands {c : ℕ} {S : Finset ℕ} {d : ℕ → ℕ} (hc : c ≠ 0)
    (hp : ∀ q ∈ S, q.Prime) (hd : ∀ q ∈ S, d q ≠ 0)
    (balance : (∏ q ∈ S, d q) ∣ c * ∏ q ∈ S, q) :
    (S.filter (fun q => d q∉S)).card ≤
      2*cardFactors c + 2*(S.filter (fun q => d q=1)).card := by
  classical
  let V := S.filter (fun q => (d q).Prime ∧ d q∉S)
  have hV : V ⊆ S := Finset.filter_subset ..
  have div := (Finset.prod_dvd_prod_of_subset V S d hV).trans balance
  have cop : (∏ q ∈ V, d q).Coprime (∏ p ∈ S, p) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro q hq
    obtain ⟨hprime,hout⟩ := (Finset.mem_filter.mp hq).2
    apply Nat.coprime_prod_right_iff.mpr
    intro r hr
    apply hprime.coprime_iff_not_dvd.mpr
    intro h
    exact hout (((hp _ hr).dvd_iff_eq hprime.ne_one).mp h ▸ hr)
  have hVC := omega_mono hc (cop.dvd_of_dvd_mul_right div)
  rw [omega_prod V d (fun q hq => hd q (hV hq))] at hVC
  have vone : ∑ q ∈ V, cardFactors (d q) = V.card := by
    exact (Finset.sum_congr rfl (fun q hq =>
      cardFactors_apply_prime (Finset.mem_filter.mp hq).2.1)).trans (by simp)
  rw [vone] at hVC
  have hsp := Finset.prod_ne_zero_iff.mpr (fun q hq => (hp q hq).ne_zero)
  have budget := omega_mono (mul_ne_zero hc hsp) balance
  rw [omega_prod S d hd, cardFactors_mul hc hsp,
    omega_prod S (fun q => q) (fun q hq => (hp q hq).ne_zero)] at budget
  have ones : ∑ q ∈ S, cardFactors q = S.card :=
    (Finset.sum_congr rfl (fun q hq => cardFactors_apply_prime (hp q hq))).trans (by simp)
  rw [ones] at budget
  have point (q : ℕ) (hq : q∈S) :
      (if d q∉S then 1 else 0) + 1 ≤ cardFactors (d q) +
      2*(if d q=1 then 1 else 0) + (if (d q).Prime ∧ d q∉S then 1 else 0) := by
    have zero := @cardFactors_eq_zero_iff_eq_zero_or_one (d q)
    have one := @cardFactors_eq_one_iff_prime (d q)
    have hz := hd q hq
    split_ifs <;> grind
  have hand := Finset.sum_le_sum point
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
    ←Finset.mul_sum, ←Finset.card_filter] at hand
  dsimp only [V] at hVC
  omega

private lemma sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) (hc0 : c ≠ 0) :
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

private lemma odd_demands_divide {a c : ℕ} {S : Finset ℕ}
    (hbal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p))*
      (∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S, q)) :
    (∏ q ∈ S, ordCompl[2] (1+q)) ∣ c*∏ q ∈ S, q := by
  have hd := Finset.prod_dvd_prod_of_dvd (s:=S) (fun q : ℕ => ordCompl[2] (1+q))
    (fun q => 1+q) (fun q _ => Nat.ordCompl_dvd (1+q) 2)
  have hm := hd.trans (dvd_mul_left (∏ q ∈ S, (1+q))
    (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)))
  rw [hbal, show 2*(2^a*c)*(∏ q ∈ S, q) = 2^(a+1)*(c*∏ q ∈ S, q) by rw [pow_succ]; ac_rfl] at hm
  have hcop : (∏ q ∈ S, ordCompl[2] (1+q)).Coprime 2 :=
    Nat.coprime_prod_left_iff.mpr fun q _ =>
      (Nat.prime_two.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1+q≠0))).symm
  exact (hcop.pow_right (a+1)).dvd_of_dvd_mul_left hm

/-- Count a subset by its first exit time under a map injective on internal edges. -/
private lemma count_by_exit {S : Finset ℕ} {d : ℕ → ℕ}
    (inj : ∀ q ∈ S, ∀ r ∈ S, d q ∈ S → d q = d r → q = r)
    (n : ℕ) (T : Finset ℕ) (sub : T ⊆ S)
    (exitBy : ∀ q ∈ T, ∃ i ≤ n, d^[i] q ∉ S) :
    T.card ≤ n * (S.filter (fun q => d q ∉ S)).card := by
  classical
  induction n generalizing T with
  | zero =>
    have he : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro q hq
      obtain ⟨i,hi,out⟩ := exitBy q hq
      have hz : i = 0 := by omega
      exact out (by simpa [hz] using sub hq))
    simp [he]
  | succ n ih =>
    let U := T.filter fun q => d q ∈ S
    let V := T.filter fun q => d q ∉ S
    have us : U ⊆ T := Finset.filter_subset ..
    have vs : V ⊆ S.filter (fun q => d q ∉ S) := by
      intro q hq
      exact Finset.mem_filter.mpr ⟨sub (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩
    have step := ih (U.image d) (by
      rintro x hx
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hq).2) (by
      intro x hx
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨i,hi,out⟩ := exitBy q (us hq)
      cases i with
      | zero => exact (out (sub (us hq))).elim
      | succ j => exact ⟨j, by omega, by simpa only [Function.iterate_succ_apply] using out⟩)
    have hi : Set.InjOn d (↑U : Set ℕ) := fun q hq r hr =>
      inj q (sub (us hq)) r (sub (us hr)) (Finset.mem_filter.mp hq).2
    rw [Finset.card_image_of_injOn hi] at step
    have parts : U.card + V.card = T.card := Finset.card_filter_add_card_filter_not ..
    have hv := Finset.card_le_card vs
    rw [Nat.succ_mul]
    omega

private lemma exponent_budget {a c K : ℕ} {S : Finset ℕ} (ha : 0 < a)
    (hc : Odd c) (height : ∀ p ∈ S, (1+p).factorization 2 ≤ K)
    (bal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p ∈ S, (1+p)) = 2*(2^a*c)*(∏ p ∈ S,p)) :
    a ≤ (∏ p ∈ c.primeFactors, (1+p^c.factorization p)).factorization 2 + S.card*K := by
  let σ := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  have hσ : σ ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)
  have hn (q : ℕ) (_ : q ∈ S) : 1+q ≠ 0 := by omega
  have hs := Finset.prod_ne_zero_iff.mpr hn
  rw [sigma_power_two_times ha hc hc.pos.ne'] at bal
  have hd : 2^a ∣ (2^a+1) * (σ * ∏ p ∈ S, (1+p)) := by
    rw [← mul_assoc]
    change 2^a ∣ ((2^a+1) * (∏ p ∈ c.primeFactors, (1+p^c.factorization p))) * _
    rw [bal]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _
  have hcop : (2^a).Coprime (2^a+1) := by simp
  have val := (Nat.prime_two.pow_dvd_iff_le_factorization (mul_ne_zero hσ hs)).mp
    (hcop.dvd_of_dvd_mul_left hd)
  rw [Nat.factorization_mul hσ hs, Finsupp.add_apply, Nat.factorization_prod_apply hn] at val
  have bound := Finset.sum_le_sum height
  simpa [σ] using val.trans (Nat.add_le_add_left bound _)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R11.H2 := by
  classical
  intro heights chains c hc powerful other
  obtain ⟨K,hK⟩ := heights c hc powerful other
  obtain ⟨L,hL⟩ := chains c hc powerful other K
  let σ := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let ends := 2*cardFactors c + 2*(2^K)
  apply (Set.finite_Iic (σ.factorization 2 + (L*ends)*K)).subset
  rintro a ⟨ha,S,hsize,hsub,hp,bal⟩
  let d := fun q : ℕ => ordCompl[2] (1+q)
  have height := hK a S ha hsize hsub hp bal
  have lengths := hL a S ha hsize hsub hp bal
  have exitBy (q : ℕ) (hq : q ∈ S) : ∃ i ≤ L, d^[i] q ∉ S := by
    by_contra! h
    have := lengths q hq (L+1) (fun i hi => ⟨h i (by omega),height _ (h i (by omega))⟩)
    omega
  have cap := odd_demands_divide bal
  have prime := fun q hq => (hp q hq).1
  have out (q : ℕ) (hq : q ∈ S) : ¬ q ∣ c :=
    fun h => (hp q hq).2 (dvd_mul_of_dvd_right h _)
  have nz (q : ℕ) (_ : q ∈ S) : d q ≠ 0 := (Nat.ordCompl_pos 2 (by omega : 1+q ≠ 0)).ne'
  have singles : S.filter (fun q => d q = 1) ⊆ Finset.range (2^K) := by
    intro q hq
    obtain ⟨mem,one⟩ := Finset.mem_filter.mp hq
    have eqn : 2^(1+q).factorization 2 * d q = 1+q := Nat.ordProj_mul_ordCompl_eq_self _ _
    rw [one,mul_one] at eqn
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) (height q mem)
    exact Finset.mem_range.mpr (by omega)
  have small := Finset.card_le_card singles
  rw [Finset.card_range] at small
  have exceptional := nonordinary_demands hc.pos.ne' prime nz cap
  change (S.filter (fun q => d q ∉ S)).card ≤
    2*cardFactors c + 2*(S.filter (fun q => d q = 1)).card at exceptional
  have he : (S.filter (fun q => d q ∉ S)).card ≤ ends := by dsimp [ends]; omega
  have card := count_by_exit (d := d)
    (fun q hq r hr hm eqn => demand_inj hc.pos.ne' prime out nz cap hq hr hm eqn)
    L S (Finset.Subset.rfl) exitBy
  have total := card.trans (Nat.mul_le_mul_left L he)
  exact (exponent_budget (by omega) hc height bal).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right K total) _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H2_R2
