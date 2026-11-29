import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H4_R1_H1_R1
import Mathlib

/-! Coprime divisors of the binary seed that force distinct repeated primes. The small-prime charge argument and the seven initial factors are from the parent reduction, PR 61364. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H4_R1_H1_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1.Erdos1052H3R2H1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2 (direct_order_dvd)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

private theorem simple_factorization {n q : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ n) (hnot : q ∉ S) :
    n.factorization q = 1 := by
  have hp := hq.factorization_pos_of_dvd hn hd
  have hlt : ¬ 2 ≤ n.factorization q :=
    fun h => hnot ((hS q).mpr ⟨hq, hq2, (hq.pow_dvd_iff_le_factorization hn).mpr h⟩)
  omega

private theorem seed_two_dvd {n : ℕ} (ha : 0 < padicValNat 2 n) : 2 ∣ n := by
  apply Nat.dvd_of_factorization_pos
  rw [Nat.factorization_def n Nat.prime_two]
  exact ha.ne'

private theorem has_charge (m : ℕ) (hm : m % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q % 3 = 2 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    obtain ⟨k, hk⟩ := Nat.minFac_dvd m
    change m = p * k at hk
    by_cases hcharge : p % 3 = 2
    · exact ⟨p, hp, ⟨k, hk⟩, hcharge⟩
    have hmod : 2 = (p % 3 * (k % 3)) % 3 := by
      calc
        2 = m % 3 := hm.symm
        _ = (p % 3 * (k % 3)) % 3 := by rw [hk, Nat.mul_mod]
    have hpmod : p % 3 = 1 := by
      by_contra hne
      have hzero : p % 3 = 0 := by omega
      simp [hzero] at hmod
    have hkmod : k % 3 = 2 := by simpa [hpmod] using hmod.symm
    have hkpos : 0 < k := by
      by_contra! h
      have he : k = 0 := by omega
      simp [he] at hk
      omega
    have hlt : k < m := by nlinarith [hp.two_le]
    obtain ⟨q, hq, hqk, hq3⟩ := ih k hlt hkmod
    exact ⟨q, hq, hqk.trans ⟨p, hk.trans (mul_comm _ _)⟩, hq3⟩

/- If p and 5 were simple, their two contributions of 3 would force
3 itself into the repeated support. The support bound rules that out. -/
private theorem charge_repeats {n p : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (hmin : ∀ q ∈ S, 128 ≤ q) (h5 : 5 ∣ n) (hp : p.Prime)
    (hp2 : p ≠ 2) (hp5 : p ≠ 5) (hpn : p ∣ n) (hpc : p % 3 = 2) : p ∈ S := by
  by_contra hpout
  have h5out : 5 ∉ S := fun h => (by decide : ¬128 ≤ (5 : ℕ)) (hmin 5 h)
  have h5e := simple_factorization hn.2.ne' hS (by norm_num : Nat.Prime 5)
    (by decide) h5 h5out
  have hpe := simple_factorization hn.2.ne' hS hp hp2 hpn hpout
  have h5prime : Nat.Prime 5 := by norm_num
  have h5mem := Nat.mem_primeFactors.mpr ⟨h5prime, h5, hn.2.ne'⟩
  have hpmem := Finset.mem_erase.mpr ⟨hp5, Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.2.ne'⟩⟩
  let f := fun q : ℕ => 1 + q^n.factorization q
  have h5src : 3 ∣ f 5 := by simp only [f, h5e, pow_one]; decide
  have hpsrc : 3 ∣ f p := by
    simp only [f, hpe, pow_one]
    apply Nat.dvd_of_mod_eq_zero
    omega
  have hd : 3 ∣ ∏ q ∈ n.primeFactors.erase 5, f q :=
    hpsrc.trans (Finset.dvd_prod_of_mem f hpmem)
  have hrep : 3^2 ∣ 2 * n := by
    rw [← prod_eq_two_mul hn, ← Finset.mul_prod_erase n.primeFactors f h5mem]
    simpa [pow_two] using mul_dvd_mul h5src hd
  have h3 := (by decide : (3^2 : ℕ).Coprime 2).dvd_of_dvd_mul_left hrep
  exact (by decide : ¬128 ≤ (3 : ℕ)) (hmin 3 ((hS 3).mpr ⟨by norm_num, by decide, h3⟩))


private def baseBlock : Fin 7 → ℕ := ![114689,
  26017793,
  63766529,
  190274191361,
  1256132134125569,
  568630647535356955169033410940867804839360742060818433,
  40386086203521847842442038116961395908045388225743593887534051882867088867451422279926227658353369309602134937818767935489955578234805439581534625494985324713549730074875381338741302421655631135507379857269344735228428553001352597596691638801743636629329355013511352942721273050339170429834278987040381747960884411851433916486144170476008852597093750739127802680309124526032940172579802008470093339990359384991503503614458710698904103258512429909701566697333753540519871100983916899540657050034590964623607736274756781417764221105569531562147057912826327014822324375878810085123801163054580870423717464500275259286644790292287618742984022979008217487409481420224445378839089353872030913057691176817044086502550278535272750787424451118761716552849620868806555149154293300951201837849814408323169458959040706805689440625767829357238882085766112685307073105174963070427573702738362159098805163558648031695168433171835632969724871377060199849541218845177450315677176119955499412825504179204908105894697957170244421770769366517833025139901383316838896066622320648993411213811241118825043233830644947321875736006536117418021434702300430337]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem base_ok : (∀ i, baseBlock i % 3 = 2 ∧ baseBlock i ∣ 2^4096+1) ∧
    (∀ i j, i ≠ j → (baseBlock i).Coprime (baseBlock j)) := by decide +kernel

private theorem odd_multiple_source {b a : ℕ} (h : ∃ s, Odd s ∧ a = b*s) :
    2^b+1 ∣ 2^a+1 := by
  obtain ⟨s,hs,rfl⟩ := h
  simpa only [one_pow, ← pow_mul] using hs.nat_add_dvd_pow_add_pow (2^b) 1

private theorem capacity {ι : Type} [Fintype ι] {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (hmin : ∀ q ∈ S, 128 ≤ q) (h5 : 5 ∣ n)
    (ha : 0 < padicValNat 2 n) (h4 : 4 ∣ padicValNat 2 n)
    (D : ι → ℕ) (data : ∀ i, D i % 3 = 2 ∧ D i ∣ 2^(padicValNat 2 n)+1)
    (cop : ∀ i j, i ≠ j → Nat.Coprime (D i) (D j)) :
    Fintype.card ι ≤ S.card := by
  classical
  choose p prime divides residue using fun i => has_charge (D i) (data i).1
  have hodd : ¬ 2 ∣ 2^(padicValNat 2 n)+1 := by
    have even := dvd_pow_self 2 ha.ne'
    omega
  have hnot5 : ¬ 5 ∣ 2^(padicValNat 2 n)+1 := by
    obtain ⟨v,hv⟩ := h4
    have hmod : 2^(padicValNat 2 n)+1 ≡ 2 [MOD 5] := by
      rw [hv,pow_mul]
      simpa using (((by decide : (2:ℕ)^4 ≡ 1 [MOD 5]).pow v).add_right 1)
    change (2^(padicValNat 2 n)+1)%5 = 2%5 at hmod
    intro hd
    rw [Nat.mod_eq_zero_of_dvd hd] at hmod
    omega
  have mem (i : ι) : p i ∈ S := by
    have hseed := (divides i).trans (data i).2
    have hp2 : p i ≠ 2 := fun e => hodd (e ▸ hseed)
    have hp5 : p i ≠ 5 := fun e => hnot5 (e ▸ hseed)
    have hpn : p i ∣ n := by
      apply component_dvd hn Nat.prime_two (seed_two_dvd ha) (prime i) hp2
      rwa [Nat.factorization_def n Nat.prime_two]
    exact charge_repeats hn hS hmin h5 (prime i) hp2 hp5 hpn (residue i)
  have inj : Function.Injective p := by
    intro i j eq
    by_contra neq
    have dd := Nat.dvd_gcd (divides i) (show p i ∣ D j from eq.symm ▸ divides j)
    rw [(cop i j neq).gcd_eq_one] at dd
    exact (prime i).not_dvd_one dd
  simpa using (Finset.card_le_card_of_injOn p (s := Finset.univ) (t := S)
    (fun {i} _ => mem i) (fun i _ j _ h => inj h))

private theorem excludes_index {m n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (hmin : ∀ q ∈ S, 128 ≤ q) (h5 : 5 ∣ n)
    (ha : padicValNat 2 n % 8192 = 4096) (h20 : S.card ≤ 20)
    (F : Fin 14 → ℕ) (rest : ∀ i, F i % 3 = 2 ∧ F i ∣ 2^(4096*m)+1 ∧
      (F i).Coprime (2^4096+1)) (pair : ∀ i j, i ≠ j → (F i).Coprime (F j)) :
    ¬ m ∣ padicValNat 2 n / 4096 := by
  intro hdiv
  let a := padicValNat 2 n
  have res : a % 8192 = 4096 := ha
  obtain ⟨s,hs⟩ := hdiv
  change a/4096 = m*s at hs
  have split : a = 4096*(a/4096) := by omega
  have odd : Odd (a/4096) := ⟨a/8192,by omega⟩
  have oddS : Odd s := (Nat.odd_mul.mp (hs ▸ odd)).2
  have hbase := odd_multiple_source (a := a) (b := 4096) ⟨_,odd,split⟩
  have hrest : 2^(4096*m)+1 ∣ 2^a+1 := by
    apply odd_multiple_source
    exact ⟨s,oddS,by calc
      a = 4096*(a/4096) := split
      _ = (4096*m)*s := by rw [hs,Nat.mul_assoc]⟩
  let D : Fin 7 ⊕ Fin 14 → ℕ := Sum.elim baseBlock F
  have data : ∀ i, D i % 3 = 2 ∧ D i ∣ 2^a+1 := by
    intro i
    cases i with
    | inl i => exact ⟨(base_ok.1 i).1, ((base_ok.1 i).2).trans hbase⟩
    | inr i => exact ⟨(rest i).1, ((rest i).2.1).trans hrest⟩
  have cp : ∀ i j, i ≠ j → Nat.Coprime (D i) (D j) := by
    intro i j ne
    cases i with
    | inl i =>
      cases j with
      | inl j => exact base_ok.2 i j (fun h => ne (congrArg Sum.inl h))
      | inr j => exact (rest j).2.2.symm.coprime_dvd_left (base_ok.1 i).2
    | inr i =>
      cases j with
      | inl j => exact (rest i).2.2.coprime_dvd_right (base_ok.1 j).2
      | inr j => exact pair i j (fun h => ne (congrArg Sum.inr h))
  have h4 : 4 ∣ a := by omega
  have ha0 : 0 < a := by omega
  have size := capacity hn hS hmin h5 ha0 h4 D data cp
  have sz : 21 ≤ S.card := by simpa using size
  omega

open scoped Classical

/-- Fourteen independent factors outside the first Fermat term, at each specified index. -/
def H1 : Prop :=
  ∀ m ∈ ({2975, 5^16, 19^39} : Finset ℕ), ∃ F : Fin 14 → ℕ,
    (∀ i, F i % 3 = 2 ∧ F i ∣ 2^(4096*m)+1 ∧ (F i).Coprime (2^4096+1)) ∧
    ∀ i j, i ≠ j → (F i).Coprime (F j)

/-- The remaining bound with the three odd index families removed. -/
def H2 : Prop :=
  let r := 114689
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
      ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
      4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
        ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
        (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
        ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
      16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
      (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
        q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
      223 ∣ n → 991 ∣ n → 1783 ∣ n → 2304 ≤ padicValNat 2 n →
      2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → 2 ≤ S.card → S.card ≤ 20 → r ∈ S →
      r ∣ 2 ^ padicValNat 2 n + 1 → 256 ∣ padicValNat 2 n → ¬ 16384 ∣ padicValNat 2 n →
      padicValNat 2 n % 8192 = 4096 → 8 ≤ S.card →
        (∃ p ∈ S, p ≠ 114689 ∧ p < 220000 ∧ ¬p ∣ 2^padicValNat 2 n+1 ∧
          (∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ∉ S ∧ p ∣ q+1)) →
      (∀ m ∈ ({2975, 5^16, 19^39} : Finset ℕ), ¬ m ∣ padicValNat 2 n / 4096) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H4_R1_H1_R1.H1 := by
  classical
  rintro extract ⟨A,remaining⟩
  refine ⟨A,?_⟩
  intro n hn hns S hS hdom hcap h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
    h223 h991 h1783 h2304 hthick hcard h20 hr hseed h256 hhigh ha h8 supply
  apply remaining n hn hns S hS hdom hcap h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
    h223 h991 h1783 h2304 hthick hcard h20 hr hseed h256 hhigh ha h8 supply
  intro m hm
  obtain ⟨F,rest,pair⟩ := extract m hm
  exact excludes_index hn hS (fun z hz => (hdom z hz).1) h5 ha h20 F rest pair

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H4_R1_H1_R1_H1_R1
