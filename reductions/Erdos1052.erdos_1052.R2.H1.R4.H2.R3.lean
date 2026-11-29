import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4
import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic

/-!
# Prime bases and external valuations in the odd-exponent repeated core

At the largest exponent in the core, the unitary balance expresses that
exponent as a sum of external and internal valuations. Fermat's little
theorem and lifting the exponent bound each internal valuation by a
constant plus the valuation of its exponent. A scaled bound on these
terms lets us absorb their sum into the largest exponent.

Credit: @bennybuoy
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R3

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod)

private lemma unitary_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n := by
  obtain ⟨hnpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rwa [sum_udiv_eq_prod hnpos.ne'] at hsum

private lemma val_unitary_factor {K p q e : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq2 : q ≠ 2) (hpK : p ≤ K) (hqK : q ≤ K) (he : 0 < e) :
    (1 + p ^ e).factorization q ≤ K ^ K + e.factorization q := by
  by_cases hpq : p = q
  · subst p
    have hd : q ∣ q ^ e := dvd_pow_self q he.ne'
    have hnd : ¬ q ∣ 1 + q ^ e := fun h =>
      hq.not_dvd_one ((Nat.dvd_add_iff_left hd).mpr h)
    simp [Nat.factorization_eq_zero_of_not_dvd hnd]
  · have hnd : ¬ q ∣ p := fun h => hpq (((Nat.dvd_prime hp).mp h).resolve_left hq.ne_one).symm
    have hcop : p.Coprime q := (hq.coprime_iff_not_dvd.mpr hnd).symm
    have hfermat := Nat.ModEq.pow_card_sub_one_eq_one hq hcop
    have hv : 1 < p ^ (q - 1) :=
      Nat.one_lt_pow (by have := hq.two_le; omega) hp.one_lt
    have hd : q ∣ p ^ (q - 1) - 1 := (Nat.modEq_iff_dvd' hv.le).mp hfermat.symm
    have hpownd : ¬ q ∣ p ^ (q - 1) := fun h => hnd (hq.dvd_of_dvd_pow h)
    have : Fact q.Prime := ⟨hq⟩
    have hlte := padicValNat.pow_sub_pow (hq.odd_of_ne_two hq2) hv hd hpownd he.ne'
    simp only [one_pow] at hlte
    simp only [Nat.factorization_def _ hq]
    have hexp : 2 ∣ q - 1 := by
      obtain ⟨u, hu⟩ := hq.odd_of_ne_two hq2
      exact ⟨u, by omega⟩
    have hdiv : 1 + p ^ e ∣ (p ^ (q - 1)) ^ e - 1 := by
      have hfirst : 1 + p ^ e ∣ (p ^ e) ^ 2 - 1 := by
        rw [← one_pow 2, Nat.sq_sub_sq, add_comm (p ^ e) 1]
        exact dvd_mul_right _ _
      have hnext := Nat.pow_sub_one_dvd_pow_sub_one (p ^ e) hexp
      have hcomm : (p ^ e) ^ (q - 1) = (p ^ (q - 1)) ^ e := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm e]
      rw [hcomm] at hnext
      exact hfirst.trans hnext
    have hpos : 0 < (p ^ (q - 1)) ^ e - 1 :=
      Nat.sub_pos_of_lt (Nat.one_lt_pow he.ne' hv)
    have hle := (Nat.factorization_le_iff_dvd (by positivity) hpos.ne').2 hdiv q
    rw [Nat.factorization_def _ hq, Nat.factorization_def _ hq, hlte] at hle
    have hbound : padicValNat q (p ^ (q - 1) - 1) ≤ K ^ K := by
      refine (Nat.padicValNat_le_self _).trans ?_
      calc
        p ^ (q - 1) - 1 ≤ p ^ (q - 1) := Nat.sub_le ..
        _ ≤ p ^ K := Nat.pow_le_pow_right hp.pos (by omega)
        _ ≤ K ^ K := Nat.pow_le_pow_left hpK _
    omega

private lemma scaled_valuation {q e D : ℕ} (hq : 2 ≤ q) (he : 0 < e) :
    D * e.factorization q ≤ e + D * D := by
  let v := e.factorization q
  change D * v ≤ e + D * D
  by_cases h : v ≤ D
  · exact (Nat.mul_le_mul_left D h).trans (Nat.le_add_left _ _)
  · have hDv : D ≤ v := by omega
    have hpow : 2 ^ v ≤ e := (Nat.pow_le_pow_left hq _).trans
      (Nat.le_of_dvd he (Nat.ordProj_dvd e q))
    have hscale : D * (v - D) ≤ 2 ^ v := by
      calc
        D * (v - D) ≤ 2 ^ D * 2 ^ (v - D) :=
          Nat.mul_le_mul (Nat.lt_pow_self (by decide : 1 < (2 : ℕ))).le
            (Nat.lt_pow_self (by decide : 1 < (2 : ℕ))).le
        _ = 2 ^ v := by rw [← pow_add, Nat.add_sub_of_le hDv]
    have heq : D * v = D * D + D * (v - D) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hDv]
    omega

/-- Bound odd repeated primes receiving a contribution from outside their class
or from a smaller prime within it. The largest prime in the class must receive
such a contribution, since it cannot divide its own unitary factor. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter
      (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p ∧ Odd (n.factorization p))
    4 ≤ S.card → 4 ≤ n.factorization 2 →
    ∀ q ∈ R, (∃ p ∈ n.primeFactors,
      (p ∉ R ∨ p < q) ∧ q ∣ 1 + p ^ n.factorization p) → q ≤ K

/-- If the odd repeated prime bases lie in a fixed interval, bound the valuation
they receive from the two-component, simple primes and even-exponent components. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ V : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter
      (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p ∧ Odd (n.factorization p))
    4 ≤ S.card → 4 ≤ n.factorization 2 → (∀ p ∈ R, p ≤ K) →
    ∀ q ∈ R, (∏ p ∈ n.primeFactors \ R, (1 + p ^ n.factorization p)).factorization q ≤ V

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R4.H2 := by
  rintro ⟨K, hK⟩ h2
  obtain ⟨V, hV⟩ := h2 K
  let D := K + 1
  let C := D * V + K * (D * K ^ K + D * D)
  refine ⟨(K ^ C) ^ K, ?_⟩
  intro n hn
  dsimp only
  intro hS hR ha _ _
  let R := n.primeFactors.filter
    (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p ∧ Odd (n.factorization p))
  change R.Nonempty at hR
  change (∏ q ∈ R, q ^ n.factorization q) ≤ _
  have hmem : ∀ p ∈ R, p ∈ n.primeFactors := fun p hp => (Finset.mem_filter.mp hp).1
  have hprime : ∀ p ∈ R, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hmem p hp)
  have hne2 : ∀ p ∈ R, p ≠ 2 := fun p hp => (Finset.mem_filter.mp hp).2.1
  have hpos : ∀ p ∈ R, 0 < n.factorization p :=
    fun p hp => lt_of_lt_of_le (by decide) (Finset.mem_filter.mp hp).2.2.1
  have hbalance := unitary_balance hn
  let q := R.max' hR
  have hq : q ∈ R := Finset.max'_mem _ _
  have hqdiv : q ∣ 2 * n := dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors (hmem q hq)) _
  rw [← hbalance] at hqdiv
  obtain ⟨p, hp, hpd⟩ := ((hprime q hq).prime.dvd_finsetProd_iff _).mp hqdiv
  have hpq : p ≠ q := by
    rintro rfl
    have hd := dvd_pow_self q (hpos q hq).ne'
    exact (hprime q hq).not_dvd_one ((Nat.dvd_add_iff_left hd).mpr hpd)
  have hsmall : ∀ p ∈ R, p ≤ K := by
    have hqK : q ≤ K := hK n hn hS ha q hq ⟨p, hp, by
      by_cases hm : p ∈ R
      · exact Or.inr (lt_of_le_of_ne (Finset.le_max' _ _ hm) hpq)
      · exact Or.inl hm, hpd⟩
    exact fun p hp => (Finset.le_max' _ _ hp).trans hqK
  have hcard : R.card ≤ K := by
    have hsub : R ⊆ Finset.Icc 1 K := fun p hp =>
      Finset.mem_Icc.mpr ⟨(hprime p hp).pos, hsmall p hp⟩
    simpa using Finset.card_le_card hsub
  let T := R.image (fun p => n.factorization p)
  have hT : T.Nonempty := hR.image _
  let M := T.max' hT
  obtain ⟨r, hr, hrM⟩ := Finset.mem_image.mp (Finset.max'_mem T hT)
  change n.factorization r = M at hrM
  have hM : ∀ p ∈ R, n.factorization p ≤ M := fun p hp =>
    Finset.le_max' T _ (Finset.mem_image_of_mem _ hp)
  let F := fun p : ℕ => 1 + p ^ n.factorization p
  have hF : ∀ p, F p ≠ 0 := fun _ => by dsimp [F]; positivity
  have hsplit : (∏ p ∈ n.primeFactors, F p) =
      (∏ p ∈ n.primeFactors \ R, F p) * ∏ p ∈ R, F p := by
    exact (Finset.prod_sdiff hmem).symm
  have hinside : (∏ p ∈ R, F p).factorization r =
      ∑ p ∈ R, (F p).factorization r := by
    rw [Nat.factorization_prod (fun p _ => hF p), Finsupp.finsetSum_apply]
  have hval := congrArg (fun x : ℕ => x.factorization r) hbalance
  change (∏ p ∈ n.primeFactors, F p).factorization r = (2 * n).factorization r at hval
  rw [hsplit, Nat.factorization_mul (Finset.prod_ne_zero_iff.mpr fun p _ => hF p)
      (Finset.prod_ne_zero_iff.mpr fun p _ => hF p), Finsupp.add_apply, hinside,
    Nat.factorization_mul two_ne_zero hn.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization, Finsupp.single_apply, if_neg (Ne.symm (hne2 r hr)),
    zero_add, hrM] at hval
  have hext : (∏ p ∈ n.primeFactors \ R, F p).factorization r ≤ V :=
    hV n hn hS ha hsmall r hr
  have hterm : ∀ p ∈ R, D * (F p).factorization r ≤ M + (D * K ^ K + D * D) := by
    intro p hp
    have h1 := Nat.mul_le_mul_left D
      (val_unitary_factor (hprime p hp) (hprime r hr) (hne2 r hr)
        (hsmall p hp) (hsmall r hr) (hpos p hp))
    rw [Nat.mul_add] at h1
    have h2 := scaled_valuation (D := D) (hprime r hr).two_le (hpos p hp)
    change D * (F p).factorization r ≤ _ at h1
    have := hM p hp
    omega
  have hint : D * (∑ p ∈ R, (F p).factorization r) ≤ K * (M + (D * K ^ K + D * D)) := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _p ∈ R, (M + (D * K ^ K + D * D)) := Finset.sum_le_sum hterm
      _ = R.card * (M + (D * K ^ K + D * D)) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hcard
  have hMC : M ≤ C := by
    have htotal := congrArg (D * ·) hval
    rw [Nat.mul_add] at htotal
    have houter := Nat.mul_le_mul_left D hext
    rw [Nat.mul_add] at hint
    rw [show D * M = K * M + M by simp [D, Nat.add_mul]] at htotal
    dsimp [C]
    omega
  calc
    (∏ p ∈ R, p ^ n.factorization p) ≤ ∏ _p ∈ R, K ^ C := by
      refine Finset.prod_le_prod' fun p hp => ?_
      exact (Nat.pow_le_pow_right (hprime p hp).pos ((hM p hp).trans hMC)).trans
        (Nat.pow_le_pow_left (hsmall p hp) C)
    _ = (K ^ C) ^ R.card := by simp
    _ ≤ (K ^ C) ^ K :=
      Nat.pow_le_pow_right (pow_pos ((hprime q hq).pos.trans_le (hsmall q hq)) _) hcard

end OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R3
