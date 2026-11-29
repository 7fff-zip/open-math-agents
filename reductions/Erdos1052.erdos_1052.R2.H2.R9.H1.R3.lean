import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9
import Mathlib.NumberTheory.Fermat

/-! Factor the Fermat divisor of the seed at an even exponent against the
odd core or a forced squarefree prime. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R3

/-- When the least prime of the Fermat number is in the core, cancel it
against the core and study the odd multipliers at this fixed Fermat index. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∀ k : ℕ, 0 < k → (Nat.fermatNumber k).minFac ∣ c →
    {t : ℕ | let a := 2^k*t
             let p := (Nat.fermatNumber k).minFac
             let C := ∏ q ∈ c.primeFactors, (1 + q^c.factorization q)
             Odd t ∧ 5 ≤ a ∧ (c = 3^7*139^2 → 4 ∣ a) ∧
               ∃ r : ℕ, 2^a+1 = p*r ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧
                 (∀ q ∈ S, q.Prime ∧ 2 < q ∧ ¬ q ∣ c) ∧
                 r*C*(∏ q ∈ S, (1+q)) = 2^(a+1)*(c/p)*(∏ q ∈ S, q)}.Finite

/-- Away from the core, remove the forced prime from the support.
Its successor contributes a factor of two. The residual numerator must
also avoid a second copy of the removed prime. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    {a : ℕ | 5 ≤ a ∧ (c = 3^7*139^2 → 4 ∣ a) ∧
      ∃ k t : ℕ, 0 < k ∧ Odd t ∧ a = 2^k*t ∧
        let p := (Nat.fermatNumber k).minFac
        let C := ∏ q ∈ c.primeFactors, (1 + q^c.factorization q)
        ¬ p ∣ c ∧ ∃ r : ℕ, 2^a+1 = p*r ∧ ¬ p ∣ r*C ∧
          ∃ U : Finset ℕ, 3 ≤ U.card ∧ p ∉ U ∧
            (∀ q ∈ U, q.Prime ∧ 2 < q ∧ ¬ q ∣ c) ∧
            r*C*((1+p)/2)*(∏ q ∈ U, (1+q)) = 2^a*c*(∏ q ∈ U, q)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R9.H1 := by
  intro core outside c hc hpower
  classical
  let indices := {k : ℕ | 0 < k ∧ (Nat.fermatNumber k).minFac ∣ c}
  have hc0 : 0 < c := by obtain ⟨i,hi⟩ := hc; omega
  have finiteIndices : indices.Finite := by
    apply (Set.finite_Iic c).subset
    rintro k ⟨_,hd⟩
    let p := (Nat.fermatNumber k).minFac
    have hp : p.Prime := Nat.minFac_prime (Nat.fermatNumber_ne_one k)
    have hF : p ∣ Nat.fermatNumber k := Nat.minFac_dvd _
    have hne : p ≠ 2 := (Nat.odd_fermatNumber k).ne_two_of_dvd_nat hF
    obtain ⟨j,hj⟩ := Nat.pow_pow_add_primeFactors_one_lt hp hne hF
    have hj0 : j ≠ 0 := by rintro rfl; simp at hj; exact hp.ne_one hj
    have hbound : 2^(k+1) ≤ p := by
      have := Nat.le_mul_of_pos_left (2^(k+1)) (Nat.pos_of_ne_zero hj0)
      omega
    have hgrowth : k+1 < 2^(k+1) := Nat.lt_two_pow_self
    have hpc : p ≤ c := Nat.le_of_dvd hc0 hd
    change k ≤ c
    omega
  have small := finiteIndices.biUnion fun k hk =>
    (core c hc hpower k hk.1 hk.2).image (fun t : ℕ => 2^k*t)
  apply (small.union (outside c hc hpower)).subset
  rintro a ⟨⟨haEven,hspecial⟩,ha,S,hcard,hI,hS,hbal⟩
  obtain ⟨k,t,ht,hat⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : a ≠ 0)
  have hk : 0 < k := by
    by_contra! h
    have : k = 0 := by omega
    simp [this] at hat
    exact (Nat.not_even_iff_odd.mpr ht) (hat ▸ haEven)
  let p := (Nat.fermatNumber k).minFac
  let C := ∏ q ∈ c.primeFactors, (1 + q^c.factorization q)
  have hp : p.Prime := Nat.minFac_prime (Nat.fermatNumber_ne_one k)
  have hF : p ∣ Nat.fermatNumber k := Nat.minFac_dvd _
  have hne : p ≠ 2 := (Nat.odd_fermatNumber k).ne_two_of_dvd_nat hF
  have hodd := hp.odd_of_ne_two hne
  have hp2 : ¬ p ∣ 2 := by
    intro hd
    exact (Nat.odd_fermatNumber k).ne_two_of_dvd_nat hF ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hp.ne_one)
  have hseed : Nat.fermatNumber k ∣ 2^a+1 := by
    rw [hat, Nat.fermatNumber, pow_mul]
    simpa using ht.nat_add_dvd_pow_add_pow ((2:ℕ)^(2^k)) 1
  obtain ⟨r,hr⟩ := hF.trans hseed
  have hprime (q : ℕ) (hq : q ∈ S) : q.Prime ∧ 2 < q ∧ ¬ q ∣ c :=
    ⟨(hS q hq).1, (Finset.mem_Icc.mp (hI hq)).1,
      fun hd => (hS q hq).2 (dvd_mul_of_dvd_right hd _)⟩
  rw [Core42255027.sigma_power_two_times (by omega) hc hc0.ne', hr] at hbal
  change p*r*C*(∏ q ∈ S, (1+q)) = (2*(2^a*c))*(∏ q ∈ S, q) at hbal
  by_cases hd : p ∣ c
  · apply Or.inl
    apply Set.mem_iUnion₂.mpr ⟨k, ⟨hk,hd⟩, ?_⟩
    refine ⟨t, ?_, hat.symm⟩
    refine ⟨ht, hat ▸ ha, hat ▸ hspecial, r, hat ▸ hr, S,hcard,hprime,?_⟩
    rw [← hat, pow_succ]
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    calc
      _ = p*r*C*(∏ q ∈ S, (1+q)) := by ring
      _ = _ := hbal
      _ = _ := by
        nth_rw 1 [← Nat.mul_div_cancel' hd]
        ring
  · have noPow : ¬ p ∣ 2^a := fun h => hp2 (hp.dvd_of_dvd_pow h)
    have noBase : ¬ p ∣ 2^a*c := fun h => (hp.dvd_mul.mp h).elim noPow hd
    have dvdS : p ∣ ∏ q ∈ S, q := by
      have h := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right p r) C) (∏ q ∈ S, (1+q))
      rw [hbal] at h
      exact (hp.dvd_mul.mp h).resolve_left fun h' => (hp.dvd_mul.mp h').elim hp2 noBase
    have dividesSupport {U : Finset ℕ} (hU : U ⊆ S) (h : p ∣ ∏ q ∈ U, q) : p ∈ U := by
      obtain ⟨q,hq,hdq⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
      exact ((Nat.prime_dvd_prime_iff_eq hp (hprime q (hU hq)).1).mp hdq) ▸ hq
    have hm := dividesSupport (Finset.Subset.refl S) dvdS
    let U := S.erase p
    have hU : U ⊆ S := Finset.erase_subset _ _
    have np : p ∉ U := Finset.notMem_erase _ _
    have hhalf : 1+p = 2*((1+p)/2) := by obtain ⟨i,hi⟩ := hodd; omega
    rw [← Finset.mul_prod_erase S (fun q : ℕ => 1+q) hm,
        ← Finset.mul_prod_erase S (fun q : ℕ => q) hm, hhalf] at hbal
    have reduced : r*C*((1+p)/2)*(∏ q ∈ U, (1+q)) = 2^a*c*(∏ q ∈ U, q) := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide : 0 < 2) hp.pos)
      dsimp only [U]
      linear_combination hbal
    have clean : ¬ p ∣ r*C := by
      intro bad
      have h := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left bad ((1+p)/2)) (∏ q ∈ U, (1+q))
      rw [reduced] at h
      exact np (dividesSupport hU ((hp.dvd_mul.mp h).resolve_left noBase))
    apply Or.inr
    refine ⟨ha,hspecial,k,t,hk,ht,hat,hd,r,hr,clean,U,?_,np,fun q hq => hprime q (hU hq),reduced⟩
    dsimp only [U]
    rw [Finset.card_erase_of_mem hm]
    omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R3
