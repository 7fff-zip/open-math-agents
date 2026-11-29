import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R1
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Data.Nat.Log

/-!
Jared Whalen (@CodeWhale44) initiated the AI-assisted work. Codex derived
the elementary sieve argument and formalized the reduction. The registered
parent by @jaredsaintaubin points to Kevin Ford's *Poisson Approximation of
Prime Divisors of Shifted Primes* (IMRN 2025, doi:10.1093/imrn/rnaf079)
as an existing analytic route. Here H1 uses a direct two-residue sieve on
ordinary integers and H2 asks for a uniform bound for its explicit Euler
product and numerical errors. The argument from these two estimates to the
rational reciprocal tail is proved below.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R1_H1_R1
open scoped BigOperators Topology

/-- Finite Bonferroni and Chinese remainder bounds for marked integer residues. -/
def H1 : Prop :=
  let singles (n : ℕ) := ((n+1).primeFactors.erase 2).filter (fun q => (n+1).factorization q=1)
  let cutoff (j : ℕ) : ℕ := ⌊Real.exp ((j * Real.log 2) ^ (4/5:ℝ))⌋₊
  let sieve (j : ℕ) (E : Finset ℕ) := (((cutoff j + 1).primesBelow.erase 2) \ E)
  let marked (j : ℕ) (E : Finset ℕ) (n : ℕ) :=
    (sieve j E).filter (fun q => q ∣ n ∨ q ∈ singles n)
  let weight (j : ℕ) (E : Finset ℕ) (n : ℕ) : ℝ := 1 / (4:ℝ)^(marked j E n).card
  let u (q : ℕ) : ℝ := (3/4) * (2/q - 1/(q:ℝ)^2)
  let degree (j : ℕ) := 2 * ⌈1000 * Real.log (j+2:ℕ)⌉₊
  let upper (j : ℕ) (E : Finset ℕ) : ℝ :=
    let P := sieve j E
    let m := degree j
    (2:ℝ)^j * ((∏ q ∈ P, (1-u q)) +
        (∑ q ∈ P, u q)^(m+1) / (m+1).factorial) +
      (m+1:ℕ) * (cutoff j:ℝ)^(3*m)
  ∀ (j : ℕ) (E : Finset ℕ),
    ∑ n ∈ Finset.Ico (2^j) (2^(j+1)), weight j E n ≤ upper j E

/-- Uniform upper bound for the independent Euler product and its numerical errors. -/
def H2 : Prop :=
  let cutoff (j : ℕ) : ℕ := ⌊Real.exp ((j * Real.log 2) ^ (4/5:ℝ))⌋₊
  let sieve (j : ℕ) (E : Finset ℕ) := (((cutoff j + 1).primesBelow.erase 2) \ E)
  let u (q : ℕ) : ℝ := (3/4) * (2/q - 1/(q:ℝ)^2)
  let degree (j : ℕ) := 2 * ⌈1000 * Real.log (j+2:ℕ)⌉₊
  let upper (j : ℕ) (E : Finset ℕ) : ℝ :=
    let P := sieve j E
    let m := degree j
    (2:ℝ)^j * ((∏ q ∈ P, (1-u q)) +
        (∑ q ∈ P, u q)^(m+1) / (m+1).factorial) +
      (m+1:ℕ) * (cutoff j:ℝ)^(3*m)
  ∀ (H : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∃ J : ℕ, ∀ j ≥ J, ∀ E : Finset ℕ,
    (∀ q ∈ E, q.Prime) → (∑ q ∈ E, 1/(q:ℚ)) ≤ H →
      upper j E ≤ (2:ℝ)^j * (C * (j:ℝ)^(-(6/5:ℝ)))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R1.H1 := by
  classical
  let singles (n : ℕ) := ((n+1).primeFactors.erase 2).filter (fun q => (n+1).factorization q=1)
  let cutoff (j : ℕ) : ℕ := ⌊Real.exp ((j * Real.log 2) ^ (4/5:ℝ))⌋₊
  let sieve (j : ℕ) (E : Finset ℕ) := (((cutoff j + 1).primesBelow.erase 2) \ E)
  let marked (j : ℕ) (E : Finset ℕ) (n : ℕ) :=
    (sieve j E).filter (fun q => q ∣ n ∨ q ∈ singles n)
  let weight (j : ℕ) (E : Finset ℕ) (n : ℕ) : ℝ := 1 / (4:ℝ)^(marked j E n).card
  let u (q : ℕ) : ℝ := (3/4) * (2/q - 1/(q:ℝ)^2)
  let degree (j : ℕ) := 2 * ⌈1000 * Real.log (j+2:ℕ)⌉₊
  let upper (j : ℕ) (E : Finset ℕ) : ℝ :=
    let P := sieve j E
    let m := degree j
    (2:ℝ)^j * ((∏ q ∈ P, (1-u q)) +
        (∑ q ∈ P, u q)^(m+1) / (m+1).factorial) +
      (m+1:ℕ) * (cutoff j:ℝ)^(3*m)
  have eligible_marks {j K p : ℕ} {E : Finset ℕ} (hp : p.Prime)
      (hk : (singles p \ E).card ≤ K) : (marked j E p).card ≤ K+1 := by
    have sub : marked j E p ⊆ insert p (singles p \ E) := by
      intro q hq
      obtain ⟨hs,hd|hd⟩ := Finset.mem_filter.mp hq
      · have hpr := Nat.prime_of_mem_primesBelow (Finset.mem_erase.mp (Finset.mem_sdiff.mp hs).1).2
        exact Finset.mem_insert.mpr (Or.inl <| (Nat.dvd_prime hp).mp hd |>.resolve_left hpr.ne_one)
      · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hd,(Finset.mem_sdiff.mp hs).2⟩)
    exact (Finset.card_le_card sub).trans ((Finset.card_insert_le _ _).trans (by omega))

  have layer {E W : Finset ℕ} {j K : ℕ}
      (conditions : ∀ p ∈ W, p.Prime ∧ (singles p \ E).card ≤ K ∧ Nat.log 2 p = j) :
      ∑ p ∈ W, 1 / ((p:ℝ) + 1) ≤
        ((4:ℝ)^(K+1) / (2:ℝ)^j) * ∑ n ∈ Finset.Ico (2^j) (2^(j+1)), weight j E n := by
    have sub : W ⊆ Finset.Ico (2^j) (2^(j+1)) := by
      intro p hp
      obtain ⟨prime,_,rfl⟩:=conditions p hp
      exact Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self 2 prime.ne_zero,Nat.lt_pow_succ_log_self (by decide) p⟩
    have coeff : 0 ≤ (4:ℝ)^(K+1)/(2:ℝ)^j := by positivity
    calc
      _ ≤ ∑ p ∈ W, ((4:ℝ)^(K+1)/(2:ℝ)^j)*weight j E p := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨pr,hk,_⟩ := conditions p hp
        have hpow := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤4) (eligible_marks (j:=j) pr hk)
        have hdenN := (Finset.mem_Ico.mp (sub hp)).1
        have hden : (2:ℝ)^j ≤ (p:ℝ)+1 := by exact_mod_cast (show 2^j ≤ p+1 by omega)
        dsimp only [weight]
        have x : (0:ℝ)<2^j := by positivity
        have y : (0:ℝ)<4^(marked j E p).card := by positivity
        have z : 0<(p:ℝ)+1 := by positivity
        rw [div_mul_div_comm,mul_one]
        apply (div_le_div_iff₀ z (mul_pos x y)).mpr
        linarith only [mul_le_mul hden hpow (le_of_lt y) (le_of_lt z)]
      _ = ((4:ℝ)^(K+1)/(2:ℝ)^j) * ∑ p ∈ W,weight j E p := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg sub
        (fun n _ _ => by dsimp [weight]; positivity)) coeff
  intro finite analytic H K D hD
  obtain ⟨C,hC,J,hJ⟩:=analytic H
  let F (j : ℕ) := ((4:ℝ)^(K+1)*C)*(j:ℝ)^(-(6/5:ℝ))
  have hsum : Summable F := (Real.summable_nat_rpow.mpr (by norm_num : -(6/5:ℝ) < -1)).mul_left _
  have hpos : (0:ℝ) < 1 / D := by positivity
  obtain ⟨T,hT⟩ := hsum.nat_tsum_vanishing (Iio_mem_nhds hpos)
  refine ⟨2^(max T J),?_⟩
  intro E hE hM W hW
  let S := W.image (Nat.log 2)
  have ge (j : ℕ) (hj : j∈S) : max T J ≤ j := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hj
    exact Nat.le_log_of_pow_le (by decide) (hW p hp).2.1.le
  have summableTail := hT (S : Set ℕ) (fun j hj => (le_max_left T J).trans (ge j hj))
  rw [Finset.tsum_subtype'] at summableTail
  have rwgt : (∑p∈W,1/((p:ℝ)+1)) ≤ 1/(D:ℝ) := by
    calc
      _ = ∑ j∈S, ∑ p∈W with Nat.log 2 p = j, 1/((p:ℝ)+1) :=
        (Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem _ hp) _).symm
      _ ≤ ∑ j ∈ S, F j := by
        apply Finset.sum_le_sum
        intro j hj
        have b := layer (E:=E) (j:=j) (K:=K) (W:=W.filter (fun p=>Nat.log 2 p=j)) (by
          intro p hp
          obtain ⟨pw,pj⟩:=Finset.mem_filter.mp hp
          exact ⟨(hW p pw).1,(hW p pw).2.2,pj⟩)
        have hi := (finite j E).trans (hJ j ((le_max_right T J).trans (ge j hj)) E hE hM)
        have nn : 0 ≤ (4:ℝ)^(K+1)/(2:ℝ)^j := by positivity
        refine b.trans ((mul_le_mul_of_nonneg_left hi nn).trans_eq ?_)
        unfold F
        field_simp
      _ ≤ _ := le_of_lt summableTail
  let L : ℚ := ∑ p ∈ W, 1/((p:ℚ)+1)
  let R : ℚ := 1/(D:ℚ)
  have realBound : (L:ℝ) ≤ (R:ℝ) := by simpa [L,R,one_div] using rwgt
  change L ≤ R
  exact_mod_cast realBound


end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R1_H1_R1
