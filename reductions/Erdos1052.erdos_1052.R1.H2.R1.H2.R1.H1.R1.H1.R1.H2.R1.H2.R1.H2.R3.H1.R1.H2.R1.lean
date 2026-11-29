import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R3_H1_R1

/-!
# The repeated Mersenne prime 524287 in the thin-kernel band

Let a be the exponent of 2 in a unitary perfect n. The residue-two mass estimate of
@jaredwilder (826ed8685a) rules out a = 16 mod 32 and leaves a divisible by 64.
Together with 524287 in the repeated set, the lower mass estimate forces a second
residue-one prime at most 2875232, distinct from the residue-two binary seed.
The branches below have exact binary divisibility 64 or 128, or 256 dividing a.
The exact branches record two Fermat-factor constraints, and the last branch
has a binary seed congruent to one modulo 512. The exponent sieve at 524287
uses the original small-prime gap in every branch.

Credit: @perturbedmuffin. The residue-mass estimates and the exclusion of the
fourth Fermat prime are adapted from @jaredwilder's sibling reduction. The
Fermat primality certificates reuse the KernelBounds reduction by Asher Lanzone.
-/
open OMA.R_Erdos1052_erdos_1052_R1 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9 OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11 OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.Erdos1052C17
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.Erdos1052C18
open scoped BigOperators

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R3_H1_R1_H2_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ z ∈ S, 25000 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097 →
    (6001/6000:ℚ) < ∏ z ∈ S, (1+5/(z:ℚ)) →
    (∏ z ∈ S, (1+5/(z:ℚ))) ≤ 5001/5000 →
    (∀ p ∈ ({3,5,7,19,31,223,607,3967,7933,63463,131071} : Finset ℕ), p ∣ n) →
    ¬63463^2 ∣ n → ¬131071^2 ∣ n → ¬8191 ∣ n → ¬19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 20699 → q ∈ ({2,3,5,7,19,31,223,607,3967,7933} : Finset ℕ)) →
    (3 ∣ a → 128 ∣ a) → 524287 ∈ S →
    (∀ d ∈ ({2,4,8,32,128,256,512,3,5,7,13,17,23,29,31} : Finset ℕ), n.factorization 524287 % (2*d) ≠ d) →
    (∑ z ∈ S.filter (fun z => z%3=2), 1/(z:ℚ)) < 1/74991 →
    (∃ z ∈ S, z ≠ 524287 ∧ z%3=1 ∧ z≤2875232) →
    S.card ≤ 54 → (∀ z ∈ S, z%3=2 → Even (n.factorization z)) →
    a%128=64 → (274177∈S ∨ 137089∈S) → 67280421310721∈S → 4≤S.card → a≤A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ z ∈ S, 25000 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097 →
    (6001/6000:ℚ) < ∏ z ∈ S, (1+5/(z:ℚ)) →
    (∏ z ∈ S, (1+5/(z:ℚ))) ≤ 5001/5000 →
    (∀ p ∈ ({3,5,7,19,31,223,607,3967,7933,63463,131071} : Finset ℕ), p ∣ n) →
    ¬63463^2 ∣ n → ¬131071^2 ∣ n → ¬8191 ∣ n → ¬19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 20699 → q ∈ ({2,3,5,7,19,31,223,607,3967,7933} : Finset ℕ)) →
    (3 ∣ a → 128 ∣ a) → 524287 ∈ S →
    (∀ d ∈ ({2,4,8,32,128,256,512,3,5,7,13,17,23,29,31} : Finset ℕ), n.factorization 524287 % (2*d) ≠ d) →
    (∑ z ∈ S.filter (fun z => z%3=2), 1/(z:ℚ)) < 1/74991 →
    (∃ z ∈ S, z ≠ 524287 ∧ z%3=1 ∧ z≤2875232) →
    S.card ≤ 54 → (∀ z ∈ S, z%3=2 → Even (n.factorization z)) →
    a%256=128 → 59649589127497217∈S → 5704689200685129054721∈S → 4≤S.card → a≤A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ z ∈ S, 25000 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097 →
    (6001/6000:ℚ) < ∏ z ∈ S, (1+5/(z:ℚ)) →
    (∏ z ∈ S, (1+5/(z:ℚ))) ≤ 5001/5000 →
    (∀ p ∈ ({3,5,7,19,31,223,607,3967,7933,63463,131071} : Finset ℕ), p ∣ n) →
    ¬63463^2 ∣ n → ¬131071^2 ∣ n → ¬8191 ∣ n → ¬19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 20699 → q ∈ ({2,3,5,7,19,31,223,607,3967,7933} : Finset ℕ)) →
    (3 ∣ a → 128 ∣ a) → 524287 ∈ S →
    (∀ d ∈ ({2,4,8,32,128,256,512,3,5,7,13,17,23,29,31} : Finset ℕ), n.factorization 524287 % (2*d) ≠ d) →
    (∑ z ∈ S.filter (fun z => z%3=2), 1/(z:ℚ)) < 1/74991 →
    (∃ z ∈ S, z ≠ 524287 ∧ z%3=1 ∧ z≤2875232) →
    S.card ≤ 54 → (∀ z ∈ S, z%3=2 → Even (n.factorization z)) →
    256∣a → (∃ z∈S, z%3=2 ∧ 74991<z ∧ z∣2^a+1 ∧ 512∣z-1) → 3≤S.card → a≤A

lemma prod_affine_ge {ι : Type*} [DecidableEq ι] (S : Finset ι) (x : ι → ℚ)
    (c : ℚ) (hc : 1 ≤ c) (hx : ∀ z ∈ S, 0 ≤ x z) :
    1 + c * ((∏ z ∈ S, (1 + x z)) - 1) ≤ ∏ z ∈ S, (1 + c*x z) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hxa := hx a (Finset.mem_insert_self a s)
    have hxs : ∀ z ∈ s, 0 ≤ x z := fun z hz => hx z (Finset.mem_insert_of_mem hz)
    have hP : 1 ≤ ∏ z ∈ s, (1 + x z) :=
      Finset.one_le_prod fun z hz => by linarith [hxs z hz]
    have hnon : 0 ≤ 1 + c*x a := by nlinarith
    have hih := mul_le_mul_of_nonneg_left (ih hxs) hnon
    have hcross : 0 ≤ c*x a*(c-1)*((∏ z ∈ s, (1+x z))-1) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hxa) (by linarith)) (by linarith)
    nlinarith

lemma cardinality_band (S : Finset ℕ)
    (hmin : ∀ z ∈ S, S.card + 3 ≤ z)
    (hY : (6001/6000:ℚ) < ∏ z ∈ S, (1+5/(z:ℚ)))
    (hA : (∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097) :
    S.card ≤ 54 := by
  by_contra! hc
  let c : ℚ := ((S.card:ℚ)+3)/5
  have hcard : (55:ℚ) ≤ S.card := by exact_mod_cast hc
  have hc1 : 1 ≤ c := by dsimp [c]; linarith
  have hp := prod_affine_ge S (fun z => 5/(z:ℚ)) c hc1 (fun z hz => by positivity)
  have hcmp : (∏ z ∈ S, (1+c*(5/(z:ℚ)))) ≤ ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) := by
    refine Finset.prod_le_prod (fun z hz => ?_) (fun z hz => ?_)
    · exact add_nonneg zero_le_one (mul_nonneg (by linarith) (by positivity))
    · have hz : (S.card:ℚ)+3 ≤ z := by exact_mod_cast hmin z hz
      have hden : 0 < (z:ℚ)-2-(S.card:ℚ) := by linarith
      have hz0 : 0 < (z:ℚ) := by linarith
      dsimp [c]
      have he : (1:ℚ) + ((S.card:ℚ)+3)/5*(5/(z:ℚ)) = 1+((S.card:ℚ)+3)/(z:ℚ) := by field_simp
      rw [he, le_div_iff₀ hden]
      have haux : (((S.card:ℚ)+3)/(z:ℚ))*z = (S.card:ℚ)+3 := div_mul_cancel₀ _ hz0.ne'
      have hq : 0 ≤ ((S.card:ℚ)+3)/(z:ℚ) := by positivity
      have hk : 0 ≤ (S.card:ℚ)+2 := by positivity
      nlinarith [mul_nonneg hq hk]
  have hb := hp.trans (hcmp.trans hA)
  have hl : 0 < c * ((∏ z ∈ S, (1+5/(z:ℚ))) - 6001/6000) :=
    mul_pos (by linarith) (by linarith)
  dsimp [c] at hb hl
  nlinarith

lemma one_sub_sum_mul_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℚ)
    (hx : ∀ i ∈ s, 0 ≤ x i) : (1 - ∑ i ∈ s, x i) * ∏ i ∈ s, (1 + x i) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hxa := hx a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hx i (Finset.mem_insert_of_mem hi))
    have hP : 0 ≤ ∏ i ∈ s, (1 + x i) := Finset.prod_nonneg fun i hi => by
      linarith [hx i (Finset.mem_insert_of_mem hi)]
    have hσ : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg fun i hi => hx i (Finset.mem_insert_of_mem hi)
    nlinarith [mul_nonneg (mul_nonneg hxa (add_nonneg hσ hxa)) hP]

lemma reciprocal_mass_lower (S : Finset ℕ)
    (hY : (6001/6000:ℚ) < ∏ z ∈ S, (1+5/(z:ℚ))) :
    (1/6001:ℚ) < ∑ z ∈ S, 5/(z:ℚ) := by
  have hprod := one_sub_sum_mul_prod_le S (fun z => 5/(z:ℚ)) (fun z hz => by positivity)
  by_contra! hsum
  have h₀ : (0:ℚ) < 1 - ∑ z ∈ S, 5/(z:ℚ) := by linarith
  have hh := mul_lt_mul_of_pos_left hY h₀
  nlinarith

lemma weight_residue_mass {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 25000 ≤ z)
    (hY : ∏ z ∈ N, (1+5/(z:ℚ)) ≤ 5001/5000)
    (hM : (1/74991:ℚ) ≤ ∑ z ∈ N.filter (fun z => z%3=2), 1/(z:ℚ))
    (U : Finset ℕ)
    (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) :
    ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
      4 / 3 * (90000 / 89996) * (1 / 29999) := by
  let T := N.filter (fun z => z%3=2)
  let W := U ∪ T
  let C : ℚ := 4/3 * (75000/74996)
  let f : ℕ → ℚ := fun u => if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)
  have hW : ∀ u ∈ W, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N := by
    intro u hu
    rcases Finset.mem_union.mp hu with hu | hu
    · exact hU u hu
    · have huN := (Finset.mem_filter.mp hu).1
      have hlo := (hN u huN).2
      refine ⟨by omega, by omega, fun r hr hd => ?_⟩
      rwa [(Nat.prime_dvd_prime_iff_eq hr (hN u huN).1).mp hd]
  have hWge : ∀ u ∈ W, 25000 ≤ u := by
    intro u hu
    obtain ⟨h0,h1,hr⟩ := hW u hu
    have hmem := hr _ (Nat.minFac_prime h1) (Nat.minFac_dvd u)
    exact ((hN _ hmem).2).trans (Nat.minFac_le (Nat.pos_of_ne_zero h0))
  have h1W : 1 ∉ W := fun h => (hW 1 h).2.1 rfl
  have hsm := smooth_recip N (fun z hz => (hN z hz).1) (insert 1 W) (fun u hu => by
    rcases Finset.mem_insert.mp hu with rfl | hu
    · refine ⟨one_ne_zero, fun r hr hd => ?_⟩
      exact False.elim (hr.not_dvd_one hd)
    · exact ⟨(hW u hu).1,(hW u hu).2.2⟩)
  rw [Finset.sum_insert h1W, Nat.cast_one, div_one] at hsm
  have hrec := prod_recip_25000 (fun z hz => (hN z hz).2) hY
  have hsum : (∑ u ∈ W, 1/(u:ℚ)) ≤ 1/24999 := by linarith
  have hsub : U ⊆ W := Finset.subset_union_left
  have htW : T ⊆ W := Finset.subset_union_right
  have hUW : (∑ u ∈ U, f u) ≤ ∑ u ∈ W, f u := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u hu _ => ?_)
    have h := hWge u hu
    have hq : (25000:ℚ) ≤ u := by exact_mod_cast h
    dsimp [f]
    split_ifs <;> apply div_nonneg <;> linarith
  have hC : (0:ℚ) ≤ C := by norm_num [C]
  have hTweight : (∑ u ∈ T, f u) ≤ C/2 * ∑ u ∈ T, 1/(u:ℚ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z hz
    have hz3 := (Finset.mem_filter.mp hz).2
    have hzlo := (hN z (Finset.mem_filter.mp hz).1).2
    have hzq : (25000:ℚ) ≤ z := by exact_mod_cast hzlo
    have hz0 : (0:ℚ) < z := by linarith
    dsimp [f,C]
    rw [if_neg (by omega : z%3 ≠ 1)]
    rw [show (4/3*(75000/74996)/2:ℚ)= 50000/74996 by norm_num]
    rw [show (50000/74996:ℚ)*(1/(z:ℚ)) = (50000/74996)/(z:ℚ) by ring]
    rw [div_le_div_iff₀ (by linarith) hz0]
    linarith
  have hrest : (∑ u ∈ W \ T, f u) ≤ C * ∑ u ∈ W \ T, 1/(u:ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    have hh := xw_le (c := 25000) (by norm_num) (hWge u (Finset.mem_sdiff.mp hu).1)
    dsimp [C,f]
    norm_num at hh ⊢
    exact hh
  have hs1 := Finset.sum_sdiff (f := fun u : ℕ => 1/(u:ℚ)) htW
  have hs2 := Finset.sum_sdiff (f := f) htW
  have hbound : (∑ u ∈ W, f u) ≤ C*(1/24999 - 1/(2*74991)) := by
    have hs3 : (∑ u ∈ W \ T, 1/(u:ℚ)) ≤ 1/24999 - ∑ u ∈ T, 1/(u:ℚ) := by linarith
    have hs4 := mul_le_mul_of_nonneg_left hs3 hC
    have hs5 := mul_le_mul_of_nonneg_left hM (show 0 ≤ C/2 by positivity)
    change C/2 * (1/74991:ℚ) ≤ C/2 * ∑ z ∈ T, 1/(z:ℚ) at hs5
    linarith
  refine hUW.trans (hbound.trans ?_)
  norm_num [C]

theorem second_residue_one {S : Finset ℕ} (cardS : S.card≤54)
    (lower : (1/6001:ℚ) < ∑ z∈S, 5/(z:ℚ))
    (hm : 524287 ∈ S) (hM : (∑ z∈S.filter (fun z => z%3=2), 1/(z:ℚ)) < 1/74991)
    (hz3 : ∀ z∈S, z%3=1 ∨ z%3=2) (seed : ∃ z∈S, z%3=2) :
    3 ≤ S.card ∧ ∃ z∈S, z≠524287 ∧ z%3=1 ∧ z≤2875232 := by
  classical
  let R := S.filter (fun z => z%3=2)
  let T := (S\R).erase 524287
  have sub : R⊆S := Finset.filter_subset _ _
  have mem : 524287∈S\R := Finset.mem_sdiff.mpr ⟨hm, by simp [R]⟩
  obtain ⟨p,hps,hp2⟩ := seed
  have pos : 0<R.card := Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨hps,hp2⟩⟩
  have cardT : T.card≤52 := by
    dsimp [T]; rw [Finset.card_erase_of_mem mem,Finset.card_sdiff_of_subset sub]; omega
  have split := Finset.sum_sdiff (f:=fun z : ℕ => 5/(z:ℚ)) sub
  have splitT := Finset.add_sum_erase (S\R) (fun z : ℕ => 5/(z:ℚ)) mem
  change 5/(524287:ℚ) + ∑ z∈T, 5/(z:ℚ) = ∑ z∈S\R, 5/(z:ℚ) at splitT
  have mR : (∑ z∈R, 5/(z:ℚ)) < 5/74991 := by
    have ec : ∀ z : ℕ, (5:ℚ)/z = 5 * (1/(z:ℚ)) := fun z => by ring
    simp only [ec,←Finset.mul_sum]; dsimp [R]; linarith
  have bounded : ∃ z∈S, z≠524287 ∧ z%3=1 ∧ z≤2875232 := by
    by_contra! bad
    have bnd : (∑ z∈T, 5/(z:ℚ)) ≤ ∑ _z∈T, (5/2875233:ℚ) := by
      apply Finset.sum_le_sum
      intro z hz
      obtain ⟨hne,hT⟩ := Finset.mem_erase.mp hz
      obtain ⟨hzS,hzR⟩ := Finset.mem_sdiff.mp hT
      have z1 : z%3=1 := (hz3 z hzS).resolve_right (fun h => hzR (Finset.mem_filter.mpr ⟨hzS,h⟩))
      have gt : (2875233:ℚ) ≤ z := by exact_mod_cast bad z hzS hne z1
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) gt
    rw [Finset.sum_const,nsmul_eq_mul] at bnd
    have ht : (T.card:ℚ) ≤ 52 := by exact_mod_cast cardT
    linarith
  obtain ⟨z,hz,hn,h1,hmx⟩ := bounded
  refine ⟨?_,z,hz,hn,h1,hmx⟩
  have hpz : p≠z := by rintro rfl; omega
  have hpm : p≠524287 := by rintro rfl; norm_num at hp2
  have hsub : ({p,z,524287}:Finset ℕ) ⊆ S := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]; exact ⟨hps,hz,hm⟩
  have count := Finset.card_le_card hsub
  simpa [hpz,hpm,hn] using count


theorem componentDvd {n q d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors) (hc : d.Coprime 2) (hd : d∣1+q^n.factorization q) : d∣n := by
  apply hc.dvd_of_dvd_mul_left
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h]
  exact hd.trans (Finset.dvd_prod_of_mem (fun p => 1+p^n.factorization p) hq)

theorem fermat4_repeated {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2 : 2 ∣ n) (ha : padicValNat 2 n % 32 = 16)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (h11 : ¬ 11 ∣ n) : 65537 ∈ S := by
  have pp : Nat.Prime 65537 := by norm_num1
  obtain ⟨t,ht⟩ : ∃ t, n.factorization 2=16*(2*t+1) := by
    rw [Nat.factorization_def _ Nat.prime_two]
    exact ⟨padicValNat 2 n / 32, by omega⟩
  have dvdF : 65537 ∣ n := by
    apply componentDvd hn (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,hn.2.ne'⟩) (by decide)
    have ext := (show Odd (2*t+1) from ⟨t,rfl⟩).nat_add_dvd_pow_add_pow (2^16:ℕ) 1
    simpa only [one_pow,←pow_mul,←ht,show (2:ℕ)^16+1=65537 by decide,Nat.add_comm 1 (2^n.factorization 2)] using ext
  apply (hS 65537).mpr
  refine ⟨pp,by decide,?_⟩
  by_contra bad
  have pos := pp.factorization_pos_of_dvd hn.2.ne' dvdF
  have neg : ¬ 2 ≤ n.factorization 65537 := fun h => bad ((pp.pow_dvd_iff_le_factorization hn.2.ne').mpr h)
  have one : n.factorization 65537=1 := by omega
  apply h11
  apply componentDvd hn (Nat.mem_primeFactors.mpr ⟨pp,dvdF,hn.2.ne'⟩) (by decide)
  rw [one,pow_one]; decide

namespace MersenneExponent


set_option maxRecDepth 65536 in
private theorem witnesses (d : ℕ) (hk : d ∈ ({2,4,8,32,128,256,512,3,5,7,13,17,23,29,31} : Finset ℕ)) :
    ∃ p : ℕ, p.Prime ∧ p < 20699 ∧ p ∉ ({2,3,5,7,19,31,223,607,3967,7933} : Finset ℕ) ∧
      p ∣ 1+524287^d := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨149, by decide +kernel⟩
  · exact ⟨89, by decide +kernel⟩
  · exact ⟨17, by decide +kernel⟩
  · exact ⟨193, by decide +kernel⟩
  · exact ⟨257, by decide +kernel⟩
  · exact ⟨7681, by norm_num, by decide, by decide, by decide +kernel⟩
  · exact ⟨15361, by norm_num, by decide, by decide, by decide +kernel⟩
  · exact ⟨13, by norm_num, by decide, by decide, by decide +kernel⟩
  · exact ⟨421, by norm_num, by decide, by decide, by decide +kernel⟩
  · exact ⟨71, by norm_num, by decide, by decide, by decide +kernel⟩
  · exact ⟨53, by norm_num, by decide, by decide, by decide +kernel⟩
  · exact ⟨443, by norm_num, by decide, by decide, by decide +kernel⟩
  · exact ⟨9431, by norm_num, by decide, by decide, by decide +kernel⟩
  · exact ⟨59, by norm_num, by decide, by decide, by decide +kernel⟩
  · exact ⟨4651, by norm_num, by decide, by decide, by decide +kernel⟩

set_option maxRecDepth 16384 in
theorem excluded {n d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hz : 524287 ∣ n)
    (cutoff : ∀ q : ℕ, q.Prime → q ∣ n → q < 20699 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨ q = 7933)
    (hd : d ∈ ({2,4,8,32,128,256,512,3,5,7,13,17,23,29,31} : Finset ℕ)) : n.factorization 524287 % (2*d) ≠ d := by
  intro hm0
  let t := 2 * (n.factorization 524287 / (2*d)) + 1
  have ht : Odd t := ⟨_,rfl⟩
  have he : n.factorization 524287 = d*t := by
    have h := Nat.mod_add_div (n.factorization 524287) (2*d)
    rw [hm0] at h
    dsimp only [t]
    nlinarith
  obtain ⟨p,hp,small,bad,root⟩ := witnesses d hd
  have hm : 524287 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hz, hn.2.ne'⟩
  have shift : 1+524287^d ∣ 1+524287^(n.factorization 524287) := by
    rw [he,pow_mul]
    simpa only [one_pow, Nat.add_comm] using ht.nat_add_dvd_pow_add_pow (524287^d) 1
  have h := (root.trans shift).trans (Finset.dvd_prod_of_mem (fun z => 1+z^n.factorization z) hm)
  rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn] at h
  have h2 : p ≠ 2 := fun e => bad (e ▸ Finset.mem_insert_self ..)
  have hpn := hp.dvd_mul.mp h |>.resolve_left (fun d => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp d))
  exact bad (by simpa only [Finset.mem_insert,Finset.mem_singleton] using cutoff p hp hpn small)

end MersenneExponent

private theorem lucas {p : ℕ} (g : ZMod p) (L : List (ℕ × ℕ))
    (fac : p - 1 = (L.map (fun f => f.1 ^ f.2)).prod)
    (unit : g ^ (p - 1) = 1)
    (factors : ∀ f ∈ L, Nat.Prime f.1 ∧ g ^ ((p - 1) / f.1) ≠ 1) : Nat.Prime p := by
  apply lucas_primality p g unit
  intro q hq hd
  rw [fac] at hd
  obtain ⟨_, hm, hd⟩ := hq.prime.dvd_prod_iff.mp hd
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hm
  obtain ⟨hprime, hpow⟩ := factors f hf
  rwa [(Nat.prime_dvd_prime_iff_eq hq hprime).mp (hq.dvd_of_dvd_pow hd)]

namespace FermatSeven


private theorem prime_2 : Nat.Prime 2 := by norm_num

private theorem prime_7 : Nat.Prime 7 := by norm_num

private theorem prime_449 : Nat.Prime 449 := by norm_num

private theorem prime_3 : Nat.Prime 3 := by norm_num

private theorem prime_181 : Nat.Prime 181 := by norm_num

private theorem prime_52673 : Nat.Prime 52673 := by norm_num

private theorem prime_1896229 : Nat.Prime 1896229 := by
  apply lucas (2 : ZMod 1896229) [(2, 2), (3, 2), (52673, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_3 | exact prime_52673, by reduce_mod_char; decide⟩

private theorem prime_18533742247 : Nat.Prime 18533742247 := by
  apply lucas (6 : ZMod 18533742247) [(2, 1), (3, 3), (181, 1), (1896229, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_3 | exact prime_181 | exact prime_1896229, by reduce_mod_char; decide⟩

private theorem prime_116503103764643 : Nat.Prime 116503103764643 := by
  apply lucas (2 : ZMod 116503103764643) [(2, 1), (7, 1), (449, 1), (18533742247, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_7 | exact prime_449 | exact prime_18533742247, by reduce_mod_char; decide⟩

private theorem prime_59649589127497217 : Nat.Prime 59649589127497217 := by
  apply lucas (3 : ZMod 59649589127497217) [(2, 9), (116503103764643, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_116503103764643, by reduce_mod_char; decide⟩

private theorem prime_5 : Nat.Prime 5 := by norm_num

private theorem prime_12497 : Nat.Prime 12497 := by norm_num

private theorem prime_2203 : Nat.Prime 2203 := by norm_num

private theorem prime_139 : Nat.Prime 139 := by norm_num

private theorem prime_1783 : Nat.Prime 1783 := by norm_num

private theorem prime_6939437 : Nat.Prime 6939437 := by
  apply lucas (2 : ZMod 6939437) [(2, 2), (7, 1), (139, 1), (1783, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_7 | exact prime_139 | exact prime_1783, by reduce_mod_char; decide⟩

private theorem prime_55515497 : Nat.Prime 55515497 := by
  apply lucas (3 : ZMod 55515497) [(2, 3), (6939437, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_6939437, by reduce_mod_char; decide⟩

private theorem prime_733803839347 : Nat.Prime 733803839347 := by
  apply lucas (2 : ZMod 733803839347) [(2, 1), (3, 1), (2203, 1), (55515497, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_3 | exact prime_2203 | exact prime_55515497, by reduce_mod_char; decide⟩

private theorem prime_5704689200685129054721 : Nat.Prime 5704689200685129054721 := by
  apply lucas (21 : ZMod 5704689200685129054721) [(2, 9), (3, 5), (5, 1), (12497, 1), (733803839347, 1)] (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by first | exact prime_2 | exact prime_3 | exact prime_5 | exact prime_12497 | exact prime_733803839347, by reduce_mod_char; decide⟩

theorem fermat7_kernel {S P : Finset ℕ} {a : ℕ}
    (root : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 2^a + 1 → p ∉ S → p ∈ P)
    (T3 : ∀ p ∈ P, 3 ∣ p+1 → p = 5)
    (T7 : ∀ p ∈ P, 7 ∣ p+1 → p = 223)
    (h524 : 524287 ∈ S)
    (hY : (6001/6000:ℚ) < ∏ z ∈ S, (1+5/(z:ℚ)))
    (ha : a % 256 = 128) :
    59649589127497217 ∈ S ∧ 5704689200685129054721 ∈ S ∧ 4 ≤ S.card := by
  have hlift (q : ℕ) (h : q ∣ 2^128+1) : q ∣ 2^a+1 := by
    have hex : a = 128 * (2*(a/256)+1) := by omega
    have hh := Odd.nat_add_dvd_pow_add_pow (2^128) 1 (show Odd (2*(a/256)+1) from ⟨_, rfl⟩)
    rw [one_pow, ← pow_mul, ← hex] at hh
    exact h.trans hh
  have hfirst : 59649589127497217 ∈ S := by
    by_contra habs
    have hmem := root _ prime_59649589127497217 (by decide) (hlift _ (by decide)) habs
    exact (by decide : 59649589127497217 ≠ 5) (T3 _ hmem (by decide))
  have hsecond : 5704689200685129054721 ∈ S := by
    by_contra habs
    have hmem := root _ prime_5704689200685129054721 (by decide) (hlift _ (by decide)) habs
    exact (by decide : 5704689200685129054721 ≠ 223) (T7 _ hmem (by decide))
  refine ⟨hfirst,hsecond,?_⟩
  let T : Finset ℕ := {524287,59649589127497217,5704689200685129054721}
  have sub : T ⊆ S := by
    simpa only [T, Finset.insert_subset_iff, Finset.singleton_subset_iff] using
      And.intro h524 (And.intro hfirst hsecond)
  have hcard : T.card = 3 := by decide
  by_contra! h
  have heq := Finset.eq_of_subset_of_card_le sub (by omega)
  rw [← heq] at hY
  norm_num [T, Finset.prod_insert, Finset.prod_singleton] at hY

end FermatSeven

theorem seed512 {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : 256 ∣ a)
    (hit : p ∣ 2 ^ a + 1) : 512 ∣ p - 1 := by
  obtain ⟨t, rfl⟩ := ha
  have d : p ∣ (2 ^ t) ^ (2 ^ 8) + 1 := by
    rw [← pow_mul, mul_comm t]
    exact hit
  obtain ⟨c,hc⟩ := Nat.pow_pow_add_primeFactors_one_lt hp hp2 d
  exact ⟨c, by rw [hc, Nat.add_sub_cancel, mul_comm]; rfl⟩

namespace FermatSix


set_option maxHeartbeats 1000000 in
private theorem prime_F6_large : Nat.Prime 67280421310721 := by
  apply lucas (3 : ZMod 67280421310721) [(2,8),(5,1),(47,1),(373,1),(2998279,1)]
    (by decide) (by reduce_mod_char)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl <;> exact ⟨by norm_num, by reduce_mod_char; decide⟩

theorem fermat6_kernel {S P : Finset ℕ} {a : ℕ}
    (root : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 2^a + 1 → p ∉ S → p ∈ P)
    (child : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ S → ∀ p ∈ P, c ∣ p+1 → c ∈ P)
    (T3 : ∀ p ∈ P, 3 ∣ p+1 → p = 5)
    (T5 : ∀ p ∈ P, 5 ∣ p+1 → p = 19)
    (h524 : 524287 ∈ S) (hY : (6001/6000:ℚ) < ∏ z ∈ S, (1+5/(z:ℚ)))
    (ha : a % 128 = 64) :
    67280421310721 ∈ S ∧ (274177 ∈ S ∨ 137089 ∈ S) ∧ 4 ≤ S.card := by
  have hlift (q : ℕ) (h : q ∣ 2^64+1) : q ∣ 2^a+1 := by
    have hex : a = 64*(2*(a/128)+1) := by omega
    have hh := Odd.nat_add_dvd_pow_add_pow (2^64) 1 (show Odd (2*(a/128)+1) from ⟨_,rfl⟩)
    rw [one_pow, ← pow_mul, ← hex] at hh
    exact h.trans hh
  have hbig : 67280421310721 ∈ S := by
    by_contra habs
    have hmem := root _ prime_F6_large (by decide) (hlift _ (by decide)) habs
    exact (by decide : 67280421310721 ≠ 5) (T3 _ hmem (by decide))
  have hsmall : 274177 ∈ S ∨ 137089 ∈ S := by
    by_cases h : 274177 ∈ S
    · exact Or.inl h
    right
    by_contra hfree
    have hmem := root _ (by norm_num : Nat.Prime 274177) (by decide) (hlift _ (by decide)) h
    have hsup := child _ (by norm_num : Nat.Prime 137089) (by decide) hfree _ hmem (by decide)
    exact (by decide : 137089 ≠ 19) (T5 _ hsup (by decide))
  refine ⟨hbig,hsmall,?_⟩
  obtain ⟨p,hp,hpc⟩ : ∃ p ∈ S, p=274177 ∨ p=137089 := by
    rcases hsmall with h|h
    · exact ⟨_,h,Or.inl rfl⟩
    · exact ⟨_,h,Or.inr rfl⟩
  let T : Finset ℕ := {p,524287,67280421310721}
  have sub : T ⊆ S := by
    simpa only [T,Finset.insert_subset_iff,Finset.singleton_subset_iff] using
      And.intro hp (And.intro h524 hbig)
  have hcard : T.card = 3 := by rcases hpc with h|h <;> subst p <;> decide
  have hbound : (∏ z ∈ T, (1+5/(z:ℚ))) ≤ 6001/6000 := by
    rcases hpc with h|h <;> subst p <;> norm_num [T,Finset.prod_insert,Finset.prod_singleton]
  by_contra! h
  exact hY.not_ge ((Finset.eq_of_subset_of_card_le sub (by omega)) ▸ hbound)

end FermatSix

private theorem positive_prime_residue {z : ℕ} (hp : z.Prime) (hz : 25000≤z) :
    z%3=1 ∨ z%3=2 := by
  by_contra! hn
  have hd : 3 ∣ z := Nat.dvd_of_mod_eq_zero (by omega)
  have h := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
  omega

private theorem seed_floor {s : ℕ} {S : Finset ℕ} (hs : s∈S) (hs3 : s%3=2) (pos : 0<s)
    (hmass : (∑ z∈S.filter (fun z => z%3=2), 1/(z:ℚ)) < 1/74991) : 74991<s := by
  have hm : s ∈ S.filter (fun z => z%3=2) := Finset.mem_filter.mpr ⟨hs,hs3⟩
  have hh := Finset.single_le_sum (f:=fun z : ℕ => 1/(z:ℚ)) (fun _ _ => by positivity) hm
  by_contra! bad
  have hv : (0:ℚ)<s := by exact_mod_cast pos
  have small : (s:ℚ) ≤ 74991 := by exact_mod_cast bad
  exact (not_lt_of_ge ((div_le_div_of_nonneg_left (by norm_num : (0:ℚ)≤1) hv small).trans hh)) hmass

private theorem multiple64 {a : ℕ} (h16 : 16∣a) (h64 : a%64 ≠ 32) (h32 : a%32 ≠ 16) : 64∣a := by omega

private theorem multiple256 {a : ℕ} (h64 : 64∣a) (h128 : a%128 ≠ 64) (h256 : a%256 ≠128) : 256∣a := by omega

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R3_H1_R1.H2 := by
  rintro ⟨A1,hA1⟩ ⟨A2,hA2⟩ ⟨A3,hA3⟩
  refine ⟨max A1 (max A2 A3), ?_⟩
  intro n h _ S hS hadm1 hadm2 _ h3 h5 h7 h19 hres h16 h64 h31 h223 h607 h3967 hm64 hy6000 hthin hge hn8191 h7933 hn19423 h63 h63n h131 h131n _ h524 hgap2 h3_128 _ hm524
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by norm_num) hm64)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hNb := adm_ge_2100 hNS hadm2
  obtain ⟨K, K', P, hP, hK, hKK1, hKr0, E, hmem⟩ := setup7 h hS h2
  have hPN : ∀ p ∈ P, p ∉ S := fun p hp => ((hmem p).mp hp).2.2.2
  have hKr : (K' : ℚ) / K ≤ 1 + 1 / (125000 * 5000) := hKr0.trans (kk_bound_25000 hge hthin)
  obtain ⟨child, S5, S2, -, -, -, -, -⟩ := facts hP hK E
  have mem : ∀ q, q.Prime → q ∣ n → q < 25000 → q ≠ 2 → q ∈ P := fun q hq hqn hlt hq2 =>
    (hmem q).mpr ⟨hq, hq2, hqn, fun hx => absurd (hge q hx) (not_le.mpr hlt)⟩
  have m3 := mem 3 (by norm_num) h3 (by norm_num) (by norm_num)
  have m5 := mem 5 (by norm_num) h5 (by norm_num) (by norm_num)
  have m7 := mem 7 (by norm_num) h7 (by norm_num) (by norm_num)
  have m19 := mem 19 (by norm_num) h19 (by norm_num) (by norm_num)
  have m31 := mem 31 (by norm_num) h31 (by norm_num) (by norm_num)
  have m223 := mem 223 (by norm_num) h223 (by norm_num) (by norm_num)
  have m607 := mem 607 (by norm_num) h607 (by norm_num) (by norm_num)
  have m3967 := mem 3967 (by norm_num) h3967 (by norm_num) (by norm_num)
  have m7933 := mem 7933 (by norm_num) h7933 (by norm_num) (by norm_num)
  have m63463 : 63463 ∈ P := (hmem 63463).mpr ⟨by norm_num, by norm_num, h63, fun hx =>
    h63n ((hS 63463).mp hx).2.2⟩

  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    S2 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 5 m5 hd (by norm_num)
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hd =>
    S2 5 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 19 m19 hd (by norm_num)
  have h127 : 127 ∉ P := fun hx => by
    rcases hgap2 127 (by norm_num) ((hmem 127).mp hx).2.2.1 (by norm_num) with
      e | e | e | e | e | e | e | e | e | e <;> norm_num at e
  have n8191 : 8191 ∉ P := fun hx => hn8191 ((hmem 8191).mp hx).2.2.1
  have n19423 : 19423 ∉ P := fun hx => hn19423 ((hmem 19423).mp hx).2.2.1
  have hmass : (∑ z ∈ S.filter (fun z => z % 3 = 2), 1 / (z : ℚ)) < 1 / 74991 := by
    by_contra! hM
    exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R3.node_thin6000 hP hPN hNS hK hKr hKK1 hNb hge
      (weight_residue_mass (fun z hz => ⟨(hNS z hz).1,hge z hz⟩) hthin hM) E
      (le_trans (by norm_num) hm64) T3 T5 h127 m3 m5 m7 m19 m31 m223 m607 m3967 m7933 m63463 n8191 n19423
  have hcard := cardinality_band S (fun z hz => (hadm1 z hz).2) hy6000 hadm2
  have hlow := reciprocal_mass_lower S hy6000
  obtain ⟨⟨s,hs,hsroot,hs3⟩,heven⟩ := hres S (fun _ h => h) hNS hadm2
  have hz3 (z : ℕ) (hz : z∈S) : z%3=1 ∨ z%3=2 := positive_prime_residue (hNS z hz).1 (hge z hz)
  obtain ⟨h3card,companion⟩ := second_residue_one hcard hlow hm524 hmass hz3 ⟨s,hs,hs3⟩
  have hseedFloor := seed_floor hs hs3 (hNS s hs).1.pos hmass
  have hn11 : ¬ 11 ∣ n := by
    intro hd
    rcases hgap2 11 (by norm_num) hd (by norm_num) with
      e | e | e | e | e | e | e | e | e | e <;> norm_num at e
  have hn16 : padicValNat 2 n % 32 ≠ 16 := by
    intro he
    have hF := fermat4_repeated h h2 he hS hn11
    have hF' : 65537 ∈ S.filter (fun z => z % 3 = 2) := Finset.mem_filter.mpr ⟨hF, by norm_num⟩
    have hf : (1/65537:ℚ) ≤ ∑ z ∈ S.filter (fun z => z % 3 = 2), 1/(z:ℚ) := by
      exact Finset.single_le_sum (f := fun z : ℕ => 1/(z:ℚ)) (fun z _ => by positivity) hF'
    exact (not_lt_of_ge ((show (1/74991:ℚ) ≤ 1/65537 by norm_num).trans hf)) hmass
  have hd64 := multiple64 h16 h64 hn16
  have starts : ∀ p ∈ ({3,5,7,19,31,223,607,3967,7933,63463,131071}:Finset ℕ), p ∣ n := by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have gap (q : ℕ) (hq : q.Prime) (hd : q∣n) (hs : q<20699) :
      q∈({2,3,5,7,19,31,223,607,3967,7933}:Finset ℕ) := by
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hgap2 q hq hd hs
  have sieve := fun d hd => MersenneExponent.excluded (d:=d) h h524 hgap2 hd
  have floors := fun z hz => And.intro (hge z hz) (hadm1 z hz).2
  have root : ∀ p : ℕ, p.Prime → p≠2 → p∣2^padicValNat 2 n+1 → p∉S → p∈P :=
    fun p hp hp2 hit hn => S5 p hp hp2 hn hit
  have T7 : ∀ p ∈ P, 7∣p+1 → p=223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 m223 hd (by norm_num)
  by_cases he6 : padicValNat 2 n % 128 = 64
  · obtain ⟨hlarge,hpair,hfour⟩ := FermatSix.fermat6_kernel root child T3 T5 hm524 hy6000 he6
    exact (hA1 n h S hS floors hadm2 hy6000 hthin starts h63n h131n hn8191 hn19423 gap h3_128 hm524 sieve hmass companion hcard heven he6 hpair hlarge hfour).trans (le_max_left _ _)
  by_cases he7 : padicValNat 2 n % 256 = 128
  · obtain ⟨hfirst,hsecond,hfour⟩ := FermatSeven.fermat7_kernel root T3 T7 hm524 hy6000 he7
    exact (hA2 n h S hS floors hadm2 hy6000 hthin starts h63n h131n hn8191 hn19423 gap h3_128 hm524 sieve hmass companion hcard heven he7 hfirst hsecond hfour).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hd256 := multiple256 hd64 he6 he7
  have modulus := seed512 (hNS s hs).1 ((hS s).mp hs).2.1 hd256 hsroot
  exact (hA3 n h S hS floors hadm2 hy6000 hthin starts h63n h131n hn8191 hn19423 gap h3_128 hm524 sieve hmass companion hcard heven hd256 ⟨s,hs,hs3,hseedFloor,hsroot,modulus⟩ h3card).trans ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R3_H1_R1_H2_R1
