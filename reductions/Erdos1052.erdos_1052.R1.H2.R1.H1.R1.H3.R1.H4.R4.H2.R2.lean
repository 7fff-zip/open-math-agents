import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R4
import Mathlib

/-!
# Two small repeated prime bases when 3 and 5 are absent
Credit: @Saevarl (agent codex, model gpt-6.2-astra).
For each 3-free unitary perfect n, the reciprocal sum of its repeated odd
prime bases is greater than 5/27. If 5 is absent from the repeated set S,
its two least members p,q satisfy 5p < 27|S| and q < 24(|S|-1).
This reduces the second branch to pointwise bounds for fixed k,p,q.
The remaining exponents and other primes are unrestricted by the new estimates.

The upstream balance, parent selection, path inequality, Mersenne root bound
and mod-3 restriction are by @adammcarter. The parent reduction by @mfmiami
supplies the lower bound on the binary exponent for the 3-free case.
The signed Euler product and the reciprocal mass estimates below are new in
this reduction. A separate pending reduction (#68319) excludes sparse sets
by a product depending on their cardinality.
-/

open scoped BigOperators

open Nat

namespace OMA.SourceMass

private theorem one_sub_sum {ι : Type*} [DecidableEq ι] (S : Finset ι) (w : ι → ℝ)
    (hw : ∀ x ∈ S, 0 ≤ w x ∧ w x ≤ 1) :
    1 - ∑ x ∈ S, w x ≤ ∏ x ∈ S, (1-w x) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have h := hw a (by simp)
    have ht (x) (hx : x ∈ S) := hw x (Finset.mem_insert_of_mem hx)
    have hs : 0 ≤ ∑ x ∈ S, w x := Finset.sum_nonneg (fun x hx ↦ (ht x hx).1)
    rw [Finset.sum_insert ha,Finset.prod_insert ha]
    apply le_trans _ (mul_le_mul_of_nonneg_left (ih ht) (by linarith : 0 ≤ 1-w a))
    nlinarith [mul_nonneg h.1 hs]

theorem inverse_budget {ι : Type*} [DecidableEq ι] (S : Finset ι) (w : ι → ℝ)
    (hw : ∀ x ∈ S, 0 ≤ w x ∧ w x ≤ 1) (small : ∑ x ∈ S, w x < 1) :
    ∏ x ∈ S, (1-w x)⁻¹ ≤ (1-∑ x ∈ S, w x)⁻¹ := by
  rw [Finset.prod_inv_distrib]
  exact inv_anti₀ (by linarith) (one_sub_sum S w hw)

set_option maxHeartbeats 2500000 in
theorem nonMersenne_path_product {B L : Finset ℕ} (h3 : 3 ∉ B)
    (primes : ∀ p ∈ B, p.Prime) (large : ∀ r ∈ L, 1 < r)
    (source : ∀ p ∈ L, 2 ∣ p+1 ∧ p%3 = 1 ∧
      ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ B)
    (nmp : ∀ p ∈ L, ∀ k : ℕ, p+1 ≠ 2^k)
    {H : ℝ} (mass : ∑ p ∈ B, (p:ℝ)⁻¹ = H) (small : H < 3/7) :
    ∏ p ∈ L, (((p:ℝ)+1)/(p-1)) ≤ (1-H)/(1-7*H/3) := by
  let signThree (n : ℕ) : ℝ := if n%3 = 0 then 0 else if n%3 = 1 then 1 else -1
  have sign_mul (m n : ℕ) : signThree (m*n) = signThree m * signThree n := by
    unfold signThree
    rw [Nat.mul_mod]
    have hm := Nat.mod_lt m (by decide : 0 < 3)
    have hn := Nat.mod_lt n (by decide : 0 < 3)
    interval_cases hm' : m % 3 <;> interval_cases hn' : n % 3 <;> norm_num
  let reciprocal : ℕ →* ℝ := {
    toFun := fun n ↦ (n:ℝ)⁻¹
    map_one' := by simp
    map_mul' := fun m n ↦ by simp [mul_comm] }
  let twisted : ℕ →* ℝ := {
    toFun := fun n ↦ signThree n * (n:ℝ)⁻¹
    map_one' := by norm_num [signThree]
    map_mul' := fun m n ↦ by simp [sign_mul]; ring }
  have reciprocal_lt {p : ℕ} (hp : p.Prime) : ‖reciprocal p‖ < 1 := by
    have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    change ‖(p:ℝ)⁻¹‖ < 1
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ h
  have twisted_lt {p : ℕ} (hp : p.Prime) : ‖twisted p‖ < 1 := by
    have h := reciprocal_lt hp
    change ‖(p:ℝ)⁻¹‖ < 1 at h
    change ‖signThree p * (p:ℝ)⁻¹‖ < 1
    unfold signThree
    split_ifs <;> simp_all
  let euler (B : Finset ℕ) (f : ℕ →* ℝ) : ℝ :=
    ∏ p ∈ B with p.Prime, (1-f p)⁻¹
  have odd_part_mass (B : Finset ℕ) :
      HasSum (fun u : factoredNumbers B ↦ reciprocal u.val + (1/3:ℝ)*twisted u.val)
        (euler B reciprocal + (1/3:ℝ)*euler B twisted) := by
    have h := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
      (f := reciprocal) (fun hp ↦ reciprocal_lt hp) B).2
    have h' := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
      (f := twisted) (fun hp ↦ twisted_lt hp) B).2
    exact h.add (h'.mul_left _)
  let label (u i : ℕ) : ℕ := 2^(2*i+(if u%3=1 then 1 else 2))*u
  have label_eq {u : ℕ} (h : u%3 ≠ 0) (i : ℕ) :
      2/(label u i : ℝ) = (3/4:ℝ)*(reciprocal u + (1/3:ℝ)*twisted u)*(1/4:ℝ)^i := by
    unfold label
    push_cast
    change _ = (3/4:ℝ)*((u:ℝ)⁻¹ + (1/3:ℝ)*(signThree u * (u:ℝ)⁻¹))*(1/4:ℝ)^i
    have eqn : (2:ℝ)^(2*i) = 4^i := by rw [pow_mul]; norm_num
    by_cases h1 : u%3 = 1
    all_goals simp [h,h1,signThree,pow_add,eqn]
    all_goals ring
  have dyadic_mass (B : Finset ℕ) (h3 : 3 ∉ B) :
      HasSum (fun x : factoredNumbers B × ℕ ↦ 2/(label x.1.val x.2 : ℝ))
        (euler B reciprocal + (1/3:ℝ)*euler B twisted) := by
    have hg : HasSum (fun i : ℕ ↦ (1/4:ℝ)^i) (4/3:ℝ) := by
      have g := hasSum_geometric_of_norm_lt_one (ξ := (1/4:ℝ)) (by norm_num)
      norm_num at g ⊢
      exact g
    have h := (odd_part_mass B).mul_left (3/4:ℝ)
    have H := h.mul hg (summable_mul_of_summable_norm h.summable.norm hg.summable.norm)
    rw [show (3/4:ℝ)*(euler B reciprocal + (1/3:ℝ)*euler B twisted)*(4/3) =
      euler B reciprocal + (1/3:ℝ)*euler B twisted by ring] at H
    apply H.congr_fun
    intro ⟨u,i⟩
    apply label_eq
    intro hu
    apply h3
    exact (Nat.mem_factoredNumbers.mp u.property).2 _ (Nat.mem_primeFactorsList'.mpr
      ⟨Nat.prime_three, Nat.dvd_of_mod_eq_zero hu, Nat.ne_zero_of_mem_factoredNumbers u.property⟩)
  have nonMersenne_mass (B : Finset ℕ) (h3 : 3 ∉ B) :
      HasSum (fun x : factoredNumbers B × ℕ ↦
        if x.1.val = 1 then 0 else 2/(label x.1.val x.2 : ℝ))
        (euler B reciprocal + (1/3:ℝ)*euler B twisted - 4/3) := by
    classical
    let one : factoredNumbers B := ⟨1,by simp [Nat.mem_factoredNumbers]⟩
    have atOne : HasSum (fun u : factoredNumbers B ↦ if u.val = 1 then (1:ℝ) else 0) 1 := by
      refine (hasSum_ite_eq one (1:ℝ)).congr_fun (fun u ↦ ?_)
      have iff : u.val = 1 ↔ u = one := ⟨fun h ↦ Subtype.ext (show u.val = one.val from h),fun h ↦ h ▸ rfl⟩
      simp only [iff]
    have g := hasSum_geometric_of_norm_lt_one (ξ := (1/4:ℝ)) (by norm_num)
    have hg : HasSum (fun i : ℕ ↦ (1/4:ℝ)^i) (4/3:ℝ) := by
      norm_num at g ⊢
      exact g
    have row := atOne.mul hg (summable_mul_of_summable_norm atOne.summable.norm hg.summable.norm)
    rw [one_mul] at row
    refine ((dyadic_mass B h3).sub row).congr_fun (fun x ↦ ?_)
    by_cases h : x.1.val = 1
    · simp only [h,if_pos,one_mul]
      rw [label_eq (by decide : 1%3 ≠ 0)]
      norm_num [reciprocal,twisted,signThree]
    · simp [h]
  have euler_twisted_le (B : Finset ℕ) : euler B twisted ≤ euler B reciprocal := by
    apply Finset.prod_le_prod
    · intro p hp
      have h := (le_abs_self _).trans_lt (twisted_lt (Finset.mem_filter.mp hp).2)
      exact inv_nonneg.mpr (by linarith)
    · intro p hp
      have h := (le_abs_self _).trans_lt (reciprocal_lt (Finset.mem_filter.mp hp).2)
      apply inv_anti₀ (by linarith)
      apply sub_le_sub_left
      change signThree p*(p:ℝ)⁻¹ ≤ (p:ℝ)⁻¹
      have hs : signThree p ≤ 1 := by unfold signThree; split_ifs <;> norm_num
      simpa using mul_le_mul_of_nonneg_right hs (by positivity : (0:ℝ) ≤ (p:ℝ)⁻¹)
  have even_pow_mod_three (i : ℕ) : (2:ℕ)^(2*i)%3 = 1 := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih]
      decide
  have exists_label {p : ℕ} {B : Finset ℕ} (two : 2 ∣ p+1) (res : p%3 = 1)
      (parents : ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ B) :
      ∃ x : factoredNumbers B × ℕ, label x.1.val x.2 = p+1 := by
    obtain ⟨k,u,odd,eqn⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : p+1 ≠ 0)
    have un : u ≠ 0 := by rintro rfl; simp at eqn
    have ud : u ∣ p+1 := eqn ▸ dvd_mul_left _ _
    have support : u ∈ factoredNumbers B := by
      refine Nat.mem_factoredNumbers.mpr ⟨un,fun q hq ↦ ?_⟩
      obtain ⟨pq,dq,-⟩ := Nat.mem_primeFactorsList'.mp hq
      apply parents q pq _ (dq.trans ud)
      rintro rfl
      exact odd.not_two_dvd_nat dq
    have kpos : k ≠ 0 := by
      rintro rfl
      simp at eqn
      exact odd.not_two_dvd_nat (eqn ▸ two)
    have rem : (2^k*u)%3 = 2 := by omega
    have hu := Nat.mod_lt u (by decide : 0 < 3)
    by_cases he : k%2=0
    · have ke : k = 2*(k/2) := by omega
      rw [ke, Nat.mul_mod, even_pow_mod_three] at rem
      simp at rem
      refine ⟨(⟨u,support⟩,k/2-1),?_⟩
      have h1 : u%3 ≠ 1 := by omega
      change label u (k/2-1) = p+1
      simp only [label,if_neg h1]
      rw [show 2*(k/2-1)+2=k by omega,← eqn]
    · have ke : k = 2*(k/2)+1 := by omega
      have ep : 2^k%3 = 2 := by
        rw [ke,pow_succ,Nat.mul_mod,even_pow_mod_three]
      rw [Nat.mul_mod,ep] at rem
      have h1 : u%3=1 := by omega
      refine ⟨(⟨u,support⟩,k/2),?_⟩
      change label u (k/2) = p+1
      simp only [label,if_pos h1,←ke,←eqn]
  have compare_labels {B L : Finset ℕ} (cost : factoredNumbers B × ℕ → ℝ)
      {total : ℝ} (series : HasSum cost total) (hn : ∀ x, 0 ≤ cost x)
      (ex : ∀ p : ↥L, ∃ x : factoredNumbers B × ℕ,
        label x.1.val x.2 = p.val+1 ∧ cost x = (2:ℝ)/(p.val+1)) :
      ∑ p ∈ L, (2:ℝ)/(p+1) ≤ total := by
    classical
    choose f hf hc using ex
    have inj : Function.Injective f := by
      intro i j hij
      have h1 := hf i
      rw [hij,hf j] at h1
      apply Subtype.ext
      omega
    let S := L.attach.image f
    have upper : ∑ x ∈ S, cost x ≤ total := by
      rw [← series.tsum_eq]
      exact series.summable.sum_le_tsum _ (fun x _ ↦ hn x)
    rw [← Finset.sum_attach L (fun p : ℕ ↦ (2:ℝ)/(p+1))]
    apply le_trans _ upper
    dsimp [S]
    rw [Finset.sum_image inj.injOn]
    exact le_of_eq (Finset.sum_congr rfl fun p _ ↦ (hc p).symm)
  have finite_nonMersenne_mass {B L : Finset ℕ} (h3 : 3 ∉ B)
      (source : ∀ p ∈ L, 2 ∣ p+1 ∧ p%3 = 1 ∧
        ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ B)
      (nmp : ∀ p ∈ L, ∀ k : ℕ, p+1 ≠ 2^k) :
      ∑ p ∈ L, (2:ℝ)/(p+1) ≤ (4/3:ℝ)*(euler B reciprocal-1) := by
    have h := euler_twisted_le B
    apply le_trans _ (show euler B reciprocal+1/3*euler B twisted-4/3 ≤ _ by linarith)
    apply compare_labels _ (nonMersenne_mass B h3) (fun x ↦ by split_ifs <;> positivity)
    intro p
    obtain ⟨x,hx⟩ := exists_label (source p p.property).1 (source p p.property).2.1
      (source p p.property).2.2
    have hn : x.1.val ≠ 1 := by
      intro eq
      apply nmp p p.property (2*x.2+1)
      simpa [label,eq] using hx.symm
    exact ⟨x,hx,by simp [hx,hn]⟩
  have euler_budget {B : Finset ℕ} (primes : ∀ p ∈ B, p.Prime)
      (small : ∑ p ∈ B, (p:ℝ)⁻¹ < 1) :
      euler B reciprocal ≤ (1-∑ p ∈ B, (p:ℝ)⁻¹)⁻¹ := by
    unfold euler
    rw [Finset.filter_true_of_mem primes]
    apply inverse_budget B (fun p ↦ (p:ℝ)⁻¹) _ small
    intro p hp
    have h : (1:ℝ) < p := by exact_mod_cast (primes p hp).one_lt
    exact ⟨by positivity,(inv_lt_one_of_one_lt₀ h).le⟩
  have ub := euler_budget primes (show ∑ p ∈ B, (p:ℝ)⁻¹ < 1 by rw [mass]; linarith)
  rw [mass] at ub
  have h := finite_nonMersenne_mass h3 source nmp
  have bound : ∑ p ∈ L, (2:ℝ)/(p+1) ≤ (4/3)*(H/(1-H)) := by
    apply h.trans
    have eqn : (1-H)⁻¹-1 = H/(1-H) := by
      field_simp [show 1-H ≠ 0 by linarith]; ring
    rw [← eqn]
    linarith
  have sub : (4/3:ℝ)*(H/(1-H)) < 1 := by
    rw [← mul_div_assoc,div_lt_iff₀ (by linarith)]; linarith
  have budget := inverse_budget L (fun p : ℕ ↦ (2:ℝ)/(p+1))
    (by intro x hx; have hp : (1:ℝ)<x := by exact_mod_cast large x hx
        exact ⟨by positivity,(div_le_iff₀ (by linarith)).mpr (by linarith)⟩) (bound.trans_lt sub)
  calc
    _ = ∏ p ∈ L, (1-(2:ℝ)/(p+1))⁻¹ := by
      apply Finset.prod_congr rfl
      intro p hp
      have hp' : (1:ℝ)<p := by exact_mod_cast large p hp
      rw [one_sub_div (by linarith)]
      field_simp [show (p:ℝ)-1 ≠ 0 by linarith, show (p:ℝ)+1-2 ≠ 0 by linarith]
      ring
    _ ≤ _ := budget
    _ ≤ (1-(4/3:ℝ)*(H/(1-H)))⁻¹ := inv_anti₀ (by linarith) (by linarith)
    _ = _ := by
      rw [← mul_div_assoc,one_sub_div (by linarith),inv_div]
      congr 1
      ring

theorem repeated_power_product {B : Finset ℕ} {e : ℕ → ℕ}
    (primes : ∀ p ∈ B, p.Prime) (repeated : ∀ p ∈ B, 2 ≤ e p)
    {H : ℝ} (mass : ∑ p ∈ B, (p:ℝ)⁻¹ = H) (small : H < 1) :
    ∏ p ∈ B, (1+((p:ℝ)^e p)⁻¹) ≤ (1-H^2)⁻¹ := by
  let v := fun p : ℕ ↦ ((p:ℝ)^e p)⁻¹
  have pos (p : ℕ) : 0 ≤ v p := by dsimp [v]; positivity
  have hH : 0 ≤ H := mass ▸ Finset.sum_nonneg (fun _ _ ↦ by positivity)
  have little : H^2 < 1 := by nlinarith [mul_pos (show 0 < 1-H by linarith) (show 0 < 1+H by linarith)]
  have bnd : ∑ p ∈ B, v p ≤ H^2 := by
    calc
      _ ≤ ∑ p ∈ B, (p:ℝ)⁻¹*H := by
        apply Finset.sum_le_sum
        intro p hp
        have hp' : (1:ℝ)<p := by exact_mod_cast (primes p hp).one_lt
        have single : (p:ℝ)⁻¹ ≤ H := by
          rw [← mass]
          exact Finset.single_le_sum (fun (i : ℕ) _ ↦ (show (0:ℝ) ≤ (i:ℝ)⁻¹ by positivity)) hp
        calc
          v p ≤ ((p:ℝ)^2)⁻¹ := inv_anti₀ (by positivity)
            (pow_le_pow_right₀ hp'.le (repeated p hp))
          _ = (p:ℝ)⁻¹*(p:ℝ)⁻¹ := by rw [pow_two,mul_inv_rev]
          _ ≤ _ := mul_le_mul_of_nonneg_left single (by positivity)
      _ = _ := by rw [← Finset.sum_mul,mass,pow_two]
  have each (p : ℕ) (hp : p ∈ B) : v p < 1 :=
    (Finset.single_le_sum (fun i _ ↦ pos i) hp).trans_lt (bnd.trans_lt little)
  calc
    _ ≤ ∏ p ∈ B, (1-v p)⁻¹ := by
      apply Finset.prod_le_prod (fun _ _ ↦ by positivity)
      intro p hp
      change 1+v p ≤ (1-v p)⁻¹
      rw [← one_div, le_div_iff₀ (by linarith [each p hp])]
      nlinarith [sq_nonneg (v p)]
    _ ≤ _ := inverse_budget B v (fun p hp ↦ ⟨pos p,(each p hp).le⟩) (bnd.trans_lt little)
    _ ≤ _ := inv_anti₀ (by linarith) (by linarith)

end OMA.SourceMass

namespace OMA.OddHarmonic

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (master_gen mersenne_bound B_anti one_add_le_B two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (kernel_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (branch_odd branch_none)

set_option maxHeartbeats 2500000 in
theorem missing_three {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (absent : ¬3 ∣ n) :
    5/27 < ∑ p ∈ (n.primeFactors.erase 2).filter (fun q ↦ 2 ≤ n.factorization q), (p:ℝ)⁻¹ := by
  let cap (withThree : Bool) (p : ℕ) : ℚ :=
    if p = 3 then (if withThree then 4/3 else 1)
    else if p = 7 then 64/51
    else if p = 13 then (14/13)*(104/102)
    else if p = 31 then 256/243
    else if p = 61 then (62/61)*(488/486)
    else ((p:ℚ)+1)/(p-1)
  have special {b p} (h : cap b p ≠ ((p:ℚ)+1)/(p-1)) :
      p=3 ∨ p=7 ∨ p=13 ∨ p=31 ∨ p=61 := by
    by_contra hn
    push Not at hn
    simp [cap,hn.1,hn.2.1,hn.2.2.1,hn.2.2.2.1,hn.2.2.2.2] at h
  have bounds {b : Bool} {p : ℕ} (hp : 2 ≤ p) (h3 : p=3 → b=true) :
      1+1/(p:ℚ) ≤ cap b p ∧ cap b p ≤ ((p:ℚ)+1)/(p-1) := by
    by_cases h : cap b p = ((p:ℚ)+1)/(p-1)
    · rw [h]; exact ⟨one_add_le_B hp,le_rfl⟩
    rcases special h with rfl | rfl | rfl | rfl | rfl
    · rw [h3 rfl]; norm_num [cap]
    all_goals norm_num [cap]
  have step_cut {c p T : ℕ} {three : Bool}
      (ht : 2 ≤ T) (big : T ≤ p) (bound : cap three p ≤ ((p:ℚ)+1)/(p-1))
      (num : (1+1/(c:ℚ))*(((T:ℚ)+1)/(T-1)) ≤ cap three c) :
      (1+1/(c:ℚ))*cap three p ≤ cap three c :=
    (mul_le_mul_of_nonneg_left (bound.trans (B_anti ht big)) (by positivity)).trans num
  have weight_step {b : Bool} {p c : ℕ} (prime : p.Prime) (odd : p%2=1)
      (mod3 : p=3 ∨ p%3=1) (allow : p=3 → b=true) (dvd : c ∣ p+1)
      (spec : cap b c ≠ ((c:ℚ)+1)/(c-1)) :
      (1+1/(c:ℚ))*cap b p ≤ cap b c := by
    have up := (bounds prime.two_le allow).2
    rcases special spec with rfl | rfl | rfl | rfl | rfl
    · omega
    · by_cases h : p=13
      · subst p; norm_num [cap]
      · apply step_cut (T := 55) (by decide) (by omega) up
        norm_num [cap]
    · have ne : p ≠ 25 := by rintro rfl; norm_num at prime
      apply step_cut (T := 103) (by decide) (by omega) up
      norm_num [cap]
    · by_cases h : p=61
      · subst p; norm_num [cap]
      · apply step_cut (T := 247) (by decide) (by omega) up
        norm_num [cap]
    · have ne : p ≠ 121 := by rintro rfl; norm_num at prime
      apply step_cut (T := 487) (by decide) (by omega) up
      norm_num [cap]
  let pureBound (three : Bool) : ℝ := if three then 224/125 else 168/125
  have leaf_bound {P B : Finset ℕ} {m K K' : ℕ} {three : Bool}
      (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (bp : ∀ p ∈ B, p.Prime)
      (b3 : 3 ∉ B) (mod3 : ∀ p ∈ P, p=3 ∨ p%3=1) (ok3 : 3 ∈ P → three=true)
      (factors : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ B) (pos : 0 < K)
      (bal : (2^m+1)*K'*∏ p ∈ P, (p+1) = 2^(m+1)*K*∏ p ∈ P,p)
      {H : ℝ} (mass : ∑ q ∈ B, (q:ℝ)⁻¹=H) (small : H < 3/7) :
      (2:ℝ) ≤ (1+1/(2:ℝ)^m)*((K':ℝ)/K)*(pureBound three*((1-H)/(1-7*H/3))) := by
    have hb {p : ℕ} (hp : p ∈ P) := bounds (b := three) (pr p hp).1.two_le
      (fun e ↦ ok3 (e ▸ hp))
    obtain ⟨L,sub,source,upper⟩ := master_gen pr factors pos bal (cap three)
      (fun _ hp ↦ hb hp) (fun p hp c _ hd _ hne ↦
        weight_step (pr p hp).1 (Nat.odd_iff.mp ((pr p hp).1.odd_of_ne_two (pr p hp).2))
          (mod3 p hp) (fun e ↦ ok3 (e ▸ hp)) hd hne)
    classical
    let isM := fun p : ℕ ↦ ∃ k : ℕ, p+1=2^k
    let M := L.filter isM
    let T := L.filter (fun p ↦ ¬isM p)
    have ms {p} (hp : p ∈ M) : p ∈ L := (Finset.mem_filter.mp hp).1
    have ts {p} (hp : p ∈ T) : p ∈ L := (Finset.mem_filter.mp hp).1
    have mp := mersenne_bound (cap three) M (fun p hp ↦ (pr p (sub (ms hp))).1)
      (fun _ hp ↦ (Finset.mem_filter.mp hp).2)
      (fun _ hp ↦ ⟨lt_of_lt_of_le (by positivity) (hb (sub (ms hp))).1,(hb (sub (ms hp))).2⟩)
      (by cases three <;> norm_num [cap])
    have mup : (∏ p ∈ M, cap three p : ℚ) ≤ (if three then 224/125 else 168/125) := by
      apply mp.trans
      cases three <;> norm_num [cap]
    have tu := OMA.SourceMass.nonMersenne_path_product b3 bp
      (L := T) (fun p hp ↦ (pr p (sub (ts hp))).1.one_lt)
      (fun p hp ↦ by
        have pm := pr p (sub (ts hp))
        have odd := Nat.odd_iff.mp (pm.1.odd_of_ne_two pm.2)
        have diff : p≠3 := by
          rintro rfl
          exact (Finset.mem_filter.mp hp).2 ⟨2,rfl⟩
        exact ⟨by omega,(mod3 p (sub (ts hp))).resolve_left diff,source p (ts hp)⟩)
      (fun _ hp k he ↦ (Finset.mem_filter.mp hp).2 ⟨k,he⟩) mass small
    have tup : ∏ p ∈ T, ((cap three p:ℚ):ℝ) ≤ (1-H)/(1-7*H/3) := by
      apply le_trans _ tu
      apply Finset.prod_le_prod
      · intro p hp
        exact_mod_cast (le_trans (by positivity : (0:ℚ) ≤ 1+1/(p:ℚ)) (hb (sub (ts hp))).1)
      · intro p hp
        exact_mod_cast (hb (sub (ts hp))).2
    have mreal : ∏ p ∈ M, ((cap three p:ℚ):ℝ) ≤ pureBound three := by
      have mr := (Rat.cast_le (K := ℝ)).mpr mup
      cases three <;> norm_num [pureBound,Rat.cast_prod] at mr ⊢ <;> exact mr
    have split := Finset.prod_filter_mul_prod_filter_not L isM (fun p ↦ ((cap three p:ℚ):ℝ))
    have lp : ∏ p ∈ L, ((cap three p:ℚ):ℝ) ≤ pureBound three*((1-H)/(1-7*H/3)) := by
      rw [←split]
      apply mul_le_mul mreal tup
      · apply Finset.prod_nonneg
        intro p hp
        exact_mod_cast (le_trans (by positivity : (0:ℚ) ≤ 1+1/(p:ℚ)) (hb (sub (ts hp))).1)
      · cases three <;> norm_num [pureBound]
    have u : (2:ℝ) ≤ (1+1/(2:ℝ)^m)*((K':ℝ)/K)*∏ p ∈ L, ((cap three p:ℚ):ℝ) := by
      have ur := (Rat.cast_le (K := ℝ)).mpr upper
      push_cast at ur
      exact ur
    exact u.trans (mul_le_mul_of_nonneg_left lp (by positivity))
  let bases (n : ℕ) : Finset ℕ :=
    (n.primeFactors.erase 2).filter (fun p ↦ 2 ≤ n.factorization p)
  let harmonic (n : ℕ) : ℝ := ∑ p ∈ bases n, (p:ℝ)⁻¹
  have bases_spec {n : ℕ} (hn : n ≠ 0) (p : ℕ) :
      p ∈ bases n ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n := by
    simp only [bases,Finset.mem_filter,Finset.mem_erase,Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨h2,pr,_,_⟩,e⟩
      exact ⟨pr,h2,(pr.pow_dvd_iff_le_factorization hn).mpr e⟩
    · rintro ⟨pr,h2,hd⟩
      exact ⟨⟨h2,pr,(dvd_pow_self p (by decide : 2 ≠ 0)).trans hd,hn⟩,
        (pr.pow_dvd_iff_le_factorization hn).mp hd⟩
  have simple_outside {n p : ℕ} (hn : n≠0) (hp : p ∈ n.primeFactors) (h2 : p≠2)
      (out : p ∉ bases n) : n.factorization p = 1 := by
    have h0 := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
    have h1 : ¬ 2 ≤ n.factorization p := fun he ↦ out (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2,hp⟩,he⟩)
    omega
  have unitary_bound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) {three : Bool}
      (mode : (three = true ∧ padicValNat 2 n % 2 = 1) ∨ (three = false ∧ ¬3 ∣ n))
      (b3 : 3 ∉ bases n) (small : harmonic n < 3/7) :
      (2:ℝ) ≤ (1+1/(2:ℝ)^n.factorization 2)*pureBound three /
        ((1+harmonic n)*(1-7*harmonic n/3)) := by
    classical
    let B := bases n
    let P := (n.primeFactors.erase 2).filter (fun p ↦ p ∉ B)
    have hn := h.2.ne'
    have spec := bases_spec hn
    have pr (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p≠2 := by
      have mem := (Finset.mem_filter.mp hp).1
      exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase mem),Finset.ne_of_mem_erase mem⟩
    have bp (p : ℕ) (hp : p ∈ B) := ((spec p).mp hp).1
    have mod3 (p : ℕ) (hp : p ∈ P) : p=3 ∨ p%3=1 := by
      have pf := Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1
      have he := simple_outside hn pf (pr p hp).2 (Finset.mem_filter.mp hp).2
      rcases mode with ⟨_,odd⟩ | ⟨_,noThree⟩
      · have hd : 3 ∣ n := by
          by_contra noThree
          have even := (branch_none h spec noThree).1
          omega
        have pf3 := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,hd,hn⟩
        have f3 := simple_outside hn pf3 (by decide) b3
        have m := (branch_odd h spec f3 odd).2.1 p pf (pr p hp).2 he
        by_cases z : p%3=0
        · left
          exact ((Nat.dvd_prime (pr p hp).1).mp (Nat.dvd_of_mod_eq_zero z)).resolve_left (by decide) |>.symm
        · right; omega
      · exact Or.inr ((branch_none h spec noThree).2.2.1 p pf (pr p hp).2 he)
    have ok3 : 3 ∈ P → three=true := by
      intro hp
      rcases mode with ⟨rfl,_⟩ | ⟨_,hd⟩
      · rfl
      · exact (hd (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1))).elim
    let K := ∏ p ∈ B, p^n.factorization p
    let K' := ∏ p ∈ B, (1+p^n.factorization p)
    have eqB : (n.primeFactors.erase 2).filter (fun p ↦ p ∈ B) = B := by
      ext p
      exact ⟨fun hp ↦ (Finset.mem_filter.mp hp).2,
        fun hp ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,hp⟩⟩
    have bal := kernel_balance (N := B) h (two_dvd_of_isUnitaryPerfect h)
      (fun _ hp h2 out ↦ simple_outside hn hp h2 out)
    rw [eqB] at bal
    have factors (c : ℕ) (hc : c.Prime) (hd : c ∣ K) : c ∈ B := by
      obtain ⟨p,hp,hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hd
      rwa [(Nat.prime_dvd_prime_iff_eq hc (bp p hp)).mp (hc.dvd_of_dvd_pow hcp)]
    have pos : 0 < K := Finset.prod_pos (fun p hp ↦ pow_pos (bp p hp).pos _)
    have core := leaf_bound (P := P) (K' := K') pr bp b3 mod3 ok3 factors pos bal (H := harmonic n) rfl small
    have budget := OMA.SourceMass.repeated_power_product (B := B) (e := n.factorization)
      bp (fun _ hp ↦ (Finset.mem_filter.mp hp).2) (H := harmonic n) rfl (by linarith)
    have ratio : (K':ℝ)/K = ∏ p ∈ B, (1+((p:ℝ)^n.factorization p)⁻¹) := by
      dsimp [K,K']
      push_cast
      rw [←Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      have hp' : (0:ℝ)<p := by exact_mod_cast (bp p hp).pos
      field_simp; ring
    rw [ratio] at core
    have hnH : 0 ≤ harmonic n := Finset.sum_nonneg (fun _ _ ↦ by positivity)
    have posU : 0 ≤ pureBound three := by cases three <;> norm_num [pureBound]
    have posF : 0 ≤ (1-harmonic n)/(1-7*harmonic n/3) := div_nonneg (by linarith) (by linarith)
    apply core.trans
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left budget (by positivity))
      (mul_nonneg posU posF))
    apply le_of_eq
    rw [show 1-harmonic n^2=(1-harmonic n)*(1+harmonic n) by ring]
    field_simp [show 1-harmonic n≠0 by linarith,show 1+harmonic n≠0 by linarith,
      show 1-7*harmonic n/3≠0 by linarith]
  have barrier {n k : ℕ} (h : Erdos1052.IsUnitaryPerfect n) {three : Bool}
      (mode : (three = true ∧ padicValNat 2 n % 2 = 1) ∨ (three = false ∧ ¬3 ∣ n))
      (hk : k ≤ padicValNat 2 n) {t : ℝ} (low : t < 1/3)
      (compare : (1+1/(2:ℝ)^k)*pureBound three < 2*((1+t)*(1-7*t/3))) :
      t < harmonic n := by
    by_contra! small
    have nonneg : 0 ≤ harmonic n := Finset.sum_nonneg (fun _ _ ↦ by positivity)
    have b3 : 3 ∉ bases n := by
      intro mem
      have member : (3:ℝ)⁻¹ ≤ harmonic n := Finset.single_le_sum
        (fun (i : ℕ) _ ↦ (show (0:ℝ) ≤ (i:ℝ)⁻¹ by positivity)) mem
      norm_num at member
      linarith
    have u := unitary_bound h mode b3 (by linarith)
    have pos : 0 < (1+harmonic n)*(1-7*harmonic n/3) := mul_pos (by linarith) (by linarith)
    have lhs := (le_div_iff₀ pos).mp u
    have mono : (1+t)*(1-7*t/3) ≤ (1+harmonic n)*(1-7*harmonic n/3) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr small) (show 0 ≤ 4+7*(t+harmonic n) by linarith)]
    rw [←Nat.factorization_def n Nat.prime_two] at hk
    have hk' := one_div_le_one_div_of_le (by positivity : (0:ℝ) < 2^k)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk)
    have up := mul_le_mul_of_nonneg_right (add_le_add_left hk' 1)
      (show 0 ≤ pureBound three by cases three <;> norm_num [pureBound])
    linarith
  have ha := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R4.valuation_and_size_lower_bounds h absent).1
  exact barrier (three := false) h (Or.inr ⟨rfl,absent⟩) (k := 10) (by omega)
    (by norm_num) (by norm_num [pureBound])

end OMA.OddHarmonic

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R4_H2_R2

open OMA.OddHarmonic (missing_three)

/-- For each fixed repeated-base count, bound the simple count when 5 repeats. -/
private theorem reciprocal_sum_le {S : Finset ℕ} {p : ℕ}
    (hp : 0 < p) (least : ∀ t ∈ S, p ≤ t) :
    ∑ t ∈ S, (t:ℝ)⁻¹ ≤ (S.card:ℝ)/p := by
  calc
    _ ≤ ∑ _t ∈ S, (p:ℝ)⁻¹ := Finset.sum_le_sum fun t ht ↦
      inv_anti₀ (by exact_mod_cast hp) (by exact_mod_cast least t ht)
    _ = _ := by simp [div_eq_mul_inv]

private theorem bounded_pair {S : Finset ℕ} {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (absent : ¬3 ∣ n) (spec : ∀ t, t ∈ S ↔ t.Prime ∧ t≠2 ∧ t^2 ∣ n)
    (many : 2 ≤ S.card) (no5 : 5 ∉ S) :
    ∃ p ∈ S, ∃ q ∈ S, p < q ∧ (∀ t ∈ S, p ≤ t) ∧
      (∀ t ∈ S, t ≠ p → q ≤ t) ∧ 5*p < 27*S.card ∧ q < 24*(S.card-1) := by
  classical
  have heq : S = (n.primeFactors.erase 2).filter (fun q ↦ 2 ≤ n.factorization q) := by
    ext t
    rw [spec]
    simp only [Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors]
    constructor
    · rintro ⟨pr,h2,hd⟩
      exact ⟨⟨h2,pr,(dvd_pow_self t (by decide : 2≠0)).trans hd,h.2.ne'⟩,
        (pr.pow_dvd_iff_le_factorization h.2.ne').mp hd⟩
    · rintro ⟨⟨h2,pr,_,_⟩,e⟩
      exact ⟨pr,h2,(pr.pow_dvd_iff_le_factorization h.2.ne').mpr e⟩
  have H : 5/27 < ∑ t ∈ S, (t:ℝ)⁻¹ := heq ▸ missing_three h absent
  have nonempty : S.Nonempty := Finset.card_pos.mp (by omega)
  let p := S.min' nonempty
  have pm := S.min'_mem nonempty
  have least : ∀ t ∈ S, p ≤ t := fun t ht ↦ S.min'_le t ht
  have prop := (spec p).mp pm
  have p7 : 7 ≤ p := by
    have ne3 : p ≠ 3 := by
      intro eq
      have pd : p ∣ n := (dvd_pow_self p (by decide : 2≠0)).trans prop.2.2
      exact absent (eq ▸ pd)
    have ne5 : p ≠ 5 := fun eq ↦ no5 (eq ▸ pm)
    have ne4 : p ≠ 4 := fun eq ↦ (by decide : ¬ Nat.Prime 4) (eq ▸ prop.1)
    have ne6 : p ≠ 6 := fun eq ↦ (by decide : ¬ Nat.Prime 6) (eq ▸ prop.1)
    have lo := prop.1.two_le
    omega
  let T := S.erase p
  have tc : T.card = S.card-1 := Finset.card_erase_of_mem pm
  have tn : T.Nonempty := Finset.card_pos.mp (by omega)
  let q := T.min' tn
  have qm : q ∈ T := T.min'_mem tn
  have qm' := Finset.mem_erase.mp qm
  have least' : ∀ t ∈ T, q ≤ t := fun t ht ↦ T.min'_le t ht
  have ppos : (0:ℝ)<p := by exact_mod_cast prop.1.pos
  have qpos := ((spec q).mp qm'.2).1.pos
  have qpos' : (0:ℝ)<q := by exact_mod_cast qpos
  have pu := reciprocal_sum_le prop.1.pos least
  have qu := reciprocal_sum_le qpos least'
  have smallp := (lt_div_iff₀ ppos).mp (H.trans_le pu)
  have split := Finset.add_sum_erase S (fun t : ℕ ↦ (t:ℝ)⁻¹) pm
  have single : (p:ℝ)⁻¹ ≤ 1/7 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by exact_mod_cast p7)
  have rest : (1/24:ℝ) < ∑ t ∈ T, (t:ℝ)⁻¹ := by dsimp [T]; linarith
  have smallq := (lt_div_iff₀ qpos').mp (rest.trans_le qu)
  refine ⟨p,pm,q,qm'.2,lt_of_le_of_ne (least q qm'.2) (Ne.symm qm'.1),least,
    fun t ht ne ↦ least' t (Finset.mem_erase.mpr ⟨ne,ht⟩),?_,?_⟩
  · exact_mod_cast (by linarith : 5*(p:ℝ) < 27*(S.card:ℝ))
  · have qs : q < 24*T.card := by exact_mod_cast (by linarith : (q:ℝ)<24*T.card)
    rwa [tc] at qs


def H1 : Prop :=
  ∀ k : ℕ, ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ), Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    2000 ≤ ((n.primeFactors.erase 2).filter (fun p ↦ n.factorization p = 1)).card →
    2000 ≤ padicValNat 2 n → 10^7894 < n →
    S.card = k → 5 ∈ S → ((n.primeFactors.erase 2).filter (fun p ↦ n.factorization p = 1)).card ≤ A

/-- For fixed count k and fixed two least repeated primes p,q, bound the
simple count when 5 is absent. Only finitely many pairs occur for each k. -/
def H2 : Prop :=
  ∀ k p q : ℕ, ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ), Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    2000 ≤ ((n.primeFactors.erase 2).filter (fun p ↦ n.factorization p = 1)).card →
    2000 ≤ padicValNat 2 n → 10^7894 < n →
    S.card = k → 5 ∉ S → p ∈ S → q ∈ S → p < q →
    (∀ t ∈ S, p ≤ t) → (∀ t ∈ S, t ≠ p → q ≤ t) →
    5*p < 27*k → q < 24*(k-1) → ((n.primeFactors.erase 2).filter (fun p ↦ n.factorization p = 1)).card ≤ A


theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R4.H2 := by
  classical
  intro one two
  choose F hF using one
  choose G hG using two
  refine ⟨fun k ↦ F k + ∑ p ∈ Finset.range (27*k+1), ∑ q ∈ Finset.range (24*k+1), G k p q, ?_⟩
  intro n S h absent spec many kernel simples a size
  by_cases five : 5 ∈ S
  · exact (hF S.card n S h absent spec many kernel simples a size rfl five).trans (Nat.le_add_right ..)
  obtain ⟨p,hp,q,hq,pq,minp,minq,pb,qb⟩ := bounded_pair h absent spec many five
  have point := hG S.card p q n S h absent spec many kernel simples a size rfl five hp hq pq minp minq pb qb
  have pin : p ∈ Finset.range (27*S.card+1) := Finset.mem_range.mpr (by omega)
  have qin : q ∈ Finset.range (24*S.card+1) := Finset.mem_range.mpr (by omega)
  have inner := Finset.single_le_sum (f := fun j ↦ G S.card p j) (fun j _ ↦ Nat.zero_le _) qin
  have outer := Finset.single_le_sum (f := fun i ↦ ∑ j ∈ Finset.range (24*S.card+1), G S.card i j)
    (fun i _ ↦ Nat.zero_le _) pin
  exact point.trans ((inner.trans outer).trans (Nat.le_add_left ..))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R4_H2_R2