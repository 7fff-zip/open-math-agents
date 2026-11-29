import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.Divisors

open Finset
open scoped Classical
namespace TerminalCertificate

def witness : ℕ → ℕ
  | 422 => 2
  | 485 => 5
  | 495 => 3
  | 511 => 7
  | 575 => 5
  | 767 => 13
  | 836 => 2
  | 845 => 5
  | 1023 => 3
  | 1268 => 2
  | 1456 => 2
  | 1535 => 5
  | 1673 => 7
  | 1691 => 19
  | 2047 => 23
  | 2255 => 5
  | 2303 => 7
  | 2483 => 13
  | 2510 => 2
  | 2537 => 43
  | 2913 => 3
  | 2943 => 3
  | 3007 => 31
  | 3071 => 37
  | 3242 => 2
  | 3311 => 7
  | 3383 => 17
  | 3455 => 5
  | 3725 => 5
  | 3806 => 2
  | 4095 => 3
  | 4323 => 3
  | 4370 => 2
  | 4415 => 5
  | 4511 => 13
  | 4607 => 17
  | 5075 => 5
  | 5887 => 7
  | 6015 => 3
  | 6485 => 5
  | 6623 => 37
  | 6767 => 67
  | 7532 => 2
  | 7613 => 23
  | 9023 => 7
  | 9215 => 5
  | 9728 => 2
  | 11420 => 2
  | 11775 => 3
  | 12031 => 53
  | 12971 => 7
  | 13112 => 2
  | 13247 => 13
  | 13535 => 5
  | 15065 => 5
  | 16383 => 3
  | 18431 => 7
  | 22841 => 7
  | 23551 => 11
  | 24063 => 3
  | 26225 => 5
  | 26495 => 5
  | 27071 => 11
  | 29186 => 2
  | 30131 => 29
  | 32767 => 7
  | 39338 => 2
  | 45683 => 11
  | 52451 => 7
  | 58373 => 7
  | 60263 => 7
  | 65535 => 3
  | 78677 => 29
  | 87560 => 2
  | 104903 => 23
  | 118016 => 2
  | 120527 => 11
  | 157355 => 5
  | 175121 => 37
  | 209807 => 13
  | 236033 => 7
  | 350243 => 71
  | 354050 => 2
  | 700487 => 113
  | 708101 => 17
  | 1400975 => 5
  | 1416203 => 19
  | 2832407 => 971
  | 5664815 => 5
  | _ => 1

def compositeWitness (n : ℕ) : Prop := 1 < witness n ∧ witness n < n ∧ witness n ∣ n

instance (n : ℕ) : Decidable (compositeWitness n) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

lemma not_prime_of_witness {n : ℕ} (h : compositeWitness n) : ¬n.Prime := by
  intro hprime
  obtain ⟨h1,hn,hd⟩ := h
  rcases (Nat.dvd_prime hprime).mp hd with e|e <;> omega

def oddSuccessor (r : ℕ) := ordCompl[2] (r+1)

lemma odd_inventory (E F : Finset ℕ) (sub : F ⊆ E) {j c : ℕ}
    (budget : 3*(∏r∈E,(r+1)) ∣ 2^j*(3*c)) :
    (∏r∈F, oddSuccessor r) ∣ c := by
  classical
  have h : 3*(∏r∈F,oddSuccessor r) ∣ 3*(2^j*c) := by
    rw [show 3*(2^j*c) = 2^j*(3*c) by ring]
    apply dvd_trans _ budget
    apply Nat.mul_dvd_mul_left
    exact (Finset.prod_dvd_prod_of_dvd oddSuccessor (fun r : ℕ => r+1) (fun r _ => Nat.ordCompl_dvd (r+1) 2)).trans
      (Finset.prod_dvd_prod_of_subset F E (fun r => r+1) sub)
  have div := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) h
  have co : (∏r∈F,oddSuccessor r).Coprime 2 := Nat.Coprime.prod_left
    (fun r _ => (Nat.coprime_ordCompl Nat.prime_two (Nat.succ_ne_zero r)).symm)
  exact (co.pow_right j).dvd_of_dvd_mul_left div

/-- Assign the cost of each mixed leaf to its odd successor part, consuming it once. -/
lemma mixed_sum {C : ℕ} (weight cost : ℕ → ℕ)
    (step : ∀ u, u∣C → ∀ d, d∣u → d≠1 → cost d + weight (u/d) ≤ weight u)
    (F : Finset ℕ) (mixed : ∀r∈F, oddSuccessor r ≠ 1) :
    ∀ u, u ∣ C → (∏r∈F,oddSuccessor r) ∣ u →
      (∑r∈F,cost (oddSuccessor r)) ≤ weight u := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert r S hr ih =>
    intro u hu fund
    rw [Finset.prod_insert hr] at fund
    let d := oddSuccessor r
    have dp : 0 < d := Nat.pos_of_dvd_of_pos (Nat.ordCompl_dvd (r+1) 2) (Nat.succ_pos _)
    obtain ⟨z,hz⟩ := fund
    have form : u=d*((∏q∈S,oddSuccessor q)*z) := by simpa [d,mul_assoc] using hz
    have dv : d∣u := ⟨_,form⟩
    have quot : u/d=(∏q∈S,oddSuccessor q)*z := by rw [form,Nat.mul_div_cancel_left _ dp]
    have next := ih (fun q hq => mixed q (Finset.mem_insert_of_mem hq)) (u/d)
      ((Nat.div_dvd_of_dvd dv).trans hu) (by rw [quot]; exact dvd_mul_right ..)
    have toll := step u hu d dv (mixed r (Finset.mem_insert_self ..))
    rw [Finset.sum_insert hr]
    exact (Nat.add_le_add_left next _).trans toll

-- Above either cutoff only exponent thirteen can occur below seventeen.
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma pure_sum (M : Finset ℕ) (pr : ∀r∈M,r.Prime ∧ 383<r ∧ oddSuccessor r=1) :
    (∑r∈M, (2:ℚ)/(r+1)) ≤ 9/32768 := by
  classical
  have form (r : ℕ) (hr : r∈M) : r+1=2^((r+1).factorization 2) := by
    obtain ⟨_,_,pure⟩ := pr r hr
    have h := Nat.ordProj_mul_ordCompl_eq_self (r+1) 2
    change (ordCompl[2] (r+1))=1 at pure
    rw [pure,mul_one] at h
    exact h.symm
  have cls (r : ℕ) (hr : r∈M) : r=8191 ∨ 17 ≤ (r+1).factorization 2 := by
    by_cases h : 17≤(r+1).factorization 2
    · exact Or.inr h
    · left
      let e := (r+1).factorization 2
      have he : e<17 := Nat.lt_of_not_ge h
      have f : r=2^e-1 := by have hh : r+1=2^e := form r hr; omega
      have rr := (pr r hr).1
      have big := (pr r hr).2.1
      have table : ∀ i ∈ List.range 17, 2^i-1 ≤ 383 ∨ 2^i-1 = 8191 ∨ compositeWitness (2^i-1) := by decide
      rcases table e (List.mem_range.mpr he) with a|a|a
      · omega
      · omega
      · exact (not_prime_of_witness a (f ▸ rr)).elim
  let S := M.erase 8191
  let j (r : ℕ) := (r+1).factorization 2-17
  have f (r : ℕ) (hr : r∈S) : r+1=131072*2^(j r) := by
    have ⟨ne,mem⟩ := Finset.mem_erase.mp hr
    have high := (cls r mem).resolve_left ne
    have eq : (r+1).factorization 2=17+j r := by dsimp [j]; omega
    rw [form r mem,eq,pow_add]; rfl
  have inj : Set.InjOn j (S:Set ℕ) := by
    intro x hx y hy eq
    have a := f x hx
    rw [eq,← f y hy] at a
    omega
  let J := S.image j
  obtain ⟨N,sub⟩ := J.exists_nat_subset_range
  have geom (n : ℕ) : (∑ x∈Finset.range n,(1/(2:ℚ)^x))=2-2/2^n := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ,ih,pow_succ]; field_simp; ring
  have g : (∑ x∈J,(1/(2:ℚ)^x))≤2 := by
    have b := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun x : ℕ => 1/(2:ℚ)^x) sub (fun _ _ _=>by positivity)
    rw [geom] at b; exact b.trans (sub_le_self _ (by positivity))
  have a : (∑r∈S,(2:ℚ)/(r+1))=(2/131072)*(∑x∈J,(1/(2:ℚ)^x)) := by
    rw [Finset.mul_sum]
    change _ = ∑ x ∈ S.image j, (2/131072)*(1/(2:ℚ)^x)
    rw [Finset.sum_image inj]
    apply Finset.sum_congr rfl
    intro r hr
    have eq : (r:ℚ)+1=131072*2^(j r) := by exact_mod_cast f r hr
    rw [eq]; ring
  by_cases h : 8191∈M
  · have split := Finset.sum_erase_add (s:=M) (fun r : ℕ => (2:ℚ)/(r+1)) h
    change (∑r∈S,(2:ℚ)/(r+1)) + _ = _ at split
    rw [← split,a]; norm_num at g ⊢; linarith
  · have eq : S=M := Finset.erase_eq_of_notMem h
    rw [←eq,a]; linarith


def keys18 : List ℕ := [1,3,9,23,27,47,69,81,141,207,423,621,1081,1269,1863,3243,3807,9729,29187,87561]

def fee18 : ℕ → ℕ
  | 3 => 32553
  | 9 => 5426
  | 23 => 4246
  | 27 => 28936
  | 47 => 4156
  | 69 => 22645
  | 81 => 77161
  | 141 => 11082
  | 207 => 3775
  | 423 => 3694
  | 621 => 40258
  | 1081 => 23127
  | 1269 => 19701
  | 1863 => 26839
  | 3243 => 7709
  | 3807 => 13134
  | 9729 => 10279
  | 29187 => 1714
  | 87561 => 72
  | _ => 0

def weight18 : ℕ → ℕ
  | 1 => 0
  | 3 => 32553
  | 9 => 65106
  | 23 => 4246
  | 27 => 97659
  | 47 => 4156
  | 69 => 36799
  | 81 => 130212
  | 141 => 36709
  | 207 => 69352
  | 423 => 69262
  | 621 => 101905
  | 1081 => 23127
  | 1269 => 101815
  | 1863 => 134458
  | 3243 => 55680
  | 3807 => 134368
  | 9729 => 88233
  | 29187 => 120786
  | 87561 => 153339
  | _ => 0

lemma keys18_complete {u : ℕ} (dv : u∣87561) : u ∈ keys18 := by
  change u∣3^4*23*47 at dv
  obtain ⟨a,b,ha,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul dv
  obtain ⟨z,w,hz,hw,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul ha
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hz
  rcases (Nat.dvd_prime (by decide : Nat.Prime 23)).mp hw with rfl|rfl <;>
    rcases (Nat.dvd_prime (by decide : Nat.Prime 47)).mp hb with rfl|rfl <;>
    interval_cases i <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
lemma spend18 : ∀ u∈keys18, ∀ d∈keys18, d≠1 → d∣u →
    fee18 d + weight18 (u/d) ≤ weight18 u := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
lemma fees18 : ∀ d ∈ keys18, d≠1 →
    (2*100000000 ≤ fee18 d * (65536*d)) ∧
    ∀ e∈List.range 16, 2*100000000 ≤ fee18 d*(2^e*d) ∨
      2^e*d-1 ≤ 2207 ∨ compositeWitness (2^e*d-1) := by decide

def keys20 : List ℕ := [1,3,9,27,31,47,81,93,141,243,279,423,837,1269,1457,2511,3807,4371,7533,11421,13113,39339,118017,354051]

def fee20 : ℕ → ℕ
  | 3 => 32553
  | 9 => 173612
  | 27 => 462963
  | 31 => 201613
  | 47 => 265958
  | 81 => 308642
  | 93 => 268818
  | 141 => 354610
  | 243 => 205762
  | 279 => 358423
  | 423 => 14776
  | 837 => 59738
  | 1269 => 19701
  | 1457 => 34318
  | 2511 => 39825
  | 3807 => 13134
  | 4371 => 22879
  | 7533 => 830
  | 11421 => 2189
  | 13113 => 477
  | 39339 => 636
  | 118017 => 424
  | 354051 => 18
  | _ => 0

def weight20 : ℕ → ℕ
  | 1 => 0
  | 3 => 32553
  | 9 => 173612
  | 27 => 462963
  | 31 => 201613
  | 47 => 265958
  | 81 => 495516
  | 93 => 268818
  | 141 => 354610
  | 243 => 636575
  | 279 => 375225
  | 423 => 439570
  | 837 => 664576
  | 1269 => 728921
  | 1457 => 467571
  | 2511 => 731781
  | 3807 => 817573
  | 4371 => 556223
  | 7533 => 838188
  | 11421 => 902533
  | 13113 => 641183
  | 39339 => 930534
  | 118017 => 1019186
  | 354051 => 1104146
  | _ => 0

lemma keys20_complete {u : ℕ} (dv : u∣354051) : u ∈ keys20 := by
  change u∣3^5*31*47 at dv
  obtain ⟨a,b,ha,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul dv
  obtain ⟨z,w,hz,hw,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul ha
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hz
  rcases (Nat.dvd_prime (by decide : Nat.Prime 31)).mp hw with rfl|rfl <;>
    rcases (Nat.dvd_prime (by decide : Nat.Prime 47)).mp hb with rfl|rfl <;>
    interval_cases i <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
lemma spend20 : ∀ u∈keys20, ∀ d∈keys20, d≠1 → d∣u →
    fee20 d + weight20 (u/d) ≤ weight20 u := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
lemma fees20 : ∀ d ∈ keys20, d≠1 →
    (2*100000000 ≤ fee20 d * (65536*d)) ∧
    ∀ e∈List.range 16, 2*100000000 ≤ fee20 d*(2^e*d) ∨
      2^e*d-1 ≤ 383 ∨ compositeWitness (2^e*d-1) := by decide


lemma inverse_loss (E : Finset ℕ) (hr : ∀ r∈E, 1<r) :
    1-(∏ r∈E, (((r:ℚ)-1)/(r+1))) ≤ ∑r∈E, (2:ℚ)/(r+1) := by
  classical
  induction E using Finset.induction_on with
  | empty => simp
  | @insert r S h ih =>
    have good (x : ℕ) (hx : x∈S) : (1:ℚ)<x := by exact_mod_cast hr x (Finset.mem_insert_of_mem hx)
    have ih' := ih (fun x hx => hr x (Finset.mem_insert_of_mem hx))
    let P := ∏x∈S, (((x:ℚ)-1)/(x+1))
    have upper : P≤1 := Finset.prod_le_one (fun x hx => by have _ := good x hx; positivity)
      (fun x hx => (div_le_one (by positivity)).mpr (by linarith))
    have f : ((r:ℚ)-1)/(r+1) = 1-2/(r+1) := by field_simp; ring
    rw [Finset.prod_insert h,Finset.sum_insert h,f]
    change 1-(1-2/((r:ℚ)+1))*P ≤ _
    change 1-P ≤ _ at ih'
    nlinarith [mul_nonneg (by positivity : (0:ℚ) ≤ 2/((r:ℚ)+1)) (sub_nonneg.mpr upper)]

lemma terminal_estimate (C cut : ℕ) (floor : 383≤cut) (target : ℚ) (positive : 0 < target)
    (fee weight : ℕ → ℕ)
    (step : ∀ u, u∣C → ∀ d, d∣u → d≠1 → fee d + weight (u/d) ≤ weight u)
    (localFee : ∀ d, d∣C → d≠1 →
      2*100000000 ≤ fee d*(65536*d) ∧
      ∀ e∈List.range 16, 2*100000000 ≤ fee d*(2^e*d) ∨
        2^e*d-1≤cut ∨ compositeWitness (2^e*d-1))
    (finalBudget : (1-(weight C:ℚ)/100000000-9/32768)*target ≥ 1)
    (E : Finset ℕ) (pr : ∀r∈E, r.Prime ∧ cut<r)
    (fund : ∃ j : ℕ, 3*(∏r∈E,(r+1)) ∣ 2^j*(3*C)) :
    (∏r∈E, (((r:ℚ)+1)/(r-1))) ≤ target := by
  classical
  let F := E.filter (fun r => oddSuccessor r≠1)
  let P := E \ F
  have sub : F ⊆ E := Finset.filter_subset ..
  obtain ⟨j,hj⟩ := fund
  have inv := odd_inventory E F sub hj
  have mix (r : ℕ) (hr : r∈F) : oddSuccessor r≠1 := (Finset.mem_filter.mp hr).2
  have sumcost := mixed_sum weight fee step F mix C (dvd_refl _) inv
  have cost (r : ℕ) (hr : r∈F) : (2:ℚ)/(r+1) ≤ (fee (oddSuccessor r):ℚ)/100000000 := by
    let d := oddSuccessor r
    let e := (r+1).factorization 2
    have dv : d∣C := (Finset.dvd_prod_of_mem oddSuccessor hr).trans inv
    obtain ⟨high,low⟩ := localFee d dv (mix r hr)
    have id : 2^e*d = r+1 := Nat.ordProj_mul_ordCompl_eq_self (r+1) 2
    have calcFee : 2*100000000 ≤ fee d*(r+1) := by
      by_cases he : e<16
      · rcases low e (List.mem_range.mpr he) with h|h|h
        · rwa [id] at h
        · have hcut := (pr r (sub hr)).2
          omega
        · rw [id,Nat.add_sub_cancel] at h
          exact (not_prime_of_witness h (pr r (sub hr)).1).elim
      · have b : 65536 ≤ 2^e := Nat.pow_le_pow_right (by decide : 0<2) (show 16≤e by omega)
        rw [←id]
        exact high.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ b))
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    exact_mod_cast calcFee
  have b : (∑r∈F,(2:ℚ)/(r+1)) ≤ (weight C:ℚ)/100000000 := calc
    _ ≤ ∑r∈F, (fee (oddSuccessor r):ℚ)/100000000 := Finset.sum_le_sum cost
    _ = (∑r∈F,(fee (oddSuccessor r):ℚ))/100000000 := by rw [Finset.sum_div]
    _ ≤ _ := by gcongr; exact_mod_cast sumcost
  have pure := pure_sum P (by
    intro r hr
    obtain ⟨hE,hF⟩ := Finset.mem_sdiff.mp hr
    refine ⟨(pr r hE).1,lt_of_le_of_lt floor (pr r hE).2,?_⟩
    by_contra h
    exact hF (Finset.mem_filter.mpr ⟨hE,h⟩))
  have split : (∑r∈P,(2:ℚ)/(r+1))+(∑r∈F,(2:ℚ)/(r+1)) = ∑r∈E,(2:ℚ)/(r+1) :=
    Finset.sum_sdiff sub
  let Z := ∏r∈E, (((r:ℚ)-1)/(r+1))
  let W := ∏r∈E, (((r:ℚ)+1)/(r-1))
  have live (r : ℕ) (hr : r∈E) : 1<r := by have := (pr r hr).2; omega
  have loss : 1-Z ≤ (weight C:ℚ)/100000000+9/32768 := by
    have l := inverse_loss E live
    dsimp [Z]; linarith
  have cancel : Z*W=1 := by
    dsimp [Z,W]; rw [←Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro r hr
    have h : (1:ℚ)<r := by exact_mod_cast live r hr
    field_simp [show (r:ℚ)-1 ≠ 0 by linarith]
  have wt : 0≤W := Finset.prod_nonneg fun r hr => by
    have h : (1:ℚ)<r := by exact_mod_cast live r hr
    positivity
  have lb : 1 ≤ target*Z := by
    have h := mul_le_mul_of_nonneg_right (show 1-(weight C:ℚ)/100000000-9/32768 ≤ Z by linarith) positive.le
    linarith
  have res := mul_le_mul_of_nonneg_right lb wt
  rwa [one_mul,mul_assoc,cancel,mul_one] at res


end TerminalCertificate

open TerminalCertificate Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro v c hc E pr fund
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with h|h <;> rcases Prod.mk.inj h with ⟨rfl,rfl⟩
  · refine terminal_estimate 87561 2207 (by decide) _ (by positivity) fee18 weight18 ?_ ?_ ?_ E ?_ ?_
    · intro u hu d hd ne
      exact spend18 u (keys18_complete hu) d (keys18_complete (hd.trans hu)) ne hd
    · intro d hd ne
      exact fees18 d (keys18_complete hd) ne
    · norm_num [weight18]
    · simpa using pr
    · simpa using fund
  · refine terminal_estimate 354051 383 (by decide) _ (by positivity) fee20 weight20 ?_ ?_ ?_ E ?_ ?_
    · intro u hu d hd ne
      exact spend20 u (keys20_complete hu) d (keys20_complete (hd.trans hu)) ne hd
    · intro d hd ne
      exact fees20 d (keys20_complete hd) ne
    · norm_num [weight20]
    · simpa using pr
    · simpa using fund
