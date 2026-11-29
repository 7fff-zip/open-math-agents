import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H2_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R2.H1.R1.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R2.H1.R1.H2.R1.H1
-- Credit: @sarrazola

/-!
When 127 is absent, five of the six candidate repeated odd prime bases
give an upper bound strictly below 2 for the unitary abundancy. For the
remaining base 17, the ordinary prime 67 is forced and the exponent of 17
is a multiple of 256.

H1 asks whether the fixed-base balance also forces 2311. Assuming it
does, its unique supplier is either 4621 or a prime at least 73951.
In the first case there are seven specified ordinary primes, every
other ordinary prime is at least 24937, and 4621 itself has a supplier
at least 314227. H2 and H3 ask for bounds in these two residual cases.

The proof uses the path decomposition of @adammcarter and the terminal
bounds of @aroth01. It refines the two-fibre calculation of #58034
by bounding the possible predecessors at nine chosen ordinary primes.
All finite inequalities use exact rational arithmetic.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H2_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts three_dvd_two_pow_add_one kernel_balance_one
  master_gen mersenne_bound zleaf_bound fiber_bound two_pow_of_no_odd_prime
  two_pow_mul_pow_of_odd_primes_eq one_add_le_B B_anti B_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)



open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H2_R1 (lower_kill kill_7_13_31 setup5 far_step table_close kk_le)

private def B (x : ℕ) : ℚ := ((x:ℚ)+1)/((x:ℚ)-1)
private def F (x : ℕ) : ℚ := 1+1/(x:ℚ)

-- A small geometric tail covers all larger powers of two, even composite candidates.
private def envelope (β : ℕ → ℚ) (good : ℕ → Bool) (t : ℕ) : ℕ → ℚ
  | 0 => (t : ℚ) / ((t : ℚ) - 2)
  | k+1 => (if good (2*t-1) then β (2*t-1) else 1) * envelope β good (2*t) k

private theorem envelope_nonneg (β : ℕ → ℚ) (good : ℕ → Bool)
    (one : ∀ x, 2 ≤ x → 1 ≤ β x) {t : ℕ} (ht : 3 ≤ t) (k : ℕ) :
    0 ≤ envelope β good t k := by
  induction k generalizing t with
  | zero =>
    have htq : (3 : ℚ) ≤ t := by exact_mod_cast ht
    exact div_nonneg (by linarith) (by linarith)
  | succ k ih =>
    simp only [envelope]
    apply mul_nonneg _ (ih (by omega))
    split
    · exact zero_le_one.trans (one _ (by omega))
    · norm_num

private theorem weighted_fiber (β : ℕ → ℚ) (good : ℕ → Bool)
    (one : ∀ x, 2 ≤ x → 1 ≤ β x) {t : ℕ} (ht : 3 ≤ t) (k : ℕ) (Q : Finset ℕ)
    (hq : ∀ x ∈ Q, ∃ i, 1 ≤ i ∧ x+1 = 2^i*t)
    (ha : ∀ x ∈ Q, good x = true) (bd : ∀ x ∈ Q, β x ≤ B x) :
    ∏ x ∈ Q, β x ≤ envelope β good t k := by
  classical
  induction k generalizing t Q with
  | zero =>
    apply le_trans _ (fiber_bound ht Q hq)
    refine Finset.prod_le_prod (fun x hx => ?_) bd
    obtain ⟨i,hi,he⟩ := hq x hx
    have : 1 ≤ (2:ℕ)^i := Nat.one_le_pow _ _ (by decide)
    exact zero_le_one.trans (one _ (by nlinarith))
  | succ k ih =>
    let x₀ := 2*t-1
    have hx₀ : x₀+1 = 2*t := by dsimp [x₀]; omega
    have tail : ∀ x ∈ Q.erase x₀, ∃ i, 1 ≤ i ∧ x+1 = 2^i*(2*t) := by
      intro x hx
      obtain ⟨hne,hxq⟩ := Finset.mem_erase.mp hx
      obtain ⟨i,hi,he⟩ := hq x hxq
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      have hj : 1 ≤ j := by
        by_contra hn
        have h0 : j=0 := by omega
        subst j
        simp at he
        omega
      exact ⟨j,hj,by simpa only [pow_succ,Nat.mul_assoc] using he⟩
    have hh := ih (by omega : 3 ≤ 2*t) (Q.erase x₀) tail
      (fun x hx => ha x (Finset.mem_of_mem_erase hx)) (fun x hx => bd x (Finset.mem_of_mem_erase hx))
    change (∏ x ∈ Q, β x) ≤ (if good x₀ then β x₀ else 1) * _
    by_cases hm : x₀ ∈ Q
    · rw [if_pos (ha x₀ hm), ← Finset.mul_prod_erase Q β hm]
      exact mul_le_mul_of_nonneg_left hh (zero_le_one.trans (one _ (by omega)))
    · rw [Finset.erase_eq_of_notMem hm] at hh
      have h1 : (1 : ℚ) ≤ (if good x₀ then β x₀ else 1) := by
        split <;> first | exact one _ (by omega) | exact le_rfl
      exact hh.trans (le_mul_of_one_le_left (envelope_nonneg β good one (by omega) _) h1)

private theorem weighted_leaves (β : ℕ → ℚ) (good : ℕ → Bool) (one : ∀ x, 2 ≤ x → 1 ≤ β x) {z : ℕ} (hz : z.Prime) (hz17 : 5 ≤ z) (L : Finset ℕ)
    (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x+1 → c=z)
    (bd : ∀ x ∈ L, β x ≤ B x) (ha : ∀ x ∈ L, z ∣ x+1 → good x = true) :
    ∏ x ∈ L.filter (fun x => z ∣ x+1), β x ≤
      (envelope β good z 9 * envelope β good (z^2) 9) * ((z:ℚ)^3 / ((z:ℚ)^3-3)) := by
  classical
  let T := L.filter (fun x => z ∣ x+1)
  let form (j x : ℕ) := ∃ k : ℕ, 1 ≤ k ∧ x+1 = 2^k*z^j
  have forms : ∀ x ∈ T, ∃ j, 1 ≤ j ∧ form j x := by
    intro x hx
    obtain ⟨hxL,hxz⟩ := Finset.mem_filter.mp hx
    obtain ⟨k,j,he⟩ := two_pow_mul_pow_of_odd_primes_eq (M:=x+1) (z:=z) (by omega) (hleaf x hxL)
    refine ⟨j,?_,k,?_,he⟩
    · by_contra hj
      have h0 : j=0 := by omega
      rw [h0,pow_zero,mul_one] at he
      rw [he] at hxz
      have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow hxz)
      omega
    · by_contra hk
      have h0 : k=0 := by omega
      rw [h0,pow_zero,one_mul] at he
      have ho := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have ho' : Odd (z^j) := Odd.pow (hz.odd_of_ne_two (by omega))
      rw [← he] at ho'
      obtain ⟨u,hu⟩ := ho
      obtain ⟨v,hv⟩ := ho'
      omega
  have ok : ∀ x ∈ T, good x = true := fun x hx =>
    ha x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
  let T₁ := T.filter (form 1)
  let R := T.filter (fun x => ¬ form 1 x)
  let T₂ := R.filter (form 2)
  let T₃ := R.filter (fun x => ¬ form 2 x)
  have h₁ := weighted_fiber β good one (by omega : 3 ≤ z) 9 T₁ (fun x hx => by
    have h : form 1 x := (Finset.mem_filter.mp hx).2
    simpa only [form, pow_one] using h)
    (fun x hx => ok x (Finset.mem_filter.mp hx).1)
    (fun x hx => bd x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)
  have h₂ := weighted_fiber β good one (by nlinarith : 3 ≤ z^2) 9 T₂
    (fun x hx => (Finset.mem_filter.mp hx).2)
    (fun x hx => ok x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)
    (fun x hx => bd x (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1)
  have h₃ := zleaf_bound (z:=z) (by omega) 3 (by decide) T₃ (fun x hx => by
    obtain ⟨hr,h2⟩ := Finset.mem_filter.mp hx
    obtain ⟨ht,h1⟩ := Finset.mem_filter.mp hr
    obtain ⟨j,hj,k,hk,he⟩ := forms x ht
    have hj1 : j ≠ 1 := fun e => h1 (e ▸ (show form j x from ⟨k,hk,he⟩))
    have hj2 : j ≠ 2 := fun e => h2 (e ▸ (show form j x from ⟨k,hk,he⟩))
    exact ⟨k,j,hk,by omega,he⟩)
  have sub : ∀ {x}, x ∈ T₃ → x ∈ L := fun hx =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1
  have nonneg : ∀ x ∈ L, 0 ≤ β x := fun x hx => zero_le_one.trans (one x (hLp x hx).1.two_le)
  have h₃' : (∏ x ∈ T₃, β x) ≤ ((z:ℚ)^3/((z:ℚ)^3-3)) :=
    (Finset.prod_le_prod (fun x hx => nonneg x (sub hx)) (fun x hx => bd x (sub hx))).trans h₃
  have eq : (∏ x ∈ T, β x) = ((∏ x ∈ T₁, β x)*(∏ x ∈ T₂, β x))*(∏ x ∈ T₃, β x) := by
    rw [mul_assoc, Finset.prod_filter_mul_prod_filter_not R (form 2),
      Finset.prod_filter_mul_prod_filter_not T (form 1)]
  change (∏ x ∈ T, β x) ≤ _
  rw [eq]
  apply mul_le_mul (mul_le_mul h₁ h₂ _ _) h₃'
  · exact Finset.prod_nonneg fun x hx => nonneg x (sub hx)
  · exact mul_nonneg (envelope_nonneg β good one (by omega) _) (envelope_nonneg β good one (by nlinarith) _)
  · exact Finset.prod_nonneg fun x hx => nonneg x (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1
  · exact envelope_nonneg β good one (by omega) _

private def bases : List ℕ := [11,13,17,19,37,79]
private def nodes : List ℕ := [3,5,7,13,31,127,61,73,103,151,157,313,631]
private def cut (z c : ℕ) : ℕ :=
  match z,c with
  | 13,7 => 181
  | 13,31 => 123
  | 13,61 => 487
  | 13,103 => 823
  | 19,151 => 603
  | 37,73 => 2335
  | 79,157 => 627
  | 79,313 => 1251
  | 79,631 => 2523
  | _,_ => 0

private def cap (z c : ℕ) : ℚ :=
  if c ∈ nodes then
    if c=3 then 8/5 else if c=5 then F 5 else if c=13 then F 13 else
    if c=127 then 1 else if c=7 ∧ z≠13 then 16/13 else
    if c=31 ∧ z≠13 then 1 else
    if c=31 ∧ z=13 then F c * max (F 61 * B 487) (B 123) else
    if c=157 ∧ z=79 then F c * max (F 313 * B 1251) (B 627) else
    if cut z c = 0 then B c else F c * B (cut z c)
  else B c

private def admissible (z p : ℕ) : Prop :=
  p.Prime ∧ p≠2 ∧ p≠z ∧ p≠127 ∧ (3∣p+1 → p=5) ∧ ¬5∣p+1 ∧ ¬49∣p+1 ∧
  (z≠13 → (7∣p+1 → p=13) ∧ (¬13∣p+1) ∧ p≠31 ∧ p≠37 ∧ p≠43)
private instance (z p : ℕ) : Decidable (admissible z p) := by unfold admissible; infer_instance

private def sieve (z x : ℕ) : Bool :=
  decide ((z=13 ∨ (x≠37 ∧ x≠43)) ∧ (z≠17 ∨ x≠67)) &&
  ([3,5,7,11,17,19,41,47,71,79,97] : List ℕ).all (fun d => decide (x=d ∨ x%d≠0))

private theorem admissible_sieve {z x} (a : admissible z x) (h17 : z=17 → x≠67) : sieve z x = true := by
  obtain ⟨prime,_,_,_,_,_,_,hn⟩ := a
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply decide_eq_true
    constructor
    · by_cases h : z=13
      · exact Or.inl h
      · exact Or.inr ⟨(hn h).2.2.2.1,(hn h).2.2.2.2⟩
    · by_cases h : z=17
      · exact Or.inr (h17 h)
      · exact Or.inl h
  · apply List.all_eq_true.mpr
    intro d hd
    apply decide_eq_true
    by_cases h : x=d
    · exact Or.inl h
    · refine Or.inr fun hzero => ?_
      rcases (Nat.dvd_prime prime).mp (Nat.dvd_of_mod_eq_zero hzero) with h1 | h2
      · subst d; simp at hd
      · exact h h2.symm

-- Every table below is a closed proposition checked on natural numbers and rational numbers.
private theorem cap_one {z : ℕ} (hz : z ∈ bases) (x : ℕ) (hx : 2 ≤ x) : 1 ≤ cap z x := by
  by_cases h : x ∈ nodes
  · have table : ∀ z ∈ bases, ∀ x ∈ nodes, 1 ≤ cap z x := by decide +kernel
    exact table z hz x h
  · simp only [cap,if_neg h,B]
    have hq : (2:ℚ) ≤ x := by exact_mod_cast hx
    rw [le_div_iff₀ (by linarith)]
    linarith

private theorem cap_bounds {z p} (hz : z ∈ bases) (a : admissible z p) : F p ≤ cap z p ∧ cap z p ≤ B p := by
  by_cases h : p ∈ nodes
  · have table : ∀ z ∈ bases, ∀ p ∈ nodes, admissible z p → F p ≤ cap z p ∧ cap z p ≤ B p := by decide +kernel
    exact table z hz p h a
  · simp only [cap,if_neg h]
    exact ⟨one_add_le_B a.1.two_le,le_rfl⟩

private theorem cap_step {z p c : ℕ} (hz : z ∈ bases) (ap : admissible z p) (ac : admissible z c)
    (hd : c∣p+1) (hne : cap z c ≠ B c) : F c * cap z p ≤ cap z c := by
  by_cases hc : c ∈ nodes
  · by_cases h3 : c=3
    · subst c
      have eq := ap.2.2.2.2.1 hd
      subst p
      norm_num [F,cap,nodes]
    by_cases h5 : c=5
    · subst c; exact (ap.2.2.2.2.2.1 hd).elim
    by_cases h7 : c=7 ∧ z≠13
    · obtain ⟨rfl,h⟩ := h7
      have eq := (ap.2.2.2.2.2.2.2 h).1 hd
      subst p
      norm_num [F,cap,nodes,h]
    by_cases h13 : c=13
    · subst c
      exact ((ap.2.2.2.2.2.2.2 (Ne.symm ac.2.2.1)).2.1 hd).elim
    let N := cut z c
    have positive : 0 < N := by
      by_contra! h
      have zero : cut z c=0 := by omega
      have table : ∀ z ∈ bases, ∀ c ∈ nodes, admissible z c → c≠3 → c≠5 → ¬(c=7 ∧ z≠13) →
          c≠13 → cut z c=0 → cap z c=B c := by decide +kernel
      exact hne (table z hz c hc ac h3 h5 h7 h13 zero)
    have bounds : ∀ z ∈ bases, ∀ c ∈ nodes, 0<cut z c →
        2 ≤ cut z c ∧ F c * B (cut z c) ≤ cap z c ∧
        (∀ k : Fin (cut z c / c + 1), admissible z (k.val*c-1) →
          F c * cap z (k.val*c-1) ≤ cap z c) := by decide +kernel
    obtain ⟨hN,hfar,hnear⟩ := bounds z hz c hc positive
    by_cases outside : N ≤ p
    · exact far_step hN outside (cap_bounds hz ap).2 hfar
    obtain ⟨j,hj⟩ := hd
    have hmul : j*c ≤ N := by rw [Nat.mul_comm,← hj]; omega
    have within : j ≤ N/c := (Nat.le_div_iff_mul_le ac.1.pos).mpr hmul
    have rep : j*c-1=p := by rw [Nat.mul_comm,← hj]; omega
    have near := hnear ⟨j,Nat.lt_succ_of_le within⟩
    simpa only [rep] using near (rep.symm ▸ ap)
  · exact (hne (by simp [cap,hc])).elim

private theorem ordinary_admissible {m e z : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime) (lo : 11 ≤ z)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hzP : z ∉ P) (h127 : 127 ∉ P) (hm4 : m%4=2) (h7 : 7 ∈ P)
    (h13 : z≠13 → 13 ∈ P) (no13 : z≠13 → ∀ p ∈ P, ¬13∣p+1) :
    ∀ p ∈ P, admissible z p := by
  classical
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_,_,unique,_,_,nosq,_,_⟩ := facts hP hK E
  obtain ⟨h3,h5,n5,only3⟩ := setup5 hP hz (by omega) E hm4
  have n7 : (7:ℕ) ∉ ({z} : Finset ℕ) := by simp; omega
  intro p hp
  refine ⟨(hP p hp).1,(hP p hp).2,(fun hh => hzP (hh ▸ hp)),(fun hh => h127 (hh ▸ hp)),
    only3 p hp,n5 p hp,nosq 7 (by decide) (by decide) n7 p hp,?_⟩
  intro h
  refine ⟨(fun d => unique 7 (by decide) (by decide) n7 p hp 13 (h13 h) d (by decide)),
    no13 h p hp, ?_, ?_, ?_⟩
  · rintro rfl; exact kill_7_13_31 hP hz E h3 h5 h7 (h13 h) hp
  · rintro rfl
    refine lower_kill hP hz E (S:={3,5,7,13,37}) ?_ (by decide +kernel)
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> first | assumption | exact h13 h
  · rintro rfl
    refine lower_kill hP hz E (S:={3,5,7,13,43}) ?_ (by decide +kernel)
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> first | assumption | exact h13 h

private theorem six_cases {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hz : z.Prime) (row : z∈bases) (lo : 11 ≤ z)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (ok : ∀ p ∈ P, admissible z p) (hm : 30 ≤ m) (he : 8 ≤ e) : z=17 ∧ 67∈P := by
  classical
  by_contra fail
  have ha : ∀ p ∈ P, sieve z p = true := fun p hp =>
    admissible_sieve (ok p hp) (fun eq eq' => fail ⟨eq,eq' ▸ hp⟩)
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨L,hLP,form,hmass⟩ := master_gen hP hK (pow_pos hz.pos e) E (cap z)
    (fun p hp => cap_bounds row (ok p hp))
    (fun p hp c hc hd _ ne => cap_step row (ok p hp) (ok c hc) hd ne)
  have leaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c≠2 → c∣x+1 → c=z := fun x hx c hc h2 hd =>
    Finset.mem_singleton.mp (form x hx c hc h2 hd)
  have pos : ∀ x ∈ L, 0 < cap z x := fun x hx =>
    zero_lt_one.trans_le (cap_one row x (hP x (hLP hx)).1.two_le)
  let C := (cap z 3 * cap z 7 * cap z 31 * cap z 127) * (2048/2047)
  have M : ∏ x ∈ L.filter (fun x => ¬z∣x+1), cap z x ≤ C := by
    apply mersenne_bound
    · exact fun x hx => (hP x (hLP (Finset.mem_filter.mp hx).1)).1
    · intro x hx
      obtain ⟨hxL,hn⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hn (leaf x hxL c hc h2 hd ▸ hd))
    · intro x hx
      have hxL := (Finset.mem_filter.mp hx).1
      exact ⟨pos x hxL,(cap_bounds row (ok x (hLP hxL))).2⟩
    · exact ⟨cap_one row _ (by decide),cap_one row _ (by decide),
        cap_one row _ (by decide),cap_one row _ (by decide)⟩
  have hC : 0 ≤ C := (Finset.prod_nonneg fun x hx => (pos x (Finset.mem_filter.mp hx).1).le).trans M
  let Z := ∏ x ∈ L.filter (fun x => z∣x+1), cap z x
  have hZ : 0 ≤ Z := Finset.prod_nonneg fun x hx => (pos x (Finset.mem_filter.mp hx).1).le
  have hmain : (2:ℚ) ≤ (1+1/(2:ℚ)^m) * (((1+z^e : ℕ):ℚ)/((z^e:ℕ):ℚ)) * (C * Z) := by
    apply hmass.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => z∣x+1) (cap z), mul_comm]
    exact mul_le_mul_of_nonneg_right M hZ
  have bound := weighted_leaves (cap z) (sieve z) (cap_one row) hz (by omega) L
    (fun x hx => hP x (hLP hx)) leaf (fun x hx => (cap_bounds row (ok x (hLP hx))).2)
    (fun x hx _ => ha x (hLP hx))
  apply table_close hm hmain (by positivity) (kk_le (a:=z) (by omega) (le_refl z) he) hC hZ bound
  have table : ∀ z ∈ bases,
      (1+1/(2:ℚ)^30) * (((1+z^8 : ℕ):ℚ)/((z^8:ℕ):ℚ)) *
      ((cap z 3 * cap z 7 * cap z 31 * cap z 127 * (2048/2047)) *
        (envelope (cap z) (sieve z) z 9 * envelope (cap z) (sieve z) (z^2) 9 *
          ((z:ℚ)^3/((z:ℚ)^3-3)))) < 2 := by decide +kernel
  exact table z row

private theorem excluded_square {q : ℕ} (hq : q.Prime) (hr : q%4=3) (b : ℕ) : ¬ q ∣ b^2+1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  intro h
  have h0 := (ZMod.natCast_eq_zero_iff (b^2+1) q).mpr h
  push_cast at h0
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one (eq_neg_of_add_eq_zero_left h0) hr

theorem source_unique {m e q : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p≠2)
    (hprime : q.Prime) (hr : q%4=3) (hq : q∈P) (hq17 : q≠17) (hm : m%2=0) (he : e%2=0)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p) :
    ∃! p, p∈P ∧ q∣p+1 := by
  classical
  have hK : ∀ c : ℕ, c.Prime → c∣17^e → c ∈ ({17} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc (by decide : Nat.Prime 17)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts hP hK E
  have no (b a : ℕ) (ha : a%2=0) : ¬q∣b^a+1 := by
    obtain ⟨r,hh⟩ : ∃ r, a=r*2 := ⟨a/2,by omega⟩
    rw [hh,pow_mul]
    exact excluded_square hprime hr _
  have right : q ∣ 2^(m+1)*17^e*∏ p ∈ P, p := (Finset.dvd_prod_of_mem (fun p : ℕ => p) hq).mul_left _
  rw [← E] at right
  rcases hprime.dvd_mul.mp right with h | h
  · rcases hprime.dvd_mul.mp h with seed | seed
    · exact (no 2 m hm seed).elim
    · exact (no 17 e he (by simpa only [Nat.add_comm] using seed)).elim
  · obtain ⟨p,hp,hs⟩ := (Prime.dvd_finsetProd_iff hprime.prime _).mp h
    exact ⟨p,⟨hp,hs⟩,fun r h => unique q hprime (hP q hq).2 (by simpa using hq17) r h.1 p hp h.2 hs⟩

private theorem doub8 (x : ℕ) (a : x%8=0) (b : x%16≠8) : x%16=0 := by omega
private theorem doub16 (x : ℕ) (a : x%16=0) (b : x%32≠16) : x%32=0 := by omega
private theorem doub32 (x : ℕ) (a : x%32=0) (b : x%64≠32) : x%64=0 := by omega
private theorem doub64 (x : ℕ) (a : x%64=0) (b : x%128≠64) : x%128=0 := by omega
private theorem doub128 (x : ℕ) (a : x%128=0) (b : x%256≠128) : x%256=0 := by omega

set_option maxRecDepth 20000 in
private theorem large_exponent {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p≠2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (ok : ∀ p ∈ P, admissible 17 p) (he : e%8=0) : 256 ∣ e := by
  have hK : ∀ c : ℕ, c.Prime → c∣17^e → c ∈ ({17} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc (by decide : Nat.Prime 17)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_,_,_,_,_,_,seed,_⟩ := facts hP hK E
  have bad (b q : ℕ) (hb : 0<b) (hq : q.Prime) (hd : q∣17^b+1)
      (ban : ¬ admissible 17 q) (h2 : q≠2) (h17 : q≠17) : e%(2*b)≠b := by
    intro hw
    let k := e/(2*b)
    have hk := Nat.mod_add_div e (2*b)
    have ex : e=b*(2*k+1) := by
      calc
        e = b + 2*b*(e/(2*b)) := by simpa only [hw] using hk.symm
        _ = b*(2*k+1) := by dsimp [k]; ring
    have odd : Odd (2*k+1) := ⟨k,by omega⟩
    have mult := odd.nat_add_dvd_pow_add_pow (17^b) 1
    have H : q∣1+17^e := by
      rw [Nat.add_comm,ex,pow_mul]
      exact hd.trans (by simpa only [one_pow] using mult)
    exact ban (ok q (seed q hq h2 (by simpa using h17) H))
  have h8 := bad 8 18913 (by decide) (by norm_num) (by norm_num)
    (fun a => a.2.2.2.2.2.2.1 (by decide)) (by decide) (by decide)
  have h16 := bad 16 257 (by decide) (by norm_num) (by norm_num)
    (fun a => (by decide : (257:ℕ)≠5) (a.2.2.2.2.1 (by decide))) (by decide) (by decide)
  have h32 := bad 32 1409 (by decide) (by norm_num) (by norm_num)
    (fun a => (by decide : (1409:ℕ)≠5) (a.2.2.2.2.1 (by decide))) (by decide) (by decide)
  have h64 := bad 64 769 (by decide) (by norm_num) (by norm_num)
    (fun a => a.2.2.2.2.2.1 (by decide)) (by decide) (by decide)
  have h128 := bad 128 3329 (by decide) (by norm_num) (by norm_num)
    (fun a => (by decide : (3329:ℕ)≠5) (a.2.2.2.2.1 (by decide))) (by decide) (by decide)
  exact Nat.dvd_of_mod_eq_zero (doub128 e (doub64 e (doub32 e (doub16 e (doub8 e he h8) h16) h32) h64) h128)

theorem first_gap {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p≠2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (h3 : 3∈P) (h5 : 5∈P) (h7 : 7∈P) (h13 : 13∈P) (h67 : 67∈P) (p : ℕ) (hp : p∈P)
    (hg : p∉([3,5,7,13,67] : List ℕ)) : 1451 ≤ p := by
  by_contra! h
  have hq : (p:ℚ) ≤ 1450 := by exact_mod_cast (show p ≤ 1450 by omega)
  have pos : (0:ℚ)<p := by exact_mod_cast (hP p hp).1.pos
  simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at hg
  apply lower_kill hP (by decide : Nat.Prime 17) E (S:=insert p {3,5,7,13,67})
  · intro q hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  rw [Finset.prod_insert (by simpa using hg)]
  norm_num [Finset.prod_insert]
  field_simp
  linarith

private theorem second_gap {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p≠2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (h3 : 3∈P) (h5 : 5∈P) (h7 : 7∈P) (h13 : 13∈P) (h67 : 67∈P) (h23 : 2311∈P)
    (p : ℕ) (hp : p∈P) (hg : p∉([3,5,7,13,67,2311] : List ℕ)) : 3899 ≤ p := by
  by_contra! h
  have hq : (p:ℚ) ≤ 3898 := by exact_mod_cast (show p ≤ 3898 by omega)
  have pos : (0:ℚ)<p := by exact_mod_cast (hP p hp).1.pos
  simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at hg
  apply lower_kill hP (by decide : Nat.Prime 17) E (S:=insert p {3,5,7,13,67,2311})
  · intro q hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  rw [Finset.prod_insert (by simpa using hg)]
  norm_num [Finset.prod_insert]
  field_simp
  linarith

private theorem third_gap {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p≠2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (h3 : 3∈P) (h5 : 5∈P) (h7 : 7∈P) (h13 : 13∈P) (h67 : 67∈P) (h23 : 2311∈P)
    (h46 : 4621∈P) (p : ℕ) (hp : p∈P) (hg : p∉([3,5,7,13,67,2311,4621] : List ℕ)) : 24937 ≤ p := by
  by_contra! h
  have hq : (p:ℚ) ≤ 24936 := by exact_mod_cast (show p ≤ 24936 by omega)
  have pos : (0:ℚ)<p := by exact_mod_cast (hP p hp).1.pos
  simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at hg
  apply lower_kill hP (by decide : Nat.Prime 17) E (S:=insert p {3,5,7,13,67,2311,4621})
  · intro q hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  rw [Finset.prod_insert (by simpa using hg)]
  norm_num [Finset.prod_insert]
  field_simp
  linarith

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem high_supplier {p : ℕ} (hp : admissible 17 p) (hd : 2311∣p+1) (absent : p≠4621) :
    73951 ≤ p := by
  by_contra! small
  have minp := Nat.le_of_dvd (by omega : 0<p+1) hd
  have n3 : ¬3∣p := fun d => by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp.1).mp d; omega
  have n7 : ¬7∣p := fun d => by have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hp.1).mp d; omega
  have s3 : ¬3∣p+1 := fun h => by have := hp.2.2.2.2.1 h; omega
  have s7 : ¬7∣p+1 := fun h => by have := (hp.2.2.2.2.2.2.2 (by decide)).1 h; omega
  obtain ⟨k,eq⟩ := hd
  have hk : k<33 := by omega
  have tab : ∀ j : Fin 33, j.val*2311-1<73951 → (j.val*2311-1)%2=1 →
      (¬3∣j.val*2311-1) → (¬7∣j.val*2311-1) → (¬3∣j.val*2311) → (¬5∣j.val*2311) →
      (¬7∣j.val*2311) → (¬13∣j.val*2311) → j.val*2311-1=4621 := by
    intro j lt odd n3' n7' s3' s5' s7' s13'
    fin_cases j <;> first
      | rfl
      | exact absurd lt (by decide)
      | exact absurd odd (by decide)
      | exact (n3' (by decide)).elim
      | exact (n7' (by decide)).elim
      | exact (s3' (by decide)).elim
      | exact (s5' (by decide)).elim
      | exact (s7' (by decide)).elim
      | exact (s13' (by decide)).elim
  have val : k*2311=p+1 := by omega
  have T := tab ⟨k,hk⟩
  simp only [val,Nat.add_sub_cancel] at T
  exact absent (T small (Nat.odd_iff.mp (hp.1.odd_of_ne_two hp.2.1)) n3 n7 s3 hp.2.2.2.2.2.1 s7 (hp.2.2.2.2.2.2.2 (by decide)).2.1)

private theorem source4621 {m e u : ℕ} {P : Finset ℕ} (hP : ∀ p∈P, p.Prime ∧ p≠2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hm : m=6*u) (hu : ∀ r : ℕ, r.Prime → r∣u → 283≤r ∧ (r%8=1 ∨ r%8=3))
    (he : 256∣e) (on : 4621∈P) : ∃! p, p∈P ∧ 4621∣p+1 := by
  classical
  have prime : Nat.Prime 4621 := by norm_num
  have binary : ¬4621∣2^m+1 := by
    intro hd
    have h0 := (ZMod.natCast_eq_zero_iff (2^m+1) 4621).mpr hd
    push_cast at h0
    have neg : (2:ZMod 4621)^m = -1 := eq_neg_of_add_eq_zero_left h0
    have eq : (1153:ZMod 4621)^m = 1 := by
      rw [←show (2:ZMod 4621)^924=1153 by reduce_mod_char,←pow_mul,Nat.mul_comm,pow_mul,neg]
      norm_num
    have exponent : m=5*(m/5)+m%5 := by omega
    rw [exponent,pow_add,pow_mul,show (1153:ZMod 4621)^5=1 by reduce_mod_char,one_pow,one_mul] at eq
    have test : ∀ i : Fin 5, (1153:ZMod 4621)^i.val=1 → i.val=0 := by decide
    have hm5 : m%5=0 := test ⟨m%5,by omega⟩ eq
    have d5 : 5∣6*u := hm ▸ Nat.dvd_of_mod_eq_zero hm5
    have many := (hu 5 (by decide) (((by decide : Nat.Prime 5).dvd_mul.mp d5).resolve_left (by decide))).1
    omega
  have seed : ¬4621∣1+17^e := by
    intro hd
    have h0 := (ZMod.natCast_eq_zero_iff (17^e+1) 4621).mpr (by simpa only [Nat.add_comm] using hd)
    push_cast at h0
    have neg : (17:ZMod 4621)^e = -1 := eq_neg_of_add_eq_zero_left h0
    obtain ⟨v,hv⟩ := he
    have h : ((17:ZMod 4621)^e)^1155=1 := by
      rw [←pow_mul,hv,show 256*v*1155=4620*(64*v) by ring,pow_mul,
        show (17:ZMod 4621)^4620=1 by reduce_mod_char,one_pow]
    rw [neg] at h
    exact (by decide +kernel : (-1:ZMod 4621)^1155 ≠ 1) h
  have hK : ∀ c : ℕ, c.Prime → c∣17^e → c ∈ ({17} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc (by decide : Nat.Prime 17)).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_,_,uniq,_,_,_,_,_⟩ := facts hP hK E
  have right : 4621 ∣ 2^(m+1)*17^e*∏ p∈P,p := (Finset.dvd_prod_of_mem (fun p : ℕ => p) on).mul_left _
  rw [←E] at right
  have prod := (prime.dvd_mul.mp right).resolve_left (fun h => (prime.dvd_mul.mp h).elim binary seed)
  obtain ⟨p,hp,hs⟩ := (Prime.dvd_finsetProd_iff prime.prime _).mp prod
  exact ⟨p,⟨hp,hs⟩,fun r h => uniq 4621 prime (by decide) (by decide) r h.1 p hp h.2 hs⟩

private theorem large4621 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p∈P, p.Prime ∧ p≠2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (ok : ∀p∈P, admissible 17 p) (h3 : 3∈P) (h5 : 5∈P) (h7 : 7∈P) (h13 : 13∈P)
    (h67 : 67∈P) (h23 : 2311∈P) (h46 : 4621∈P) {p : ℕ} (hp : p∈P) (hd : 4621∣p+1) :
    314227≤p := by
  have hK : ∀ c : ℕ, c.Prime → c∣17^e → c ∈ ({17} : Finset ℕ) := fun c hc hx =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc (by decide : Nat.Prime 17)).mp (hc.dvd_of_dvd_pow hx))
  obtain ⟨shift,_,_,_,_,_,_,_⟩ := facts hP hK E
  have ng : p∉([3,5,7,13,67,2311,4621] : List ℕ) := by
    intro inj
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at inj
    rcases inj with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at hd
  have lower := third_gap hP E h3 h5 h7 h13 h67 h23 h46 p hp ng
  let D : List ℕ := [3,5,7,11,13,19,23,29,31,37,41,43,47,53,59,61]
  have cut : ∀d∈D, ¬d∣p+1 := by
    intro d hx dv
    have tab : ∀d∈D, d.Prime ∧ d≠2 ∧ d≠17 ∧ d≤61 := by decide
    obtain ⟨prime,h2,h17,small⟩ := tab d hx
    have dp := shift d prime h2 (by simpa using h17) p hp dv
    by_cases base : d∈([3,5,7,13,67] : List ℕ)
    · have a := ok p hp
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at base
      rcases base with rfl|rfl|rfl|rfl|rfl
      · have := a.2.2.2.2.1 dv; omega
      · exact a.2.2.2.2.2.1 dv
      · have := (a.2.2.2.2.2.2.2 (by decide)).1 dv; omega
      · exact (a.2.2.2.2.2.2.2 (by decide)).2.1 dv
      · omega
    · have := first_gap hP E h3 h5 h7 h13 h67 d dp base; omega
  have sieve' : ∀ d∈([3,7,29]:List ℕ), ¬d∣p := by
    intro d hx dv
    rcases (Nat.dvd_prime (hP p hp).1).mp dv with h|h
    · subst d; simp at hx
    · subst d; simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx; omega
  by_contra! small
  obtain ⟨k,eq⟩ := hd
  have hk : k<68 := by omega
  have tab : ∀ i : Fin 68, (24937 ≤ i.val * 4621 - 1) →
      (i.val * 4621 - 1) % 2 = 1 → (∀d∈D, ¬d∣i.val*4621) →
      (∀d∈([3,7,29]:List ℕ), ¬d∣i.val*4621-1) → False := by decide +kernel
  have h := tab ⟨k,hk⟩
  have val : k*4621=p+1 := by omega
  simp only [val,Nat.add_sub_cancel] at h
  exact h lower (Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)) cut sieve'

/-- Fixed-base mass gap. After 67 the first ordinary prime outside the core is at least 1451.
Does the shift and abundancy balance then force the terminal prime 2311? -/
def H1 : Prop :=
  ∀ m e : ℕ, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p≠2 ∧ p≠17) →
    (30 ≤ m) → (m % 4 = 2) → (256 ≤ e) → (256 ∣ e) →
    ((2 ^ m + 1) * (1 + 17 ^ e) * (∏ p ∈ P, (p + 1)) = 2 ^ (m + 1) * 17 ^ e * (∏ p ∈ P, p)) →
    (∀ c ∈ ([3,5,7,13,67] : List ℕ), c ∈ P) → 127∉P →
    (∀ p ∈ P, ¬13∣p+1) → (∀ p ∈ P, p∉([3,5,7,13,67] : List ℕ) → 1451≤p) → 2311∈P

/-- If 4621 supplies 2311, the next ordinary prime is at least 24937. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17) →
    256 ∣ n.factorization 17 → padicValNat 2 n % 4 = 2 →
    (∀ c ∈ ([3,5,7,13,67,2311,4621] : List ℕ), c∣n) → (¬127∣n) →
    (∀ p : ℕ, p.Prime → p≠2 → p≠17 → p∣n → ¬13∣p+1) →
    (∀ p : ℕ, p.Prime → p≠2 → p≠17 → p∣n → p∉([3,5,7,13,67,2311,4621] : List ℕ) → 24937≤p) →
    (∀ q ∈ ([67,2311] : List ℕ), ∃! p : ℕ, p.Prime ∧ p≠2 ∧ p≠17 ∧ p∣n ∧ q∣p+1) →
    (∃! p : ℕ, p.Prime ∧ p≠2 ∧ p≠17 ∧ p∣n ∧ 4621∣p+1 ∧ 314227≤p) →
    ∀ u : ℕ, 1<u → padicValNat 2 n=6*u →
      (∀ r : ℕ, r.Prime → r∣u → 283≤r ∧ (r%8=1 ∨ r%8=3)) → padicValNat 2 n≤A

/-- Otherwise the unique supplier of 2311 is at least 73951. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17) →
    256 ∣ n.factorization 17 → padicValNat 2 n % 4 = 2 →
    (∀ c ∈ ([3,5,7,13,67,2311] : List ℕ), c∣n) → (¬127∣n) → (¬4621∣n) →
    (∀ p : ℕ, p.Prime → p≠2 → p≠17 → p∣n → ¬13∣p+1) →
    (∀ p : ℕ, p.Prime → p≠2 → p≠17 → p∣n → p∉([3,5,7,13,67,2311] : List ℕ) → 3899≤p) →
    (∀ q ∈ ([67,2311] : List ℕ), ∃! p : ℕ, p.Prime ∧ p≠2 ∧ p≠17 ∧ p∣n ∧ q∣p+1) →
    (∀ p : ℕ, p.Prime → p≠2 → p≠17 → p∣n → 2311∣p+1 → 73951≤p) →
    ∀ u : ℕ, 1<u → padicValNat 2 n=6*u →
      (∀ r : ℕ, r.Prime → r∣u → 283≤r ∧ (r%8=1 ∨ r%8=3)) → padicValNat 2 n≤A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H2_R1.H1 := by
  classical
  rintro analytic ⟨A,bA⟩ ⟨B,bB⟩
  refine ⟨max 30 (max A B),?_⟩
  intro n h z hz hrow h127 _sources uniq he hm _h20 _h28 d3 d5 d7 d13 u hu hm6 hpr hsup
  by_cases tiny : padicValNat 2 n≤30
  · exact tiny.trans (le_max_left _ _)
  have lo : 11≤z := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hrow
    omega
  obtain ⟨hzn,hs⟩ := simple_of_unique_repeated h.2.ne' uniq
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({z} : Finset ℕ))
  have mem (p : ℕ) (hp : p.Prime) (h2 : p≠2) (hz' : p≠z) (hd : p∣n) : p∈P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2,Nat.mem_primeFactors.mpr ⟨hp,hd,h.2.ne'⟩⟩,by simpa using hz'⟩
  have den {p} (hp : p∈P) := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  have exc {p} (hp : p∈P) : p≠z := by simpa using (Finset.mem_filter.mp hp).2
  have hzP : z∉P := fun H => exc H rfl
  obtain ⟨hP,E⟩ := kernel_balance_one h (Nat.mem_primeFactors.mpr ⟨hz,hzn,h.2.ne'⟩) (by omega) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have h3 := mem 3 (by decide) (by decide) (by omega) d3
  have h5 := mem 5 (by decide) (by decide) (by omega) d5
  have h7 := mem 7 (by decide) (by decide) (by omega) d7
  have h13 (h : z≠13) := mem 13 (by decide) (by decide) h.symm d13
  have no13 (hz' : z≠13) (p) (hp : p∈P) := hsup hz' p (hP p hp).1 (hP p hp).2 (exc hp) (den hp)
  have abs127 : 127∉P := fun hp => h127 (den hp)
  have legal := ordinary_admissible hP hz lo E hzP abs127 hm h7 h13 no13
  have he2 := (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((uniq z).mpr rfl).2.2
  obtain ⟨rfl,h67⟩ := six_cases hP hz hrow lo E legal (by omega) (by omega)
  have ex := large_exponent hP E legal he
  have core : ∀ c ∈ ([3,5,7,13,67] : List ℕ), c∈P := by
    intro c hc
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl <;> first | assumption | exact h13 (by decide)
  have h23 := analytic _ _ P (fun p hp => ⟨(hP p hp).1,(hP p hp).2,exc hp⟩)
    (by omega) hm (Nat.le_of_dvd (by omega) ex) ex E core abs127 (no13 (by decide))
    (first_gap hP E h3 h5 h7 (h13 (by decide)) h67)
  have uniq' : ∀ q ∈ ([67,2311] : List ℕ), ∃! p : ℕ, p.Prime ∧ p≠2 ∧ p≠17 ∧ p∣n ∧ q∣p+1 := by
    intro q hq
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
    have qr : q.Prime ∧ q%4=3 ∧ q∈P ∧ q≠17 := by
      rcases hq with rfl|rfl <;> exact ⟨by norm_num,by decide,by assumption,by decide⟩
    obtain ⟨p,⟨hp,hd⟩,only⟩ := source_unique hP qr.1 qr.2.1 qr.2.2.1 qr.2.2.2 (by omega) (by omega) E
    refine ⟨p,⟨(hP p hp).1,(hP p hp).2,exc hp,den hp,hd⟩,?_⟩
    rintro v ⟨hv,h2,hz',hdn,hdv⟩
    exact only v ⟨mem v hv h2 hz' hdn,hdv⟩

  by_cases on : 4621∣n
  · have h46 := mem 4621 (by norm_num) (by decide) (by decide) on
    apply le_trans _ ((le_max_left A B).trans (le_max_right 30 _))
    apply bA n h uniq ex hm _ h127 (hsup (by decide)) _ uniq' _ u hu hm6 hpr
    · intro c hc
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | assumption | exact den h67 | exact den h23
    · intro p hp h2 hz' hd ng
      exact third_gap hP E h3 h5 h7 (h13 (by decide)) h67 h23 h46 p (mem p hp h2 hz' hd) ng
    · obtain ⟨p,⟨hp,hd⟩,only⟩ := source4621 hP E hm6 hpr ex h46
      refine ⟨p,⟨(hP p hp).1,(hP p hp).2,exc hp,den hp,hd,large4621 hP E legal h3 h5 h7 (h13 (by decide)) h67 h23 h46 hp hd⟩,?_⟩
      rintro v ⟨hv,h2,hz',hdn,hdv,_⟩
      exact only v ⟨mem v hv h2 hz' hdn,hdv⟩
  · apply le_trans _ ((le_max_right A B).trans (le_max_right 30 _))
    apply bB n h uniq ex hm _ h127 on (hsup (by decide)) _ uniq' _ u hu hm6 hpr
    · intro c hc
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> first | assumption | exact den h67 | exact den h23
    · intro p hp h2 hz' hd ng
      exact second_gap hP E h3 h5 h7 (h13 (by decide)) h67 h23 p (mem p hp h2 hz' hd) ng
    · intro p hp h2 hz' hd shift
      exact high_supplier (legal p (mem p hp h2 hz' hd)) shift (fun eq => on (eq ▸ hd))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H2_R1_H1_R1
