import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3
import Mathlib

open Finset
open scoped Classical

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H1_R2

-- Keep only odd widths after charging the even widths against the
-- exponent of three. An internal successor is any q in P dividing p+1.

def H1 : Prop := ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 →
    262 ≤ padicValNat 2 n →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144,
        524288} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (padicValNat 2 n % 2 = 1 →
      ((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4) →
    let U := (n.primeFactors.erase 3).filter (fun p => 4 ∣ p+1 ∧ p+1 ≠ 2^((p+1).factorization 2))
    let P := U.filter (fun p => ¬Even ((p+1).factorization 2))
    (P.filter (fun p => ¬ ∃ q ∈ P, q ∣ p+1)).card ≤ C

def H2 : Prop := ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 5 →
    262 ≤ padicValNat 2 n →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144,
        524288} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    (padicValNat 2 n % 2 = 1 →
      ((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4) →
    let U := (n.primeFactors.erase 3).filter (fun p => 4 ∣ p+1 ∧ p+1 ≠ 2^((p+1).factorization 2))
    let P := U.filter (fun p => ¬Even ((p+1).factorization 2))
    (P.filter (fun p => (∃ q ∈ P, q ∣ p+1) ∧ ¬ ∃ q ∈ P, q ∣ p+1 ∧ p % 7 < q % 7)).card ≤ C

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem support_ownership_general {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    :
    let S := (n.primeFactors.erase 2).erase 3
    (∀ q, q.Prime → q ≠ 2 → q ≠ 3 → ∀ p ∈ S, q ∣ p+1 → q ∈ S) ∧
    (∀ q, q.Prime → q ≠ 2 → q ≠ 3 → ∀ p ∈ S, ∀ r ∈ S, q ∣ p+1 → q ∣ r+1 → p = r) ∧
    (S.filter (fun p => 3 ∣ p+1)).card ≤ n.factorization 3 := by
  classical
  let S := (n.primeFactors.erase 2).erase 3
  change _ ∧ _ ∧ (S.filter (fun p => 3 ∣ p+1)).card ≤ n.factorization 3
  have nz := perfect.2.ne'
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r=1 := by
    intro r hr r2 r3
    have prime:=Nat.prime_of_mem_primeFactors hr
    have pos:=prime.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors hr)
    have no : ¬2 ≤ n.factorization r := fun h => r3 ((rep r).mp
      ⟨prime,r2,(prime.pow_dvd_iff_le_factorization nz).mpr h⟩)
    omega
  have mem3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three,(show (3:ℕ) ∣ 3^2 by decide).trans ((rep 3).mpr rfl).2.2,nz⟩
  obtain ⟨pr,eq⟩:=kernel_balance_one perfect mem3 (by decide) simple
  have sets : (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = S := by
    ext p
    simp only [S,mem_filter,mem_erase,mem_singleton]
    tauto
  rw [sets] at pr eq
  have no3 : 3 ∉ S := by simp [S]
  obtain ⟨cl,_,uniq,_,_,_,_,_⟩:=facts (N:=({3}:Finset ℕ)) pr
    (fun t pt dv => by
      have he := (Nat.prime_dvd_prime_iff_eq pt Nat.prime_three).mp (pt.dvd_of_dvd_pow dv)
      simpa using he) eq
  refine ⟨fun q hq h2 h3 => cl q hq h2 (by simpa using h3),
    fun q hq h2 h3 => uniq q hq h2 (by simpa using h3), ?_⟩
  let T := S.filter (fun p => 3 ∣ p+1)
  change T.card ≤ n.factorization 3
  by_contra! large
  have div := prod_dvd_prod_of_dvd (s:=T) (fun _ => 3) (fun q => q+1)
    (fun q hq => (mem_filter.mp hq).2)
  rw [prod_const] at div
  have allprod := div.trans (Finset.prod_dvd_prod_of_subset _ _ (fun q => q+1)
    (show T ⊆ S from filter_subset _ _))
  have div6 : 3^(n.factorization 3+1) ∣ (2^n.factorization 2+1)*(1+3^(n.factorization 3))*∏ q ∈ S, (q+1) :=
    (pow_dvd_pow 3 (by omega : n.factorization 3+1 ≤ T.card)).trans (dvd_mul_of_dvd_right allprod _)
  rw [eq] at div6
  have align : 2^(n.factorization 2+1)*3^(n.factorization 3)*∏ q ∈ S,q = 3^(n.factorization 3)*(2^(n.factorization 2+1)*∏ q ∈ S,q) := by ring
  rw [align,pow_succ] at div6
  exact three_not_dvd_rhs pr no3
    (Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < (3:ℕ)^(n.factorization 3)) div6)

theorem charge_odd_prime {p : ℕ} (hp : p.Prime) (hn3 : p≠3)
    (hw : Even ((p+1).factorization 2)) (nr : ¬3∣p+1) :
    ∃ q : ℕ, q.Prime ∧ q≠2 ∧ q%3=2 ∧ q∣p+1 := by
  obtain ⟨k,hk⟩ := hw
  let m := (p+1)/2^((p+1).factorization 2)
  have he := Nat.ordProj_mul_ordCompl_eq_self (p+1) 2
  change 2^((p+1).factorization 2)*m=p+1 at he
  have hg : 2^((p+1).factorization 2)%3=1 := by
    rw [hk, ← two_mul, pow_mul]
    have pow4 (j : ℕ) : (4^j)%3=1 := by
      induction j with
      | zero => decide
      | succ j ih =>
        rw [pow_succ,Nat.mul_mod,ih]
    exact pow4 k
  have hnot : ¬3∣p := fun h=>hn3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm)
  have hm : m%3=2 := by
    have eqn := congrArg (fun x : ℕ => x%3) he
    change (2^((p+1).factorization 2)*m)%3=(p+1)%3 at eqn
    rw [Nat.mul_mod,hg,one_mul,Nat.mod_mod] at eqn
    omega
  obtain ⟨q,hq,hd,hr⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_prime_mod3 m hm
  refine ⟨q,hq,?_,hr,hd.trans (Nat.ordCompl_dvd (p+1) 2)⟩
  intro eq
  subst q
  exact (Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero p)) hd

/-- Each even-width shift is either itself charged to 3 or supplies a prime
whose shift is charged to 3. Distinct suppliers never share that prime. -/
theorem even_width_count {S : Finset ℕ}
    (pr : ∀ p ∈ S, p.Prime ∧ p≠3)
    (closed : ∀ q : ℕ, q.Prime → q≠2 → q≠3 → ∀ p ∈ S, q ∣ p+1 → q∈S)
    (owner : ∀ q ∈ S, ∀ p ∈ S, ∀ r ∈ S, q ∣ p+1 → q ∣ r+1 → p=r) :
    (S.filter (fun p=>Even ((p+1).factorization 2))).card ≤
        2*(S.filter (fun p=>3∣p+1)).card := by
  classical
  let T := S.filter (fun p=>3∣p+1)
  let F (q : ℕ) := S.filter (fun p=>q∣p+1)
  have fibers (q : ℕ) (hq : q∈T) : (F q).card≤1 := by
    apply Finset.card_le_one.mpr
    intro p hp r hr
    exact owner q (mem_filter.mp hq).1 p (mem_filter.mp hp).1 r (mem_filter.mp hr).1
      (mem_filter.mp hp).2 (mem_filter.mp hr).2
  have sub : S.filter (fun p=>Even ((p+1).factorization 2)) ⊆ T ∪ T.biUnion F := by
    intro p hp
    obtain ⟨pm,ev⟩:=mem_filter.mp hp
    by_cases h : 3∣p+1
    · exact mem_union_left _ (mem_filter.mpr ⟨pm,h⟩)
    obtain ⟨q,hq,q2,qr,dv⟩:=charge_odd_prime (pr p pm).1 (pr p pm).2 ev h
    have q3 : q≠3 := by omega
    have qt : q∈T := mem_filter.mpr ⟨closed q hq q2 q3 p pm dv, by omega⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨q,qt,mem_filter.mpr ⟨pm,dv⟩⟩)
  have fs : (T.biUnion F).card ≤ T.card := calc
    _ ≤ ∑ q ∈ T, (F q).card := card_biUnion_le
    _ ≤ ∑ _q ∈ T, (1:ℕ) := sum_le_sum fibers
    _ = T.card := by simp
  have cap := (card_le_card sub).trans (card_union_le _ _)
  change _ ≤ 2*T.card
  omega


/-- Remove all even valuations simultaneously before classifying endpoints. -/
theorem remove_even_width {e : ℕ} {S P : Finset ℕ} (sub : P ⊆ S)
    (pr : ∀ p ∈ S, p.Prime ∧ p≠3)
    (closed : ∀ q : ℕ, q.Prime → q≠2 → q≠3 → ∀ p ∈ S, q ∣ p+1 → q∈S)
    (owner : ∀ q ∈ S, ∀ p ∈ S, ∀ r ∈ S, q ∣ p+1 → q ∣ r+1 → p=r)
    (budget : (S.filter (fun p=>3∣p+1)).card ≤e) :
    P.card ≤ 2*e + (P.filter (fun p=>¬Even ((p+1).factorization 2))).card := by
  classical
  have cap := even_width_count pr closed owner
  have sub' : P.filter (fun p=>Even ((p+1).factorization 2)) ⊆
      S.filter (fun p=>Even ((p+1).factorization 2)) := by
    intro p pm
    exact mem_filter.mpr ⟨sub (mem_filter.mp pm).1, (mem_filter.mp pm).2⟩
  have bound := card_le_card sub'
  have split := card_filter_add_card_filter_not (s:=P) (fun p=>Even ((p+1).factorization 2))
  omega



/-- Charge finite sets of residue-increasing links to their endpoints. Each
target has at most one incoming source; a source may have several targets. -/
theorem residue_endpoint_bound (P : Finset ℕ) (L : ℕ → ℕ → Prop)
    (nonzero : ∀ p ∈ P, p % 7 ≠ 0)
    (increases : ∀ p ∈ P, ∀ q ∈ P, L p q → p % 7 < q % 7)
    (owner : ∀ p ∈ P, ∀ r ∈ P, ∀ q ∈ P, L p q → L r q → p = r) :
    P.card ≤ 6 * (P.filter (fun p => ¬ ∃ q ∈ P, L p q)).card := by
  classical
  let R := P.filter (fun p => ¬ ∃ q ∈ P, L p q)
  let T := fun k : ℕ => P.filter (fun p => k ≤ p % 7)
  let target := fun p : ℕ => if h : ∃ q ∈ P, L p q then h.choose else 0
  have spec (p : ℕ) (h : ∃ q ∈ P, L p q) : target p ∈ P ∧ L p (target p) := by
    simpa [target, h] using h.choose_spec
  have step (k : ℕ) : (T k).card ≤ R.card + (T (k+1)).card := by
    let F := (T k).filter (fun p => ∃ q ∈ P, L p q)
    let Z := (T k).filter (fun p => ¬ ∃ q ∈ P, L p q)
    have src {p : ℕ} (h : p ∈ F) : p ∈ P ∧ k ≤ p % 7 ∧ ∃ q ∈ P, L p q := by
      obtain ⟨m, e⟩ := mem_filter.mp h
      exact ⟨(mem_filter.mp m).1, (mem_filter.mp m).2, e⟩
    have fc : F.card ≤ (T (k+1)).card := by
      apply card_le_card_of_injOn target
      · intro p m
        obtain ⟨pm, pk, e⟩ := src m
        obtain ⟨qm, edge⟩ := spec p e
        have lt := increases p pm _ qm edge
        exact mem_filter.mpr ⟨qm, by omega⟩
      · intro p hp r hr eqn
        obtain ⟨pm, _, pe⟩ := src hp
        obtain ⟨rm, _, re⟩ := src hr
        have ps := spec p pe
        have rs := spec r re
        exact owner p pm r rm _ ps.1 ps.2 (eqn ▸ rs.2)
    have zc : Z.card ≤ R.card := by
      apply card_le_card
      intro p m
      obtain ⟨m, e⟩ := mem_filter.mp m
      exact mem_filter.mpr ⟨(mem_filter.mp m).1, e⟩
    have split : F.card + Z.card = (T k).card :=
      card_filter_add_card_filter_not (s := T k) _
    omega
  have first : T 1 = P := by
    apply filter_true_of_mem
    intro p pm
    have hn := nonzero p pm
    omega
  have last : T 7 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p m
    have h := (mem_filter.mp m).2
    change 7 ≤ p % 7 at h
    omega
  have h1 : (T 1).card ≤ R.card + (T 2).card := step 1
  have h2 : (T 2).card ≤ R.card + (T 3).card := step 2
  have h3 : (T 3).card ≤ R.card + (T 4).card := step 3
  have h4 : (T 4).card ≤ R.card + (T 5).card := step 4
  have h5 : (T 5).card ≤ R.card + (T 6).card := step 5
  have h6 : (T 6).card ≤ R.card + (T 7).card := step 6
  rw [first] at h1
  change (T 6).card ≤ R.card + (T 7).card at h6
  rw [last, card_empty, Nat.add_zero] at h6
  change P.card ≤ 6 * R.card
  omega


-- This estimate holds for every exponent of the unique repeated odd prime 3.
-- In particular it requires none of the dyadic sieve conditions.
theorem seven_width_value : (7+1:ℕ) = 2^((7+1:ℕ).factorization 2) := by
  change (2:ℕ)^3 = 2^(((2:ℕ)^3).factorization 2)
  rw [Nat.factorization_pow_self Nat.prime_two]

theorem wide_membership {V : Finset ℕ} :
    V.filter (fun p => 4 ∣ p+1 ∧ p+1 ≠ 2^((p+1).factorization 2)) ⊆ V.erase 2 := by
  intro p h
  obtain ⟨m,h4,_⟩ := mem_filter.mp h
  exact mem_erase.mpr ⟨fun e => (by decide : ¬ 4 ∣ 2+1) (e ▸ h4),m⟩

theorem seven_excluded (V : Finset ℕ) :
    7 ∉ V.filter (fun p => 4 ∣ p+1 ∧ p+1 ≠ 2^((p+1).factorization 2)) := by
  exact fun h => (mem_filter.mp h).2.2 seven_width_value

theorem abstract_endpoint {S U : Finset ℕ} {e : ℕ}
    (sub : U ⊆ S) (not7 : 7 ∉ U)
    (pr : ∀ p ∈ S, p.Prime ∧ p≠3)
    (closed : ∀ q : ℕ, q.Prime → q≠2 → q≠3 → ∀ p ∈ S, q ∣ p+1 → q∈S)
    (owner : ∀ q ∈ S, ∀ p ∈ S, ∀ r ∈ S, q ∣ p+1 → q ∣ r+1 → p=r)
    (budget : (S.filter (fun p=>3∣p+1)).card ≤e) :
    let P := U.filter (fun p => ¬Even ((p+1).factorization 2))
    U.card ≤ 2*e+6*(P.filter (fun p => ¬ ∃ q ∈ P, q ∣ p+1 ∧ p % 7 < q % 7)).card := by
  intro P
  have ev := remove_even_width (P:=U) (e:=e) (S:=S) sub pr closed owner budget
  have sP : P ⊆ S := (filter_subset _ U).trans sub
  have nz (p : ℕ) (m : p∈P) : p%7≠0 := by
    intro h
    have eqp : 7=p := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) (pr p (sP m)).1).mp
      (Nat.dvd_of_mod_eq_zero h)
    exact not7 (eqp.symm ▸ (mem_filter.mp m).1)
  have count := residue_endpoint_bound P (fun p q=>q∣p+1 ∧ p%7<q%7) nz
    (fun _ _ _ _ edge=>edge.2) (fun p pm r rm q qm a b=>owner q (sP qm) p (sP pm) r (sP rm) a.1 b.1)
  have count' : P.card ≤ 6 * (P.filter (fun p=>¬∃ q ∈ P, q∣p+1 ∧ p%7<q%7)).card := by
    convert count using 1
    congr 2
    ext p
    simp only [mem_filter]
  have ev' : U.card ≤ 2*e+P.card := ev
  exact Nat.le_trans ev' (Nat.add_le_add_left count' (2*e))

theorem support_endpoint_estimate {n : ℕ} (hp : Erdos1052.IsUnitaryPerfect n)
    (hr : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) :
    let U := (n.primeFactors.erase 3).filter (fun p => 4 ∣ p+1 ∧ p+1 ≠ 2^((p+1).factorization 2))
    let P := U.filter (fun p => ¬Even ((p+1).factorization 2))
    let ends := P.filter (fun p => ¬ ∃ q ∈ P, q ∣ p+1 ∧ p % 7 < q % 7)
    U.card ≤ 2 * n.factorization 3 + 6 * ends.card := by
  intro U P ends
  let S := (n.primeFactors.erase 2).erase 3
  have sub : U ⊆ S := by
    intro p m
    have h := mem_erase.mp (wide_membership (V:=n.primeFactors.erase 3) m)
    have hh := mem_erase.mp h.2
    exact mem_erase.mpr ⟨hh.1,mem_erase.mpr ⟨h.1,hh.2⟩⟩
  have pr (p : ℕ) (m : p∈S) : p.Prime ∧ p≠3 :=
    ⟨Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_of_mem_erase m)),(mem_erase.mp m).1⟩
  obtain ⟨closed,owned,budget⟩ := support_ownership_general hp hr
  apply abstract_endpoint (S:=S) (U:=U) (e:=n.factorization 3) sub (seven_excluded _) pr closed _ budget
  intro q qm
  exact owned q (pr q qm).1 (mem_erase.mp (mem_erase.mp qm).2).1 (pr q qm).2

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3.H1 := by
  classical
  rintro ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨10 + 6*(A+B), ?_⟩
  intro n hp hr he hd hs hf ho
  let U := (n.primeFactors.erase 3).filter (fun p => 4 ∣ p+1 ∧ p+1 ≠ 2^((p+1).factorization 2))
  let P := U.filter (fun p => ¬Even ((p+1).factorization 2))
  let L := fun p q : ℕ => q ∣ p+1 ∧ p % 7 < q % 7
  let ends := P.filter (fun p => ¬ ∃ q ∈ P, L p q)
  let terminal := P.filter (fun p => ¬ ∃ q ∈ P, q ∣ p+1)
  let blocked := P.filter (fun p => (∃ q ∈ P, q ∣ p+1) ∧ ¬ ∃ q ∈ P, L p q)
  have cover : ends ⊆ terminal ∪ blocked := by
    intro p mem
    obtain ⟨pm, nomore⟩ := mem_filter.mp mem
    by_cases h : ∃ q ∈ P, q ∣ p+1
    · exact mem_union_right _ (mem_filter.mpr ⟨pm, h, nomore⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨pm, h⟩)
  have h1 : terminal.card ≤ A := ha n hp hr he hd hs hf ho
  have h2 : blocked.card ≤ B := hb n hp hr he hd hs hf ho
  have hc : ends.card ≤ terminal.card + blocked.card :=
    (card_le_card cover).trans (card_union_le _ _)
  have h := support_endpoint_estimate hp hr
  change U.card ≤ 2 * n.factorization 3 + 6*ends.card at h
  change U.card ≤ 10 + 6*(A+B)
  rw [he] at h
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H1_R2
