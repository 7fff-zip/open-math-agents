import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1

/-!
# The size of the smaller-child tree at a binary fork

For a fixed odd core, bound each shifted two-adic valuation by its distance
in rank from the largest labels. Removing a bounded number of those labels
leaves a child-closed forest with bounded exponents. If the forest cardinalities
are unbounded, finite branching gives a single increasing unary prime sequence
whose finite prefixes occur together in arbitrarily large physical trees.
Its dyadic exponents are aperiodic and satisfy one of two residue conditions.
The hypotheses ask for the rank bound and the exclusion of this physical sequence.

The subtree balance is from @yuka30240 in PR #61816. Coefficient allocation
uses PR #79088. The proof also uses the branching count credited to
@VestigeClub, the finite-growth argument of @physbuzz, and the affine-chain
obstruction from PR #50151. The individual proofs retain their source credits.
-/

/- From the physical unitary divisor balance to a labelled tree at an arbitrary root.
The reachability and abundance lemmas below are from @yuka30240's merged
PR #61816. The coefficient allocation is reproduced from PR #79088. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H1_R1.Physical
open scoped BigOperators Classical

private theorem child_lt {l s : ℕ} (hl : l.Prime) (hl3 : 3 ≤ l)
    (hs : s.Prime) (hs3 : 3 ≤ s) (hd : l ∣ 1 + s) : l < s := by
  have he : 2 ∣ 1 + s := by
    simpa [add_comm] using even_iff_two_dvd.mp ((hs.odd_of_ne_two (by omega)).add_one)
  have hcop := Nat.coprime_two_left.mpr (hl.odd_of_ne_two (by omega))
  have := Nat.le_of_dvd (show 0 < 1 + s by omega) (hcop.mul_dvd_of_dvd_of_dvd he hd)
  omega

private theorem reachable_mem_le {S : Finset ℕ} {x z : ℕ} (hx : x ∈ S)
    (h : Relation.ReflTransGen (fun s l : ℕ => l ∈ S ∧ l < s ∧ l ∣ 1 + s) x z) :
    z ∈ S ∧ z ≤ x := by
  induction h with
  | refl => exact ⟨hx, le_rfl⟩
  | tail _ edge ih => exact ⟨edge.1, edge.2.1.le.trans ih.2⟩

/-- Among the primes of `S`, the ones in the shifted product are exactly the
non-root descendants. The last edge of a path supplies each such prime. -/
private theorem descendant_support {S : Finset ℕ} {x : ℕ} (hx : x ∈ S)
    (hS : ∀ s ∈ S, s.Prime ∧ 3 ≤ s) :
    let T := S.filter (Relation.ReflTransGen
      (fun s l : ℕ => l ∈ S ∧ l < s ∧ l ∣ 1 + s) x)
    ∀ z ∈ S, z ∣ (∏ s ∈ T, (1 + s)) ↔ z ∈ T.erase x := by
  intro T z hz
  constructor
  · intro hd
    obtain ⟨s, hsT, hzs⟩ := (Prime.dvd_finsetProd_iff (hS z hz).1.prime _).mp hd
    obtain ⟨hs, path⟩ := Finset.mem_filter.mp hsT
    have hlt := child_lt (hS z hz).1 (hS z hz).2 (hS s hs).1 (hS s hs).2 hzs
    have hzx := hlt.trans_le (reachable_mem_le hx path).2
    exact Finset.mem_erase.mpr ⟨hzx.ne, Finset.mem_filter.mpr ⟨hz, path.tail ⟨hz, hlt, hzs⟩⟩⟩
  · intro h
    obtain ⟨hne, hzT⟩ := Finset.mem_erase.mp h
    obtain ⟨s, path, edge⟩ := (Finset.mem_filter.mp hzT).2.cases_tail.resolve_left hne
    have hsT : s ∈ T := Finset.mem_filter.mpr ⟨(reachable_mem_le hx path).1, path⟩
    exact edge.2.2.trans (Finset.dvd_prod_of_mem (fun s => 1 + s) hsT)

private theorem shift_product_le {b : ℕ} {S : Finset ℕ} (hb : b ≠ 0)
    (hbal : (∏ z ∈ b.primeFactors, (1 + z ^ b.factorization z)) * (∏ s ∈ S, (1 + s)) =
      2 * b * (∏ s ∈ S, s)) :
    (∏ s ∈ S, (1 + s)) ≤ 2 * (∏ s ∈ S, s) := by
  have hu : b ≤ ∏ z ∈ b.primeFactors, (1 + z ^ b.factorization z) :=
    (Nat.prod_primeFactors_pow_factorization hb).le.trans
      (Finset.prod_le_prod' fun _ _ => Nat.le_add_left _ _)
  apply Nat.le_of_mul_le_mul_left (c := b) _ (Nat.pos_of_ne_zero hb)
  calc
    _ ≤ _ := Nat.mul_le_mul_right _ hu
    _ = 2 * b * (∏ s ∈ S, s) := hbal
    _ = _ := by ac_rfl

theorem unique_parent {T : Finset ℕ} {x d : ℕ} (dOdd : Odd d)
    (hT : ∀ s ∈ T, s.Prime ∧ s ≠ 2 ∧ ¬ s ∣ d)
    (balance : (∏ s ∈ T, (1+s)) =
      (2^(∑ s ∈ T, (1+s).factorization 2)*d)*(∏ r ∈ T.erase x, r))
    {r : ℕ} (hr : r ∈ T.erase x) : ∃! s, s ∈ T ∧ r ∣ 1+s := by
  classical
  obtain ⟨rp,r2,rd⟩ := hT r (Finset.mem_erase.mp hr).2
  let k := ∑ s ∈ T, (1+s).factorization 2
  let w (s : ℕ) := (1+s).factorization r
  have primeNZ (q : ℕ) (hq : q ∈ T.erase x) : q ≠ 0 :=
    (hT q (Finset.mem_erase.mp hq).2).1.ne_zero
  have once : (∏ q ∈ T.erase x, q).factorization r = 1 := by
    rw [Nat.factorization_prod_apply primeNZ]
    calc
      _ = ∑ q ∈ T.erase x, (if q = r then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro q hq
        simp [(hT q (Finset.mem_erase.mp hq).2).1.factorization, Finsupp.single_apply]
      _ = _ := by simp [hr]
  have d0 : d ≠ 0 := by obtain ⟨m,hm⟩ := dOdd; omega
  have rpow : ¬ r ∣ 2^k := fun hd => r2
    ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow hd))
  have total : (∑ s ∈ T, w s) = 1 := by
    have h := congrArg (fun z : ℕ => z.factorization r) balance
    change (∏ s ∈ T, (1+s)).factorization r = ((2^k*d)*(∏ q ∈ T.erase x,q)).factorization r at h
    rw [Nat.factorization_prod_apply (fun s _ => by omega),
      Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ (by decide)) d0) (Finset.prod_ne_zero_iff.mpr primeNZ),
      Finsupp.add_apply, Nat.factorization_mul (pow_ne_zero _ (by decide)) d0,
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd rpow,
      Nat.factorization_eq_zero_of_not_dvd rd, once] at h
    exact h
  have present : ∃ s ∈ T, r ∣ 1+s := by
    by_contra! absent
    have allZero : (∑ s ∈ T, w s) = 0 := Finset.sum_eq_zero (fun s hs =>
      Nat.factorization_eq_zero_of_not_dvd (absent s hs))
    omega
  obtain ⟨s,hs,ds⟩ := present
  refine ⟨s,⟨hs,ds⟩,?_⟩
  rintro u ⟨hu,du⟩
  by_contra ne
  have ps : 0 < w s := rp.factorization_pos_of_dvd (by omega : 1+s ≠ 0) ds
  have pu : 0 < w u := rp.factorization_pos_of_dvd (by omega : 1+u ≠ 0) du
  have rem : w u ≤ ∑ q ∈ T.erase s, w q :=
    Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨ne,hu⟩)
  rw [← Finset.add_sum_erase T w hs] at total
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H1_R1.Physical



/- Factor allocation inside a finite subtree. The strict decrease argument
is the child-size inequality from the accepted reduction PR #61816. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H1_R1.Physical
open Finset

theorem factor_allocation {T : Finset ℕ} {x d : ℕ}
    (hT : ∀s∈T,s.Prime ∧ s≠2)
    (balance : (∏s∈T,(1+s))=(2^(∑s∈T,(1+s).factorization 2)*d)*(∏r∈T.erase x,r))
    (parent : ∀r∈T.erase x, ∃!s, s∈T ∧ r∣1+s) :
    ∃ C : ℕ → Finset ℕ, ∃ k : ℕ → ℕ,
      (∀s∈T,C s=(T.erase x).filter (fun r => r∣1+s)) ∧
      (∀s∈T,∀r∈C s,r∈T ∧ r < s) ∧
      (∀r∈T.erase x,∃!s,s∈T ∧ r∈C s) ∧
      (∀s∈T,1+s=2^(1+s).factorization 2*k s*(∏r∈C s,r)) ∧
      (∏s∈T,k s)=d := by
  classical
  let C (s : ℕ) := (T.erase x).filter (fun r => r∣1+s)
  let e (s : ℕ) := (1+s).factorization 2
  have lower (s : ℕ) (hs : s∈T) (r : ℕ) (hr : r∈C s) : r∈T ∧ r < s := by
    obtain ⟨hrt,dv⟩ := mem_filter.mp hr
    have rt := mem_of_mem_erase hrt
    obtain ⟨pr,nt⟩ := hT r rt
    have ds : 2∣1+s := by
      simpa [add_comm] using even_iff_two_dvd.mp ((hT s hs).1.odd_of_ne_two (hT s hs).2).add_one
    have cop := Nat.coprime_two_left.mpr (pr.odd_of_ne_two nt)
    have le := Nat.le_of_dvd (show 0<1+s by omega) (cop.mul_dvd_of_dvd_of_dvd ds dv)
    exact ⟨rt,by have := pr.two_le; omega⟩
  have unique (r : ℕ) (hr : r∈T.erase x) : ∃!s, s∈T ∧ r∈C s := by
    simpa only [C,mem_filter,hr,true_and] using parent r hr
  have cover : T.biUnion C=T.erase x := by
    ext r
    constructor
    · intro hr
      obtain ⟨s,_,has⟩ := mem_biUnion.mp hr
      exact (mem_filter.mp has).1
    · intro hr
      obtain ⟨s,hs,has⟩ := (unique r hr).exists
      exact mem_biUnion.mpr ⟨s,hs,has⟩
  have disj : (T:Set ℕ).Pairwise (fun s t => Disjoint (C s) (C t)) := by
    intro s hs t ht ne
    apply disjoint_left.mpr
    intro r hr ht'
    exact ne ((unique r (mem_filter.mp hr).1).unique ⟨hs,hr⟩ ⟨ht,ht'⟩)
  have prodC : (∏s∈T,∏r∈C s,r) = ∏r∈T.erase x,r := by rw [←prod_biUnion disj,cover]
  have alloc (s : ℕ) : ∃ k : ℕ,s∉T ∨ 1+s=2^(e s)*k*(∏r∈C s,r) := by
    by_cases hs : s∈T
    · have sub : C s ⊆ (1+s).primeFactors := by
        intro r hr
        exact Nat.mem_primeFactors.mpr
          ⟨(hT r (lower s hs r hr).1).1,(mem_filter.mp hr).2,by omega⟩
      have mult := (prod_dvd_prod_of_subset _ _ (fun r : ℕ => r) sub).trans (Nat.prod_primeFactors_dvd (1+s))
      have cop : Nat.Coprime 2 (∏r∈C s,r) := by
        apply Nat.coprime_prod_right_iff.mpr
        intro r hr
        have pr := hT r (lower s hs r hr).1
        exact Nat.coprime_two_left.mpr (pr.1.odd_of_ne_two pr.2)
      have pow : 2^(e s)∣1+s :=
        (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1+s≠0)).mpr le_rfl
      obtain ⟨k,hk⟩ := (cop.pow_left (e s)).mul_dvd_of_dvd_of_dvd pow mult
      exact ⟨k,Or.inr (hk.trans (by ac_rfl))⟩
    · exact ⟨1,Or.inl hs⟩
  choose k allocated using alloc
  have hk (s : ℕ) (hs : s∈T) : 1+s=2^(e s)*k s*(∏r∈C s,r) :=
    (allocated s).resolve_left (not_not_intro hs)
  refine ⟨C,k,fun _ _ => rfl,lower,unique,hk,?_⟩
  have prodEq : (∏s∈T,(1+s)) = (2^(∑s∈T,e s)*(∏s∈T,k s))*(∏r∈T.erase x,r) := by
    rw [prod_congr rfl hk]
    simp only [prod_mul_distrib,prod_pow_eq_pow_sum,prodC]
  have positive : 0<∏r∈T.erase x,r := prod_pos fun r hr => (hT r (mem_of_mem_erase hr)).1.pos
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^(∑s∈T,e s))
    (Nat.eq_of_mul_eq_mul_right positive (prodEq.symm.trans balance))


theorem tree_allocation {T : Finset ℕ} {x d : ℕ} (_hx : x∈T) (dOdd : Odd d)
    (hT : ∀s∈T,s.Prime ∧ s≠2 ∧ ¬s∣d)
    (balance : (∏s∈T,(1+s))=(2^(∑s∈T,(1+s).factorization 2)*d)*(∏r∈T.erase x,r)) :
    ∃ C : ℕ → Finset ℕ, ∃ k : ℕ → ℕ,
      (∀s∈T,C s=(T.erase x).filter (fun r => r∣1+s)) ∧
      (∀s∈T,∀r∈C s,r∈T ∧ r < s) ∧
      (∀r∈T.erase x,∃!s,s∈T ∧ r∈C s) ∧
      (∀s∈T,1+s=2^(1+s).factorization 2*k s*(∏r∈C s,r)) ∧
      (∏s∈T,k s)=d :=
  factor_allocation (fun s hs => ⟨(hT s hs).1,(hT s hs).2.1⟩) balance
    (fun _ hr => unique_parent dOdd hT balance hr)

open scoped Classical

/-- Allocate the child primes and odd coefficients at all descendants of any
simple prime root. No bound on the number of descendants is assumed. -/
theorem source_row_tree {a c : ℕ} (S : Finset ℕ) (co : Odd c) :
    let b := 2^a*c
    let u := ∏z∈b.primeFactors,(1+z^b.factorization z)
    S⊆Icc 3 u → (∀z∈S,z.Prime ∧ ¬z∣b) →
    u*(∏z∈S,(1+z))=2*b*(∏z∈S,z) → ∀x∈S,
    let T := S.filter (Relation.ReflTransGen (fun s l : ℕ => l∈S ∧ l < s ∧ l∣1+s) x)
    x∈T ∧ T⊆S ∧ (∀s∈T,s ≤ x) ∧
    ∃ (C : ℕ → Finset ℕ) (k : ℕ → ℕ),
      (∀s∈T,s.Prime ∧ 3 ≤ s) ∧
      (∀s∈T,∀r∈C s,r∈T ∧ r < s) ∧
      (T:Set ℕ).PairwiseDisjoint C ∧ T.biUnion C=T.erase x ∧
      (∀s∈T,0 < k s) ∧ (∀s∈T,0<(1+s).factorization 2) ∧
      (∀s∈T,1+s=2^((1+s).factorization 2)*k s*(∏r∈C s,r)) ∧
      (∏s∈T,k s)∣c := by
  classical
  intro b u interval spec bal x hx T
  have atRoot : x∈T := mem_filter.mpr ⟨hx,.refl⟩
  have sub : T⊆S := filter_subset _ _
  have data (s : ℕ) (hs : s∈S) : s.Prime ∧ 3 ≤ s :=
    ⟨(spec s hs).1,(mem_Icc.mp (interval hs)).1⟩
  have nz : b≠0 := Nat.mul_ne_zero (pow_ne_zero _ (by decide)) co.pos.ne'
  have div : (∏s∈S,(1+s)) ∣ 2^(a+1)*c*(∏s∈S,s) := by
    have eq : u*(∏s∈S,(1+s)) = 2^(a+1)*c*(∏s∈S,s) := by
      rw [bal,pow_succ]
      dsimp only [b]
      ring
    exact eq ▸ Nat.dvd_mul_left _ u
  obtain ⟨d,dc,eq,_,_⟩ :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1.subtree_balance
      sub atRoot data div (shift_product_le nz bal) (descendant_support hx data)
  have dt (s : ℕ) (hs : s∈T) : s.Prime ∧ s≠2 ∧ ¬s∣d :=
    ⟨(data s (sub hs)).1,by have := (data s (sub hs)).2; omega,fun sd =>
      (spec s (sub hs)).2 ((sd.trans dc).trans (Nat.dvd_mul_left _ _))⟩
  obtain ⟨C,k,child,lower,unique,shape,prod⟩ := tree_allocation atRoot (co.of_dvd_nat dc) dt eq
  have disj : (T:Set ℕ).PairwiseDisjoint C := by
    intro s hs t ht ne
    apply disjoint_left.mpr
    intro r hrs hrt
    have h := hrs
    rw [child s hs] at h
    exact ne ((unique r (mem_filter.mp h).1).unique ⟨hs,hrs⟩ ⟨ht,hrt⟩)
  have cover : T.biUnion C=T.erase x := by
    ext r
    constructor
    · intro h
      obtain ⟨s,hs,has⟩ := mem_biUnion.mp h
      rw [child s hs] at has
      exact (mem_filter.mp has).1
    · intro h
      obtain ⟨s,hs,has⟩ := (unique r h).exists
      exact mem_biUnion.mpr ⟨s,hs,has⟩
  refine ⟨atRoot,sub,fun s h => (reachable_mem_le hx (mem_filter.mp h).2).2,
    C,k,fun s h => data s (sub h),lower,disj,cover,?_,?_,shape,prod ▸ dc⟩
  · intro s hs
    have dk : k s∣d := prod ▸ dvd_prod_of_mem k hs
    exact Nat.pos_of_dvd_of_pos (dk.trans dc) co.pos
  · intro s hs
    have odd := (dt s hs).1.odd_of_ne_two (dt s hs).2.1
    have dvs : 2∣1+s := by simpa [add_comm] using even_iff_two_dvd.mp odd.add_one
    exact Nat.prime_two.factorization_pos_of_dvd (by omega) dvs

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H1_R1.Physical

/- Remove the largest K+1 labels from a finite forest. Every predecessor
of a retained label is retained, and the minimum of valuation and upper
rank controls the valuations on what remains. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H1_R1.Physical
open Finset

theorem upper_rank_card (T : Finset ℕ) (K : ℕ) :
    (T.filter (fun s => (T.filter (s < ·)).card ≤ K)).card ≤ K+1 := by
  classical
  let R := T.filter (fun s => (T.filter (s < ·)).card ≤ K)
  change R.card ≤ K+1
  by_cases ne : R.Nonempty
  · let b := R.min' ne
    have hb : b ∈ R := min'_mem _ _
    have cap : (T.filter (b < ·)).card ≤ K := (mem_filter.mp hb).2
    have sub : R.erase b ⊆ T.filter (b < ·) := by
      intro s hs
      obtain ⟨ns,mem⟩ := mem_erase.mp hs
      have low : b ≤ s := min'_le _ _ mem
      exact mem_filter.mpr ⟨(mem_filter.mp mem).1,by omega⟩
    have card := (card_le_card sub).trans cap
    have one := card_erase_add_one hb
    omega
  · simp [not_nonempty_iff_eq_empty.mp ne]

theorem ranked_prefix {T : Finset ℕ} (v : ℕ → ℕ) (K : ℕ)
    (price : ∀ s ∈ T, min (v s) ((T.filter (s < ·)).card) ≤ K) :
    ∃ A : Finset ℕ, A ⊆ T ∧ (∀s∈A, ∀r∈T, r < s → r∈A) ∧
      (∀s∈A, v s ≤ K) ∧ T.card ≤ A.card + (K+1) := by
  classical
  let A := T.filter (fun s => K < (T.filter (s < ·)).card)
  refine ⟨A,filter_subset _ _, ?_, ?_, ?_⟩
  · intro s hs r hr rs
    have includes : T.filter (s < ·) ⊆ T.filter (r < ·) := fun z hz =>
      mem_filter.mpr ⟨(mem_filter.mp hz).1, rs.trans (mem_filter.mp hz).2⟩
    exact mem_filter.mpr ⟨hr,lt_of_lt_of_le (mem_filter.mp hs).2 (card_le_card includes)⟩
  · intro s hs
    obtain ⟨mem,above⟩ := mem_filter.mp hs
    have h := price s mem
    omega
  · have eq : T \ A = T.filter (fun s => (T.filter (s < ·)).card ≤ K) := by
      ext s
      simp [A,not_lt]
      exact fun hs => Or.inl hs
    have c := card_sdiff_add_card_eq_card (show A ⊆ T from filter_subset _ _)
    have bound := upper_rank_card T K
    rw [eq] at c
    omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H1_R1.Physical

/- Finitely many exceptional vertices and finite upward orbits bound a finite labeled forest.
This generalizes the Cunningham-ray argument of @physbuzz. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H1_R1.Forest
open Finset

private theorem indexed_starting_mark {edge : ℕ → ℕ → Prop} {T E : Finset ℕ}
    (back : ∀ y ∈ T, y ∉ E → ∃ x ∈ T, x < y ∧ edge x y) :
    ∀ y ∈ T, ∃ r ∈ E, Relation.ReflTransGen edge r y := by
  intro y
  induction y using Nat.strong_induction_on with
  | h y ih =>
    intro hy
    by_cases m : y ∈ E
    · exact ⟨y,m,.refl⟩
    · obtain ⟨x,hx,lt,ed⟩ := back y hy m
      obtain ⟨r,hr,path⟩ := ih x lt hx
      exact ⟨r,hr,path.tail ed⟩

/-- Every unmarked label has a smaller predecessor. The exceptional labels may combine many
smaller labels, subject only to a uniform growth bound when those smaller labels are bounded. -/
theorem bounded_indexed_growth {ι : Type*} (edge : ι → ℕ → ℕ → Prop)
    (orbit : ∀ r, ∃ K : ℕ, ∀ i y, Relation.ReflTransGen (edge i) r y → y ≤ K)
    (step : ℕ → ℕ) (D : ℕ) :
    ∃ N : ℕ, ∀ i, ∀ T E : Finset ℕ, E ⊆ T → E.card ≤ D →
      (∀ y ∈ T, y ∉ E → ∃ x ∈ T, x < y ∧ edge i x y) →
      (∀ e ∈ E, ∀ B, (∀ y ∈ T, y < e → y ≤ B) → e ≤ step B) →
      ∀ y ∈ T, y ≤ N := by
  classical
  choose K hK using orbit
  induction D with
  | zero =>
    refine ⟨0,?_⟩
    intro i T E _ cap back _ y hy
    obtain ⟨r,hr,_⟩ := indexed_starting_mark back y hy
    have pos := Finset.card_pos.mpr ⟨r,hr⟩
    omega
  | succ D ih =>
    obtain ⟨B,hB⟩ := ih
    let M := max B (step B)
    refine ⟨(range (M+1)).sup K,?_⟩
    intro i T E sub cap back grow y hy
    obtain ⟨r,hr,path⟩ := indexed_starting_mark back y hy
    let e := E.max' ⟨r,hr⟩
    have he : e ∈ E := E.max'_mem _
    let F := T.filter (· < e)
    have incl : E.erase e ⊆ F := by
      intro s hs
      obtain ⟨ne,mem⟩ := mem_erase.mp hs
      exact mem_filter.mpr ⟨sub mem,lt_of_le_of_ne (E.le_max' s mem) ne⟩
    have count : (E.erase e).card ≤ D := by
      rw [card_erase_of_mem he]
      omega
    have small : ∀ s ∈ F, s ≤ B := by
      apply hB i F (E.erase e) incl count
      · intro s hs ns
        obtain ⟨st,lt⟩ := mem_filter.mp hs
        have notmark : s ∉ E := fun mem => ns (mem_erase.mpr ⟨lt.ne,mem⟩)
        obtain ⟨a,at',as',ed⟩ := back s st notmark
        exact ⟨a,mem_filter.mpr ⟨at',as'.trans lt⟩,as',ed⟩
      · intro s hs H prev
        obtain ⟨st,lt⟩ := mem_filter.mp (incl hs)
        exact grow s (mem_of_mem_erase hs) H
          (fun a at' as' => prev a (mem_filter.mpr ⟨at',as'.trans lt⟩) as')
    have eb : e ≤ step B := grow e he B (fun s st lt => small s (mem_filter.mpr ⟨st,lt⟩))
    have rb : r ≤ M := (E.le_max' r hr).trans (eb.trans (le_max_right ..))
    exact (hK r i y path).trans (le_sup (mem_range.mpr (Nat.lt_succ_of_le rb)))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H1_R1.Forest

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H1_R1.Forest
open Finset

/-- A positive integer budget bounds the number of non-unit factors. -/
theorem charged_count (T : Finset ℕ) (k : ℕ → ℕ) (c : ℕ)
    (cpos : 0 < c) (positive : ∀p∈T, 1 ≤ k p) (budget : (∏p∈T,k p)∣c) :
    (T.filter (fun p => k p ≠ 1)).card ≤ c := by
  classical
  let A := T.filter (fun p => k p ≠ 1)
  have sub : A ⊆ T := filter_subset .. 
  calc
    A.card ≤ 2^A.card := (Nat.lt_two_pow_self).le
    _ = ∏ _p∈A, (2:ℕ) := (prod_const _).symm
    _ ≤ ∏ p∈A, k p := prod_le_prod' (fun p hp => by
      have h := (mem_filter.mp hp).2
      have h' := positive p (sub hp)
      omega)
    _ ≤ ∏ p∈T, k p := prod_le_prod_of_subset_of_one_le' sub (fun p hp _ => positive p hp)
    _ ≤ c := Nat.le_of_dvd cpos budget

/-- The disjoint-child incidence count, as in the exponent-five reduction of
@VestigeClub, needs only the child relation and its ambient finite set. -/
theorem branch_count_le_leaves (T : Finset ℕ) (C : ℕ → Finset ℕ)
    (sub : ∀p∈T,C p⊆T) (dis : (T : Set ℕ).PairwiseDisjoint C) :
    (T.filter (fun p => 2≤(C p).card)).card ≤ (T.filter (fun p => (C p).card=0)).card := by
  classical
  have cover : T.biUnion C ⊆ T := by
    intro r hr
    obtain ⟨p,hp,hr⟩ := mem_biUnion.mp hr
    exact sub p hp hr
  have incidence := card_le_card cover
  rw [card_biUnion dis] at incidence
  have count := sum_le_sum (s:=T)
    (f:=fun p => 1 + (if 2≤(C p).card then 1 else 0 : ℕ))
    (g:=fun p => (C p).card + (if (C p).card=0 then 1 else 0 : ℕ))
    (fun p _ => by split_ifs <;> omega)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_boole,Nat.cast_id] at count
  omega

/-- Pure leaves are uniquely determined by their dyadic exponents. All other leaves
consume the core budget. Every remaining exception has either a charge or at least two
children. -/
theorem tree_exception_count (T : Finset ℕ) (C : ℕ → Finset ℕ) (k v : ℕ → ℕ) (c V : ℕ)
    (cpos : 0 < c) (sub : ∀p∈T,C p⊆T) (dis : (T : Set ℕ).PairwiseDisjoint C)
    (positive : ∀p∈T,1 ≤ k p) (budget : (∏p∈T,k p)∣c)
    (cap : ∀p∈T,v p ≤ V)
    (shape : ∀p∈T,1+p=2^(v p)*k p*∏r∈C p,r) :
    (T.filter fun p => k p≠1 ∨ (C p).card≠1).card ≤ 3*c + 2*(V+1) := by
  classical
  let A := T.filter (fun p => k p≠1)
  let L := T.filter (fun p => (C p).card=0)
  let B := T.filter (fun p => 2≤(C p).card)
  let Q := L.filter (fun p => k p=1)
  have charge : A.card ≤ c := charged_count T k c cpos positive budget
  have branch : B.card ≤ L.card := branch_count_le_leaves T C sub dis
  have pure_label (p : ℕ) (hp : p∈Q) : 1+p = 2^(v p) := by
    obtain ⟨hL,hk⟩ := mem_filter.mp hp
    obtain ⟨hT,hcard⟩ := mem_filter.mp hL
    simpa [hk, card_eq_zero.mp hcard] using shape p hT
  have clean : Q.card ≤ V+1 := calc
    Q.card ≤ (range (V+1)).card := by
      apply card_le_card_of_injOn v
      · intro p hp
        exact mem_range.mpr (Nat.lt_succ_of_le (cap p (mem_filter.mp (mem_filter.mp hp).1).1))
      · intro p hp q hq h
        have same : 1+p=1+q := (pure_label p hp).trans ((congrArg (fun e : ℕ => 2^e) h).trans (pure_label q hq).symm)
        omega
    _ = V+1 := card_range _
  have leaves : L.card ≤ c + (V+1) := by
    have covers : L ⊆ A∪Q := by
      intro p hp
      by_cases hk : k p=1
      · exact mem_union_right _ (mem_filter.mpr ⟨hp,hk⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hp).1,hk⟩)
    exact (card_le_card covers).trans ((card_union_le ..).trans (Nat.add_le_add charge clean))
  have covers : (T.filter fun p => k p≠1 ∨ (C p).card≠1) ⊆ (A∪L)∪B := by
    intro p hp
    obtain ⟨hT,h⟩ := mem_filter.mp hp
    rcases h with hk | hc
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hT,hk⟩))
    · by_cases hl : (C p).card=0
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hT,hl⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hT,by omega⟩)
  have u := card_union_le (A∪L) B
  have u' := card_union_le A L
  have cover := card_le_card covers
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H1_R1.Forest

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H1_R1.Forest
open Finset


/-- Unbounded cardinality forces arbitrarily large reachable labels above a single fixed start.
Each entire pure finite run uses the children and multipliers of a single original row. -/
theorem unbounded_clean_orbit {ι : Type*} (c V : ℕ) (cpos : 0 < c)
    (T : ι → Finset ℕ) (C : ι → ℕ → Finset ℕ) (k v : ι → ℕ → ℕ)
    (child : ∀ i s, s ∈ T i → ∀ r ∈ C i s, r ∈ T i ∧ r < s)
    (dis : ∀ i, (T i : Set ℕ).PairwiseDisjoint (C i))
    (pos : ∀ i s, s ∈ T i → 1 ≤ k i s) (budget : ∀ i, (∏ s ∈ T i,k i s) ∣ c)
    (cap : ∀ i s, s ∈ T i → v i s ≤ V)
    (shape : ∀ i s, s ∈ T i → 1+s=2^(v i s)*k i s*∏ r ∈ C i s,r)
    (large : ∀ M : ℕ, ∃ i, M < (T i).card) :
    ∃ r : ℕ, ∀ K : ℕ, ∃ i y, Relation.ReflTransGen ((fun (linkSet : Finset ℕ) (linkChildren : ℕ → Finset ℕ) (linkCharge : ℕ → ℕ) (linkLow linkHigh : ℕ) => linkLow ∈ linkSet ∧ linkHigh ∈ linkSet ∧ linkCharge linkHigh = 1 ∧ linkChildren linkHigh = {linkLow}) (T i) (C i) (k i)) r y ∧ K < y := by
  classical
  let edge := fun i => (fun (linkSet : Finset ℕ) (linkChildren : ℕ → Finset ℕ) (linkCharge : ℕ → ℕ) (linkLow linkHigh : ℕ) => linkLow ∈ linkSet ∧ linkHigh ∈ linkSet ∧ linkCharge linkHigh = 1 ∧ linkChildren linkHigh = {linkLow}) (T i) (C i) (k i)
  by_contra! stopped
  have orbit (r : ℕ) : ∃ K : ℕ, ∀ i y, Relation.ReflTransGen (edge i) r y → y ≤ K := by
    obtain ⟨K,hK⟩ := stopped r
    exact ⟨K,fun i y path => (hK i y path)⟩
  let step := fun B : ℕ => 2^V * c * (B+1)^(B+1)
  obtain ⟨N,hN⟩ := bounded_indexed_growth edge orbit step (3*c+2*(V+1))
  obtain ⟨i,gt⟩ := large (N+1)
  let E := (T i).filter (fun s => k i s ≠ 1 ∨ (C i s).card ≠ 1)
  have cnt := tree_exception_count (T i) (C i) (k i) (v i) c V cpos
    (fun s hs r hr => (child i s hs r hr).1) (dis i) (pos i) (budget i) (cap i) (shape i)
  have back : ∀ s ∈ T i, s ∉ E → ∃ r ∈ T i, r < s ∧ edge i r s := by
    intro s hs ns
    have neg : ¬(k i s ≠ 1 ∨ (C i s).card ≠ 1) := fun bad => ns (mem_filter.mpr ⟨hs,bad⟩)
    have one := not_not.mp (fun bad => neg (Or.inl bad))
    obtain ⟨r,hr⟩ := card_eq_one.mp (not_not.mp (fun bad => neg (Or.inr bad)))
    obtain ⟨rt,lt⟩ := child i s hs r (hr ▸ mem_singleton_self _)
    exact ⟨r,rt,lt,rt,hs,one,hr⟩
  have grow : ∀ s ∈ E, ∀ B, (∀ y ∈ T i, y < s → y ≤ B) → s ≤ step B := by
    intro s se B small
    have st := (mem_filter.mp se).1
    have cc (r) (rc : r ∈ C i s) : r ≤ B := small r (child i s st r rc).1 (child i s st r rc).2
    have inc : C i s ⊆ range (B+1) := fun r rc => mem_range.mpr (Nat.lt_succ_of_le (cc r rc))
    have card : (C i s).card ≤ B+1 := by simpa only [card_range] using card_le_card inc
    have product : (∏ r ∈ C i s, r) ≤ (B+1)^(B+1) := calc
      _ ≤ ∏ _r ∈ C i s, (B+1) := prod_le_prod' fun r rc => (cc r rc).trans (Nat.le_succ _)
      _ = (B+1)^(C i s).card := prod_const _
      _ ≤ _ := Nat.pow_le_pow_right (by omega) card
    have ks : k i s ≤ c := Nat.le_of_dvd cpos ((dvd_prod_of_mem (k i) st).trans (budget i))
    exact (show s ≤ 1+s from Nat.le_add_left ..).trans ((shape i s st) ▸ Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (cap i s st)) ks) product)
  have bound := hN i (T i) E (filter_subset ..) cnt back grow
  have sub : T i ⊆ range (N+1) := fun r hr => mem_range.mpr (Nat.lt_succ_of_le (bound r hr))
  have le := card_le_card sub
  rw [card_range] at le
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H1_R1.Forest

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H1_R1.Forest
open Relation

/-- Finite branching turns unbounded reachable heights into a ray. -/
theorem bounded_reachable_of_no_ray {α : Type*} (r : α → α → Prop) (height : α → ℕ)
    (succs : α → Finset α) (finiteBranch : ∀ x y, r x y → y ∈ succs x) (start : α)
    (noRay : ¬∃ f : ℕ → α, f 0 = start ∧ ∀ n, r (f n) (f (n+1))) :
    ∃ K : ℕ, ∀ y, ReflTransGen r start y → height y ≤ K := by
  classical
  let Good (x : α) := ¬∃ K : ℕ, ∀ y, ReflTransGen r x y → height y ≤ K
  by_contra initial
  change Good start at initial
  have extend {x : α} (good : Good x) : ∃ y, r x y ∧ Good y := by
    by_contra! stuck
    have bounds (y : α) : ∃ B : ℕ, ∀ z, r x y → ReflTransGen r y z → height z ≤ B := by
      by_cases edge : r x y
      · have b := stuck y edge
        simp only [Good,not_not] at b
        obtain ⟨B,hB⟩ := b
        exact ⟨B, fun z _ => hB z⟩
      · exact ⟨0, fun _ e => (edge e).elim⟩
    choose B hB using bounds
    apply good
    refine ⟨max (height x) ((succs x).sup B), ?_⟩
    intro z hz
    rcases hz.cases_head with rfl | ⟨y,xy,yz⟩
    · exact le_max_left _ _
    · exact ((hB y z xy yz).trans (Finset.le_sup (finiteBranch x y xy))).trans (le_max_right _ _)
  let step (x : {x // Good x}) : {x // Good x} :=
    ⟨(extend x.property).choose,(extend x.property).choose_spec.2⟩
  let path : ℕ → {x // Good x} := Nat.rec ⟨start,initial⟩ (fun _ x => step x)
  exact noRay ⟨fun i => (path i).1,rfl,fun i => (extend (path i).property).choose_spec.1⟩


end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H1_R1.Forest

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H1_R1.Forest
open Relation

/-- An unbounded union of fixed-root row orbits admits a ray each of whose prefixes
is realized within a single row. -/
theorem physical_ray_of_row_orbits {ι : Type*} (row : ι → ℕ → ℕ → Prop) (V r : ℕ)
    (edge : ∀ i x y, row i x y → (fun (linkCap linkLow linkHigh : ℕ) => Nat.Prime linkLow ∧ Nat.Prime linkHigh ∧ linkLow < linkHigh ∧ ∃ linkExp : ℕ, 1 ≤ linkExp ∧ linkExp ≤ linkCap ∧ linkHigh + 1 = 2 ^ linkExp * linkLow) V x y)
    (large : ∀ K, ∃ i y, ReflTransGen (row i) r y ∧ K < y) :
    ∃ f : ℕ → ℕ, f 0 = r ∧ StrictMono f ∧ (∀ j, (f j).Prime) ∧
      (∀ j, ∃ e, 1 ≤ e ∧ e ≤ V ∧ f (j+1)+1=2^e*f j) ∧
      ∀ L, ∃ i, ∀ j < L, row i (f j) (f (j+1)) := by
  classical
  let Node := ℕ × (ℕ → ℕ)
  let start : Node := (0,fun _ => r)
  let push (s : Node) (y : ℕ) : Node := (s.1+1,Function.update s.2 (s.1+1) y)
  let ok (i : ι) (s : Node) := ∀ j < s.1, row i (s.2 j) (s.2 (j+1))
  let next (s t : Node) := ∃ y, t=push s y ∧ (fun (linkCap linkLow linkHigh : ℕ) => Nat.Prime linkLow ∧ Nat.Prime linkHigh ∧ linkLow < linkHigh ∧ ∃ linkExp : ℕ, 1 ≤ linkExp ∧ linkExp ≤ linkCap ∧ linkHigh + 1 = 2 ^ linkExp * linkLow) V (s.2 s.1) y ∧ ∃ i, ok i t
  have old (s : Node) (y j : ℕ) (hj : j ≤ s.1) : (push s y).2 j = s.2 j :=
    Function.update_of_ne (by omega) _ _
  have last (s : Node) (y : ℕ) : (push s y).2 (s.1+1) = y := Function.update_self ..
  have liftPath {i : ι} {y : ℕ} (path : ReflTransGen (row i) r y) :
      ∃ s, ReflTransGen next start s ∧ s.2 s.1 = y ∧ ok i s := by
    induction path with
    | refl => exact ⟨start,.refl,rfl,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
    | @tail x y _ xy ih =>
      obtain ⟨s,hs,hx,eligible⟩ := ih
      have eligible' : ok i (push s y) := by
        intro j hj
        change j < s.1+1 at hj
        by_cases eq : j=s.1
        · subst j
          rw [old _ _ _ le_rfl,last,hx]
          exact xy
        · rw [old _ _ _ (by omega),old _ _ _ (by omega)]
          exact eligible j (by omega)
      refine ⟨push s y,hs.tail ⟨y,rfl,hx ▸ edge i x y xy,i,eligible'⟩,last _ _,eligible'⟩
  let kids (s : Node) := (Finset.Icc 1 V).image (fun e => push s (2^e*s.2 s.1-1))
  have kid (s t : Node) (h : next s t) : t ∈ kids s := by
    obtain ⟨y,rfl,⟨_,_,_,e,leV,geV,eq⟩,_⟩ := h
    exact Finset.mem_image.mpr ⟨e,Finset.mem_Icc.mpr ⟨leV,geV⟩,congrArg (push s) (by omega)⟩
  obtain ⟨g,gs,steps⟩ : ∃ g : ℕ → Node, g 0 = start ∧ ∀ n, next (g n) (g (n+1)) := by
    by_contra no
    obtain ⟨K,lim⟩ := bounded_reachable_of_no_ray next (fun s => s.2 s.1) kids kid start no
    obtain ⟨i,y,hy,gt⟩ := large K
    obtain ⟨s,hs,eq,_⟩ := liftPath hy
    exact gt.not_ge (eq ▸ lim s hs)
  have len (n : ℕ) : (g n).1=n := by
    induction n with
    | zero => rw [gs]
    | succ n ih =>
      obtain ⟨y,h,_,_⟩ := steps n
      rw [h]; exact congrArg Nat.succ ih
  let f (n : ℕ) := (g n).2 n
  have stable {j L : ℕ} (le : j ≤ L) : (g L).2 j = f j := by
    induction L, le using Nat.le_induction with
    | base => rfl
    | succ L h ih =>
      obtain ⟨y,eq,_⟩ := steps L
      rw [eq,old _ _ _ (by simpa only [len] using h)]
      exact ih
  have physical (L : ℕ) : ∃ i, ∀ j < L, row i (f j) (f (j+1)) := by
    cases L with
    | zero =>
      obtain ⟨i,_,_,_⟩ := large 0
      exact ⟨i,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
    | succ L =>
      obtain ⟨_,_,_,i,hi⟩ := steps L
      refine ⟨i,fun j hj => ?_⟩
      have v := hi j (by simpa only [len] using hj)
      rwa [stable (by omega : j ≤ L+1),stable (by omega : j+1 ≤ L+1)] at v
  have each (j : ℕ) : (fun (linkCap linkLow linkHigh : ℕ) => Nat.Prime linkLow ∧ Nat.Prime linkHigh ∧ linkLow < linkHigh ∧ ∃ linkExp : ℕ, 1 ≤ linkExp ∧ linkExp ≤ linkCap ∧ linkHigh + 1 = 2 ^ linkExp * linkLow) V (f j) (f (j+1)) := by
    obtain ⟨i,hi⟩ := physical (j+1)
    exact edge i _ _ (hi j (Nat.lt_succ_self j))
  exact ⟨f,by simp [f,gs,start],strictMono_nat_of_lt_succ (fun j => (each j).2.2.1),
    fun j => (each j).1,fun j => (each j).2.2.2,physical⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H1_R1.Forest

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H1_R1.Forest
open Finset

/-- If fixed-budget, capped finite forests have unbounded cardinality, one strictly increasing
prime ray has every finite prefix realized by the clean child edges of a single actual row. -/
theorem unbounded_forest_physical_ray {ι : Type*} (c V : ℕ) (cpos : 0 < c)
    (T : ι → Finset ℕ) (C : ι → ℕ → Finset ℕ) (k v : ι → ℕ → ℕ)
    (prime : ∀ i s, s ∈ T i → s.Prime)
    (child : ∀ i s, s ∈ T i → ∀ r ∈ C i s, r ∈ T i ∧ r < s)
    (dis : ∀ i, (T i : Set ℕ).PairwiseDisjoint (C i))
    (pos : ∀ i s, s ∈ T i → 1 ≤ k i s) (budget : ∀ i, (∏ s ∈ T i,k i s) ∣ c)
    (exp : ∀ i s, s ∈ T i → 1 ≤ v i s ∧ v i s ≤ V)
    (shape : ∀ i s, s ∈ T i → 1+s=2^(v i s)*k i s*∏ r ∈ C i s,r)
    (large : ∀ M : ℕ, ∃ i, M < (T i).card) :
    ∃ f e : ℕ → ℕ, StrictMono f ∧ (∀ j, (f j).Prime) ∧
      (∀ j, 1 ≤ e j ∧ e j ≤ V ∧ f (j+1)+1=2^(e j)*f j) ∧
      ∀ L, ∃ i, ∀ j < L, (fun (linkSet : Finset ℕ) (linkChildren : ℕ → Finset ℕ) (linkCharge : ℕ → ℕ) (linkLow linkHigh : ℕ) => linkLow ∈ linkSet ∧ linkHigh ∈ linkSet ∧ linkCharge linkHigh = 1 ∧ linkChildren linkHigh = {linkLow}) (T i) (C i) (k i) (f j) (f (j+1)) := by
  let row := fun i => (fun (linkSet : Finset ℕ) (linkChildren : ℕ → Finset ℕ) (linkCharge : ℕ → ℕ) (linkLow linkHigh : ℕ) => linkLow ∈ linkSet ∧ linkHigh ∈ linkSet ∧ linkCharge linkHigh = 1 ∧ linkChildren linkHigh = {linkLow}) (T i) (C i) (k i)
  have edge (i x y) (cl : row i x y) : (fun (linkCap linkLow linkHigh : ℕ) => Nat.Prime linkLow ∧ Nat.Prime linkHigh ∧ linkLow < linkHigh ∧ ∃ linkExp : ℕ, 1 ≤ linkExp ∧ linkExp ≤ linkCap ∧ linkHigh + 1 = 2 ^ linkExp * linkLow) V x y := by
    obtain ⟨xt,yt,one,single⟩ := cl
    obtain ⟨_,lt⟩ := child i y yt x (single ▸ mem_singleton_self _)
    refine ⟨prime i x xt,prime i y yt,lt,v i y,(exp i y yt).1,(exp i y yt).2,?_⟩
    simpa only [Nat.add_comm 1,single,prod_singleton,one,mul_one] using shape i y yt
  obtain ⟨r,unbounded⟩ := unbounded_clean_orbit c V cpos T C k v child dis pos budget
    (fun i s hs => (exp i s hs).2) shape large
  obtain ⟨f,_,mono,pr,step,simultaneous⟩ := physical_ray_of_row_orbits row V r edge unbounded
  choose e he using step
  exact ⟨f,e,mono,pr,he,simultaneous⟩


end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H1_R1.Forest

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H1_R1.Physical
open Finset

/-- A bound on the lesser of the exponent and the number of larger labels suffices to
extract a bounded-exponent ray with each finite prefix occurring in one original row. -/
theorem trim_forest_physical_ray {ι : Type*} (c K : ℕ) (cpos : 0 < c)
    (T : ι → Finset ℕ) (C : ι → ℕ → Finset ℕ) (k : ι → ℕ → ℕ) (v : ℕ → ℕ)
    (prime : ∀ i s, s ∈ T i → s.Prime)
    (child : ∀ i s, s ∈ T i → ∀ r ∈ C i s, r ∈ T i ∧ r < s)
    (dis : ∀ i, (T i : Set ℕ).PairwiseDisjoint (C i))
    (pos : ∀ i s, s ∈ T i → 1 ≤ k i s) (budget : ∀ i, (∏ s ∈ T i, k i s) ∣ c)
    (expPos : ∀ i s, s ∈ T i → 1 ≤ v s)
    (shape : ∀ i s, s ∈ T i → 1+s = 2^(v s)*k i s*∏ r ∈ C i s, r)
    (price : ∀ i s, s ∈ T i → min (v s) (((T i).filter (s < ·)).card) ≤ K)
    (large : ∀ M : ℕ, ∃ i, M < (T i).card) :
    ∃ f e : ℕ → ℕ, StrictMono f ∧ (∀ j, (f j).Prime) ∧
      (∀ j, 1 ≤ e j ∧ e j ≤ K ∧ f (j+1)+1 = 2^(e j)*f j) ∧
      ∀ L, ∃ i, (∀ j ≤ L, f j ∈ T i) ∧
        ∀ j < L, (fun (linkSet : Finset ℕ) (linkChildren : ℕ → Finset ℕ) (linkCharge : ℕ → ℕ) (linkLow linkHigh : ℕ) => linkLow ∈ linkSet ∧ linkHigh ∈ linkSet ∧ linkCharge linkHigh = 1 ∧ linkChildren linkHigh = {linkLow}) (T i) (C i) (k i) (f j) (f (j+1)) := by
  classical
  choose A sub closed cap cards using fun i => ranked_prefix v K (price i)
  have inside (i : ι) (s : ℕ) (hs : s ∈ A i) (r : ℕ) (hr : r ∈ C i s) : r ∈ A i ∧ r < s := by
    obtain ⟨rt,lt⟩ := child i s (sub i hs) r hr
    exact ⟨closed i s hs r rt lt,lt⟩
  have disA (i : ι) : (A i : Set ℕ).PairwiseDisjoint (C i) := by
    intro s hs r hr ne
    exact dis i (sub i hs) (sub i hr) ne
  have budA (i : ι) : (∏ s ∈ A i, k i s) ∣ c :=
    (prod_dvd_prod_of_subset (A i) (T i) (k i) (sub i)).trans (budget i)
  have largeA (M : ℕ) : ∃ i, M < (A i).card := by
    obtain ⟨i, hi⟩ := large (M+(K+1))
    exact ⟨i, by have := cards i; omega⟩
  obtain ⟨f,e,mono,pr,edges,realized⟩ :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H1_R1.Forest.unbounded_forest_physical_ray c K cpos A C k (fun _ => v)
      (fun i s h => prime i s (sub i h)) inside disA (fun i s h => pos i s (sub i h)) budA
      (fun i s h => ⟨expPos i s (sub i h),cap i s h⟩) (fun i s h => shape i s (sub i h)) largeA
  refine ⟨f,e,mono,pr,edges,?_⟩
  intro L
  obtain ⟨i, hi⟩ := realized (L+1)
  refine ⟨i,fun j hj => sub i (hi j (by omega)).1,?_⟩
  intro j hj
  obtain ⟨x,y,one,single⟩ := hi j (by omega)
  exact ⟨sub i x,sub i y,one,single⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H1_R1.Physical

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H1_R1.Affine

/-- Along a strictly increasing chain of primes, a repeated residue modulo the first
prime can be traced back through the recurrence to a second multiple of that prime. -/
theorem affine_shift_prime_chain_length (f : ℕ → ℕ) (B : ℕ) {L A : ℕ} (cop : Nat.Coprime A (f 0))
    (prime : ∀ j ≤ L, (f j).Prime) (chain : ∀ j < L, f (j+1)+B = A*f j)
    (grow : ∀ j < L, f j < f (j+1)) : L < f 0 := by
  have increasing (j : ℕ) (hj : j ≤ L) : f 0 + j ≤ f j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have old := ih (by omega)
      have step := grow j (by omega)
      omega
  have distinct (j k : ℕ) (jk : j < k) (kL : k ≤ L) : ¬ f j ≡ f k [MOD f 0] := by
    induction j generalizing k with
    | zero =>
      intro same
      have zero : f 0 ≡ 0 [MOD f 0] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
      have dvd := Nat.modEq_zero_iff_dvd.mp (same.symm.trans zero)
      have eq := (Nat.prime_dvd_prime_iff_eq (prime 0 (Nat.zero_le _)) (prime k kL)).mp dvd
      have bound := increasing k kL
      omega
    | succ j ih =>
      cases k with
      | zero => omega
      | succ k =>
        intro same
        apply ih k (by omega) (by omega)
        apply Nat.ModEq.cancel_left_of_coprime cop.symm
        rw [← chain j (by omega), ← chain k (by omega)]
        exact same.add_right B
  by_contra! long
  let residue (i : Fin (f 0+1)) : Fin (f 0) :=
    ⟨f i.val % f 0, Nat.mod_lt _ (prime 0 (Nat.zero_le _)).pos⟩
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt residue (by simp)
  have different : i.val ≠ j.val := fun h => ne (Fin.ext h)
  have same : f i.val ≡ f j.val [MOD f 0] := congrArg Fin.val eq
  rcases lt_or_gt_of_ne different with lt | gt
  · exact distinct _ _ lt (by have := j.isLt; omega) same
  · exact distinct _ _ gt (by have := i.isLt; omega) same.symm

theorem affine_prime_chain_length (f : ℕ → ℕ) {L A : ℕ} (cop : Nat.Coprime A (f 0))
    (prime : ∀ j ≤ L, (f j).Prime) (chain : ∀ j < L, f (j+1)+1 = A*f j)
    (grow : ∀ j < L, f j < f (j+1)) : L < f 0 :=
  affine_shift_prime_chain_length f 1 cop prime chain grow

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H1_R1.Affine

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H1_R1.Periodic

/-- An infinite prime orbit with positive binary exponents cannot have an eventually
periodic exponent sequence. A full period acts on all its endpoints by the same
affine recurrence. -/
theorem no_eventually_periodic_exponents {f u : ℕ→ℕ} (prime : ∀j,(f j).Prime)
    (positive : ∀j,0 < u j) (step : ∀j,f (j+1)+1=2^(u j)*f j) :
    ¬ ∃ start k : ℕ, 0 < k ∧ ∀j≥start, u (j+k)=u j := by
  rintro ⟨start,k,kpos,period⟩
  have growing (j : ℕ) : f j < f (j+1) := by
    have two : 2≤2^(u j) := by
      simpa using Nat.pow_le_pow_right (by decide : 0<2) (positive j)
    have := Nat.mul_le_mul_right (f j) two
    have := (prime j).two_le
    have := step j
    omega
  let s := start+1
  have odd : Odd (f s) := (prime s).odd_of_ne_two (by
    have := (prime start).two_le
    have := growing start
    dsimp [s]
    omega)
  have along (b t : ℕ) : u (s+b*k+t)=u (s+t) := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [show s+(b+1)*k+t=(s+b*k+t)+k by ring,
        period _ (by dsimp [s]; omega),ih]
  have block (t : ℕ) : ∃ h off : ℕ,
      ∀ b : ℕ, f (s+b*k+t)+off = 2^h*f (s+b*k) := by
    induction t with
    | zero => exact ⟨0,0,by simp⟩
    | succ t ih =>
      obtain ⟨h,off,blockAt⟩ := ih
      refine ⟨u (s+t)+h,1+2^(u (s+t))*off,?_⟩
      intro b
      have edge := step (s+b*k+t)
      rw [along b t] at edge
      calc
        f (s+b*k+(t+1))+(1+2^(u (s+t))*off) =
            (f (s+b*k+t+1)+1)+2^(u (s+t))*off := by simp [Nat.add_assoc]
        _ = 2^(u (s+t))*(f (s+b*k+t)+off) := by rw [edge,Nat.mul_add]
        _ = 2^(u (s+t)+h)*f (s+b*k) := by rw [blockAt b,pow_add,Nat.mul_assoc]
  obtain ⟨h,off,full⟩ := block k
  let g (b : ℕ) := f (s+b*k)
  have cop : Nat.Coprime (2^h) (g 0) := by
    simpa [g] using (Nat.coprime_two_left.mpr odd).pow_left h
  have index (b : ℕ) : s+(b+1)*k=s+b*k+k := by ring
  have imposs := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H1_R1.Affine.affine_shift_prime_chain_length g off (L:=g 0) cop
    (fun b _ => prime _)
    (fun b _ => by simpa [g,index] using full b)
    (fun b _ => by
      change f (s+b*k) < f (s+(b+1)*k)
      apply strictMono_nat_of_lt_succ growing
      rw [index]
      omega)
  exact lt_irrefl _ imposs

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H1_R1.Periodic

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H1_R1.Forest

private theorem phase_power (e : ℕ) : 2^e ≡ 2^(e%4) [MOD 15] := by
  calc
    2^e = (2^4)^(e/4)*2^(e%4) := by rw [← pow_mul, ← pow_add]; congr 1; omega
    _ ≡ 1^(e/4)*2^(e%4) [MOD 15] :=
      ((show 2^4 ≡ 1 [MOD 15] by decide).pow (e/4)).mul_right _
    _ = _ := by simp

private theorem phase_vertex {a b e : ℕ} (pa : a.Prime) (pb : b.Prime)
    (la : 5 < a) (lb : 5 < b) (step : b+1 = 2^e*a) :
    b%15=1 ∨ b%15=7 ∨ b%15=13 := by
  have clean {r : ℕ} (pr : r.Prime) (lo : 2 < r) (hi : r≤5) :
      ¬ r∣b ∧ ¬ r∣b+1 := by
    constructor
    · intro h; have := (Nat.prime_dvd_prime_iff_eq pr pb).mp h; omega
    · rw [step]; intro h
      rcases pr.dvd_mul.mp h with h | h
      · have := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow h)
        omega
      · have := (Nat.prime_dvd_prime_iff_eq pr pa).mp h; omega
  obtain ⟨b3,b3'⟩ := clean (by decide : Nat.Prime 3) (by decide) (by decide)
  obtain ⟨b5,b5'⟩ := clean (by decide : Nat.Prime 5) (by decide) (by decide)
  omega

/-- The four transitions remaining in the mod-five table of PR #61692 after
    both endpoints and their successors avoid divisibility by three and five. -/
private theorem phase_edge {a b e : ℕ}
    (u : a%15=1 ∨ a%15=7 ∨ a%15=13) (v : b%15=1 ∨ b%15=7 ∨ b%15=13)
    (step : b+1 = 2^e*a) :
    (a%15=1 ∧ b%15=1 ∧ e%4=1) ∨ (a%15=1 ∧ b%15=7 ∧ e%4=3) ∨
      (a%15=7 ∧ b%15=13 ∧ e%4=1) ∨ (a%15=13 ∧ b%15=13 ∧ e%4=3) := by
  have congr := (phase_power e).mul_right a
  rw [←step] at congr
  have eq : (b%15+1)%15=(2^(e%4)*(a%15))%15 := by
    calc (b%15+1)%15 = (b+1)%15 := by simp
         _ = (2^(e%4)*a)%15 := congr
         _ = _ := by simp
  rcases (show e%4=0 ∨ e%4=1 ∨ e%4=2 ∨ e%4=3 by omega) with j|j|j|j <;>
    rcases u with x|x|x <;> rcases v with y|y|y <;>
    rw [j,x,y] at eq ⊢ <;> first | decide | norm_num at eq

/-- An infinite increasing dyadic unary prime chain has a single stable
    residue class, with its associated exponent class, on an entire tail. -/
theorem eventual_mod_fifteen {f e : ℕ → ℕ} (inc : StrictMono f)
    (pr : ∀ i, (f i).Prime) (step : ∀ i, f (i+1)+1 = 2^(e i)*f i) :
    ∃ J, (∀ i ≥ J, f i%15=1 ∧ e i%4=1) ∨
      (∀ i ≥ J, f i%15=13 ∧ e i%4=3) := by
  have vertex (i : ℕ) (hi : 7 ≤ i) : f i%15=1 ∨ f i%15=7 ∨ f i%15=13 := by
    cases i with
    | zero => omega
    | succ i =>
      have h : i ≤ f i := inc.id_le i
      have h' : i+1 ≤ f (i+1) := inc.id_le (i+1)
      exact phase_vertex (pr i) (pr (i+1)) (by omega) (by omega) (step i)
  have edges (i : ℕ) (hi : 7 ≤ i) := phase_edge (vertex i hi) (vertex (i+1) (by omega)) (step i)
  by_cases enter : ∃ i ≥ 7, f i%15=13
  · obtain ⟨J, hJ, start⟩ := enter
    have stay (i : ℕ) (hi : J ≤ i) : f i%15=13 := by
      induction i, hi using Nat.le_induction with
      | base => exact start
      | succ i hi ih => have := edges i (by omega); omega
    refine ⟨J, Or.inr fun i hi => ⟨stay i hi, ?_⟩⟩
    have := stay i hi
    have := edges i (by omega)
    omega
  · have avoid (i : ℕ) (hi : 7 ≤ i) : f i%15≠13 := fun h => enter ⟨i,hi,h⟩
    have ones (i : ℕ) (hi : 7 ≤ i) : f i%15=1 := by
      have := avoid i hi
      have := avoid (i+1) (by omega)
      have := edges i hi
      omega
    refine ⟨7, Or.inl fun i hi => ⟨ones i hi, ?_⟩⟩
    have := ones (i+1) (by omega)
    have := edges i hi
    omega

private theorem residue_recurs_large (e : ℕ → ℕ) {r N : ℕ} (hr : r < 4)
    (residue : ∀ i ≥ N, e i % 4 = r)
    (aper : ∀ N d : ℕ, 0 < d → ∃ i ≥ N, e (i+d) ≠ e i) :
    ∀ K : ℕ, ∃ i ≥ K, r+4 ≤ e i := by
  intro K
  by_contra! short
  obtain ⟨i,hi,ne⟩ := aper (max N K) 1 (by decide)
  have hN := (le_max_left N K).trans hi
  have hK := (le_max_right N K).trans hi
  have r0 := residue i hN
  have r1 := residue (i+1) (by omega)
  have b0 := short i hK
  have b1 := short (i+1) (by omega)
  omega

/-- Combining the residue phases with the qualitative failure of eventual
    periodicity from PR #50151 forces recurrent large exponents in each phase. -/
theorem aperiodic_mod_fifteen {f e : ℕ → ℕ} (inc : StrictMono f)
    (pr : ∀ i, (f i).Prime) (step : ∀ i, f (i+1)+1 = 2^(e i)*f i)
    (aper : ∀ N d : ℕ, 0 < d → ∃ i ≥ N, e (i+d) ≠ e i) :
    ∃ J, ((∀ i ≥ J, f i%15=1 ∧ e i%4=1) ∧ (∀ N, ∃ i ≥ N, 5 ≤ e i)) ∨
      ((∀ i ≥ J, f i%15=13 ∧ e i%4=3) ∧ (∀ N, ∃ i ≥ N, 7 ≤ e i)) := by
  obtain ⟨J, h|h⟩ := eventual_mod_fifteen inc pr step
  · exact ⟨J, Or.inl ⟨h, residue_recurs_large e (by decide : 1<4) (fun i hi => (h i hi).2) aper⟩⟩
  · exact ⟨J, Or.inr ⟨h, residue_recurs_large e (by decide : 3<4) (fun i hi => (h i hi).2) aper⟩⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H1_R1.Forest

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H1_R1.Forest

/-- A prime greater than seven and its successor along a pure chain avoid
    divisibility by seven. Exponents divisible by three then decrement the
    label modulo seven and cannot occupy five consecutive edges. -/
theorem five_edges_escape_mod_three {f e : ℕ → ℕ} (inc : StrictMono f)
    (pr : ∀ i, (f i).Prime) (step : ∀ i, f (i+1)+1 = 2^(e i)*f i)
    (i : ℕ) (hi : 9 ≤ i) : ∃ j<5, e (i+j)%3≠0 := by
  have no7 (k : ℕ) (hk : 8 ≤ k) : ¬7∣f k := by
    intro div
    have equal := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) (pr k)).mp div
    have : k ≤ f k := inc.id_le k
    omega
  have capped : f i%7≤5 := by
    cases i with
    | zero => omega
    | succ t =>
      have nn : ¬7∣f (t+1)+1 := by
        rw [step t]
        intro div
        have pp : Nat.Prime 7 := by decide
        rcases pp.dvd_mul.mp div with left|right
        · exact (by decide : ¬7∣2) (pp.dvd_of_dvd_pow left)
        · exact no7 t (by omega) right
      omega
  by_contra! stuck
  have advance (j : ℕ) (h : j≤5) : (f (i+j)+j)%7=f i%7 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have val := stuck j (by omega)
      obtain ⟨v,hv⟩ := Nat.dvd_of_mod_eq_zero val
      have powOne : 2^(e (i+j)) ≡ 1 [MOD 7] := by
        rw [hv,pow_mul]
        simpa only [one_pow] using (show 2^3 ≡ 1 [MOD 7] by decide).pow v
      have row := step (i+j)
      calc
        (f (i+(j+1))+(j+1))%7 = (f ((i+j)+1)+1+j)%7 := by rw [Nat.add_assoc i j 1]; congr 1; omega
        _ = (2^(e (i+j))*f (i+j)+j)%7 := by rw [row]
        _ = (f (i+j)+j)%7 := by
          change 2^(e (i+j))*f (i+j)+j ≡ f (i+j)+j [MOD 7]
          simpa only [Nat.one_mul] using (powOne.mul_right (f (i+j))).add_right j
        _ = _ := ih (by omega)
  have hit := advance _ capped
  have divides : 7 ∣ f (i+f i%7) := by omega
  exact no7 _ (by omega) divides

theorem five_edges_large_in_thirteen_phase {f e : ℕ → ℕ} (inc : StrictMono f)
    (pr : ∀ i, (f i).Prime) (step : ∀ i, f (i+1)+1 = 2^(e i)*f i)
    {J : ℕ} (phase : ∀ i ≥ J, e i%4=3) (i : ℕ) (hi : max 9 J ≤ i) :
    ∃ j<5, 7 ≤ e (i+j) := by
  obtain ⟨j,jl,nz⟩ := five_edges_escape_mod_three inc pr step i (by omega)
  have := phase (i+j) (by omega)
  exact ⟨j,jl,by omega⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H1_R1.Forest

/- Large descendant sets at fixed odd core produce either unbounded local
valuation at unbounded upper rank, or a nonperiodic prime chain whose finite
prefixes occur in arbitrarily large physical rows. The periodic obstruction
uses the affine-iteration method from PR #50151. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H1_R1
open Finset
open scoped Classical

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀z∈c.primeFactors,2 ≤ c.factorization z) →
    let row := fun (a : ℕ) (S : Finset ℕ) (w q p r : ℕ) =>
      let b := 2^a*c
      let u := ∏z∈b.primeFactors,(1+z^b.factorization z)
      5 ≤ a ∧ 5 ≤ S.card ∧ S⊆Icc 3 u ∧ (∀z∈S,z.Prime ∧ ¬z∣b) ∧
      u*(∏z∈S,(1+z))=2*b*(∏z∈S,z) ∧ w∈S ∧ w∣2^a+1 ∧ q∈S ∧ q∣1+w ∧
      p∈S ∧ r∈S ∧ p≠r ∧ (∃t∈S,t≠p ∧ t≠r ∧ 2*p*r*t∣1+q)
    let tree := fun (S : Finset ℕ) (p r : ℕ) =>
      S.filter (Relation.ReflTransGen (fun s l : ℕ => l∈S ∧ l < s ∧ l∣1+s) (min p r))
    ¬ ∃ (V : ℕ) (f e : ℕ → ℕ), StrictMono f ∧ (∀j,(f j).Prime) ∧
      (∀j,1 ≤ e j ∧ e j ≤ V ∧ f (j+1)+1=2^(e j)*f j) ∧
      (∀ N d : ℕ, 0 < d → ∃j≥N, e (j+d)≠e j) ∧
      (∃ J : ℕ,
        ((∀j≥J, f j%15=1 ∧ e j%4=1) ∧ (∀N:ℕ, ∃j≥N,5 ≤ e j)) ∨
        ((∀j≥J, f j%15=13 ∧ e j%4=3) ∧ (∀i≥J, ∃j<5,7 ≤ e (i+j)))) ∧
      ∀L : ℕ, ∃ a S w q p r, row a S w q p r ∧
        (∀j ≤ L,f j∈tree S p r) ∧
        ∀j < L,∀z∈S,z∣1+f (j+1) ↔ z=f j

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀z∈c.primeFactors,2 ≤ c.factorization z) → ∃K : ℕ,
    let row := fun (a : ℕ) (S : Finset ℕ) (w q p r : ℕ) =>
      let b := 2^a*c
      let u := ∏z∈b.primeFactors,(1+z^b.factorization z)
      5 ≤ a ∧ 5 ≤ S.card ∧ S⊆Icc 3 u ∧ (∀z∈S,z.Prime ∧ ¬z∣b) ∧
      u*(∏z∈S,(1+z))=2*b*(∏z∈S,z) ∧ w∈S ∧ w∣2^a+1 ∧ q∈S ∧ q∣1+w ∧
      p∈S ∧ r∈S ∧ p≠r ∧ (∃t∈S,t≠p ∧ t≠r ∧ 2*p*r*t∣1+q)
    let tree := fun (S : Finset ℕ) (p r : ℕ) =>
      S.filter (Relation.ReflTransGen (fun s l : ℕ => l∈S ∧ l < s ∧ l∣1+s) (min p r))
    ∀a S w q p r, row a S w q p r →
      let T := tree S p r
      ∀s∈T, min ((1+s).factorization 2) ((T.filter (s < ·)).card) ≤ K

theorem card_branches_to_target (noRay : H1) (rankPrice : H2) : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1.H1 := by
  classical
  intro c co thick
  obtain ⟨K,hK⟩ := rankPrice c co thick
  let row := fun (a : ℕ) (S : Finset ℕ) (w q p r : ℕ) =>
    let b := 2^a*c
    let u := ∏z∈b.primeFactors,(1+z^b.factorization z)
    5 ≤ a ∧ 5 ≤ S.card ∧ S⊆Icc 3 u ∧ (∀z∈S,z.Prime ∧ ¬z∣b) ∧
    u*(∏z∈S,(1+z))=2*b*(∏z∈S,z) ∧ w∈S ∧ w∣2^a+1 ∧ q∈S ∧ q∣1+w ∧
    p∈S ∧ r∈S ∧ p≠r ∧ (∃t∈S,t≠p ∧ t≠r ∧ 2*p*r*t∣1+q)
  let tree := fun (S : Finset ℕ) (p r : ℕ) =>
    S.filter (Relation.ReflTransGen (fun s l : ℕ => l∈S ∧ l < s ∧ l∣1+s) (min p r))
  let I := {T : Finset ℕ // ∃ a S w q p r, row a S w q p r ∧ T=tree S p r}
  choose a S w q p r row_ok tree_eq using fun i : I => i.2
  suffices ∃ M : ℕ, ∀ i : I, i.val.card ≤ M by
    obtain ⟨M,hM⟩ := this
    refine ⟨M,?_⟩
    intro a S b u age card inside spec bal w hw seed q hq link p hp r hr ne triple T
    have ok : row a S w q p r := ⟨age,card,inside,spec,bal,hw,seed,hq,link,hp,hr,ne,triple⟩
    exact hM ⟨T,a,S,w,q,p,r,ok,rfl⟩
  by_contra! large
  let v := fun s : ℕ => (1+s).factorization 2
  have forest (i : I) : ∃ (C : ℕ → Finset ℕ) (k : ℕ → ℕ),
      (∀s∈i.val,s.Prime) ∧ (∀s∈i.val,∀r∈C s,r∈i.val ∧ r < s) ∧
      (i.val:Set ℕ).PairwiseDisjoint C ∧ (∀s∈i.val,1 ≤ k s) ∧ (∏s∈i.val,k s)∣c ∧
      (∀s∈i.val,1 ≤ v s) ∧ (∀s∈i.val,1+s=2^(v s)*k s*(∏r∈C s,r)) := by
    obtain ⟨_,_,inside,spec,bal,_,_,_,_,hp,hr,_⟩ := row_ok i
    have hx : min (p i) (r i) ∈ S i := by
      rcases le_total (p i) (r i) with h|h
      · rwa [min_eq_left h]
      · rwa [min_eq_right h]
    obtain ⟨_,_,_,C,k,ps,child,dis,_,pos,vpos,shift,core⟩ :=
      OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H1_R1.Physical.source_row_tree (S i) co inside spec bal _ hx
    rw [tree_eq i]
    exact ⟨C,k,fun s hs => (ps s hs).1,child,dis,pos,core,vpos,shift⟩
  choose C k prime child dis pos budget vpos shape using forest
  have priced (i : I) : ∀s∈i.val, min (v s) ((i.val.filter (s < ·)).card) ≤ K := by
    rw [tree_eq i]
    exact hK _ _ _ _ _ _ (row_ok i)
  obtain ⟨f,e,inc,pr,steps,seen⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H1_R1.Physical.trim_forest_physical_ray
    c K co.pos (fun i : I => i.val) C k v prime child dis pos budget vpos shape priced large
  have periodic := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H1_R1.Periodic.no_eventually_periodic_exponents pr
    (fun j => (steps j).1) (fun j => (steps j).2.2)
  have aper : ∀ N d : ℕ, 0 < d → ∃j≥N, e (j+d)≠e j := by
    intro N d dp
    by_contra! assumePeriod
    exact periodic ⟨N,d,dp,assumePeriod⟩
  have phases : ∃ J : ℕ,   ((∀j≥J, f j%15=1 ∧ e j%4=1) ∧ (∀N:ℕ, ∃j≥N,5 ≤ e j)) ∨   ((∀j≥J, f j%15=13 ∧ e j%4=3) ∧ (∀i≥J, ∃j<5,7 ≤ e (i+j))) := by
    obtain ⟨J,a|b⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H1_R1.Forest.aperiodic_mod_fifteen inc pr (fun j => (steps j).2.2) aper
    · exact ⟨J,Or.inl a⟩
    · refine ⟨max 9 J,Or.inr ⟨fun j hj => b.1 j (by omega),?_⟩⟩
      exact OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H1_R1.Forest.five_edges_large_in_thirteen_phase inc pr (fun j => (steps j).2.2)
        (fun j hj => (b.1 j hj).2)
  apply noRay c co thick
  refine ⟨K,f,e,inc,pr,steps,aper,phases,?_⟩
  intro L
  obtain ⟨i,allIn,_⟩ := seen L
  refine ⟨a i,S i,w i,q i,p i,r i,row_ok i,?_,?_⟩
  · intro j hj
    change f j ∈ tree (S i) (p i) (r i)
    rw [←tree_eq i]
    exact allIn j hj
  · intro j _ z hz
    obtain ⟨_,_,inside,spec,_⟩ := row_ok i
    have zp := (spec z hz).1
    have lo := (mem_Icc.mp (inside hz)).1
    rw [Nat.add_comm 1 _,(steps j).2.2]
    constructor
    · intro dvd
      rcases zp.dvd_mul.mp dvd with d|d
      · have isTwo := (Nat.prime_dvd_prime_iff_eq zp Nat.prime_two).mp (zp.dvd_of_dvd_pow d)
        omega
      · exact (Nat.prime_dvd_prime_iff_eq zp (pr j)).mp d
    · rintro rfl
      exact Nat.dvd_mul_left _ _

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H1_R1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1.H1 :=
  card_branches_to_target

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1_H1_R1
