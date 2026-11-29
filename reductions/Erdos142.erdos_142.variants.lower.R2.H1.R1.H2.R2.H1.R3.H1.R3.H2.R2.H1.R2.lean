import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R2

/-! For a fixed missing fourth term, progressions in one parity of the
3-adic valuation of their steps are pairwise disjoint. Outside at most L exceptional
endpoints, a bound L on these families gives a cubic estimate by alteration.
Thus cubic excess forces more than L distinct missing endpoints, each supporting
more than L disjoint progressions, simultaneously in every near-extremal row.

The proof of the sparse-endpoint estimate H1 uses the one-color case of
Cross142.alteration by @connoranderson (merged reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2).
The comparison of the total row size to each row also appears in @sarrazola's
sibling reduction. Credit: @perturbedmuffin. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R2_H1_R2
open Finset Erdos142

def H1 : Prop := ∀ (N L : ℕ) (A T : Finset ℕ), T.card ≤ L → 0<N → A ⊆ Icc 1 N →
    (∀ h < 2*N+1, h ∉ T → ∀ b < 2,
      (((range (N+1)).filter (fun d => 0<d ∧ 3*d≤h ∧ h-3*d∈A ∧ h-2*d∈A ∧ h-d∈A)).filter
        (fun d => d.factorization 3%2=b)).card ≤ L) →
    A.card^3 ≤ 64*(1+8*L)*N*(r 3 N)^2

def H2 : Prop := ∃ p L K : ℕ, 2 ≤ p ∧ ∀ (M : ℕ) (B : Fin 4 → Finset ℕ), 0 < M →
    (∀ j, B j ⊆ range M ∧ (p - 1) * r 4 M ≤ p * (B j).card ∧
      ∀ u d, 0 < d → ¬ ∀ k < 4, u + k * d ∈ B j) →
    (∀ (j : Fin 4 → Fin 4) (u : Fin 4 → ℕ), j 0 ≠ j 1 →
      (∀ k, u k ∈ B (j k)) →
      ((j 0).val + 4 * u 0) + ((j 2).val + 4 * u 2) = 2 * ((j 1).val + 4 * u 1) →
      ((j 1).val + 4 * u 1) + ((j 3).val + 4 * u 3) = 2 * ((j 2).val + 4 * u 2) → False) →
    4 * M ≤ (∑ j, (B j).card) ^ 2 →
    (∀ j, let A := (B j).image (fun x => x+1)
        ∃ T : Finset ℕ, L<T.card ∧ ∀ h∈T, h<2*M+1 ∧ h∉A ∧ ∃ b < 2, ∃ D : Finset ℕ,
      L < D.card ∧ (∀ d∈D, 0<d ∧ 3*d≤h ∧ h-3*d∈A ∧ h-2*d∈A ∧ h-d∈A) ∧
      (D : Set ℕ).PairwiseDisjoint (fun d => ({h-d,h-2*d,h-3*d}:Finset ℕ)) ∧
      ∀ d∈D, d.factorization 3%2=b) →
    (∑ j, (B j).card) ^ 3 ≤ K * (4 * M) * (r 3 (4 * M)) ^ 2

theorem no_double {A : Finset ℕ} {h N d : ℕ}
    (free : ∀ x t, 0<t → x∈A → x+t∈A → x+2*t∈A → x+3*t∉A)
    (hd : d∈((range (N+1)).filter (fun d =>
      0<d ∧ 3*d ≤ h ∧ h-3*d∈A ∧ h-2*d∈A ∧ h-d∈A))) : 2*d∉((range (N+1)).filter (fun d =>
      0<d ∧ 3*d ≤ h ∧ h-3*d∈A ∧ h-2*d∈A ∧ h-d∈A)) := by
  intro h2
  obtain ⟨_,pos,_,v3,v2,v1⟩ := mem_filter.mp hd
  obtain ⟨_,_,lt,_,v4,_⟩ := mem_filter.mp h2
  have start : h-4*d∈A := by simpa only [show 2*(2*d)=4*d by omega] using v4
  have next := free (h-4*d) d pos start
  rw [show h-4*d+d=h-3*d by omega,show h-4*d+2*d=h-2*d by omega,
    show h-4*d+3*d=h-d by omega] at next
  exact next v3 v2 v1

theorem missing {A : Finset ℕ} {h N d : ℕ}
    (free : ∀ x t, 0<t → x∈A → x+t∈A → x+2*t∈A → x+3*t∉A)
    (hd : d∈((range (N+1)).filter (fun d =>
      0<d ∧ 3*d ≤ h ∧ h-3*d∈A ∧ h-2*d∈A ∧ h-d∈A))) : h∉A := by
  obtain ⟨_,pos,lt,v3,v2,v1⟩ := mem_filter.mp hd
  have next := free (h-3*d) d pos v3
  rw [show h-3*d+d=h-2*d by omega,show h-3*d+2*d=h-d by omega,
    show h-3*d+3*d=h by omega] at next
  exact next v2 v1

theorem distance_unique {d e i j : ℕ} (dp : 0<d) (ep : 0<e)
    (parity : d.factorization 3 % 2=e.factorization 3 % 2)
    (nd : d≠2*e) (ne : e≠2*d) (il : 1 ≤ i) (ih : i ≤ 3) (jl : 1 ≤ j) (jh : j ≤ 3)
    (eqn : i*d=j*e) : d=e := by
  have val := congrArg (fun n : ℕ => n.factorization 3) eqn
  change (i*d).factorization 3=(j*e).factorization 3 at val
  rw [Nat.factorization_mul (by omega : i≠0) dp.ne', Nat.factorization_mul (by omega : j≠0) ep.ne',
    Finsupp.add_apply,Finsupp.add_apply] at val
  have v1 : (1:ℕ).factorization 3=0 := by simp
  have v2 : (2:ℕ).factorization 3=0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  have v3 : (3:ℕ).factorization 3=1 := Nat.prime_three.factorization_self
  interval_cases i <;> interval_cases j <;> simp only [v1,v2,v3] at val <;> omega

/-- In either valuation parity, progressions with a fixed missing endpoint have disjoint supports. -/
theorem disjoint_at_h {A : Finset ℕ} {h N b : ℕ}
    (free : ∀ x t, 0<t → x∈A → x+t∈A → x+2*t∈A → x+3*t∉A) :
    (↑((((range (N+1)).filter (fun d =>
      0<d ∧ 3*d ≤ h ∧ h-3*d∈A ∧ h-2*d∈A ∧ h-d∈A))).filter (fun d => d.factorization 3%2=b)) : Set ℕ).PairwiseDisjoint
      (fun d => ({h-d,h-2*d,h-3*d} : Finset ℕ)) := by
  intro d hd e he diff
  obtain ⟨dg,dp⟩ := mem_filter.mp hd
  obtain ⟨eg,ep⟩ := mem_filter.mp he
  obtain ⟨_,dpos,dhi,_⟩ := mem_filter.mp dg
  obtain ⟨_,epos,ehi,_⟩ := mem_filter.mp eg
  have nd : d≠2*e := fun eq => no_double free eg (eq ▸ dg)
  have ne : e≠2*d := fun eq => no_double free dg (eq ▸ eg)
  have elem (v x : ℕ) (hx : x ∈ ({h-v,h-2*v,h-3*v}:Finset ℕ)) :
      ∃ i, 1 ≤ i ∧ i ≤ 3 ∧ x=h-i*v := by
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact ⟨1,by decide,by decide,by simp⟩
    · exact ⟨2,by decide,by decide,rfl⟩
    · exact ⟨3,by decide,by decide,rfl⟩
  apply disjoint_left.mpr
  intro x xd xe
  obtain ⟨i,il,ih,xi⟩ := elem d x xd
  obtain ⟨j,jl,jh,xj⟩ := elem e x xe
  apply diff (distance_unique dpos epos (dp.trans ep.symm) nd ne il ih jl jh ?_)
  have idle := Nat.mul_le_mul_right d ih
  have jele := Nat.mul_le_mul_right e jh
  omega

/-- Control of the largest common-endpoint parity class implies the cubic estimate. -/
theorem cubic_of_fiber_bound {N L : ℕ} (altBound : (∀ (N : ℕ) (A : Finset ℕ) (E : Finset (ℕ × ℕ)), A ⊆ Icc 1 N →
    (∀ x d : ℕ, 0<d → x∈A → x+d∈A → x+2*d∈A → (x,d)∈E) →
    A.card^3 ≤ 64*(r 3 N)^2*(A.card+E.card))) (A T : Finset ℕ) (nt : T.card ≤ L) (pos : 0<N) (bounds : A⊆Icc 1 N)
    (cap : ∀ h < 2*N+1, h ∉ T → ∀ b < 2,
      ((((range (N+1)).filter (fun d =>
      0<d ∧ 3*d ≤ h ∧ h-3*d∈A ∧ h-2*d∈A ∧ h-d∈A))).filter (fun d => d.factorization 3 % 2=b)).card ≤ L) :
    A.card^3 ≤ 64*(1+8*L)*N*(Erdos142.r 3 N)^2 := by
  classical
  let F (h : ℕ) := (((range (N+1)).filter (fun d =>
      0<d ∧ 3*d ≤ h ∧ h-3*d∈A ∧ h-2*d∈A ∧ h-d∈A))).image fun d => (h-3*d,d)
  let E := (range (2*N+1)).biUnion F
  have bound (h : ℕ) (hh : h<2*N+1) (ht : h∉T) : (((range (N+1)).filter (fun d =>
      0<d ∧ 3*d ≤ h ∧ h-3*d∈A ∧ h-2*d∈A ∧ h-d∈A))).card ≤ 2*L := by
    let G := ((range (N+1)).filter (fun d =>
      0<d ∧ 3*d ≤ h ∧ h-3*d∈A ∧ h-2*d∈A ∧ h-d∈A))
    have split := G.card_filter_add_card_filter_not (fun d => d.factorization 3%2=0)
    have equality : G.filter (fun d => ¬d.factorization 3%2=0) = G.filter (fun d => d.factorization 3%2=1) := by
      ext d
      simp only [mem_filter, show (¬d.factorization 3%2=0) ↔ d.factorization 3%2=1 by omega]
    rw [equality] at split
    have g0 := cap h hh ht 0 (by decide)
    have g1 := cap h hh ht 1 (by decide)
    change (G.filter _).card ≤ L at g0 g1
    change G.card ≤ 2*L
    omega
  have outside : E ⊆ ((range (2*N+1) \ T).biUnion F) ∪ (T.biUnion F) := by
    intro u hu
    obtain ⟨h,hh,hf⟩ := mem_biUnion.mp hu
    by_cases ht : h∈T
    · exact mem_union_right _ (mem_biUnion.mpr ⟨h,ht,hf⟩)
    · exact mem_union_left _ (mem_biUnion.mpr ⟨h,mem_sdiff.mpr ⟨hh,ht⟩,hf⟩)
  have low : ((range (2*N+1) \ T).biUnion F).card ≤ (2*N+1)*(2*L) := calc
    _ ≤ ∑ h ∈ range (2*N+1) \ T, (F h).card := card_biUnion_le
    _ ≤ ∑ _h ∈ range (2*N+1) \ T, 2*L := by
      apply sum_le_sum
      intro h hh
      obtain ⟨hr,ht⟩ := mem_sdiff.mp hh
      exact card_image_le.trans (bound _ (mem_range.mp hr) ht)
    _ = (range (2*N+1) \ T).card*(2*L) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans_eq (card_range _))
  have high : (T.biUnion F).card ≤ L*(N+1) := calc
    _ ≤ ∑ h ∈ T, (F h).card := card_biUnion_le
    _ ≤ ∑ _h ∈ T, (N+1) := by
      apply sum_le_sum
      intro h _
      exact card_image_le.trans ((card_filter_le ..).trans_eq (card_range _))
    _ = T.card*(N+1) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ nt
  have total : E.card ≤ (2*N+1)*(2*L) + L*(N+1) :=
    (card_le_card outside).trans ((card_union_le ..).trans (Nat.add_le_add low high))
  have cover (x d : ℕ) (hd : 0<d) (hx : x∈A) (h1 : x+d∈A) (h2 : x+2*d∈A) : (x,d)∈E := by
    have xmax := (mem_Icc.mp (bounds h2)).2
    apply mem_biUnion.mpr
    refine ⟨x+3*d,mem_range.mpr (by omega),?_⟩
    apply mem_image.mpr
    refine ⟨d,mem_filter.mpr ⟨mem_range.mpr (by omega),hd,by omega,?_,?_,?_⟩,?_⟩
    · simpa only [show x+3*d-3*d=x by omega] using hx
    · simpa only [show x+3*d-2*d=x+d by omega] using h1
    · simpa only [show x+3*d-d=x+2*d by omega] using h2
    · simp
  have alt := altBound N A E bounds cover
  have card := Finset.card_le_card bounds
  have small : A.card ≤ N := by simpa using card
  have lim : A.card+E.card ≤ (1+8*L)*N := calc
    _ ≤ N + ((2*N+1)*(2*L) + L*(N+1)) := Nat.add_le_add small total
    _ ≤ N + ((3*N)*(2*L) + L*(2*N)) := Nat.add_le_add_left
      (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_left _ (by omega))) _
    _ = _ := by ring
  calc
    _ ≤ 64*(Erdos142.r 3 N)^2*(A.card+E.card) := by simpa using alt
    _ ≤ 64*(Erdos142.r 3 N)^2*((1+8*L)*N) := Nat.mul_le_mul_left _ lim
    _ = _ := by ring


theorem many_missing {N L : ℕ} (altBound : H1) (A : Finset ℕ) (pos : 0<N) (bounds : A⊆Icc 1 N)
    (free : ∀ x t, 0<t → x∈A → x+t∈A → x+2*t∈A → x+3*t∉A)
    (excess : 64*(1+8*L)*N*(Erdos142.r 3 N)^2 < A.card^3) :
    ∃ T : Finset ℕ, L<T.card ∧ ∀ h∈T, h<2*N+1 ∧ h∉A ∧ ∃ b < 2, ∃ D : Finset ℕ,
      L < D.card ∧ (∀ d∈D, 0<d ∧ 3*d≤h ∧ h-3*d∈A ∧ h-2*d∈A ∧ h-d∈A) ∧
      (D : Set ℕ).PairwiseDisjoint (fun d => ({h-d,h-2*d,h-3*d}:Finset ℕ)) ∧
      ∀ d∈D, d.factorization 3%2=b := by
  classical
  let G (h : ℕ) := ((range (N+1)).filter (fun d =>
      0<d ∧ 3*d ≤ h ∧ h-3*d∈A ∧ h-2*d∈A ∧ h-d∈A))
  let T := (range (2*N+1)).filter (fun h => ∃ b < 2, L < ((G h).filter (fun d => d.factorization 3%2=b)).card)
  have big : L<T.card := by
    by_contra! small
    apply excess.not_ge (altBound N L A T small pos bounds ?_)
    intro h hi ht b hb
    by_contra! large
    exact ht (mem_filter.mpr ⟨mem_range.mpr hi,b,hb,large⟩)
  refine ⟨T,big,?_⟩
  intro h ht
  obtain ⟨hin,b,bi,large⟩ := mem_filter.mp ht
  let D := (G h).filter (fun d => d.factorization 3%2=b)
  have dp : 0<D.card := lt_of_le_of_lt (Nat.zero_le L) large
  obtain ⟨d,hd⟩ := Finset.card_pos.mp dp
  exact ⟨mem_range.mp hin,missing free (mem_filter.mp hd).1,b,bi,D,large,
    (fun d hd => (mem_filter.mp (mem_filter.mp hd).1).2),disjoint_at_h free,
    fun d hd => (mem_filter.mp hd).2⟩

open OMA.R_Erdos142_erdos_142_variants_lower_R2 (card_le_maxCard maxCard_monotone)
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1 (free_of_noAP)

theorem four_row_obstruction {M L p : ℕ} (altBound : H1) (p2 : 2≤p) (B : Fin 4 → Finset ℕ) (pos : 0<M)
    (rows : ∀ j, B j ⊆ range M ∧ (p-1)*r 4 M ≤ p*(B j).card ∧
      ∀ u d, 0<d → ¬ ∀ k<4, u+k*d ∈ B j)
    (bad : 8192*(1+8*L)*(4*M)*(r 3 (4*M))^2 < (∑ j, (B j).card)^3) (j : Fin 4) :
    let A := (B j).image (fun x => x+1)
    ∃ T : Finset ℕ, L<T.card ∧ ∀ h∈T, h<2*M+1 ∧ h∉A ∧ ∃ b < 2, ∃ D : Finset ℕ,
      L < D.card ∧ (∀ d∈D, 0<d ∧ 3*d≤h ∧ h-3*d∈A ∧ h-2*d∈A ∧ h-d∈A) ∧
      (D : Set ℕ).PairwiseDisjoint (fun d => ({h-d,h-2*d,h-3*d}:Finset ℕ)) ∧
      ∀ d∈D, d.factorization 3%2=b := by
  let A (t : Fin 4) := (B t).image (fun x => x+1)
  have card (t : Fin 4) : (A t).card=(B t).card :=
    card_image_of_injective _ (fun _ _ eq => Nat.add_right_cancel eq)
  have bounds (t : Fin 4) : A t ⊆ Icc 1 M := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have lt := mem_range.mp ((rows t).1 hy)
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have noAP (t : Fin 4) : ¬ ∃ a d : ℕ, 0<d ∧ ∀ i<4, a+i*d∈A t := by
    rintro ⟨a,d,hd,inside⟩
    have mem := inside 0 (by decide)
    simp only [Nat.zero_mul,Nat.add_zero] at mem
    have apos := (mem_Icc.mp (bounds t mem)).1
    apply (rows t).2.2 (a-1) d hd
    intro i hi
    obtain ⟨x,hx,eq⟩ := mem_image.mp (inside i hi)
    have : x=a-1+i*d := by omega
    exact this ▸ hx
  have upper (t : Fin 4) : (B t).card ≤ r 4 M := by
    rw [← card]
    exact card_le_maxCard (bounds t) (free_of_noAP (by decide) (noAP t))
  have total : ∑ t, (B t).card ≤ 8*(B j).card := calc
    _ ≤ ∑ _t : Fin 4, r 4 M := sum_le_sum (fun t _ => upper t)
    _ = 4*r 4 M := by simp
    _ ≤ _ := by
      have h := (rows j).2.1
      have dbl : r 4 M ≤ 2*(B j).card := by
        apply Nat.le_of_mul_le_mul_left (c:=p-1) _ (by omega)
        apply h.trans
        nlinarith [Nat.mul_le_mul_right (B j).card (show p≤2*(p-1) by omega)]
      omega
  have free (x d : ℕ) (hd : 0<d) (h0 : x∈A j) (h1 : x+d∈A j) (h2 : x+2*d∈A j) : x+3*d∉A j := by
    intro h3
    apply noAP j ⟨x,d,hd,?_⟩
    intro k hk
    interval_cases k
    · simpa using h0
    · simpa using h1
    · exact h2
    · exact h3
  apply many_missing altBound (A j) pos (bounds j) free
  rw [card]
  by_contra! small
  have mono : r 3 M ≤ r 3 (4*M) := maxCard_monotone 3 (by omega)
  apply bad.not_ge
  calc
    _ ≤ (8*(B j).card)^3 := Nat.pow_le_pow_left total _
    _ = 512*(B j).card^3 := by ring
    _ ≤ 512*(64*(1+8*L)*M*(r 3 M)^2) := Nat.mul_le_mul_left _ small
    _ ≤ 512*(64*(1+8*L)*M*(r 3 (4*M))^2) := by gcongr
    _ = _ := by ring

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R2.H1 := by
  intro alteration residual
  obtain ⟨p,L,K,p2,hard⟩ := residual
  refine ⟨p,max K (8192*(1+8*L)),p2,?_⟩
  intro M B pos rows mixed dense
  by_cases cheap : (∑ j, (B j).card)^3 ≤ 8192*(1+8*L)*(4*M)*(r 3 (4*M))^2
  · exact cheap.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right _ _)))
  · have rich := four_row_obstruction alteration p2 B pos rows (lt_of_not_ge cheap)
    exact (hard M B pos rows mixed dense rich).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left _ _)))

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R3_H2_R2_H1_R2
