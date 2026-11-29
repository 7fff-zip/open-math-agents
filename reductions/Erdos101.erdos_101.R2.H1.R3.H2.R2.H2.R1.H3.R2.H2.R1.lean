import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R1_H3_R2

/-!
# Disjoint configurations with distinct Ceva products

The three records witnessing a mixed triangle can be written as
`(x,y,w), (x,v,z), (u,y,z)`. Their coefficients are determined by first
coordinates. The signed Ceva product of the three opposite side points is
the triangle ratio in the parent. An actual record has ratio one.

Split the records according to whether the third first-coordinate lies between
the first two. In each class the geometric question only tests collections
of vertex-disjoint mixed configurations with pairwise different Ceva products.
A largest collection of size at most `k` meets every configuration whose
product is new. Removing its vertices costs at most `18*k*n` records, since
each of its six vertices per configuration lies in at most `3*n` records.
The remaining configurations therefore have at most `k` mixed ratios.
-/

-- Credit: @Pixelstorm44


namespace OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R1_H3_R2_H2_R1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical
noncomputable section

private lemma degree_bound {V : Type*} [Fintype V]
    (U : Finset (V × V × V)) (hU : ExplicitDisjoint U) (s : V) :
    (U.filter (fun e => e.1 = s ∨ e.2.1 = s ∨ e.2.2 = s)).card ≤ 3 * Fintype.card V := by
  let A := U.filter (fun e => e.1 = s)
  let B := U.filter (fun e => e.2.1 = s)
  let C := U.filter (fun e => e.2.2 = s)
  have hA : A.card ≤ Fintype.card V := by
    apply Finset.card_le_card_of_injOn (t := Finset.univ) (fun e => e.2.1) (by simp [Set.MapsTo])
    rintro ⟨x,y,z⟩ h ⟨x',y',z'⟩ h' rfl
    obtain ⟨hm,hx⟩ := Finset.mem_filter.mp h
    obtain ⟨hm',hx'⟩ := Finset.mem_filter.mp h'
    change x = s at hx
    change x' = s at hx'
    subst x
    subst x'
    simp only [Prod.mk.injEq, true_and]
    exact hU.inj₂ hm hm'
  have hB : B.card ≤ Fintype.card V := by
    apply Finset.card_le_card_of_injOn (t := Finset.univ) (fun e => e.1) (by simp [Set.MapsTo])
    rintro ⟨x,y,z⟩ h ⟨x',y',z'⟩ h' rfl
    obtain ⟨hm,hy⟩ := Finset.mem_filter.mp h
    obtain ⟨hm',hy'⟩ := Finset.mem_filter.mp h'
    change y = s at hy
    change y' = s at hy'
    subst y
    subst y'
    simp only [Prod.mk.injEq, true_and]
    exact hU.inj₂ hm hm'
  have hC : C.card ≤ Fintype.card V := by
    apply Finset.card_le_card_of_injOn (t := Finset.univ) (fun e => e.1) (by simp [Set.MapsTo])
    rintro ⟨x,y,z⟩ h ⟨x',y',z'⟩ h' rfl
    obtain ⟨hm,hz⟩ := Finset.mem_filter.mp h
    obtain ⟨hm',hz'⟩ := Finset.mem_filter.mp h'
    change z = s at hz
    change z' = s at hz'
    subst z
    subst z'
    simp only [Prod.mk.injEq, true_and, and_true]
    exact hU.inj₁ hm hm'
  have hs : U.filter (fun e => e.1 = s ∨ e.2.1 = s ∨ e.2.2 = s) ⊆ A ∪ B ∪ C := by
    intro e he
    simp only [A,B,C,Finset.mem_union,Finset.mem_filter] at *
    tauto
  have h := Finset.card_le_card hs
  have h' := Finset.card_union_le (A ∪ B) C
  have h'' := Finset.card_union_le A B
  omega

private lemma trim {V : Type*} [Fintype V] (U : Finset (V × V × V))
    (hU : ExplicitDisjoint U) (gain : (Fin 6 → V) → ℝ) (k : ℕ) :
    let mixed := fun (A : Finset (V × V × V)) (f : Fin 6 → V) =>
    (f 0,f 1,f 5) ∈ A ∧ (f 0,f 4,f 2) ∈ A ∧ (f 3,f 1,f 2) ∈ A ∧
      f 0 ≠ f 3 ∧ f 1 ≠ f 4 ∧ f 2 ≠ f 5
    let separate := fun (f g : Fin 6 → V) =>
      ∀ i j, f i ≠ g j
    let packing := fun (F : Finset (Fin 6 → V)) =>
    (∀ f ∈ F, mixed U f) ∧ (F : Set (Fin 6 → V)).Pairwise separate ∧
      (F : Set (Fin 6 → V)).InjOn gain
    (∀ F, packing F → F.card ≤ k) →
    ∃ T ⊆ U, U.card ≤ T.card + 18*k*Fintype.card V ∧
      ∃ L : Finset ℝ, L.card ≤ k ∧ ∀ f, mixed T f → gain f ∈ L := by
  classical
  intro mixed separate packing bound
  let packs := (Finset.univ : Finset (Finset (Fin 6 → V))).filter packing
  have emp : ∅ ∈ packs := by simp [packs,packing,Set.InjOn]
  obtain ⟨F,hF,hmax⟩ := Finset.exists_max_image packs Finset.card ⟨_,emp⟩
  have hp := (Finset.mem_filter.mp hF).2
  change packing F at hp
  have hk := bound F hp
  let D := F.biUnion (fun f => Finset.univ.image f)
  have hd : D.card ≤ 6 * F.card := by
    calc
      D.card ≤ ∑ f ∈ F, (Finset.univ.image f).card := Finset.card_biUnion_le
      _ ≤ ∑ _f ∈ F, 6 := by
        apply Finset.sum_le_sum
        intro f _
        exact Finset.card_image_le.trans_eq (by simp)
      _ = _ := by simp [Nat.mul_comm]
  let bad := D.biUnion (fun s => U.filter (fun e => e.1 = s ∨ e.2.1 = s ∨ e.2.2 = s))
  have hb : bad.card ≤ 18*k*Fintype.card V := by
    calc
      bad.card ≤ _ := Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ D, 3 * Fintype.card V := Finset.sum_le_sum (fun s _ => degree_bound U hU s)
      _ = D.card * (3 * Fintype.card V) := by simp
      _ ≤ (6*k) * (3 * Fintype.card V) := by gcongr; omega
      _ = _ := by ring
  let T := U \ bad
  have sub : T ⊆ U := Finset.sdiff_subset
  refine ⟨T, sub, ?_, F.image gain, Finset.card_image_le.trans hk, ?_⟩
  · have hh := Finset.card_le_card (show U ⊆ T ∪ bad by
        intro e he
        by_cases h : e ∈ bad <;> simp [T,he,h])
    have := Finset.card_union_le T bad
    omega
  · intro f h
    by_contra hn
    have safe {x y z : V} (ht : (x,y,z) ∈ T) : x ∉ D ∧ y ∉ D ∧ z ∉ D := by
      have hu := sub ht
      have hb' := (Finset.mem_sdiff.mp ht).2
      change (x,y,z) ∉ D.biUnion _ at hb'
      simp only [Finset.mem_biUnion, Finset.mem_filter, hu, true_and, not_exists, not_and] at hb'
      exact ⟨fun hx => hb' x hx (Or.inl rfl),fun hy => hb' y hy (Or.inr (Or.inl rfl)),
        fun hz => hb' z hz (Or.inr (Or.inr rfl))⟩
    obtain ⟨ht₁,ht₂,ht₃,huv⟩ := h
    obtain ⟨hx,hy,hw⟩ := safe ht₁
    obtain ⟨_,hv,hz⟩ := safe ht₂
    obtain ⟨hu,_,_⟩ := safe ht₃
    have outside : Disjoint (Finset.univ.image f) D := by
      rw [Finset.disjoint_left]
      intro v hv'
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv'
      fin_cases i <;> assumption
    have sep (g) (hg : g ∈ F) : separate f g := by
      intro i j he
      apply Finset.disjoint_left.mp outside (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
      rw [he]
      exact Finset.mem_biUnion.mpr ⟨g,hg,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩
    have fresh : ∀ g ∈ F, gain f ≠ gain g := by
      intro g hg he
      exact hn (Finset.mem_image.mpr ⟨g,hg,he.symm⟩)
    have nf : f ∉ F := fun hf => fresh _ hf rfl
    have hins : insert f F ∈ packs := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      refine ⟨?_, ?_, ?_⟩
      · intro g hg
        rcases Finset.mem_insert.mp hg with rfl|hg
        · exact ⟨sub ht₁,sub ht₂,sub ht₃,huv⟩
        · exact hp.1 g hg
      · intro g hg j hj hgj
        rcases Finset.mem_insert.mp hg with hg₁|hg₁ <;> rcases Finset.mem_insert.mp hj with hj₁|hj₁
        · exact (hgj (hg₁.trans hj₁.symm)).elim
        · subst g; exact sep _ hj₁
        · subst j; exact fun i j => (sep _ hg₁ j i).symm
        · exact hp.2.1 hg₁ hj₁ hgj
      · intro g hg j hj he
        rcases Finset.mem_insert.mp hg with hg₁|hg₁ <;> rcases Finset.mem_insert.mp hj with hj₁|hj₁
        · exact hg₁.trans hj₁.symm
        · subst g; exact (fresh _ hj₁ he).elim
        · subst j; exact (fresh _ hg₁ he.symm).elim
        · exact hp.2.2 hg₁ hj₁ he
    have := hmax _ hins
    rw [Finset.card_insert_of_notMem nf] at this
    omega

private lemma disjoint_subset {V : Type*} {A B : Finset (V × V × V)}
    (h : B ⊆ A) (ha : ExplicitDisjoint A) : ExplicitDisjoint B :=
  ⟨fun _ _ _ _ hu hv => ha.inj₀ (h hu) (h hv), fun _ _ _ _ hu hv => ha.inj₁ (h hu) (h hv),
    fun _ _ _ _ hu hv => ha.inj₂ (h hu) (h hv)⟩

private lemma side_weights (x y z : ℝ) (a b d : ℝˣ) (hxy : x ≠ y)
    (hs : (a : ℝ) + b = 1) (hz : (a : ℝ)*x + b*y = z) (hd : d = b/a) :
    (a : ℝ) = (y-z)/(y-x) ∧ (b : ℝ) = (z-x)/(y-x) ∧ (d : ℝ) = (z-x)/(y-z) := by
  have h : y-x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have ha : (a : ℝ)*(y-x) = y-z := by linear_combination y*hs - hz
  have hb : (b : ℝ)*(y-x) = z-x := by linear_combination hz - x*hs
  refine ⟨(eq_div_iff h).2 ha, (eq_div_iff h).2 hb, ?_⟩
  rw [hd,Units.val_div_eq_div_val, ← ha, ← hb]
  field_simp

private lemma palette {S : Finset ℝ²} {T : Finset (S × S × S)}
    (a b d : S → S → ℝˣ)
    (weights : ∀ x y z, (x,y,z) ∈ T →
      (a x z : ℝ) = ((y : ℝ²) 0 - (z : ℝ²) 0) / ((y : ℝ²) 0 - (x : ℝ²) 0) ∧
      (b y z : ℝ) = ((z : ℝ²) 0 - (x : ℝ²) 0) / ((y : ℝ²) 0 - (x : ℝ²) 0) ∧
      (d x y : ℝ) = ((z : ℝ²) 0 - (x : ℝ²) 0) / ((y : ℝ²) 0 - (z : ℝ²) 0))
    (identity : ∀ x y z, (x,y,z) ∈ T → d x y = b y z / a x z)
    (L : Finset ℝ)
    (hmix : ∀ f : Fin 6 → S,
      ((f 0,f 1,f 5) ∈ T ∧ (f 0,f 4,f 2) ∈ T ∧ (f 3,f 1,f 2) ∈ T ∧
        f 0 ≠ f 3 ∧ f 1 ≠ f 4 ∧ f 2 ≠ f 5) →
      let p := fun v : S => (v : ℝ²) 0
      ((p (f 4)-p (f 2))/(p (f 4)-p (f 0))) * ((p (f 5)-p (f 0))/(p (f 1)-p (f 5))) /
        ((p (f 2)-p (f 3))/(p (f 1)-p (f 3))) ∈ L) :
    ∃ K : Finset ℝˣ, K.card ≤ L.card + 1 ∧ ∀ x y z, (∃ w, (x,y,w) ∈ T) →
      (∃ v, (x,v,z) ∈ T) → (∃ u, (u,y,z) ∈ T) → a x z * d x y / b y z ∈ K := by
  classical
  let lift := fun r : ℝ => if h : r = 0 then (1 : ℝˣ) else Units.mk0 r h
  refine ⟨insert 1 (L.image lift), ?_, ?_⟩
  · have := Finset.card_insert_le (1 : ℝˣ) (L.image lift)
    have := Finset.card_image_le (s := L) (f := lift)
    omega
  · rintro x y z ⟨w,hw⟩ ⟨v,hv⟩ ⟨u,hu⟩
    by_cases h : (x,y,z) ∈ T
    · rw [identity _ _ _ h]
      simp
    · have hx : x ≠ u := by rintro rfl; exact h hu
      have hy : y ≠ v := by rintro rfl; exact h hv
      have hz : z ≠ w := by rintro rfl; exact h hw
      have hr := hmix ![x,y,z,u,v,w] ⟨hw,hv,hu,hx,hy,hz⟩
      let r := a x z * d x y / b y z
      have mem : (r : ℝ) ∈ L := by
        simp only [r, Units.val_div_eq_div_val, Units.val_mul]
        rw [(weights _ _ _ hv).1,(weights _ _ _ hw).2.2,(weights _ _ _ hu).2.1]
        exact hr
      apply Finset.mem_insert_of_mem
      apply Finset.mem_image.mpr
      refine ⟨(r : ℝ), mem, ?_⟩
      apply Units.ext
      change ((lift (r : ℝ) : ℝˣ) : ℝ) = (r : ℝ)
      simp [lift, Units.ne_zero r]

/-- The third point lies between the two endpoints. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
  ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
      (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
  ∀ A : Finset (S × S × S), ExplicitDisjoint A → δ * (S.card : ℝ)^2 ≤ A.card →
    (A : Set (S × S × S)).InjOn (fun e => line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)]) →
    (∀ e ∈ A, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
      (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0 ∧ (e.1 : ℝ²) 1 ≠ (e.2.1 : ℝ²) 1 ∧
      line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    (∃ c : S → Fin 3, ∀ e ∈ A, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) →
    (∀ e ∈ A, ∃ a b : ℝ, a ≠ 0 ∧ b ≠ 0 ∧ a+b=1 ∧
      a • (e.1 : ℝ²) + b • (e.2.1 : ℝ²) = (e.2.2 : ℝ²)) →
    let p := fun s : S => (s : ℝ²) 0
    (∀ e ∈ A, (p e.2.2 - p e.1) * (p e.2.2 - p e.2.1) < 0) →
    ∃ U ⊆ A, η * (S.card : ℝ)^2 ≤ U.card ∧
    ∀ F : Finset (Fin 6 → S), (∀ f ∈ F, (f 0,f 1,f 5) ∈ U ∧ (f 0,f 4,f 2) ∈ U ∧
      (f 3,f 1,f 2) ∈ U ∧ f 0 ≠ f 3 ∧ f 1 ≠ f 4 ∧ f 2 ≠ f 5) →
      (F : Set (Fin 6 → S)).Pairwise (fun f g => ∀ i j, f i ≠ g j) →
      (F : Set (Fin 6 → S)).InjOn (fun f : Fin 6 → S =>
      ((p (f 4) - p (f 2)) / (p (f 4) - p (f 0))) *
      ((p (f 5) - p (f 0)) / (p (f 1) - p (f 5))) /
      ((p (f 2) - p (f 3)) / (p (f 1) - p (f 3)))) → F.card ≤ k

/-- The third point is exterior to the segment. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
  ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
      (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
  ∀ A : Finset (S × S × S), ExplicitDisjoint A → δ * (S.card : ℝ)^2 ≤ A.card →
    (A : Set (S × S × S)).InjOn (fun e => line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)]) →
    (∀ e ∈ A, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
      (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0 ∧ (e.1 : ℝ²) 1 ≠ (e.2.1 : ℝ²) 1 ∧
      line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    (∃ c : S → Fin 3, ∀ e ∈ A, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) →
    (∀ e ∈ A, ∃ a b : ℝ, a ≠ 0 ∧ b ≠ 0 ∧ a+b=1 ∧
      a • (e.1 : ℝ²) + b • (e.2.1 : ℝ²) = (e.2.2 : ℝ²)) →
    let p := fun s : S => (s : ℝ²) 0
    (∀ e ∈ A, 0 ≤ (p e.2.2 - p e.1) * (p e.2.2 - p e.2.1)) →
    ∃ U ⊆ A, η * (S.card : ℝ)^2 ≤ U.card ∧
    ∀ F : Finset (Fin 6 → S), (∀ f ∈ F, (f 0,f 1,f 5) ∈ U ∧ (f 0,f 4,f 2) ∈ U ∧
      (f 3,f 1,f 2) ∈ U ∧ f 0 ≠ f 3 ∧ f 1 ≠ f 4 ∧ f 2 ≠ f 5) →
      (F : Set (Fin 6 → S)).Pairwise (fun f g => ∀ i j, f i ≠ g j) →
      (F : Set (Fin 6 → S)).InjOn (fun f : Fin 6 → S =>
      ((p (f 4) - p (f 2)) / (p (f 4) - p (f 0))) *
      ((p (f 5) - p (f 0)) / (p (f 1) - p (f 5))) /
      ((p (f 2) - p (f 3)) / (p (f 1) - p (f 3)))) → F.card ≤ k

section

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R1_H3_R2.H2 := by
  classical
  intro inside outside δ hδ
  obtain ⟨k₁,η₁,hη₁,N₁,hi⟩ := inside (δ/216) (by positivity)
  obtain ⟨k₂,η₂,hη₂,N₂,ho⟩ := outside (δ/216) (by positivity)
  let k := max k₁ k₂
  let η := min η₁ η₂
  have hη : 0 < η := lt_min hη₁ hη₂
  obtain ⟨M,hM⟩ := exists_nat_ge ((36 * (k : ℝ)) / η)
  refine ⟨k+1, η/2, by positivity, max (max N₁ N₂) M, ?_⟩
  intro S hS hfive hmel A hA hcount hinj hrich hcolors a b d hcoeff
  have hn₁ : N₁ ≤ S.card := (le_max_left ..).trans ((le_max_left ..).trans hS)
  have hn₂ : N₂ ≤ S.card := (le_max_right ..).trans ((le_max_left ..).trans hS)
  let p := fun s : S => (s : ℝ²) 0
  let between := fun e : S × S × S => (p e.2.2 - p e.1) * (p e.2.2 - p e.2.1) < 0
  let I := A.filter between
  let O := A.filter (fun e => ¬ between e)
  have hc : I.card + O.card = A.card := Finset.card_filter_add_card_filter_not ..
  let gain := fun f : Fin 6 → S =>
    ((p (f 4)-p (f 2))/(p (f 4)-p (f 0))) * ((p (f 5)-p (f 0))/(p (f 1)-p (f 5))) /
      ((p (f 2)-p (f 3))/(p (f 1)-p (f 3)))
  let packed := fun (U : Finset (S × S × S)) (F : Finset (Fin 6 → S)) =>
    (∀ f ∈ F, (f 0,f 1,f 5) ∈ U ∧ (f 0,f 4,f 2) ∈ U ∧ (f 3,f 1,f 2) ∈ U ∧
      f 0 ≠ f 3 ∧ f 1 ≠ f 4 ∧ f 2 ≠ f 5) ∧
    (F : Set (Fin 6 → S)).Pairwise (fun f g => ∀ i j, f i ≠ g j) ∧
    (F : Set (Fin 6 → S)).InjOn gain
  obtain ⟨col,hcol⟩ := hcolors
  have bary (e) (he : e ∈ A) := (hcoeff e he)
  have extract : ∃ U ⊆ A, η * (S.card : ℝ)^2 ≤ U.card ∧ ∀ F, packed U F → F.card ≤ k := by
    have hc' : (I.card : ℝ) + O.card = A.card := by exact_mod_cast hc
    by_cases hhalf : δ/216 * (S.card : ℝ)^2 ≤ I.card
    · have si : I ⊆ A := Finset.filter_subset .. 
      obtain ⟨U,sub,hd,hp⟩ := hi S hn₁ hfive hmel I (disjoint_subset si hA) hhalf
        (hinj.mono si) (fun e he => hrich e (si he)) ⟨col,fun e he => hcol e (si he)⟩
        (fun e he => ⟨_,_,Units.ne_zero _,Units.ne_zero _,(bary e (si he)).1,(bary e (si he)).2.1⟩)
        (fun _ he => (Finset.mem_filter.mp he).2)
      refine ⟨U,sub.trans si, ?_, fun F hh => (hp F hh.1 hh.2.1 hh.2.2).trans (le_max_left ..)⟩
      exact (mul_le_mul_of_nonneg_right (min_le_left ..) (sq_nonneg _)).trans hd
    · have so : O ⊆ A := Finset.filter_subset ..
      have hhalf' : δ/216 * (S.card : ℝ)^2 ≤ O.card := by linarith
      obtain ⟨U,sub,hd,hp⟩ := ho S hn₂ hfive hmel O (disjoint_subset so hA) hhalf'
        (hinj.mono so) (fun e he => hrich e (so he)) ⟨col,fun e he => hcol e (so he)⟩
        (fun e he => ⟨_,_,Units.ne_zero _,Units.ne_zero _,(bary e (so he)).1,(bary e (so he)).2.1⟩)
        (fun _ he => le_of_not_gt (Finset.mem_filter.mp he).2)
      refine ⟨U,sub.trans so, ?_, fun F hh => (hp F hh.1 hh.2.1 hh.2.2).trans (le_max_right ..)⟩
      exact (mul_le_mul_of_nonneg_right (min_le_right ..) (sq_nonneg _)).trans hd
  obtain ⟨U,su,hd,hbound⟩ := extract
  obtain ⟨T,st,hl,L,hL,hmix⟩ := trim U (disjoint_subset su hA) gain k hbound
  have sub := st.trans su
  have size : η/2*(S.card : ℝ)^2 ≤ T.card := by
    have hcS : Fintype.card S = S.card := Fintype.card_coe _
    rw [hcS] at hl
    have hl' : (U.card : ℝ) ≤ T.card + 18*(k : ℝ)*S.card := by exact_mod_cast hl
    have hmS : (M : ℝ) ≤ S.card := by exact_mod_cast (le_max_right (max N₁ N₂) M).trans hS
    have hkn := (div_le_iff₀ hη).mp (hM.trans hmS)
    have he := mul_le_mul_of_nonneg_right hkn (Nat.cast_nonneg (α := ℝ) S.card)
    nlinarith
  refine ⟨T,sub,size,?_⟩
  obtain ⟨K,hK,hvalid⟩ := palette a b d (T := T) (fun x y z ht =>
    side_weights (p x) (p y) (p z) _ _ _ (hrich _ (sub ht)).2.2.2.1
      (bary _ (sub ht)).1 (by
        have hh := congrArg (fun v : ℝ² => v 0) (bary _ (sub ht)).2.1
        simpa [p] using hh) (bary _ (sub ht)).2.2)
    (fun _ _ _ ht => (bary _ (sub ht)).2.2) L hmix
  exact ⟨K,hK.trans (Nat.add_le_add_right hL 1),hvalid⟩

end

end

end OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R2_H2_R1_H3_R2_H2_R1
