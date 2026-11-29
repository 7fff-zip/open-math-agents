import OMAStatements.S_oeis_a397551
import Mathlib

namespace PascalSubsetSums

open Finset

def weightSum (weight : ℕ → ℕ) (s : Finset ℕ) : ℕ := ∑ i ∈ s, weight i

def signedWeight (weight : ℕ → ℕ) (a b : Finset ℕ) : ℤ :=
  (weightSum weight a : ℤ) - weightSum weight b

def search (weight : ℕ → ℕ) : ℕ → ℤ → Finset (Finset ℕ × Finset ℕ)
  | 0, d => if d=0 then {(∅,∅)} else ∅
  | k+1, d =>
    if d.natAbs ≤ weightSum weight (range (k+1)) then
      search weight k d ∪
        ((search weight k (d-(weight k : ℤ))).image (fun ab => (insert k ab.1,ab.2)) ∪
         (search weight k (d+weight k)).image (fun ab => (ab.1,insert k ab.2)))
    else ∅

private theorem signedWeight_bound (weight : ℕ → ℕ) {a b : Finset ℕ} {k : ℕ}
    (ha : a⊆range k) (hb : b⊆range k) :
    (signedWeight weight a b).natAbs ≤ weightSum weight (range k) := by
  have h₁ : weightSum weight a ≤ weightSum weight (range k) :=
    sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => Nat.zero_le _)
  have h₂ : weightSum weight b ≤ weightSum weight (range k) :=
    sum_le_sum_of_subset_of_nonneg hb (fun _ _ _ => Nat.zero_le _)
  unfold signedWeight
  omega

private theorem signedWeight_insert_left (weight : ℕ → ℕ) {a b : Finset ℕ} {k : ℕ} (h : k∉a) :
    signedWeight weight (insert k a) b = signedWeight weight a b + weight k := by
  simp [signedWeight,weightSum,sum_insert h]
  ring

private theorem signedWeight_insert_right (weight : ℕ → ℕ) {a b : Finset ℕ} {k : ℕ} (h : k∉b) :
    signedWeight weight a (insert k b) = signedWeight weight a b - weight k := by
  simp [signedWeight,weightSum,sum_insert h]
  ring

private theorem subset_previous_range {s : Finset ℕ} {k : ℕ} (hs : s⊆range (k+1)) (hk : k∉s) :
    s⊆range k := by
  intro i hi
  have hil := mem_range.mp (hs hi)
  have hne : i≠k := fun h => hk (h ▸ hi)
  exact mem_range.mpr (by omega)

private theorem erase_subset_previous_range {s : Finset ℕ} {k : ℕ} (hs : s⊆range (k+1)) :
    erase s k⊆range k :=
  subset_previous_range ((erase_subset k s).trans hs) (notMem_erase _ _)

theorem mem_search (weight : ℕ → ℕ) (k : ℕ) (d : ℤ) (a b : Finset ℕ) :
    (a,b)∈search weight k d ↔ a⊆range k ∧ b⊆range k ∧ Disjoint a b ∧ signedWeight weight a b=d := by
  induction k generalizing d a b with
  | zero =>
    simp only [search,range_zero,subset_empty]
    by_cases hd : d=0
    · subst d
      constructor
      · intro h
        have he : (a,b) = (∅,∅) := by simpa using h
        rcases Prod.mk.inj he with ⟨rfl,rfl⟩
        simp [signedWeight,weightSum]
      · rintro ⟨rfl,rfl,_,_⟩
        simp
    · simp only [if_neg hd,notMem_empty,false_iff]
      rintro ⟨rfl,rfl,_,he⟩
      exact hd (by simpa [signedWeight,weightSum] using he.symm)
  | succ k ih =>
    by_cases hd : d.natAbs ≤ weightSum weight (range (k+1))
    · rw [search,if_pos hd]
      simp only [mem_union,mem_image]
      constructor
      · rintro (h | ⟨⟨a',b'⟩,h,he⟩ | ⟨⟨a',b'⟩,h,he⟩)
        · obtain ⟨ha,hb,hab,he⟩ := (ih d a b).mp h
          exact ⟨ha.trans (range_mono (by omega)),hb.trans (range_mono (by omega)),hab,he⟩
        · simp only [Prod.mk.injEq] at he
          obtain ⟨rfl,rfl⟩ := he
          obtain ⟨ha,hb,hab,he⟩ := (ih _ _ _).mp h
          have ha' : k∉a' := fun hk => (Nat.lt_irrefl k) (mem_range.mp (ha hk))
          have hb' : k∉b' := fun hk => (Nat.lt_irrefl k) (mem_range.mp (hb hk))
          have hka : k∈range (k+1) := mem_range.mpr (by omega)
          refine ⟨insert_subset hka (ha.trans (range_mono (by omega))),
            hb.trans (range_mono (by omega)),disjoint_insert_left.mpr ⟨hb',hab⟩,?_⟩
          rw [signedWeight_insert_left weight ha',he]
          omega
        · simp only [Prod.mk.injEq] at he
          obtain ⟨rfl,rfl⟩ := he
          obtain ⟨ha,hb,hab,he⟩ := (ih _ _ _).mp h
          have ha' : k∉a' := fun hk => (Nat.lt_irrefl k) (mem_range.mp (ha hk))
          have hb' : k∉b' := fun hk => (Nat.lt_irrefl k) (mem_range.mp (hb hk))
          have hka : k∈range (k+1) := mem_range.mpr (by omega)
          refine ⟨ha.trans (range_mono (by omega)),
            insert_subset hka (hb.trans (range_mono (by omega))),disjoint_insert_right.mpr ⟨ha',hab⟩,?_⟩
          rw [signedWeight_insert_right weight hb',he]
          omega
      · rintro ⟨ha,hb,hab,h⟩
        by_cases hka : k∈a
        · right
          left
          have hkb : k∉b := fun hk => disjoint_left.mp hab hka hk
          refine ⟨(erase a k,b),(ih _ _ _).mpr ⟨erase_subset_previous_range ha,
            subset_previous_range hb hkb,hab.mono_left (erase_subset ..),?_⟩,?_⟩
          · have he := signedWeight_insert_left weight (b:=b) (notMem_erase k a)
            rw [insert_erase hka,h] at he
            omega
          · simp [insert_erase hka]
        · by_cases hkb : k∈b
          · right
            right
            refine ⟨(a,erase b k),(ih _ _ _).mpr ⟨subset_previous_range ha hka,
              erase_subset_previous_range hb,hab.mono_right (erase_subset ..),?_⟩,?_⟩
            · have he := signedWeight_insert_right weight (a:=a) (notMem_erase k b)
              rw [insert_erase hkb,h] at he
              omega
            · simp [insert_erase hkb]
          · exact Or.inl ((ih _ _ _).mpr ⟨subset_previous_range ha hka,subset_previous_range hb hkb,hab,h⟩)
    · rw [search,if_neg hd]
      simp only [notMem_empty,false_iff]
      rintro ⟨ha,hb,_,he⟩
      exact hd (he ▸ signedWeight_bound weight ha hb)

end PascalSubsetSums

namespace PascalSubsetSums

open Finset

def subsets (k : ℕ) : Finset (Finset ℕ) := (range k).powerset

def representations (weight : ℕ → ℕ) (k s : ℕ) : Finset (Finset ℕ) :=
  (subsets k).filter (fun a => weightSum weight a=s)

def repeatedValues (weight : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  ((subsets k).image (weightSum weight)).filter (fun s => 1 < (representations weight k s).card)

theorem mem_repeatedValues (weight : ℕ → ℕ) (k s : ℕ) :
    s∈repeatedValues weight k ↔ ∃ a b : Finset ℕ, a⊆range k ∧ b⊆range k ∧
      a≠b ∧ weightSum weight a=s ∧ weightSum weight b=s := by
  rw [repeatedValues,mem_filter]
  simp only [one_lt_card,representations,mem_filter,subsets,mem_powerset,mem_image]
  constructor
  · rintro ⟨_,a,⟨ha,hsa⟩,b,⟨hb,hsb⟩,hne⟩
    exact ⟨a,b,ha,hb,hne,hsa,hsb⟩
  · rintro ⟨a,b,ha,hb,hne,hsa,hsb⟩
    exact ⟨⟨a,ha,hsa⟩,a,⟨ha,hsa⟩,b,⟨hb,hsb⟩,hne⟩

noncomputable def balancedSupports (weight : ℕ → ℕ) (k : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (subsets k).filter fun s => ∃ a b : Finset ℕ,
    a ∪ b=s ∧ a≠b ∧ Disjoint a b ∧ signedWeight weight a b=0

def minimalSupports (supports : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  supports.filter (fun s => (supports.filter (fun t => t ⊂ s)).card=0)

def weightedSupports (k : ℕ) (supports : Finset (Finset ℕ)) : ℕ :=
  ∑ s ∈ minimalSupports supports, 2^(k-s.card)

def relationPairs (weight : ℕ → ℕ) (k : ℕ) : Finset (Finset ℕ × Finset ℕ) :=
  (search weight k 0).filter (fun ab => ab.1≠ab.2)

theorem mem_relationPairs (weight : ℕ → ℕ) (k : ℕ) (a b : Finset ℕ) :
    (a,b)∈relationPairs weight k ↔ a⊆range k ∧ b⊆range k ∧ Disjoint a b ∧
      signedWeight weight a b=0 ∧ a≠b := by
  simp only [relationPairs,mem_filter,mem_search]
  tauto

def checkedBalanced (weight : ℕ → ℕ) (k : ℕ) : Finset (Finset ℕ) :=
  (relationPairs weight k).image (fun ab => ab.1 ∪ ab.2)

theorem checkedBalanced_exact (weight : ℕ → ℕ) (k : ℕ) :
    checkedBalanced weight k=balancedSupports weight k := by
  ext s
  simp only [checkedBalanced,balancedSupports,mem_image,mem_filter,subsets,mem_powerset]
  constructor
  · rintro ⟨⟨a,b⟩,h,he⟩
    obtain ⟨ha,hb,hab,hs,hn⟩ := (mem_relationPairs weight k a b).mp h
    exact ⟨he ▸ union_subset ha hb,a,b,he,hn,hab,hs⟩
  · rintro ⟨hsub,a,b,rfl,hne,hab,hs⟩
    have ha : a⊆range k := (subset_union_left (s₂:=b)).trans hsub
    have hb : b⊆range k := (subset_union_right (s₁:=a)).trans hsub
    exact ⟨(a,b),(mem_relationPairs weight k a b).mpr ⟨ha,hb,hab,hs,hne⟩,rfl⟩

def checkedRepeated (weight : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  (relationPairs weight k).biUnion fun ab =>
    ((range k \ (ab.1 ∪ ab.2)).powerset).image (fun c => weightSum weight ab.1+weightSum weight c)

private theorem recover_of_disjoint_right {a b c : Finset ℕ} (ha : Disjoint a c)
    (hb : Disjoint b c) (h : a∪c=b∪c) : a=b := by
  ext i
  by_cases hi : i∈c
  · have hia : i∉a := fun h' => disjoint_left.mp ha h' hi
    have hib : i∉b := fun h' => disjoint_left.mp hb h' hi
    simp [hia,hib]
  · have he : i∈a∪c ↔ i∈b∪c := by rw [h]
    simpa [hi] using he

theorem checkedRepeated_exact (weight : ℕ → ℕ) (k : ℕ) :
    checkedRepeated weight k=repeatedValues weight k := by
  ext s
  rw [mem_repeatedValues]
  simp only [checkedRepeated,mem_biUnion,mem_image,mem_powerset]
  constructor
  · rintro ⟨⟨a,b⟩,h,c,hc,hvalue⟩
    obtain ⟨ha,hb,_,hs,hn⟩ := (mem_relationPairs weight k a b).mp h
    have hca : Disjoint a c := by
      apply disjoint_left.mpr
      intro i hi hic
      exact (mem_sdiff.mp (hc hic)).2 (mem_union_left _ hi)
    have hcb : Disjoint b c := by
      apply disjoint_left.mpr
      intro i hi hic
      exact (mem_sdiff.mp (hc hic)).2 (mem_union_right _ hi)
    have hsub : c⊆range k := hc.trans sdiff_subset
    have hsa : weightSum weight (a∪c) = weightSum weight a+weightSum weight c := sum_union hca
    have hsb : weightSum weight (b∪c) = weightSum weight b+weightSum weight c := sum_union hcb
    have he : weightSum weight a = weightSum weight b := by
      unfold signedWeight at hs
      omega
    exact ⟨a∪c,b∪c,union_subset ha hsub,union_subset hb hsub,
      fun hab => hn (recover_of_disjoint_right hca hcb hab),hsa.trans hvalue,
      hsb.trans (by rw [← he]; exact hvalue)⟩
  · rintro ⟨a,b,ha,hb,hn,hsa,hsb⟩
    let x := a \ b
    let y := b \ a
    let c := a∩b
    have hxa : x∪c=a := sdiff_union_inter a b
    have hyb : y∪c=b := by rw [show c=b∩a from inter_comm _ _]; exact sdiff_union_inter b a
    have hxc : Disjoint x c := disjoint_sdiff_inter _ _
    have hyc : Disjoint y c := by rw [show c=b∩a from inter_comm _ _]; exact disjoint_sdiff_inter _ _
    have hx : x⊆range k := sdiff_subset.trans ha
    have hy : y⊆range k := sdiff_subset.trans hb
    have hxy : Disjoint x y := by
      dsimp only [x,y]
      exact disjoint_left.mpr fun i hi hj => (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).1
    have hxv : weightSum weight x+weightSum weight c=s := by
      rw [← hxa] at hsa
      exact (sum_union hxc).symm.trans hsa
    have hyv : weightSum weight y+weightSum weight c=s := by
      rw [← hyb] at hsb
      exact (sum_union hyc).symm.trans hsb
    have hsign : signedWeight weight x y=0 := by unfold signedWeight; omega
    have hne : x≠y := fun he => hn (hxa.symm.trans ((congrArg (·∪c) he).trans hyb))
    refine ⟨(x,y),(mem_relationPairs weight k x y).mpr ⟨hx,hy,hxy,hsign,hne⟩,c,?_,hxv⟩
    intro i hi
    refine mem_sdiff.mpr ⟨ha (mem_inter.mp hi).1,?_⟩
    intro hh
    rcases mem_union.mp hh with h | h
    · exact disjoint_left.mp hxc h hi
    · exact disjoint_left.mp hyc h hi

end PascalSubsetSums

namespace PascalSubsetSums

open Finset

theorem weightSum_congr_on {a b : ℕ → ℕ} {s : Finset ℕ} {k : ℕ}
    (hs : s⊆range k) (he : ∀ j < k, a j=b j) :
    weightSum a s=weightSum b s := by
  unfold weightSum
  exact sum_congr rfl (fun i hi => he i (mem_range.mp (hs hi)))

theorem repeatedValues_congr_on {a b : ℕ → ℕ} {k : ℕ} (h : ∀ j < k, a j=b j) :
    repeatedValues a k=repeatedValues b k := by
  ext s
  rw [mem_repeatedValues,mem_repeatedValues]
  constructor
  · rintro ⟨x,y,hx,hy,hne,hxs,hys⟩
    rw [weightSum_congr_on hx h] at hxs
    rw [weightSum_congr_on hy h] at hys
    exact ⟨x,y,hx,hy,hne,hxs,hys⟩
  · rintro ⟨x,y,hx,hy,hne,hxs,hys⟩
    rw [← weightSum_congr_on hx h] at hxs
    rw [← weightSum_congr_on hy h] at hys
    exact ⟨x,y,hx,hy,hne,hxs,hys⟩

theorem balancedSupports_congr_on {a b : ℕ → ℕ} {k : ℕ} (h : ∀ j < k, a j=b j) :
    balancedSupports a k=balancedSupports b k := by
  ext s
  simp only [balancedSupports,mem_filter,subsets,mem_powerset]
  constructor
  · rintro ⟨hs,x,y,rfl,hne,hdisj,hd⟩
    have hx : x⊆range k := (subset_union_left (s₂:=y)).trans hs
    have hy : y⊆range k := (subset_union_right (s₁:=x)).trans hs
    unfold signedWeight at hd ⊢
    rw [weightSum_congr_on hx h,weightSum_congr_on hy h] at hd
    exact ⟨hs,x,y,rfl,hne,hdisj,hd⟩
  · rintro ⟨hs,x,y,rfl,hne,hdisj,hd⟩
    have hx : x⊆range k := (subset_union_left (s₂:=y)).trans hs
    have hy : y⊆range k := (subset_union_right (s₁:=x)).trans hs
    unfold signedWeight at hd ⊢
    rw [← weightSum_congr_on hx h,← weightSum_congr_on hy h] at hd
    exact ⟨hs,x,y,rfl,hne,hdisj,hd⟩

def halfSize (n : ℕ) : ℕ := (n-1)/2+1

def a397551 (n : ℕ) : ℕ := (repeatedValues (n.choose ·) (halfSize n)).card

noncomputable def primitiveWeight (n : ℕ) : ℕ :=
  weightedSupports (halfSize n) (balancedSupports (n.choose ·) (halfSize n))

private def row35 : List ℕ :=
  [1,35,595,6545,52360,324632,1623160,6724520,23535820,70607460,183579396,
    417225900,834451800,1476337800,2319959400,3247943160,4059928950,4537567650]

private def w35 (i : ℕ) : ℕ := (row35[i]?).getD 0

private theorem w35_correct : ∀ j < 18, (35:ℕ).choose j=w35 j := by
  intro j hj
  interval_cases j <;> rw [Nat.choose_eq_descFactorial_div_factorial] <;> decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem row35_certificate :
    (checkedRepeated w35 18).card=12 ∧ weightedSupports 18 (checkedBalanced w35 18)=8 := by
  decide

theorem row35_counts : a397551 35=12 ∧ primitiveWeight 35=8 := by
  have hrepeat := repeatedValues_congr_on w35_correct
  have hbalanced := balancedSupports_congr_on w35_correct
  unfold a397551 primitiveWeight
  have hh : halfSize 35=18 := by decide
  rw [hh,hrepeat,hbalanced,← checkedRepeated_exact,← checkedBalanced_exact]
  exact row35_certificate

theorem a397551_conjecture_false :
    ¬∀ n : ℕ, 0<n → a397551 n=primitiveWeight n := by
  intro h
  have he := h 35 (by decide)
  rw [row35_counts.1,row35_counts.2] at he
  norm_num at he


end PascalSubsetSums

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a397551.main) := by
  exact PascalSubsetSums.a397551_conjecture_false
