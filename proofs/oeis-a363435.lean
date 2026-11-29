import OMAStatements.S_oeis_a363435
import Mathlib

namespace ParityBlocks
open Finset

variable {α : Type*} [DecidableEq α] {s B : Finset α}

def eraseBlock (P : Finpartition s) (hB : B ∈ P.parts) : Finpartition (s \ B) := by
  apply P.ofSubset (parts := P.parts.erase B) (erase_subset _ _)
  ext x
  simp only [Finset.mem_sup, id_eq, mem_erase, mem_sdiff]
  constructor
  · rintro ⟨U, ⟨hne,hU⟩, hx⟩
    exact ⟨P.subset hU hx, fun hb => hne (P.eq_of_mem_parts hU hB hx hb)⟩
  · rintro ⟨hx, hnot⟩
    obtain ⟨U,hU,hu⟩ := P.exists_mem hx
    exact ⟨U, ⟨fun h => hnot (h ▸ hu), hU⟩, hu⟩

def addBlock (Q : Finpartition (s \ B)) (hne : B.Nonempty) (hsub : B ⊆ s) :
    Finpartition s :=
  Q.extend hne.ne_empty disjoint_sdiff_self_left (sdiff_sup_cancel hsub)

theorem block_not_mem (Q : Finpartition (s \ B)) (hne : B.Nonempty) : B ∉ Q.parts := by
  intro hmem
  obtain ⟨x,hx⟩ := hne
  exact (mem_sdiff.mp (Q.subset hmem hx)).2 hx

/-- Specifying a block leaves an unrestricted partition of its complement. -/
def withBlock (hne : B.Nonempty) (hsub : B ⊆ s) :
    Finpartition (s \ B) ≃ {P : Finpartition s // B ∈ P.parts} where
  toFun Q := ⟨addBlock Q hne hsub, by simp [addBlock]⟩
  invFun P := eraseBlock P.val P.property
  left_inv Q := by
    apply Finpartition.ext
    change (insert B Q.parts).erase B = Q.parts
    exact erase_insert (block_not_mem Q hne)
  right_inv P := by
    apply Subtype.ext
    apply Finpartition.ext
    exact insert_erase P.property

/-- The marked-block count satisfies the distinguished-block recurrence. -/
theorem addBlock_filtered (Q : Finpartition (s \ B)) (hne : B.Nonempty)
    (hsub : B ⊆ s) (pred : Finset α → Prop) [DecidablePred pred] :
    ((addBlock Q hne hsub).parts.filter pred).card =
      (Q.parts.filter pred).card + if pred B then 1 else 0 := by
  change ((insert B Q.parts).filter pred).card = _
  have hn := block_not_mem Q hne
  by_cases h : pred B <;> simp [filter_insert, h, hn]

end ParityBlocks

namespace ParityBlocks
open Finset

variable {α : Type*} [DecidableEq α] {s : Finset α} {u : α}

abbrev AnchorBlock (s : Finset α) (u : α) := {B : Finset α // B ⊆ s ∧ u ∈ B}

/-- Split off the unique block that contains a specified label. -/
noncomputable def byAnchor (hu : u ∈ s) :
    (Σ b : AnchorBlock s u, Finpartition (s \ b.val)) ≃ Finpartition s where
  toFun x := addBlock x.2 ⟨u,x.1.property.2⟩ x.1.property.1
  invFun P := ⟨⟨P.part u, P.part_subset u, P.mem_part_self.mpr hu⟩,
    eraseBlock P (P.part_mem.mpr hu)⟩
  right_inv P := by
    apply Finpartition.ext
    exact insert_erase (P.part_mem.mpr hu)
  left_inv := by
    rintro ⟨⟨B,hBs,huB⟩,Q⟩
    let P := addBlock Q ⟨u,huB⟩ hBs
    have hBP : B ∈ P.parts := by simp [P,addBlock]
    have he : P.part u = B := P.part_eq_of_mem hBP huB
    apply Sigma.ext
    · exact Subtype.ext he
    · change HEq (eraseBlock P (P.part_mem.mpr hu)) Q
      have recove : eraseBlock P hBP = Q := (withBlock ⟨u,huB⟩ hBs).left_inv Q
      have same {A B' : Finset α} (a : A ∈ P.parts) (b : B' ∈ P.parts) (h : A = B') :
          HEq (eraseBlock P a) (eraseBlock P b) := by cases h; rfl
      exact (same _ _ he).trans (heq_of_eq recove)


end ParityBlocks

namespace ParityBlocks
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The exact finite recurrence, with the same marked-block counting convention as A363435. -/
theorem marked_recurrence {s : Finset α} {u : α} (hu : u ∈ s)
    (pred : Finset α → Prop) [DecidablePred pred] (k : ℕ) :
    Nat.card {P : Finpartition s // (P.parts.filter pred).card = k} =
    ∑ B : AnchorBlock s u, ∑ Q : Finpartition (s \ B.val),
      if (Q.parts.filter pred).card + (if pred B.val then 1 else 0) = k then 1 else 0 := by
  classical
  calc
    _ = ∑ P : Finpartition s, if (P.parts.filter pred).card = k then (1:ℕ) else 0 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]
      norm_cast
    _ = ∑ x : (Σ b : AnchorBlock s u, Finpartition (s \ b.val)),
        if (((byAnchor hu) x).parts.filter pred).card = k then 1 else 0 :=
      ((byAnchor hu).sum_comp (fun P => if (P.parts.filter pred).card = k then (1:ℕ) else 0)).symm
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro B _
      apply Finset.sum_congr rfl
      intro Q _
      exact congrArg (fun c : ℕ => if c = k then (1:ℕ) else 0)
        (addBlock_filtered Q ⟨u,B.property.2⟩ B.property.1 pred)

end ParityBlocks

namespace ParityBlocks
open Finset

variable {α : Type*} [DecidableEq α]

/-- With one red label fixed, the rest of its block is an arbitrary subset of
the remaining red labels together with an arbitrary subset of the blue ones. -/
def byColour (R B : Finset α) {u : α} (huR : u ∉ R) (huB : u ∉ B) (hd : Disjoint R B) :
    AnchorBlock (insert u (R ∪ B)) u ≃ {r : Finset α // r ⊆ R} × {b : Finset α // b ⊆ B} where
  toFun U := (⟨U.val ∩ R, inter_subset_right⟩, ⟨U.val ∩ B, inter_subset_right⟩)
  invFun v := ⟨insert u (v.1.val ∪ v.2.val),
    insert_subset_insert _ (union_subset_union v.1.property v.2.property), mem_insert_self ..⟩
  left_inv U := by
    apply Subtype.ext
    ext t
    have hU := U.property
    simp only [mem_insert, mem_union, mem_inter]
    constructor
    · rintro (rfl | ⟨ht,_⟩ | ⟨ht,_⟩)
      · exact hU.2
      · exact ht
      · exact ht
    · intro ht
      have := hU.1 ht
      simp only [mem_insert,mem_union] at this
      tauto
  right_inv v := by
    have hs := Finset.disjoint_left.mp hd
    apply Prod.ext <;> apply Subtype.ext <;> ext t <;>
      simp only [mem_inter, mem_insert, mem_union]
    · constructor
      · rintro ⟨h,ht⟩
        rcases h with rfl|hr|hb
        · exact (huR ht).elim
        · exact hr
        · exact (hs ht (v.2.property hb)).elim
      · intro h
        exact ⟨Or.inr (Or.inl h),v.1.property h⟩
    · constructor
      · rintro ⟨h,ht⟩
        rcases h with rfl|hr|hb
        · exact (huB ht).elim
        · exact (hs (v.1.property hr) ht).elim
        · exact hb
      · intro h
        exact ⟨Or.inr (Or.inr h),v.2.property h⟩

end ParityBlocks

namespace ParityBlocks
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]

variable {K : Type*} [Semiring K]

theorem subset_sum (R : Finset α) (f : ℕ → K) :
    (∑ S : {T : Finset α // T ⊆ R}, f S.val.card) =
      ∑ i ∈ range (R.card+1), (R.card.choose i : K) * f i := by
  classical
  calc
    _ = ∑ t ∈ R.powerset, f t.card := (sum_subtype R.powerset (fun _ => mem_powerset) _).symm
    _ = _ := by simpa [nsmul_eq_mul] using (sum_powerset_apply_card f (x:=R))

theorem profile_sum (R B : Finset α) {u : α} (huR : u ∉ R) (huB : u ∉ B)
    (hd : Disjoint R B) (f : ℕ → ℕ → K) :
    (∑ U : AnchorBlock (insert u (R ∪ B)) u, f (U.val ∩ R).card (U.val ∩ B).card) =
      ∑ i ∈ range (R.card+1), ∑ j ∈ range (B.card+1),
        ((R.card.choose i : K) * (B.card.choose j : K)) * f i j := by
  classical
  let e := byColour R B huR huB hd
  calc
    _ = ∑ p : {r : Finset α // r ⊆ R} × {b : Finset α // b ⊆ B},
        f p.1.val.card p.2.val.card :=
      e.sum_comp (fun p => f p.1.val.card p.2.val.card)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp_rw [subset_sum B]
      rw [subset_sum R (fun i => ∑ j ∈ range (B.card+1), (B.card.choose j : K) * f i j)]
      simp_rw [Finset.mul_sum, mul_assoc]

end ParityBlocks

namespace ParityBlocks
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]

/-- One indeterminate records the number of selected blocks. -/
noncomputable def marks (s : Finset α) (pred : Finset α → Prop) [DecidablePred pred] :
    Polynomial ℕ := ∑ P : Finpartition s, Polynomial.X ^ ((P.parts.filter pred).card)

omit [Fintype α] in
theorem coeff_marks (s : Finset α) (pred : Finset α → Prop) [DecidablePred pred] (k : ℕ) :
    (marks s pred).coeff k = Nat.card {P : Finpartition s // (P.parts.filter pred).card = k} := by
  classical
  simp only [marks, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [eq_comm]

theorem marks_recurrence {s : Finset α} {u : α} (hu : u ∈ s)
    (pred : Finset α → Prop) [DecidablePred pred] :
    marks s pred = ∑ B : AnchorBlock s u,
      (if pred B.val then Polynomial.X else 1) * marks (s \ B.val) pred := by
  classical
  unfold marks
  rw [← (byAnchor hu).sum_comp (fun P => Polynomial.X ^ ((P.parts.filter pred).card)), Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro B _
  rw [mul_sum]
  apply Finset.sum_congr rfl
  intro Q _
  have hc := addBlock_filtered Q ⟨u,B.property.2⟩ B.property.1 pred
  change Polynomial.X ^ ((addBlock Q ⟨u,B.property.2⟩ B.property.1).parts.filter pred).card = _
  rw [hc,pow_add]
  by_cases h : pred B.val <;> simp [h,mul_comm]

end ParityBlocks

namespace ParityBlocks
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

def pureFor (c : α → Prop) (U : Finset α) : Prop :=
  (∀ x ∈ U, c x) ∨ (∀ x ∈ U, ¬ c x)

instance (c : α → Prop) [DecidablePred c] : DecidablePred (pureFor c) := by
  intro U
  unfold pureFor
  infer_instance

omit [Fintype α] in
private theorem anchor_pure (c : α → Prop) (R B : Finset α) {u : α}
    (hu : c u) (hr : ∀ x ∈ R, c x) (hb : ∀ x ∈ B, ¬ c x)
    (U : AnchorBlock (insert u (R ∪ B)) u) :
    pureFor c U.val ↔ (U.val ∩ B).card=0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · rintro (all|none) x hx
    · obtain ⟨hxU,hxB⟩ := mem_inter.mp hx
      exact hb x hxB (all x hxU)
    · exact none u U.property.2 hu
  · intro hempty
    left
    intro x hx
    have h := U.property.1 hx
    simp only [mem_insert,mem_union] at h
    rcases h with rfl|hR|hB
    · exact hu
    · exact hr _ hR
    · exact (hempty _ (mem_inter.mpr ⟨hx,hB⟩)).elim

/-- The recurrence from differentiating the two-colour exponential generating function
holds for the partition count as soon as its smaller values agree. -/
theorem red_step (c : α → Prop) [DecidablePred c] (R B : Finset α) {u : α}
    (hu : c u) (huR : u ∉ R) (huB : u ∉ B) (hd : Disjoint R B)
    (hr : ∀ x ∈ R, c x) (hb : ∀ x ∈ B, ¬ c x) (g : ℕ → ℕ → Polynomial ℕ)
    (smaller : ∀ U : AnchorBlock (insert u (R ∪ B)) u,
      marks ((R \ U.val) ∪ (B \ U.val)) (pureFor c) =
        g (R \ U.val).card (B \ U.val).card) :
    marks (insert u (R ∪ B)) (pureFor c) =
      ∑ i ∈ range (R.card+1), ∑ j ∈ range (B.card+1),
        ((R.card.choose i : Polynomial ℕ) * (B.card.choose j : Polynomial ℕ)) *
        ((if j=0 then Polynomial.X else 1) * g (R.card-i) (B.card-j)) := by
  classical
  rw [marks_recurrence (mem_insert_self u (R ∪ B))]
  rw [← profile_sum R B huR huB hd (fun i j =>
      (if j=0 then Polynomial.X else 1) * g (R.card-i) (B.card-j))]
  apply Finset.sum_congr rfl
  intro U _
  have hset : insert u (R ∪ B) \ U.val = (R \ U.val) ∪ (B \ U.val) := by
    ext x
    have this := U.property.2
    simp only [mem_sdiff,mem_union,mem_insert]
    grind
  simp only [anchor_pure c R B hu hr hb U, hset, smaller U, Finset.card_sdiff, Finset.inter_comm U.val]

end ParityBlocks


namespace ParitySeries
open PowerSeries
noncomputable section
abbrev Y := PowerSeries ℚ
abbrev XY := PowerSeries Y

def red : XY := exp Y
def blue : XY := C (exp ℚ - 1)
def pureBlock : XY := red - 1 + blue
def mixedBlock : XY := (red - 1) * blue
def mixedSets : XY := (exp Y).subst mixedBlock

/-- The exponential generating function for exactly k unordered single-colour blocks. -/
def row (k : ℕ) : XY := algebraMap ℚ XY ((k.factorial : ℚ)⁻¹) * pureBlock^k * mixedSets

theorem deriv_red : derivative Y red = red := derivative_exp _
theorem deriv_blue : derivative Y blue = 0 := derivative_C
theorem deriv_pure : derivative Y pureBlock = red := by
  simp [pureBlock,deriv_red,deriv_blue]
theorem deriv_mixed : derivative Y mixedBlock = red * blue := by
  simp [mixedBlock,Derivation.leibniz,deriv_red,deriv_blue,smul_eq_mul,mul_comm]
theorem constant_mixed : constantCoeff mixedBlock = 0 := by simp [mixedBlock, red]
theorem deriv_mixedSets : derivative Y mixedSets = mixedSets * (red * blue) := by
  unfold mixedSets
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' constant_mixed),derivative_exp,deriv_mixed]

theorem deriv_row_zero : derivative Y (row 0) = red * blue * row 0 := by
  simp [row,deriv_mixedSets,mul_comm]
theorem deriv_row_succ (k : ℕ) :
    derivative Y (row (k+1)) = red * (row k + blue * row (k+1)) := by
  have hx : derivative Y (algebraMap ℚ XY ((↑(k+1).factorial : ℚ)⁻¹)) = 0 := by
    have eq : algebraMap ℚ XY = (C : Y →+* XY).comp (C : ℚ →+* Y) := Subsingleton.elim _ _
    rw [eq]
    exact derivative_C
  have hk : algebraMap ℚ XY ((↑(k+1).factorial : ℚ)⁻¹) * (k+1) =
      algebraMap ℚ XY ((k.factorial : ℚ)⁻¹) := by
    have hq : ((↑(k+1).factorial : ℚ)⁻¹) * (k+1) = (k.factorial : ℚ)⁻¹ := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      field_simp
    simpa using congrArg (algebraMap ℚ XY) hq
  unfold row
  simp only [Derivation.leibniz, hx, Derivation.leibniz_pow,
    Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul, deriv_pure, deriv_mixedSets, Nat.cast_add,
    Nat.cast_one]
  linear_combination (norm := ring_nf) red*pureBlock^k*mixedSets*hk

end
end ParitySeries


namespace ParitySeries
open PowerSeries Finset
noncomputable section
variable {R : Type*} [CommRing R]
/-- Factorial-normalized formal coefficient as a linear form. -/
def term (n : ℕ) : PowerSeries R →ₗ[R] R := (n.factorial : R) • coeff n

theorem term_apply (n : ℕ) (f : PowerSeries R) :
    term n f = n.factorial * coeff n f := rfl

theorem term_mul (n : ℕ) (f g : PowerSeries R) :
    term n (f*g) = ∑ i ∈ range (n+1), n.choose i * term i f * term (n-i) g := by
  simp only [term_apply, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => coeff a f * coeff b g), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hf := congrArg (fun m : ℕ => (m : R))
    (Nat.choose_mul_factorial_mul_factorial (show i ≤ n by simpa using hi))
  push_cast at hf
  rw [←hf]
  ring

theorem term_deriv (n : ℕ) (f : PowerSeries R) :
    term n (derivative R f) = term (n+1) f := by
  simp [term_apply, coeff_derivative,Nat.factorial_succ]
  ring

theorem term_exp [Algebra ℚ R] (n : ℕ) : term n (exp R) = 1 := by
  rw [term_apply,coeff_exp]
  have h : (n.factorial : ℚ) * (1/(n.factorial:ℚ)) = 1 := by field_simp
  simpa using congrArg (algebraMap ℚ R) h

end
end ParitySeries

namespace ParitySeries
open PowerSeries Finset
noncomputable section

def entry (f : XY) (r b : ℕ) : ℚ := term b (term r f)

private theorem term_red_mul (f : XY) (r : ℕ) :
    term r (red*f) = ∑ i ∈ range (r+1), r.choose i • term (r-i) f := by
  simp [term_mul,red,term_exp,nsmul_eq_mul]

private theorem term_C_mul {R : Type*} [CommRing R] (f : PowerSeries R) (a : R) (n : ℕ) :
    term n (C a*f) = a*term n f := by
  simp [term_apply,coeff_C_mul,mul_left_comm]

private theorem term_blue_mul (f : Y) (b : ℕ) :
    term b ((exp ℚ-1)*f) = ∑ j ∈ range (b+1),
      if j=0 then 0 else b.choose j * term (b-j) f := by
  rw [term_mul]
  apply sum_congr rfl
  intro j _
  rw [map_sub,term_exp]
  by_cases h : j=0
  · subst j
    simp [term_apply]
  · simp [h,term_apply,coeff_one]

theorem entry_red (f g : XY) (r b : ℕ) :
    entry (red*(f+blue*g)) r b =
      ∑ i ∈ range (r+1), (r.choose i : ℚ) *
        ∑ j ∈ range (b+1), (b.choose j : ℚ) *
          (if j=0 then entry f (r-i) (b-j) else entry g (r-i) (b-j)) := by
  unfold entry
  rw [term_red_mul,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_nsmul, nsmul_eq_mul, map_add, blue, term_C_mul, map_add,term_blue_mul]
  congr 1
  simp only [mul_ite]
  rw [sum_ite, sum_ite]
  simp

theorem entry_succ (k r b : ℕ) :
    entry (row (k+1)) (r+1) b =
      ∑ i ∈ range (r+1), (r.choose i : ℚ) *
        ∑ j ∈ range (b+1), (b.choose j : ℚ) *
          (if j=0 then entry (row k) (r-i) (b-j) else entry (row (k+1)) (r-i) (b-j)) := by
  rw [← entry_red, ← deriv_row_succ]
  simp [entry,term_deriv]

end
end ParitySeries

namespace ParitySeries
open PowerSeries Finset
noncomputable section

def previous (v : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | k+1 => v k

/-- Contribution of an anchor block with j labels of the opposite colour. -/
def marked (j k : ℕ) (v : ℕ → ℚ) : ℚ := if j=0 then previous v k else v k

theorem entry_step (k r b : ℕ) :
    entry (row k) (r+1) b = ∑ i ∈ range (r+1), ∑ j ∈ range (b+1),
      ((r.choose i : ℚ) * (b.choose j : ℚ)) *
        marked j k (fun l => entry (row l) (r-i) (b-j)) := by
  cases k with
  | succ k => simp only [entry_succ, marked,previous,mul_sum,mul_assoc]
  | zero =>
    have h : derivative Y (row 0) = red * (0+blue*row 0) := by rw [deriv_row_zero]; ring
    have eq := entry_red 0 (row 0) r b
    rw [← h] at eq
    simpa only [entry,term_deriv,map_zero,marked,previous,mul_sum,mul_assoc] using eq

private theorem mixedSets_const : constantCoeff mixedSets = 1 := by
  have hz := constantCoeff_subst_eq_zero (S:=Y) constant_mixed (exp Y - 1) (by simp)
  rw [subst_sub (HasSubst.of_constantCoeff_zero' constant_mixed),
    ← coe_substAlgHom (HasSubst.of_constantCoeff_zero' constant_mixed),map_one,
    map_sub, map_one,sub_eq_zero] at hz
  simpa only [mixedSets,PowerSeries.constantCoeff.eq_def, ←coe_substAlgHom (HasSubst.of_constantCoeff_zero' constant_mixed)] using hz

private theorem row_edge (k : ℕ) :
    term 0 (row k) = algebraMap ℚ Y ((k.factorial : ℚ)⁻¹) * (exp ℚ - 1)^k := by
  have h : (constantCoeff : XY →+* Y).comp (algebraMap ℚ XY) = algebraMap ℚ Y := Subsingleton.elim _ _
  have h' := DFunLike.congr_fun h ((k.factorial : ℚ)⁻¹)
  simp only [RingHom.comp_apply] at h'
  simp [term_apply,coeff_zero_eq_constantCoeff_apply,row,pureBlock,red,blue,mixedSets_const,h']

/-- With no red labels, each blue anchor block is marked. -/
theorem entry_edge (k b : ℕ) :
    entry (row k) 0 (b+1) = ∑ j ∈ range (b+1), (b.choose j : ℚ) *
      previous (fun l => entry (row l) 0 (b-j)) k := by
  cases k with
  | zero =>
    simp only [entry,row_edge,previous]
    simp [term_apply]
  | succ k =>
    let f (i : ℕ) : Y := C ((i.factorial : ℚ)⁻¹) * (exp ℚ - 1)^i
    have hq : (↑(k+1).factorial : ℚ)⁻¹ * (k+1) = (k.factorial : ℚ)⁻¹ := by
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
      field_simp
    have hm := congrArg (C : ℚ →+* Y) hq
    simp only [map_mul,map_add,map_natCast,map_one] at hm
    have hd : derivative ℚ (f (k+1)) = exp ℚ * f k := by
      simp only [f,Derivation.leibniz,derivative_C,Derivation.leibniz_pow,
        map_sub,derivative_exp,Derivation.map_one_eq_zero,sub_zero,smul_eq_mul,
        nsmul_eq_mul,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
      linear_combination (norm := ring_nf) (exp ℚ-1)^k * exp ℚ * hm
    have he : (algebraMap ℚ Y) = C := Subsingleton.elim _ _
    simp only [entry,row_edge,he,previous]
    change term (b+1) (f (k+1)) = ∑ j ∈ range (b+1), _ * term (b-j) (f k)
    rw [← term_deriv,hd,term_mul]
    simp [term_exp]

theorem entry_empty (k : ℕ) : entry (row k) 0 0 = (if k=0 then 1 else 0) := by
  simp only [entry,row_edge]
  have he : (algebraMap ℚ Y) = C := Subsingleton.elim _ _
  cases k <;> simp [term_apply, he]

end
end ParitySeries

namespace ParityBlocks
open Finset ParitySeries
variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem mark_coeff (p : Polynomial ℕ) (j k : ℕ) :
    ((((if j=0 then Polynomial.X else 1) * p).coeff k : ℕ) : ℚ) =
      marked j k (fun l => (p.coeff l : ℚ)) := by
  by_cases h : j=0
  · cases k <;> simp [h,marked,previous,Polynomial.coeff_X_mul]
  · simp [h,marked]

/-- Scalar form of the anchored partition recurrence. Only smaller coefficients
are required and the candidate array may have rational coefficients. -/
theorem anchor_match (c : α → Prop) [DecidablePred c] (R B : Finset α) {u : α}
    (hu : c u) (huR : u ∉ R) (huB : u ∉ B) (hd : Disjoint R B)
    (hr : ∀ x ∈ R, c x) (hb : ∀ x ∈ B, ¬c x) (g : ℕ → ℕ → ℕ → ℚ)
    (smaller : ∀ U : AnchorBlock (insert u (R ∪ B)) u, ∀ l,
      (((marks ((R \ U.val) ∪ (B \ U.val)) (pureFor c)).coeff l : ℕ) : ℚ) =
        g (R \ U.val).card (B \ U.val).card l) (k : ℕ) :
    (((marks (insert u (R ∪ B)) (pureFor c)).coeff k : ℕ) : ℚ) =
      ∑ i ∈ range (R.card+1), ∑ j ∈ range (B.card+1),
        ((R.card.choose i : ℚ) * (B.card.choose j : ℚ)) *
        marked j k (g (R.card-i) (B.card-j)) := by
  classical
  rw [marks_recurrence (mem_insert_self u (R ∪ B))]
  simp only [Polynomial.finsetSum_coeff,Nat.cast_sum]
  rw [← profile_sum R B huR huB hd (fun i j => marked j k (g (R.card-i) (B.card-j)))]
  apply sum_congr rfl
  intro U _
  have hset : insert u (R ∪ B) \ U.val = (R \ U.val) ∪ (B \ U.val) := by
    ext x
    have := U.property.2
    simp only [mem_sdiff,mem_union,mem_insert]
    grind
  simp only [anchor_pure c R B hu hr hb U,hset,mark_coeff,smaller U,card_sdiff,inter_comm U.val]

end ParityBlocks

namespace ParityBlocks
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem marks_flip (s : Finset α) (c : α → Prop) [DecidablePred c] :
    marks s (pureFor fun x => ¬ c x) = marks s (pureFor c) := by
  classical
  unfold marks
  apply sum_congr rfl
  intro P _
  congr 2
  ext x
  simp [pureFor, or_comm]

end ParityBlocks

namespace ParityBlocks
open Finset ParitySeries
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem exact_series (s : Finset α) (c : α → Prop) [DecidablePred c] (k : ℕ) :
    (((marks s (pureFor c)).coeff k : ℕ) : ℚ) =
      entry (row k) (s.filter c).card (s.filter fun x => ¬c x).card := by
  classical
  induction s using Finset.strongInduction generalizing k with
  | H s ih =>
    have step (u : α) (hus : u ∈ s) (d : α → Prop) [DecidablePred d] (hud : d u)
        (g : ℕ → ℕ → ℕ → ℚ)
        (sm : ∀ t ⊂ s, ∀ l, (((marks t (pureFor d)).coeff l : ℕ) : ℚ) =
          g (t.filter d).card (t.filter fun x => ¬ d x).card l)
        (rec : ∀ r b, b ≤ (s.filter fun x => ¬d x).card →
          g (r+1) b k = ∑ i ∈ range (r+1), ∑ j ∈ range (b+1),
            ((r.choose i : ℚ)*(b.choose j : ℚ))*marked j k (g (r-i) (b-j))) :
        (((marks s (pureFor d)).coeff k : ℕ) : ℚ) =
          g (s.filter d).card (s.filter fun x => ¬d x).card k := by
      let R := (s.erase u).filter d
      let B := (s.erase u).filter fun x => ¬d x
      have heq : R ∪ B = s.erase u := by ext x; simp [R,B]; tauto
      have hs : insert u (R ∪ B) = s := by rw [heq,insert_erase hus]
      have hr : ∀ x ∈ R, d x := fun x h => (mem_filter.mp h).2
      have hb : ∀ x ∈ B, ¬d x := fun x h => (mem_filter.mp h).2
      have hd : Disjoint R B := disjoint_left.mpr fun _ hx hy => hb _ hy (hr _ hx)
      have hur : u ∉ R := by simp [R]
      have hub : u ∉ B := by simp [B]
      have hr' : s.filter d = insert u R := by ext x; simp [R]; grind
      have hb' : (s.filter fun x => ¬d x) = B := by ext x; simp [B]; grind
      rw [hr',hb',card_insert_of_notMem hur,rec _ _ (by rw [hb']),←hs]
      apply anchor_match d R B hud hur hub hd hr hb g
      intro U l
      let t := (R \ U.val) ∪ (B \ U.val)
      have ht : t ⊆ s.erase u := by rw [← heq]; exact Finset.union_subset_union sdiff_subset sdiff_subset
      have h₁ : t.filter d = R \ U.val := by ext x; simp [t]; grind
      have h₂ : (t.filter fun x => ¬d x) = B \ U.val := by ext x; simp [t]; grind
      simpa only [h₁,h₂] using sm t (lt_of_le_of_lt ht (erase_ssubset hus)) l
    by_cases ex : ∃ u ∈ s, c u
    · obtain ⟨u,hu,hd⟩ := ex
      exact step u hu c hd (fun r b l => entry (row l) r b) ih (fun r b _ => entry_step k r b)
    · have empty_red (t : Finset α) (ht : t ⊆ s) : t.filter c = ∅ := by
        ext x
        simp only [mem_filter,notMem_empty,iff_false]
        exact fun ⟨hx,hc⟩ => ex ⟨x,ht hx,hc⟩
      rcases s.eq_empty_or_nonempty with rfl|⟨u,hu⟩
      · have h : marks (∅ : Finset α) (pureFor c) = 1 := by
          simp [marks,Finpartition.parts_eq_empty_iff.mpr (rfl : (∅ : Finset α) = ⊥)]
          exact @Fintype.card_unique (Finpartition (⊥ : Finset α)) _ _
        simp [h,entry_empty,Polynomial.coeff_one]
      · have hu' : ¬ c u := fun hc => ex ⟨u,hu,hc⟩
        have ans := step u hu (fun x => ¬ c x) hu' (fun r _ l => entry (row l) 0 r)
          (by
            intro t ht l
            rw [marks_flip]
            simpa [empty_red t ht.le] using ih t ht l)
          (by
            intro r b hb
            simp [empty_red s (Subset.rfl)] at hb
            subst b
            simpa [marked] using entry_edge k r)
        simpa [marks_flip,empty_red s (Subset.rfl)] using ans

end ParityBlocks


namespace OMA.S_oeis_a363435
open Finset ParityBlocks

private theorem even_card (n : ℕ) :
    ((univ : Finset (Fin (2*n))).filter fun x => x.val % 2 = 0).card = n := by
  calc
    _ = (univ : Finset (Fin n)).card := by
      apply Finset.card_bij (fun x _ => (⟨x.val / 2, by omega⟩ : Fin n))
      · simp
      · intro a ha b hb h
        simp at ha hb
        apply Fin.ext
        have h' := congrArg Fin.val h
        dsimp at h'
        omega
      · intro b _
        refine ⟨⟨2*b.val, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
        simp
    _ = n := by simp

private theorem odd_card (n : ℕ) :
    ((univ : Finset (Fin (2*n))).filter fun x => ¬x.val % 2 = 0).card = n := by
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin (2*n))))
    (fun x => x.val % 2 = 0)
  simp only [even_card, card_univ, Fintype.card_fin] at h
  omega


open ParityBlocks ParitySeries

theorem diagonal_egf (n : ℕ) :
  (a n : ℚ) / n.factorial =
    PowerSeries.coeff n (PowerSeries.coeff n (ParitySeries.pureBlock^n * ParitySeries.mixedSets)) := by
  classical
  have h := exact_series (Finset.univ : Finset (Fin (2*n))) (fun x => x.val % 2 = 0) n
  rw [even_card,odd_card] at h
  have hpred : @sameParity n = pureFor (fun x : Fin (2*n) => x.val % 2 = 0) := by
    funext U
    apply propext
    have h' (x : Fin (2*n)) : (x.val % 2 = 1) ↔ ¬ x.val % 2 = 0 := by omega
    simp only [sameParity,pureFor,h']
  have count : (a n : ℚ) = entry (row n) n n := by
    rw [←h,coeff_marks]
    unfold a
    congr 1
    congr! 3
    simp only [hpred]
  have ratC : algebraMap ℚ XY = (PowerSeries.C : Y →+* XY).comp (PowerSeries.C : ℚ →+* Y) :=
    Subsingleton.elim _ _
  rw [count]
  simp only [entry,row,ratC,RingHom.comp_apply,mul_assoc,term_apply,PowerSeries.coeff_C_mul]
  rw [show (n.factorial : Y) = PowerSeries.C (n.factorial : ℚ) by simp]
  rw [←mul_assoc,←map_mul,PowerSeries.coeff_C_mul]
  field_simp
end OMA.S_oeis_a363435

namespace ParitySeries
open PowerSeries Finset
noncomputable section

def val (f : XY) (i j : ℕ) := coeff j (coeff i f)
def PosCoeffs (f : XY) := ∀ i j, 0 ≤ val f i j

theorem val_mul (f g : XY) (r b : ℕ) :
    val (f*g) r b = ∑ i ∈ range (r+1), ∑ j ∈ range (b+1),
      val f i j * val g (r-i) (b-j) := by
  simp only [val,coeff_mul r, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i f * coeff j g),map_sum]
  apply sum_congr rfl
  intro i _
  rw [coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => coeff x (coeff i f) * coeff y (coeff (r-i) g))]

theorem pos_mul {f g : XY} (hf : PosCoeffs f) (hg : PosCoeffs g) :
    PosCoeffs (f*g) := by
  intro i j
  rw [val_mul]
  exact sum_nonneg fun a _ => sum_nonneg fun b _ => mul_nonneg (hf _ _) (hg _ _)

theorem pos_one : PosCoeffs 1 := by
  intro i j
  simp [val,coeff_one]
  split_ifs <;> simp [coeff_one]; positivity

theorem pos_pow {f : XY} (hf : PosCoeffs f) (n : ℕ) : PosCoeffs (f^n) := by
  induction n with
  | zero => simpa using pos_one
  | succ n ih => rw [pow_succ]; exact pos_mul ih hf

theorem val_mul_lower {f g : XY} (hf : PosCoeffs f) (hg : PosCoeffs g)
    (r b i j : ℕ) :
    val f i j * val g r b ≤ val (f*g) (r+i) (b+j) := by
  rw [val_mul]
  calc
    _ ≤ ∑ y ∈ range (b+j+1), val f i y * val g (r+i-i) (b+j-y) := by
      have a := single_le_sum (s:=range (b+j+1))
        (f:=fun y => val f i y * val g (r+i-i) (b+j-y))
        (fun y _ => mul_nonneg (hf _ _) (hg _ _)) (show j ∈ range (b+j+1) by simp)
      simpa using a
    _ ≤ _ := single_le_sum (s:=range (r+i+1)) (f:=fun x => ∑ y ∈ range (b+j+1), val f x y * val g (r+i-x) (b+j-y)) (fun x _ => sum_nonneg fun y _ => mul_nonneg (hf _ _) (hg _ _))
      (show i ∈ range (r+i+1) by simp)

theorem pure_val (i j : ℕ) :
    val pureBlock i j = (if j=0 ∧ i≠0 then (i.factorial : ℚ)⁻¹ else 0) +
      (if i=0 ∧ j≠0 then (j.factorial : ℚ)⁻¹ else 0) := by
  by_cases hi : i=0 <;> by_cases hj : j=0 <;>
    simp_all [val,pureBlock,red,blue,coeff_exp,coeff_C,coeff_one]

theorem pure_pos : PosCoeffs pureBlock := by
  intro i j
  rw [pure_val]
  split_ifs <;> positivity

theorem mixed_pos : PosCoeffs mixedBlock := by
  apply pos_mul
  · intro i j
    by_cases hi : i=0 <;> by_cases hj : j=0 <;>
      simp_all [val,red,coeff_exp,coeff_C,coeff_one]
  · intro i j
    by_cases hi : i=0 <;> by_cases hj : j=0 <;>
      simp_all [val,blue,coeff_exp,coeff_C,coeff_one]

end
end ParitySeries

namespace ParitySeries
open PowerSeries Finset
noncomputable section

theorem mixedSets_val (i j : ℕ) :
    val mixedSets i j = ∑ k ∈ range (i+1), (k.factorial : ℚ)⁻¹ * val (mixedBlock^k) i j := by
  have hz (d : ℕ) (hd : i < d) : coeff i (mixedBlock^d) = 0 :=
    coeff_of_lt_order _ ((show (i : ℕ∞) < d by exact_mod_cast hd).trans_le
      (le_order_pow_of_constantCoeff_eq_zero d constant_mixed))
  have H : algebraMap ℚ Y = C := Subsingleton.elim _ _
  unfold val mixedSets
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' constant_mixed)]
  rw [finsum_eq_sum_of_support_subset (s:=range (i+1))]
  · rw [map_sum]
    apply sum_congr rfl
    intro k _
    simp [coeff_exp,smul_eq_mul,H,coeff_C_mul]
  · intro d hd
    by_contra he
    exact hd (by simp [hz d (by simpa using he)])

theorem mixedSets_pos : PosCoeffs mixedSets := by
  intro i j
  rw [mixedSets_val]
  exact sum_nonneg fun k _ => mul_nonneg (by positivity) (pos_pow mixed_pos k _ _)

theorem mixedSets_zero : val mixedSets 0 0 = 1 := by
  rw [mixedSets_val]
  simp [val]

theorem pure_diagonal_le (n : ℕ) :
    val (pureBlock^n) n n ≤ val (pureBlock^n*mixedSets) n n := by
  have h := val_mul_lower mixedSets_pos (pos_pow pure_pos n) n n 0 0
  simpa [mixedSets_zero,mul_comm] using h

end
end ParitySeries

namespace ParitySeries
open PowerSeries Finset
noncomputable section

def weight (f : XY) (t : ℝ) (i j : ℕ) := (val f i j : ℝ) * t^i * t^j

def MassBound (f : XY) (t M : ℝ) := ∀ i j,
    ∑ a ∈ range (i+1), ∑ b ∈ range (j+1), weight f t a b ≤ M

def PointBound (f : XY) (t M : ℝ) := ∀ i j, weight f t i j ≤ M

theorem weight_nonneg {f : XY} (hf : PosCoeffs f) {t : ℝ} (ht : 0 ≤ t) (i j : ℕ) :
    0 ≤ weight f t i j := mul_nonneg (mul_nonneg (by exact_mod_cast hf i j) (pow_nonneg ht _))
      (pow_nonneg ht _)

theorem weight_mul (f g : XY) (t : ℝ) (i j : ℕ) :
    weight (f*g) t i j = ∑ a ∈ range (i+1), ∑ b ∈ range (j+1),
      weight f t a b * weight g t (i-a) (j-b) := by
  simp only [weight,val_mul,Rat.cast_sum,Rat.cast_mul,Finset.sum_mul]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  have hi : t^a*t^(i-a)=t^i := by rw [←pow_add,Nat.add_sub_of_le (by simpa using ha)]
  have hj : t^b*t^(j-b)=t^j := by rw [←pow_add,Nat.add_sub_of_le (by simpa using hb)]
  rw [←hi,←hj]
  ring

theorem mul_bound {f g : XY} {t M N : ℝ} (ht : 0 ≤ t) (hf : PosCoeffs f)
    (hM : MassBound f t M) (hN : PointBound g t N) (h₀ : 0 ≤ N) :
    PointBound (f*g) t (M*N) := by
  intro i j
  rw [weight_mul]
  calc
    _ ≤ ∑ a ∈ range (i+1), ∑ b ∈ range (j+1), weight f t a b*N := by
      exact sum_le_sum fun a _ => sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_left (hN _ _) (weight_nonneg hf ht _ _)
    _ = _ := by simp only [←Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hM i j) h₀

theorem one_pointBound (t : ℝ) : PointBound 1 t 1 := by
  intro i j
  by_cases hi : i=0 <;> by_cases hj : j=0 <;> simp [weight,val,coeff_one,hi,hj]

theorem pow_bound {f : XY} {t M : ℝ} (ht : 0 ≤ t) (hf : PosCoeffs f)
    (hM : MassBound f t M) (h₀ : 0 ≤ M) (n : ℕ) : PointBound (f^n) t (M^n) := by
  induction n with
  | zero => simpa using one_pointBound t
  | succ n ih =>
    rw [pow_succ',pow_succ']
    exact mul_bound ht hf hM ih (pow_nonneg h₀ _)

end
end ParitySeries

namespace ParitySeries
open Finset PowerSeries
noncomputable section

def atom (t : ℝ) (i : ℕ) := if i=0 then 0 else t^i/i.factorial

theorem atom_nonneg {t : ℝ} (h : 0 ≤ t) (i : ℕ) : 0 ≤ atom t i := by
  unfold atom
  split_ifs <;> positivity

theorem sum_atom {t : ℝ} (h : 0 ≤ t) (n : ℕ) :
    ∑ i ∈ range (n+1), atom t i ≤ Real.exp t - 1 := by
  have a := Real.sum_le_exp_of_nonneg h (n+1)
  rw [Finset.sum_range_succ' (fun i => t^i/(i.factorial:ℝ))] at a
  rw [Finset.sum_range_succ' (atom t)]
  simp [atom] at a ⊢
  linarith

theorem weight_pure (t : ℝ) (i j : ℕ) :
    weight pureBlock t i j = (if j=0 then atom t i else 0) + (if i=0 then atom t j else 0) := by
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
    simp [weight,pure_val,atom,hi,hj,div_eq_inv_mul]

theorem weight_mixed (t : ℝ) (i j : ℕ) :
    weight mixedBlock t i j = atom t i * atom t j := by
  unfold weight val mixedBlock blue red
  rw [coeff_mul_C,map_sub,coeff_exp]
  have H : algebraMap ℚ Y = C := Subsingleton.elim _ _
  rw [H]
  by_cases hi : i=0 <;> by_cases hj : j=0 <;>
    simp [atom,hi,hj,coeff_one,coeff_C_mul,coeff_exp,div_eq_inv_mul]; ring

theorem pure_mass {t : ℝ} (ht : 0 ≤ t) : MassBound pureBlock t (2*(Real.exp t-1)) := by
  intro i j
  simp only [weight_pure,sum_add_distrib,sum_ite_irrel,Finset.sum_const_zero]
  simp
  linarith [sum_atom ht i,sum_atom ht j]

theorem mixed_mass {t : ℝ} (ht : 0 ≤ t) : MassBound mixedBlock t ((Real.exp t-1)^2) := by
  intro i j
  simp only [weight_mixed, ←Finset.mul_sum, ←Finset.sum_mul, pow_two]
  exact mul_le_mul (sum_atom ht i) (sum_atom ht j) (sum_nonneg fun b _ => atom_nonneg ht b)
    (by linarith [Real.add_one_le_exp t])

theorem mixedSets_bound {t : ℝ} (ht : 0 ≤ t) :
    PointBound mixedSets t (Real.exp ((Real.exp t-1)^2)) := by
  intro i j
  simp only [weight,mixedSets_val,Rat.cast_sum,Finset.sum_mul,Rat.cast_mul,Rat.cast_inv,
    Rat.cast_natCast]
  refine le_trans (sum_le_sum (g:=fun k => ((Real.exp t-1)^2)^k/k.factorial) ?_)
    (Real.sum_le_exp_of_nonneg (sq_nonneg _) _)
  intro k _
  have h := pow_bound ht mixed_pos (mixed_mass ht) (sq_nonneg _) k i j
  simp only [weight] at h
  rw [div_eq_inv_mul]
  calc
    _ = ((k.factorial : ℝ)⁻¹) * ((val (mixedBlock^k) i j : ℝ)*t^i*t^j) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

theorem all_upper {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    PointBound (pureBlock^n*mixedSets) t ((2*(Real.exp t-1))^n * Real.exp ((Real.exp t-1)^2)) := by
  induction n with
  | zero => simpa using mixedSets_bound ht
  | succ n ih =>
    rw [pow_succ',mul_assoc,pow_succ',mul_assoc]
    apply mul_bound ht pure_pos (pure_mass ht) ih
    exact mul_nonneg (pow_nonneg (by linarith [Real.add_one_le_exp t]) _) (Real.exp_pos _).le

end
end ParitySeries

namespace OMA.S_oeis_a363435
open ParitySeries
open scoped Topology

theorem bounds (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (val (pureBlock^n) n n : ℝ) ≤ (a n : ℝ) / n.factorial ∧
      (a n : ℝ) / n.factorial ≤
        Real.exp ((Real.exp t-1)^2) * (2*(Real.exp t-1)/t^2)^n := by
  have hq : (a n : ℚ)/n.factorial = val (pureBlock^n*mixedSets) n n := diagonal_egf n
  have hr : (a n : ℝ)/n.factorial = (val (pureBlock^n*mixedSets) n n : ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_natCast] using congrArg (fun q : ℚ => (q : ℝ)) hq
  rw [hr]
  refine ⟨by exact_mod_cast pure_diagonal_le n, ?_⟩
  have b := all_upper ht.le n n n
  unfold weight at b
  rw [div_pow,←mul_div_assoc,le_div_iff₀ (by positivity : 0 < (t^2)^n)]
  rw [pow_right_comm,pow_two]
  linarith only [b]

theorem eventual_upper_root {t : ℝ} (ht : 0 < t) :
    ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
      ((a n : ℝ)/n.factorial)^(1/(n:ℝ)) < 2*(Real.exp t-1)/t^2 + ε := by
  intro ε hε
  let C := 2*(Real.exp t-1)/t^2
  let M := Real.exp ((Real.exp t-1)^2)
  have hC : 0 < C := by dsimp [C]; positivity [Real.one_lt_exp_iff.mpr ht]
  have hM : 0 < M := Real.exp_pos _
  have hroot : Filter.Tendsto (fun n : ℕ => M^(1/(n:ℝ))) Filter.atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuousAt_const_rpow (b:=0) hM.ne').tendsto.comp
      (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
  have hlim := hroot.mul_const C
  rw [one_mul] at hlim
  filter_upwards [hlim.eventually_lt_const (show C<C+ε by linarith),
    Filter.eventually_gt_atTop (0:ℕ)] with n hn hpos
  refine lt_of_le_of_lt ?_ hn
  calc
    _ ≤ (M*C^n)^(1/(n:ℝ)) := Real.rpow_le_rpow (by positivity) (bounds n ht).2 (by positivity)
    _ = _ := by
      have hn₀ : (n:ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
      rw [Real.mul_rpow hM.le (pow_nonneg hC.le _),←Real.rpow_natCast_mul hC.le]
      simp [hn₀]

end OMA.S_oeis_a363435

namespace ParityBlocks

/-- Fill a prescribed total using a fixed number of parts from one to three. -/
theorem fill_axis (slots total : ℕ) (lo : slots ≤ total) (hi : total ≤ 3 * slots) :
    ∃ parts : List ℕ, parts.length = slots ∧ parts.sum = total ∧
      ∀ t ∈ parts, 1 ≤ t ∧ t ≤ 3 := by
  let excess := total - slots
  let threes := excess / 2
  let twos := excess % 2
  let ones := slots - threes - twos
  refine ⟨List.replicate ones 1 ++ List.replicate twos 2 ++ List.replicate threes 3, ?_, ?_, ?_⟩
  · simp [ones, twos, threes, excess]
    omega
  · simp [ones, twos, threes, excess]
    omega
  · intro t ht
    simp only [List.mem_append, List.mem_replicate] at ht
    rcases ht with (h|h)|h <;> obtain ⟨_, rfl⟩ := h <;> decide

/-- Fill both coordinate deficits by appending exactly the available number of blocks. -/
theorem fill_axes (a b x y : ℕ) (hx₀ : a ≤ x) (hx₁ : x ≤ 3*a)
    (hy₀ : b ≤ y) (hy₁ : y ≤ 3*b) :
    ∃ steps : List (ℕ × ℕ), steps.length = a+b ∧
      (steps.map Prod.fst).sum = x ∧ (steps.map Prod.snd).sum = y ∧
      ∀ v ∈ steps, (v.2 = 0 ∧ 1 ≤ v.1 ∧ v.1 ≤ 3) ∨
        (v.1 = 0 ∧ 1 ≤ v.2 ∧ v.2 ≤ 3) := by
  obtain ⟨p, hp, sx, hpx⟩ := fill_axis a x hx₀ hx₁
  obtain ⟨q, hq, sy, hqy⟩ := fill_axis b y hy₀ hy₁
  refine ⟨p.map (fun i => (i,0)) ++ q.map (fun i => (0,i)), ?_, ?_, ?_, ?_⟩
  · simp [hp,hq]
  · simpa [List.map_append, List.map_map, Function.comp_def] using sx
  · simpa [List.map_append, List.map_map, Function.comp_def] using sy
  · intro v hv
    rcases List.mem_append.mp hv with h|h
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
      exact Or.inl ⟨rfl,hpx t ht⟩
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
      exact Or.inr ⟨rfl,hqy t ht⟩

end ParityBlocks

namespace ParityBlocks

def allowed (v : ℕ × ℕ) : Prop :=
  (v.2 = 0 ∧ 1 ≤ v.1 ∧ v.1 ≤ 3) ∨ (v.1 = 0 ∧ 1 ≤ v.2 ∧ v.2 ≤ 3)

/-- A positive lower bound for each allowed step gives a lower bound for a prescribed extension. -/
theorem extend_mass {A : ℕ → ℕ → ℕ → ℝ} {p : ℝ} (hp : 0 ≤ p)
    (hs : ∀ m x y v, allowed v → p*A m x y ≤ A (m+1) (x+v.1) (y+v.2))
    (steps : List (ℕ × ℕ)) (hsteps : ∀ v ∈ steps, allowed v) (m x y : ℕ) :
    p^steps.length * A m x y ≤
      A (m+steps.length) (x+(steps.map Prod.fst).sum) (y+(steps.map Prod.snd).sum) := by
  induction steps generalizing m x y with
  | nil => simp
  | cons a tail ih =>
    have first := hs m x y a (hsteps a (by simp))
    have rest := ih (fun v hv => hsteps v (by simp [hv])) (m+1) (x+a.1) (y+a.2)
    have combined := (mul_le_mul_of_nonneg_left first (pow_nonneg hp tail.length)).trans rest
    simpa only [List.length_cons, List.map_cons, List.sum_cons, pow_succ,
      mul_assoc, Nat.add_assoc, Nat.add_comm 1 tail.length] using combined

/-- A near-central coefficient cannot be exponentially lost when corrected to the diagonal. -/
theorem diagonal_completion {A : ℕ → ℕ → ℕ → ℝ} {p : ℝ} (hp : 0 ≤ p)
    (hs : ∀ m x y v, allowed v → p*A m x y ≤ A (m+1) (x+v.1) (y+v.2))
    (n m h x y : ℕ) (hlen : m+(h+h)=n)
    (hx : x+h ≤ n) (hx' : n ≤ x+3*h) (hy : y+h ≤ n) (hy' : n ≤ y+3*h) :
    p^(h+h) * A m x y ≤ A n n n := by
  obtain ⟨s,hlen',hsx,hsy,good⟩ := fill_axes h h (n-x) (n-y)
    (by omega) (by omega) (by omega) (by omega)
  have h := extend_mass hp hs s good m x y
  simpa only [hlen',hsx,hsy,hlen,Nat.add_sub_of_le (by omega : x≤n),
    Nat.add_sub_of_le (by omega : y≤n)] using h

end ParityBlocks

namespace ParitySeries
open Finset
noncomputable section

def walk (t D : ℝ) (m i j : ℕ) := weight (pureBlock^m) t i j / D^m

theorem small_step {t : ℝ} (ht : 1 ≤ t) {v : ℕ × ℕ} (hv : ParityBlocks.allowed v) :
    1/6 ≤ weight pureBlock t v.1 v.2 := by
  obtain ⟨x,y⟩ := v
  rcases hv with ⟨rfl,hx,hx'⟩|⟨rfl,hy,hy'⟩ <;>
    first | interval_cases x | interval_cases y
  all_goals norm_num [weight,pure_val,Nat.factorial]
  all_goals nlinarith [sq_nonneg (t-1),mul_nonneg (sq_nonneg (t-1)) (show 0 ≤ t+2 by linarith)]

theorem walk_step {t D : ℝ} (ht : 1 ≤ t) (hD : 0 < D) (m i j : ℕ) (v : ℕ × ℕ)
    (hv : ParityBlocks.allowed v) :
    (1/(6*D))*walk t D m i j ≤ walk t D (m+1) (i+v.1) (j+v.2) := by
  have ht' : 0 ≤ t := by linarith
  have H := val_mul_lower pure_pos (pos_pow pure_pos m) i j v.1 v.2
  have HR : ((val pureBlock v.1 v.2 : ℝ) * (val (pureBlock^m) i j : ℝ)) ≤
      (val (pureBlock*(pureBlock^m)) (i+v.1) (j+v.2) : ℝ) := by exact_mod_cast H
  have hw : weight pureBlock t v.1 v.2 * weight (pureBlock^m) t i j ≤
      weight (pureBlock^(m+1)) t (i+v.1) (j+v.2) := by
    unfold weight
    rw [pow_succ' pureBlock, pow_add t i v.1, pow_add t j v.2]
    calc
      _ = ((val pureBlock v.1 v.2 : ℝ)*(val (pureBlock^m) i j : ℝ)) *
        (t^i*t^v.1*(t^j*t^v.2)) := by ring
      _ ≤ _ := by
        have := mul_le_mul_of_nonneg_right HR (show 0 ≤ t^i*t^v.1*(t^j*t^v.2) by positivity)
        linarith only [this]
  have HL := (mul_le_mul_of_nonneg_right (small_step ht hv)
    (weight_nonneg (pos_pow pure_pos m) ht' i j)).trans hw
  unfold walk
  calc
    _ = (1/6*weight (pureBlock^m) t i j) / D^(m+1) := by rw [pow_succ]; ring
    _ ≤ _ := div_le_div_of_nonneg_right HL (pow_nonneg hD.le _)

theorem walk_correct {t D : ℝ} (ht : 1 ≤ t) (hD : 0 < D)
    (n m h i j : ℕ) (hlen : m+(h+h)=n)
    (hi : i+h ≤ n) (hi' : n ≤ i+3*h) (hj : j+h ≤ n) (hj' : n ≤ j+3*h) :
    (1/(6*D))^(h+h) * walk t D m i j ≤ walk t D n n n :=
  ParityBlocks.diagonal_completion (by positivity) (walk_step ht hD) n m h i j hlen hi hi' hj hj'

end
end ParitySeries

namespace ParityMoment
open Finset
abbrev Grid := ℕ → ℕ → ℝ

/-- The iterated sum, retaining the individual row sums. -/
def Sum2 (f : Grid) (total : ℝ) : Prop :=
  ∃ g : ℕ → ℝ, (∀ i, HasSum (f i) (g i)) ∧ HasSum g total

def conv (f g : Grid) (i j : ℕ) := ∑ a ∈ range (i+1), ∑ b ∈ range (j+1),
    f a b * g (i-a) (j-b)

theorem sum2_add {f g : Grid} {F G : ℝ} (hf : Sum2 f F) (hg : Sum2 g G) :
    Sum2 (fun i j => f i j + g i j) (F+G) := by
  obtain ⟨u,hu,hU⟩ := hf
  obtain ⟨v,hv,hV⟩ := hg
  exact ⟨fun i => u i+v i,fun i => (hu i).add (hv i),hU.add hV⟩

theorem sum2_smul {f : Grid} {F : ℝ} (hf : Sum2 f F) (t : ℝ) :
    Sum2 (fun i j => t*f i j) (t*F) := by
  obtain ⟨u,hu,hU⟩ := hf
  exact ⟨fun i => t*u i,fun i => (hu i).mul_left t,hU.mul_left t⟩

private theorem cauchy {f g : ℕ → ℝ} {F G : ℝ} (hf : HasSum f F) (hg : HasSum g G) :
    HasSum (fun n => ∑ i ∈ range (n+1), f i*g (n-i)) (F*G) := by
  rw [←hf.tsum_eq,←hg.tsum_eq]
  exact hasSum_sum_range_mul_of_summable_norm hf.summable.norm hg.summable.norm

theorem sum2_conv {f g : Grid} {F G : ℝ} (hf : Sum2 f F) (hg : Sum2 g G) :
    Sum2 (conv f g) (F*G) := by
  obtain ⟨u,hu,hU⟩ := hf
  obtain ⟨v,hv,hV⟩ := hg
  refine ⟨fun i => ∑ a ∈ range (i+1), u a*v (i-a),?_,cauchy hU hV⟩
  intro i
  apply hasSum_sum
  intro a _
  exact cauchy (hu a) (hv (i-a))

def location (red : Bool) (i j : ℕ) : ℝ := if red then i else j

def centered (red : Bool) (m : ℕ) (f : Grid) (i j : ℕ) : ℝ :=
  (location red i j - m) * f i j

theorem centered_conv (red : Bool) (m n : ℕ) (f g : Grid) :
    centered red (m+n) (conv f g) =
      fun i j => conv (centered red m f) g i j + conv f (centered red n g) i j := by
  funext i j
  unfold centered conv
  simp only [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  have he : location red i j = location red a b + location red (i-a) (j-b) := by
    cases red <;> simp [location,Nat.cast_sub (show a ≤ i by simpa using ha),
      Nat.cast_sub (show b ≤ j by simpa using hb)]
  push_cast
  rw [he]
  ring

def square (red : Bool) (m : ℕ) (f : Grid) := centered red m (centered red m f)

structure Moments (red : Bool) (m : ℕ) (f : Grid) (V : ℝ) : Prop where
  mass : Sum2 f 1
  mean : Sum2 (centered red m f) 0
  variance : Sum2 (square red m f) V

theorem add_independent {red : Bool} {m n : ℕ} {f g : Grid} {V W : ℝ}
    (hf : Moments red m f V) (hg : Moments red n g W) :
    Moments red (m+n) (conv f g) (V+W) := by
  refine ⟨by simpa using sum2_conv hf.mass hg.mass, ?_, ?_⟩
  · rw [centered_conv]
    simpa using sum2_add (sum2_conv hf.mean hg.mass) (sum2_conv hf.mass hg.mean)
  · have hadd (a b : Grid) : centered red (m+n) (fun i j => a i j + b i j) =
        fun i j => centered red (m+n) a i j + centered red (m+n) b i j := by
      funext i j; simp [centered,mul_add]
    rw [square,centered_conv,hadd,centered_conv,centered_conv]
    simpa [square] using sum2_add
      (sum2_add (sum2_conv hf.variance hg.mass) (sum2_conv hf.mean hg.mean))
      (sum2_add (sum2_conv hf.mean hg.mean) (sum2_conv hf.mass hg.variance))

end ParityMoment

namespace ParityMoment
open Finset

noncomputable def jump (t : ℝ) (i : ℕ) := if i=0 then 0 else t^i/i.factorial

theorem jump_mass (t : ℝ) : HasSum (jump t) (Real.exp t-1) := by
  have h : HasSum (fun i : ℕ => t^i / i.factorial) (Real.exp t) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp t
  have one : HasSum (fun i : ℕ => if i=0 then (1:ℝ) else 0) 1 := hasSum_ite_eq 0 1
  apply (h.sub one).congr_fun
  intro i
  by_cases hi : i=0 <;> simp [jump,hi]

theorem jump_first (t : ℝ) :
    HasSum (fun i : ℕ => i * jump t i) (t*Real.exp t) := by
  have h : HasSum (fun i : ℕ => t^i / i.factorial) (Real.exp t) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp t
  rw [←hasSum_nat_add_iff' 1]
  simpa only [sum_range_one,Nat.cast_zero,zero_mul,sub_zero] using
    (h.mul_left t).congr_fun (fun i => by
      simp [jump,Nat.factorial_succ,pow_succ]
      field_simp)

theorem jump_factorial_second (t : ℝ) :
    HasSum (fun i : ℕ => (i:ℝ)*((i:ℝ)-1)*jump t i) (t^2*Real.exp t) := by
  have h : HasSum (fun i : ℕ => t^i / i.factorial) (Real.exp t) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp t
  rw [←hasSum_nat_add_iff' 2]
  have hz : ∑ i ∈ range 2, (i:ℝ)*((i:ℝ)-1)*jump t i = 0 := by norm_num [sum_range_succ]
  rw [hz,sub_zero]
  apply (h.mul_left (t^2)).congr_fun
  intro i
  simp [jump,Nat.factorial_succ,pow_succ]
  field_simp
  ring

end ParityMoment

namespace ParityMoment
open Finset
noncomputable section

def axes (f g : ℕ → ℝ) : Grid := fun i j => (if j=0 then f i else 0) + (if i=0 then g j else 0)

theorem sum_axes {f g : ℕ → ℝ} {F G : ℝ} (hf : HasSum f F) (hg : HasSum g G) :
    Sum2 (axes f g) (F+G) := by
  apply sum2_add
  · exact ⟨f,fun i => hasSum_ite_eq 0 (f i),hf⟩
  · refine ⟨fun i => if i=0 then G else 0,?_,hasSum_ite_eq 0 G⟩
    intro i
    by_cases h : i=0 <;> simp [h,hg,hasSum_zero]

theorem weighted_axes (red : Bool) (u f : ℕ → ℝ) :
    (fun i j => u (if red then i else j) * axes f f i j) =
      if red then axes (fun i => u i * f i) (fun j => u 0 * f j)
      else axes (fun i => u 0 * f i) (fun j => u j * f j) := by
  funext i j
  cases red <;> by_cases hi : i=0 <;> by_cases hj : j=0 <;> simp [axes,hi,hj,mul_add]

theorem sum_weighted_axes (red : Bool) (u f : ℕ → ℝ) {U F : ℝ}
    (hU : HasSum (fun i => u i * f i) U) (hF : HasSum f F) :
    Sum2 (fun i j => u (if red then i else j) * axes f f i j) (U+u 0*F) := by
  rw [weighted_axes]
  cases red
  · simpa [add_comm] using sum_axes (hF.mul_left (u 0)) hU
  · simpa using sum_axes hU (hF.mul_left (u 0))

def kernel (t : ℝ) : Grid := fun i j => (2*(Real.exp t-1))⁻¹ * axes (jump t) (jump t) i j

theorem kernel_moments {t : ℝ} (ht : 0 < t) (he : t*Real.exp t=2*(Real.exp t-1)) (red : Bool) :
    Moments red 1 (kernel t) t := by
  let a := Real.exp t-1
  have ha : 0<a := sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)
  have hmass : HasSum (jump t) a := jump_mass t
  have hf := jump_first t
  have h₂ := jump_factorial_second t
  have hmean : HasSum (fun i : ℕ => ((i:ℝ)-1)*jump t i) (t*Real.exp t-a) := by
    apply (hf.sub hmass).congr_fun
    intro i
    ring
  have hvar : HasSum (fun i : ℕ => ((i:ℝ)-1)^2*jump t i) (t^2*Real.exp t-t*Real.exp t+a) := by
    apply ((h₂.sub hf).add hmass).congr_fun
    intro i
    ring
  refine ⟨?_,?_,?_⟩
  · have h := sum2_smul (sum_axes hmass hmass) ((2*a)⁻¹)
    rw [show (2*a)⁻¹*(a+a)=1 by field_simp; ring] at h
    exact h
  · have h := sum2_smul (sum_weighted_axes red (fun i => (i:ℝ)-1) _ hmean hmass) ((2*a)⁻¹)
    have hc : t*Real.exp t=2*a := he
    convert h using 1
    · funext i j
      cases red <;> simp [centered,kernel,location,a] <;> ring
    · norm_num; rw [hc]; ring_nf; simp
  · have h := sum2_smul (sum_weighted_axes red (fun i => ((i:ℝ)-1)^2) _ hvar hmass) ((2*a)⁻¹)
    have hc : t*Real.exp t=2*a := he
    convert h using 1
    · funext i j
      cases red <;> simp [square,centered,kernel,location,a] <;> ring
    · norm_num
      field_simp
      nlinarith only [hc,congrArg (t*·) hc]

end
end ParityMoment

namespace ParitySeries
open ParityMoment Finset PowerSeries
noncomputable section
private theorem weight_kernel (t : ℝ) (i j : ℕ) :
    weight pureBlock t i j / (2*(Real.exp t-1)) = kernel t i j := by
  rw [weight_pure]
  simp [kernel,axes,atom,ParityMoment.jump,div_eq_inv_mul]

theorem walk_conv (t : ℝ) (m : ℕ) :
    walk t (2*(Real.exp t-1)) (m+1) = conv (kernel t) (walk t (2*(Real.exp t-1)) m) := by
  funext i j
  simp only [walk,pow_succ' pureBlock,weight_mul,Finset.sum_div,conv]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  rw [←weight_kernel,pow_succ' (2*(Real.exp t-1))]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

private theorem walk_base (t D : ℝ) (i j : ℕ) :
    walk t D 0 i j = if i=0 ∧ j=0 then 1 else 0 := by
  by_cases hi : i=0 <;> by_cases hj : j=0 <;> simp [walk,weight,val,coeff_one,hi,hj]

theorem walk_moments {t : ℝ} (ht : 0 < t) (he : t*Real.exp t=2*(Real.exp t-1))
    (red : Bool) (m : ℕ) : Moments red m (walk t (2*(Real.exp t-1)) m) (m*t) := by
  induction m with
  | zero =>
    let D := 2*(Real.exp t-1)
    have H : Sum2 (walk t D 0) 1 := by
      refine ⟨fun i => if i=0 then 1 else 0,?_,hasSum_ite_eq 0 1⟩
      intro i
      change HasSum (fun j => walk t D 0 i j) _
      by_cases hi : i=0
      · simpa [hi,walk_base] using hasSum_ite_eq (0:ℕ) (1:ℝ)
      · simp [hi,walk_base]
    have hZ : Sum2 (fun _ _ => 0) 0 := ⟨fun _ => 0,fun _ => hasSum_zero,hasSum_zero⟩
    have hz : centered red 0 (walk t D 0) = fun _ _ => 0 := by
      funext i j
      cases red <;> by_cases hi : i=0 <;> by_cases hj : j=0 <;> simp [centered,location,walk_base,hi,hj]
    refine ⟨H,?_,?_⟩
    · exact hz ▸ hZ
    · change Sum2 (centered red 0 (centered red 0 (walk t D 0))) _
      rw [hz]
      change Sum2 (fun i j => (location red i j - (0:ℕ))*0) _
      simpa using hZ
  | succ m ih =>
    rw [walk_conv]
    have h := add_independent (kernel_moments ht he red) ih
    convert h using 1 <;> push_cast <;> ring

end
end ParitySeries

namespace ParityConcentration
open Finset

/-- A finite piece of a distribution carrying mass at least three quarters and
small centered second moment contains a point of polynomially large mass in
the prescribed central square. -/
theorem central_point (S : Finset (ℕ × ℕ)) (A : ℕ × ℕ → ℝ)
    (hA : ∀ x, 0 ≤ A x) (m h : ℕ) (hh : 0 < h)
    (hmass : 3/4 ≤ ∑ x ∈ S, A x)
    (hvar : ∑ x ∈ S, (((x.1:ℝ)-m)^2 + ((x.2:ℝ)-m)^2) * A x ≤ (h:ℝ)^2/4) :
    ∃ x, x.1 ≤ m+h ∧ m ≤ x.1+h ∧ x.2 ≤ m+h ∧ m ≤ x.2+h ∧
      1 / (2*((m+h+1:ℕ):ℝ)^2) ≤ A x := by
  classical
  let good := fun x : ℕ × ℕ => x.1 ≤ m+h ∧ m ≤ x.1+h ∧ x.2 ≤ m+h ∧ m ≤ x.2+h
  let T := S.filter good
  let bad := S.filter (fun x => ¬good x)
  let V := fun x : ℕ × ℕ => ((x.1:ℝ)-m)^2 + ((x.2:ℝ)-m)^2
  have cost x (hx : ¬good x) : (h:ℝ)^2 ≤ V x := by
    dsimp [good] at hx
    push Not at hx
    dsimp [V]
    by_cases hc : m+h < x.1
    · have h₁ : (m:ℝ)+h ≤ x.1 := by exact_mod_cast hc.le
      nlinarith [sq_nonneg ((x.2:ℝ)-m), mul_nonneg (by linarith : 0 ≤ (x.1:ℝ)-m-h) (by linarith : 0 ≤ (x.1:ℝ)-m+h)]
    · by_cases hd : x.1+h < m
      · have h₁ : (x.1:ℝ)+h ≤ m := by exact_mod_cast hd.le
        nlinarith [sq_nonneg ((x.2:ℝ)-m), mul_nonneg (by linarith : 0 ≤ (m:ℝ)-x.1-h) (by linarith : 0 ≤ (m:ℝ)-x.1+h)]
      · by_cases he : m+h < x.2
        · have h₁ : (m:ℝ)+h ≤ x.2 := by exact_mod_cast he.le
          nlinarith [sq_nonneg ((x.1:ℝ)-m), mul_nonneg (by linarith : 0 ≤ (x.2:ℝ)-m-h) (by linarith : 0 ≤ (x.2:ℝ)-m+h)]
        · have hf : x.2+h < m := by omega
          have h₁ : (x.2:ℝ)+h ≤ m := by exact_mod_cast hf.le
          nlinarith [sq_nonneg ((x.1:ℝ)-m), mul_nonneg (by linarith : 0 ≤ (m:ℝ)-x.2-h) (by linarith : 0 ≤ (m:ℝ)-x.2+h)]
  have hB : (h:ℝ)^2 * ∑ x ∈ bad, A x ≤ (h:ℝ)^2/4 := calc
    _ = ∑ x ∈ bad, (h:ℝ)^2*A x := Finset.mul_sum ..
    _ ≤ ∑ x ∈ bad, V x*A x := sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (cost x (mem_filter.mp hx).2) (hA x)
    _ ≤ ∑ x ∈ S, V x*A x := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (hA x)
    _ ≤ _ := hvar
  have hbc : ∑ x ∈ bad, A x ≤ 1/4 := by
    apply (le_of_mul_le_mul_left ?_ (sq_pos_of_pos (by exact_mod_cast hh : 0 < (h:ℝ))))
    linarith only [hB]
  have split : ∑ x ∈ T, A x + ∑ x ∈ bad, A x = ∑ x ∈ S, A x := sum_filter_add_sum_filter_not ..
  have hT : 1/2 ≤ ∑ x ∈ T, A x := by linarith
  have hex : T.Nonempty := by by_contra! e; simp [e] at hT; norm_num at hT
  obtain ⟨x,hx,hmax⟩ := exists_max_image T A hex
  have hc : T.card ≤ (m+h+1)^2 := by
    have hs : T ⊆ (range (m+h+1)) ×ˢ (range (m+h+1)) := by
      intro y hy
      have hy' : good y := (mem_filter.mp hy).2
      exact mem_product.mpr ⟨mem_range.mpr (by dsimp [good] at hy'; omega),mem_range.mpr (by dsimp [good] at hy'; omega)⟩
    simpa [pow_two] using card_le_card hs
  have hsum : ∑ y ∈ T, A y ≤ (T.card:ℝ)*A x := by
    simpa [nsmul_eq_mul] using sum_le_sum (fun y hy => hmax y hy)
  have hbound := hsum.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc : (T.card:ℝ) ≤ ((m+h+1:ℕ):ℝ)^2) (hA x))
  have hg : good x := (mem_filter.mp hx).2
  refine ⟨x,hg.1,hg.2.1,hg.2.2.1,hg.2.2.2,?_⟩
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [hT,hbound]

end ParityConcentration

namespace ParityMoment
open Filter Finset
open scoped Topology

theorem finite_mass {f : Grid} (h : Sum2 f 1) :
    ∃ i j, 3/4 ≤ ∑ a ∈ range i, ∑ b ∈ range j, f a b := by
  obtain ⟨u,hu,hU⟩ := h
  obtain ⟨i,hi⟩ := (hU.tendsto_sum_nat.eventually_const_lt (show (7:ℝ)/8 < 1 by norm_num)).exists
  have lim : Tendsto (fun j => ∑ a ∈ range i, ∑ b ∈ range j, f a b) atTop
      (𝓝 (∑ a ∈ range i, u a)) := tendsto_finsetSum _ fun a _ => (hu a).tendsto_sum_nat
  obtain ⟨j,hj⟩ := (lim.eventually_const_lt (show (3:ℝ)/4 < ∑ a ∈ range i, u a by linarith)).exists
  exact ⟨i,j,hj.le⟩

theorem finite_le_total {f : Grid} {F : ℝ} (h : Sum2 f F) (hn : ∀ a b, 0 ≤ f a b)
    (i j : ℕ) : ∑ a ∈ range i, ∑ b ∈ range j, f a b ≤ F := by
  obtain ⟨u,hu,hU⟩ := h
  calc
    _ ≤ ∑ a ∈ range i, u a := sum_le_sum fun a _ => (hu a).tsum_eq ▸ (hu a).summable.sum_le_tsum (range j) (fun b _ => hn a b)
    _ ≤ _ := hU.tsum_eq ▸ hU.summable.sum_le_tsum (range i) (fun a _ => (hu a).nonneg (hn a))

theorem central_from_moments {f : Grid} {m h : ℕ} {V W : ℝ}
    (hred : Moments true m f V) (hblue : Moments false m f W)
    (hn : ∀ a b, 0 ≤ f a b) (hh : 0 < h) (hv : V+W ≤ (h:ℝ)^2/4) :
    ∃ x : ℕ × ℕ, x.1 ≤ m+h ∧ m ≤ x.1+h ∧ x.2 ≤ m+h ∧ m ≤ x.2+h ∧
      1/(2*((m+h+1:ℕ):ℝ)^2) ≤ f x.1 x.2 := by
  obtain ⟨i,j,hMass⟩ := finite_mass hred.mass
  apply ParityConcentration.central_point ((range i) ×ˢ (range j)) _ (fun x => hn x.1 x.2) m h hh
  · simpa only [sum_product] using hMass
  · rw [sum_product]
    have H : Sum2 (fun a b => (((a:ℝ)-m)^2 + ((b:ℝ)-m)^2)*f a b) (V+W) := by
      convert sum2_add hred.variance hblue.variance using 1
      funext a b
      simp only [square,centered,location,Bool.false_eq_true,if_false,if_true]
      ring
    exact (finite_le_total H (fun a b => mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (hn a b)) i j).trans hv

end ParityMoment

namespace ParityRadius
open Real Filter
open scoped Topology

noncomputable def radius (n : ℕ) := ⌈4 * Real.sqrt (n:ℝ)⌉₊ + 1

theorem radius_pos (n : ℕ) : 0 < radius n := Nat.succ_pos _

theorem radius_square (n : ℕ) : 4*(n:ℝ) ≤ (radius n : ℝ)^2/4 := by
  have h := Nat.le_ceil (4*sqrt (n:ℝ))
  have ht : 4*sqrt (n:ℝ) ≤ (radius n : ℝ) := by
    unfold radius
    push_cast
    linarith
  nlinarith [sq_sqrt (show 0 ≤ (n:ℝ) by positivity),
    mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ (radius n : ℝ)+4*sqrt (n:ℝ) by positivity)]

theorem radius_small : Tendsto (fun n => (radius n : ℝ)/(n:ℝ)) atTop (𝓝 0) := by
  have hs := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hzero := (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ))
  have hu : Tendsto (fun n : ℕ => 4/sqrt (n:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def,div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hs).const_mul (4:ℝ)
  have h := hu.add hzero
  simp only [zero_add] at h
  apply squeeze_zero' (Eventually.of_forall fun n => by positivity) _ h
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs' := Real.sqrt_pos.mpr hp
  have hc := Nat.ceil_lt_add_one (show 0 ≤ 4*sqrt (n:ℝ) by positivity)
  have hR : (radius n : ℝ) ≤ 4*sqrt (n:ℝ)+2 := by
    unfold radius
    push_cast
    linarith
  change (radius n : ℝ)/n ≤ 4/sqrt n+2/n
  calc
    _ ≤ (4*sqrt (n:ℝ)+2)/n := div_le_div_of_nonneg_right hR hp.le
    _ = _ := by field_simp; nlinarith [Real.sq_sqrt hp.le]
end ParityRadius

namespace ParityRadius
open Real Filter
open scoped Topology
theorem small_root : Tendsto (fun n : ℕ => ((n:ℝ)+1)^((n:ℝ)⁻¹)) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => log ((n:ℝ)+1)/n) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h1 := h0.comp (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)
    have h2 := (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).const_add 1
    have h3 := h1.mul h2
    simp only [zero_mul] at h3
    apply h3.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    change log ((n:ℝ)+1) / (n+1) * (1+1/n) = _
    field_simp
  have he := Real.continuous_exp.continuousAt.tendsto.comp h
  rw [exp_zero] at he
  apply he.congr
  intro n
  simp [Real.rpow_def_of_pos (by positivity : 0 < (n:ℝ)+1), div_eq_mul_inv]


end ParityRadius

namespace ParityRadius
open Real Filter
open scoped Topology

noncomputable def loss (p : ℝ) (n : ℕ) : ℝ :=
    p^(radius n+radius n)/(2*((n:ℝ)+1)^2)

theorem loss_root {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n : ℕ => (loss p n)^(1/(n:ℝ))) atTop (𝓝 1) := by
  have h := radius_small.add radius_small
  have he : Tendsto (fun n : ℕ => ((radius n+radius n:ℕ):ℝ)/(n:ℝ)) atTop (𝓝 0) := by
    simpa [Nat.cast_add,add_div] using h
  have hnum : Tendsto (fun n : ℕ => p^(((radius n+radius n:ℕ):ℝ)/(n:ℝ))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuousAt_const_rpow (b:=0) hp.ne').tendsto.comp he
  have htwo : Tendsto (fun n : ℕ => (2:ℝ)^(1/(n:ℝ))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuousAt_const_rpow (b:=0) (by norm_num : (2:ℝ) ≠ 0)).tendsto.comp
      (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
  have hden := htwo.mul (small_root.pow 2)
  simp only [one_pow,one_mul] at hden
  have ht := hnum.div hden (one_ne_zero)
  simp only [div_one] at ht
  apply ht.congr
  intro n
  change p^(((radius n+radius n:ℕ):ℝ)/(n:ℝ)) /
    ((2:ℝ)^(1/(n:ℝ))*(((n:ℝ)+1)^((n:ℝ)⁻¹))^2) = _
  unfold loss
  rw [Real.div_rpow (pow_nonneg hp.le _) (by positivity),
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg _),
    ←Real.rpow_natCast_mul hp.le,
    ←Real.rpow_natCast_mul (by positivity : 0 ≤ (n:ℝ)+1),
    ←Real.rpow_mul_natCast (by positivity : 0 ≤ (n:ℝ)+1)]
  simp [div_eq_mul_inv,mul_comm]

end ParityRadius

namespace ParitySeries
open ParityMoment ParityRadius Finset Filter
open scoped Topology

theorem diagonal_walk_lower {t : ℝ} (ht : 1 < t) (ht₂ : t < 2)
    (he : t*Real.exp t=2*(Real.exp t-1)) :
    ∀ᶠ n : ℕ in atTop, loss (1/(6*(2*(Real.exp t-1)))) n ≤
      walk t (2*(Real.exp t-1)) n n n := by
  let D := 2*(Real.exp t-1)
  have ht₀ : 0 < t := by linarith
  have hD : 0 < D := mul_pos (by norm_num) (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht₀))
  filter_upwards [radius_small.eventually_lt_const (show (0:ℝ)<1/2 by norm_num),
    eventually_gt_atTop (0:ℕ)] with n hsmall hn
  let h := radius n
  let m := n - (h+h)
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  have hl : h+h ≤ n := by
    apply Nat.le_of_lt
    have h' := (div_lt_iff₀ hn₀).mp hsmall
    exact_mod_cast (show ((h:ℝ)+(h:ℝ)) < n by change (h:ℝ) < _ at h'; linarith)
  have hlen : m+(h+h)=n := Nat.sub_add_cancel hl
  have hm : (m:ℝ) ≤ n := by exact_mod_cast Nat.sub_le n (h+h)
  have hv : (m:ℝ)*t + (m:ℝ)*t ≤ (h:ℝ)^2/4 := by
    have := radius_square n
    nlinarith [mul_nonneg (show 0 ≤ (m:ℝ) by positivity) (le_of_lt (sub_pos.mpr ht₂))]
  have hnon (i j : ℕ) : 0 ≤ walk t D m i j :=
    div_nonneg (weight_nonneg (pos_pow pure_pos m) ht₀.le _ _) (pow_nonneg hD.le _)
  obtain ⟨⟨i,j⟩,hi,hi',hj,hj',hxy⟩ := central_from_moments
    (walk_moments ht₀ he true m) (walk_moments ht₀ he false m) hnon (radius_pos n) hv
  dsimp only at hi hi' hj hj' hxy
  have hc := walk_correct ht.le hD n m h i j hlen (by omega) (by omega) (by omega) (by omega)
  have hpoly : 1/(2*((n:ℝ)+1)^2) ≤ 1/(2*((m+h+1:ℕ):ℝ)^2) := by
    gcongr
    exact_mod_cast (show m+h+1 ≤ n+1 by omega)
  calc
    _ = (1/(6*D))^(h+h) * (1/(2*((n:ℝ)+1)^2)) := by simp [loss,h,D,div_eq_mul_inv]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hpoly.trans hxy) (pow_nonneg (by positivity) _)).trans hc

end ParitySeries

namespace ParityBlocks
open Real Set

/-- The real saddle gives the Lambert-W characterization used in the upstream statement. -/
theorem saddle_exists : ∃ r w : ℝ, 1 < r ∧ r < 2 ∧ -1 < w ∧ w < 0 ∧
    w * exp w = -2 * exp (-2) ∧ r * exp r = 2*(exp r - 1) ∧
    2*(exp r - 1)/r^2 = -2/(w*(2+w)) := by
  let f := fun x : ℝ => x*exp x - 2*(exp x-1)
  have h₁ : f 1 < 0 := by dsimp [f]; linarith [exp_one_gt_two]
  have h₂ : 0 < f 2 := by dsimp [f]; ring_nf; norm_num
  obtain ⟨r, hr, hz⟩ := intermediate_value_Icc (show (1:ℝ) ≤ 2 by norm_num)
    (show ContinuousOn f (Icc 1 2) by fun_prop)
    (show 0 ∈ Icc (f 1) (f 2) from ⟨h₁.le,h₂.le⟩)
  have hr₁ : 1 < r := lt_of_le_of_ne hr.1 (by rintro rfl; linarith)
  have hr₂ : r < 2 := lt_of_le_of_ne hr.2 (by rintro rfl; linarith)
  change r*exp r - 2*(exp r-1) = 0 at hz
  have he : (r-2)*exp r = -2 := by linarith only [hz] 
  refine ⟨r,r-2,hr₁,hr₂,by linarith,by linarith,?_,by linarith,?_⟩
  · rw [sub_eq_add_neg,exp_add,← mul_assoc]
    exact congrArg (· * exp (-2)) he
  · have hn : r-2 ≠ 0 := by linarith
    have hr₀ : r ≠ 0 := by linarith
    rw [show 2+(r-2)=r by ring, ←he, mul_div_mul_left _ _ hn]
    rw [show 2*(exp r-1)=r*exp r by linarith]
    field_simp [hr₀]
end ParityBlocks

namespace OMA.S_oeis_a363435
open ParitySeries ParityRadius Filter Real
open scoped Topology

theorem lower_count {t : ℝ} (ht : 1 < t) (ht₂ : t < 2)
    (he : t*Real.exp t=2*(Real.exp t-1)) :
    ∀ᶠ n : ℕ in atTop, loss (1/(6*(2*(Real.exp t-1)))) n *
      (2*(Real.exp t-1)/t^2)^n ≤ (a n : ℝ)/n.factorial := by
  let D := 2*(Real.exp t-1)
  have ht₀ : 0 < t := by linarith
  have hD : 0 < D := mul_pos (by norm_num) (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht₀))
  filter_upwards [diagonal_walk_lower ht ht₂ he] with n h
  apply le_trans _ (bounds n ht₀).1
  have hn : (0:ℝ) < t^n := pow_pos ht₀ n
  have h' : loss (1/(6*D)) n * D^n ≤ (val (pureBlock^n) n n : ℝ)*t^n*t^n :=
    (le_div_iff₀ (pow_pos hD n)).mp h
  change loss _ n * (D/t^2)^n ≤ _
  rw [div_pow,←mul_div_assoc,div_le_iff₀ (by positivity : 0 < (t^2)^n),pow_right_comm,pow_two]
  linarith only [h']

theorem limit_result : ∃ w : ℝ, -1 < w ∧ w < 0 ∧ w * Real.exp w = -2 * Real.exp (-2) ∧
      Tendsto (fun n : ℕ => ((a n : ℝ)/n.factorial)^(1/(n:ℝ))) atTop (𝓝 (-2/(w*(2+w)))) := by
  obtain ⟨t,w,ht,ht₂,hw,hw',hew,hs,hC⟩ := ParityBlocks.saddle_exists
  refine ⟨w,hw,hw',hew,?_⟩
  rw [←hC]
  let D := 2*(Real.exp t-1)
  let C := D/t^2
  let p := 1/(6*D)
  have ht₀ : 0 < t := by linarith
  have hD : 0 < D := mul_pos (by norm_num) (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht₀))
  have hC' : 0 < C := div_pos hD (sq_pos_of_pos ht₀)
  have hp : 0 < p := by dsimp [p]; positivity
  apply tendsto_order.mpr
  constructor
  · intro l hl
    have hh := (loss_root hp).mul_const C
    rw [one_mul] at hh
    filter_upwards [hh.eventually_const_lt hl,lower_count ht ht₂ hs,eventually_gt_atTop (0:ℕ)]
      with n h₁ h₂ hn
    have hL : 0 ≤ loss p n := by unfold loss; positivity
    have hr := Real.rpow_le_rpow (mul_nonneg hL (pow_nonneg hC'.le n)) h₂
      (by positivity : 0 ≤ 1/(n:ℝ))
    rw [Real.mul_rpow hL (pow_nonneg hC'.le _),one_div,Real.pow_rpow_inv_natCast hC'.le hn.ne'] at hr
    exact h₁.trans_le (by simpa only [one_div] using hr)
  · intro l hl
    have hε : 0 < l-C := sub_pos.mpr hl
    simpa [C,D] using eventual_upper_root ht₀ (l-C) hε

end OMA.S_oeis_a363435

theorem OMA.solution : type_of% @OMA.S_oeis_a363435.main := OMA.S_oeis_a363435.limit_result
