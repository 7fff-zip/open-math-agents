import OMAStatements.S_oeis_a366141

/-!
# The complementary-column limit for Critzer's Frobenius-form matrix triangle

OEIS A366141 (Geoffrey Critzer, 2023) gives the labelled generating function
in terms of acyclic digraphs. We count the singleton-component matrices by
choosing their diagonal separately. Every additional matrix has a repeated
row and column in a strongly connected component, and deleting the larger
of two such indices preserves the marked-component count. This gives a
bounded error relative to the singleton count, which grows by a factor
of at least two to the power of the previous size at each new vertex.
-/

namespace Critzer
open OMA.S_oeis_a366141
abbrev Mat (n : ℕ) := Fin n → Fin n → Bool
def Simple {n : ℕ} (r : Mat n) : Prop := ∀ i j, SameComp r i j → i=j
noncomputable def B (n k : ℕ) : ℕ := Set.ncard {r : Mat n | Simple r ∧ numOnes r=k}
theorem simple_ok {n : ℕ} {r : Mat n} (h : Simple r) : Ok r :=
  fun i j i' j' hi hj => by rw [h i i' hi,h j j' hj]
theorem base_le_count (n k : ℕ) : B n k ≤ T n k :=
  Set.ncard_le_ncard (fun _ hr => ⟨simple_ok hr.1,hr.2⟩)
theorem count_zero {n k : ℕ} (hk : n<k) : T n k = 0 := by
  have hsub (r : Mat n) : numOnes r ≤ n := by
    unfold numOnes
    exact (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq (by simp)
  unfold T
  have empty : {r : Mat n | Ok r ∧ numOnes r=k} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro r hr
    have := hsub r
    change Ok r ∧ numOnes r=k at hr
    omega
  rw [empty,Set.ncard_empty]
end Critzer

namespace Critzer
open OMA.S_oeis_a366141

abbrev DAGType (n : ℕ) := {r : Mat n // Simple r ∧ ∀ i, r i i = false}
noncomputable def D (n : ℕ) : ℕ := Nat.card (DAGType n)

private def marks {n : ℕ} (r : Mat n) : Finset (Fin n) := Finset.univ.filter (fun i => r i i = true)
private def paint {n : ℕ} (r : Mat n) (s : Finset (Fin n)) : Mat n :=
  fun i j => if i=j then decide (i∈s) else r i j

private theorem transport_path {n : ℕ} {r t : Mat n} (off : ∀ i j, i≠j → r i j=t i j)
    {i j : Fin n} (h : Reach r i j) : Reach t i j := by
  induction h with
  | refl => exact .refl
  | @tail a b _ edge ih =>
    by_cases eq : a=b
    · subst b;exact ih
    · exact ih.tail ((off a b eq) ▸ edge)

private theorem paint_simple {n : ℕ} {r : Mat n} (hr : Simple r) (s : Finset (Fin n)) :
    Simple (paint r s) := by
  have off (i j : Fin n) (h : i≠j) : paint r s i j = r i j := by simp [paint,h]
  exact fun i j h => hr i j ⟨transport_path off h.1,transport_path off h.2⟩

private theorem marked_ones {n : ℕ} {r : Mat n} (hr : Simple r) : numOnes r = (marks r).card := by
  unfold numOnes
  convert Set.ncard_coe_finset (marks r) using 2
  ext i
  simp only [marks,Set.mem_ofPred_eq,Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨And.left,fun h => ⟨h,fun j hj => (hr _ _ hj).le⟩⟩

private theorem paint_marks {n : ℕ} (r : Mat n) (s : Finset (Fin n)) : marks (paint r s) = s := by
  ext i;simp [marks,paint]

private noncomputable def bEquiv (n k : ℕ) :
    {r : Mat n // Simple r ∧ numOnes r=k} ≃
      (↥((Finset.univ : Finset (Fin n)).powersetCard k) × DAGType n) where
  toFun v := (⟨marks v.val,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(marked_ones v.property.1).symm.trans v.property.2⟩⟩,
    ⟨paint v.val ∅,paint_simple v.property.1 _,by simp [paint]⟩)
  invFun z := ⟨paint z.2.val z.1.val,paint_simple z.2.property.1 _,by
    rw [marked_ones (paint_simple z.2.property.1 _),paint_marks]
    exact (Finset.mem_powersetCard.mp z.1.property).2⟩
  left_inv v := by
    apply Subtype.ext;funext i j
    by_cases e : i=j
    · subst j;simp [paint,marks]
    · simp [paint,e]
  right_inv z := by
    apply Prod.ext
    · exact Subtype.ext (paint_marks _ _)
    · apply Subtype.ext;funext i j
      by_cases e : i=j
      · subst j;simp [paint,z.2.property.2]
      · simp [paint,e]

theorem B_formula (n k : ℕ) : B n k = n.choose k * D n := by
  classical
  unfold B
  rw [Set.ncard_eq_toFinset_card',Set.toFinset_card,←Nat.card_eq_fintype_card]
  change Nat.card {r : Mat n // Simple r ∧ numOnes r=k} = _
  rw [Nat.card_congr (bEquiv n k),Nat.card_prod]
  simp [D,Nat.card_eq_fintype_card]

theorem B_symm (n k : ℕ) (hk : k≤n) : B n (n-k)=B n k := by
  rw [B_formula,B_formula,Nat.choose_symm hk]

theorem D_pos (n : ℕ) : 0 < D n := by
  let z : Mat n := fun _ _ => false
  have hz : Simple z := by
    intro a b h
    have path := h.1
    induction path with
    | refl => rfl
    | tail _ e _ => contradiction
  let : Nonempty (DAGType n) := ⟨⟨z,hz,fun _ => rfl⟩⟩
  exact Nat.card_pos

private def sink {n : ℕ} (r : Mat n) (f : Fin n→Bool) : Mat (n+1) :=
  Fin.cases (fun _ => false) (fun a => Fin.cases (f a) (r a))

private def liftReach {n : ℕ} (r : Mat n) (i j : Fin (n+1)) : Prop :=
  Fin.cases (j=0) (fun a => Fin.cases True (Reach r a) j) i

private theorem reach_sink {n : ℕ} {r : Mat n} {f : Fin n→Bool} {i j : Fin (n+1)}
    (h : Reach (sink r f) i j) : liftReach r i j := by
  induction h with
  | refl =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact Relation.ReflTransGen.refl
  | @tail a b _ edge ih =>
    cases a using Fin.cases with
    | zero => simp [sink] at edge
    | succ a =>
      cases b using Fin.cases with
      | zero =>
        cases i using Fin.cases with
        | zero => rfl
        | succ i => trivial
      | succ b =>
        cases i using Fin.cases with
        | zero => simp [liftReach] at ih
        | succ i => exact Relation.ReflTransGen.tail ih edge

private def extension {n : ℕ} (p : (Fin n→Bool) × DAGType n) : DAGType (n+1) := by
  refine ⟨sink p.2.val p.1,?_,?_⟩
  · intro i j hp
    have hij := reach_sink hp.1
    have hji := reach_sink hp.2
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp_all [liftReach]
    exact p.2.property.1 _ _ ⟨hij,hji⟩
  · intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact p.2.property.2 i

theorem D_growth (n : ℕ) : 2^n * D n ≤ D (n+1) := by
  have inj : Function.Injective (extension (n:=n)) := by
    intro p q he
    apply Prod.ext
    · funext i
      exact congrArg (fun v : DAGType (n+1) => v.val i.succ 0) he
    · apply Subtype.ext;funext i j
      exact congrArg (fun v : DAGType (n+1) => v.val i.succ j.succ) he
  have h := Nat.card_le_card_of_injective extension inj
  rw [Nat.card_prod,Nat.card_fun] at h
  simpa [D] using h

end Critzer

namespace Critzer
open OMA.S_oeis_a366141

private def smaller {n : ℕ} (d : Fin (n+1)) (r : Mat (n+1)) : Mat n :=
  fun i j => r (d.succAbove i) (d.succAbove j)

private def shrink {n : ℕ} (d : Fin (n+1)) (z : Fin n) : Fin (n+1) → Fin n :=
  Fin.insertNth (α := fun _ => Fin n) d z id

@[local simp] private theorem shrink_self {n : ℕ} (d : Fin (n+1)) (z : Fin n) : shrink d z d=z := by
  simp [shrink]
@[local simp] private theorem shrink_in {n : ℕ} (d : Fin (n+1)) (z i : Fin n) :
    shrink d z (d.succAbove i)=i := by simp [shrink]

private theorem same_rfl {n : ℕ} (r : Mat n) (i : Fin n) : SameComp r i i := ⟨.refl,.refl⟩

private theorem lift_same {n m : ℕ} {r : Mat n} {s : Mat m} (f : Fin n → Fin m)
    (edges : ∀ i j, r i j = true → s (f i) (f j) = true) {i j} (h : SameComp r i j) :
    SameComp s (f i) (f j) :=
  ⟨h.1.lift (p:=fun a b => s a b=true) f edges,h.2.lift (p:=fun a b => s a b=true) f edges⟩

private theorem mirror {n : ℕ} {r : Mat (n+1)} {d : Fin (n+1)} {z : Fin n}
    (ht : SameComp r d (d.succAbove z)) (i : Fin (n+1)) :
    SameComp r i (d.succAbove (shrink d z i)) := by
  by_cases he : i=d
  · subst i; simpa using ht
  · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq he
    simp only [shrink_in]; exact same_rfl _ _

private theorem reconstruct {n : ℕ} {r : Mat (n+1)} {d : Fin (n+1)} {z : Fin n}
    (hr : Ok r) (ht : SameComp r d (d.succAbove z)) (i j : Fin (n+1)) :
    r i j = smaller d r (shrink d z i) (shrink d z j) :=
  hr _ _ _ _ (mirror ht _) (mirror ht _)

private theorem ok_smaller {n : ℕ} {r : Mat (n+1)} {d : Fin (n+1)} (hr : Ok r) : Ok (smaller d r) :=
  fun _ _ _ _ hi hj => hr _ _ _ _ (lift_same d.succAbove (fun _ _ he => he) hi)
    (lift_same d.succAbove (fun _ _ he => he) hj)

private def Marked {n : ℕ} (r : Mat n) (i : Fin n) : Prop :=
  r i i=true ∧ ∀ j, SameComp r i j → i≤j

private theorem rep_small {n : ℕ} {r : Mat (n+1)} {d : Fin (n+1)} {z : Fin n}
    (hr : Ok r) (ht : SameComp r d (d.succAbove z)) (hz : d.succAbove z < d) (i : Fin n) :
    Marked (smaller d r) i ↔ Marked r (d.succAbove i) := by
  constructor
  · rintro ⟨hm,hl⟩
    refine ⟨hm,fun j h => ?_⟩
    have hp := lift_same (shrink d z) (r:=r) (s:=smaller d r)
      (fun a b he => (reconstruct hr ht a b) ▸ he) h
    rw [shrink_in] at hp
    have hle := (Fin.strictMono_succAbove d).monotone (hl _ hp)
    by_cases h' : j=d
    · subst j; simpa using hle.trans (by simpa using hz.le)
    · obtain ⟨u,rfl⟩ := Fin.exists_succAbove_eq h'
      simpa using hle
  · rintro ⟨hm,hl⟩
    exact ⟨hm,fun j h => (Fin.strictMono_succAbove d).le_iff_le.mp
      (hl _ (lift_same d.succAbove (fun _ _ h' => h') h))⟩

private theorem num_smaller {n : ℕ} {r : Mat (n+1)} {d : Fin (n+1)} {z : Fin n}
    (hr : Ok r) (ht : SameComp r d (d.succAbove z)) (hz : d.succAbove z < d) :
    numOnes (smaller d r) = numOnes r := by
  classical
  let e : {i // Marked (smaller d r) i} ≃ {i // Marked r i} :=
    { toFun := fun i => ⟨d.succAbove i.val,(rep_small hr ht hz _).1 i.property⟩
      invFun := fun i => ⟨shrink d z i.val,by
        have hi : i.val ≠ d := by
          rintro he; exact hz.not_ge (he ▸ i.property.2 _ (he ▸ ht))
        obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq hi
        have hm := i.property
        rw [←hj] at hm ⊢
        simpa using (rep_small hr ht hz _).2 hm⟩
      left_inv := fun i => Subtype.ext (shrink_in _ _ _)
      right_inv := fun i => Subtype.ext (by
        have hi : i.val ≠ d := by
          rintro he; exact hz.not_ge (he ▸ i.property.2 _ (he ▸ ht))
        obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq hi
        change d.succAbove (shrink d z i.val)=i.val
        rw [←hj,shrink_in]) }
  exact Nat.card_congr e

private theorem has_twin {n : ℕ} {r : Mat (n+1)} (h : ¬ Simple r) :
    ∃ d : Fin (n+1), ∃ z : Fin n, d.succAbove z < d ∧ SameComp r d (d.succAbove z) := by
  unfold Simple at h
  push Not at h
  obtain ⟨i,j,h,hn⟩ := h
  rcases lt_or_gt_of_ne hn with hl|hl
  · obtain ⟨z,hz⟩ := Fin.exists_succAbove_eq hn
    exact ⟨j,z,hz ▸ hl,hz ▸ ⟨h.2,h.1⟩⟩
  · obtain ⟨z,hz⟩ := Fin.exists_succAbove_eq hn.symm
    exact ⟨i,z,hz ▸ hl,hz ▸ h⟩
end Critzer

namespace Critzer
open OMA.S_oeis_a366141

theorem twin_bound (n k : ℕ) :
    T (n+1) k ≤ B (n+1) k + (n+1)^2 * T n k := by
  classical
  let V (m : ℕ) := {r : Mat m // Ok r ∧ numOnes r=k}
  let D := {r : Mat (n+1) // Simple r ∧ numOnes r=k}
  let C := D ⊕ ((Fin (n+1) × Fin n) × V n)
  let reconstructCode : C → Mat (n+1)
    | .inl r => r.val
    | .inr ((d,z),r) => fun i j => r.val (shrink d z i) (shrink d z j)
  have enc (r : V (n+1)) : ∃ c : C, reconstructCode c = r.val := by
    by_cases h : Simple r.val
    · exact ⟨.inl ⟨r.val,h,r.property.2⟩,rfl⟩
    · obtain ⟨d,z,hz,ht⟩ := has_twin h
      refine ⟨.inr ((d,z),⟨smaller d r.val,ok_smaller r.property.1,
        (num_smaller r.property.1 ht hz).trans r.property.2⟩),?_⟩
      exact funext fun i => funext fun j => (reconstruct r.property.1 ht i j).symm
  choose code hc using enc
  have inj : Function.Injective code := fun x y h => Subtype.ext <| (hc x).symm.trans <| (congrArg reconstructCode h).trans (hc y)
  have card_le := Nat.card_le_card_of_injective code inj
  change Nat.card (V (n+1)) ≤ Nat.card D + (n+1)^2 * Nat.card (V n)
  calc _ ≤ Nat.card C := card_le
       _ = Nat.card D + ((n+1)*n) * Nat.card (V n) := by simp [C]
       _ ≤ _ := by rw [pow_two]; gcongr; omega
end Critzer

namespace Critzer
open Filter Topology

private theorem weight_tiny {n : ℕ} (hn : 10 ≤ n) : 2*(n+1)^2 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ (2:ℕ) n]
    nlinarith only [ih, Nat.mul_le_mul_left n (show 4≤n by omega), hn]

/-- Uniform domination of the full row by its singleton-component contribution. -/
private theorem bounded_rows (T B : ℕ → ℕ → ℕ)
    (step : ∀ n k, T (n+1) k ≤ B (n+1) k+(n+1)^2*T n k)
    (grow : ∀ n k, 2^n*B n k ≤ B (n+1) k)
    (positive : ∀ n k, k≤n → 0<B n k)
    (vanish : ∀ n k, n<k → T n k=0) :
    ∃ C : ℕ, ∀ n≥10, ∀ k, T n k≤C*B n k := by
  let C := 2+∑ i ∈ Finset.range 11, T 10 i
  have hC : 2≤C := by dsimp [C]; omega
  refine ⟨C,?_⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro k
    by_cases hk : k≤10
    · have hsum := Finset.single_le_sum (f:=fun i => T 10 i) (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : k<11))
      have hb := positive 10 k hk
      exact (show T 10 k≤C by dsimp [C]; omega).trans (Nat.le_mul_of_pos_right _ hb)
    · rw [vanish 10 k (by omega)]
      exact Nat.zero_le _
  | succ n hn ih =>
    intro k
    have row := step n k
    have err : 2*(n+1)^2*B n k ≤ B (n+1) k :=
      (Nat.mul_le_mul_right _ (weight_tiny hn)).trans (grow n k)
    have h0 := Nat.mul_le_mul_left ((n+1)^2) (ih k)
    have h1 := Nat.mul_le_mul_left C err
    have h2 := Nat.mul_le_mul_right (B (n+1) k) hC
    nlinarith only [row,h0,h1,h2]

/-- A comparison principle for complementary columns of triangular counting arrays. -/
theorem complementary_limit (T B : ℕ → ℕ → ℕ)
    (lower : ∀ n k, B n k≤T n k)
    (step : ∀ n k, T (n+1) k ≤ B (n+1) k+(n+1)^2*T n k)
    (grow : ∀ n k, 2^n*B n k≤B (n+1) k)
    (positive : ∀ n k, k≤n → 0<B n k)
    (symm : ∀ n k, k≤n → B n (n-k)=B n k)
    (vanish : ∀ n k, n<k → T n k=0) :
    ∀ k : ℕ, Tendsto (fun n : ℕ => (T n k : ℝ)/(T n (n-k) : ℝ)) atTop (𝓝 1) := by
  obtain ⟨C,hC⟩ := bounded_rows T B step grow positive vanish
  have normed (f : ℕ → ℕ) (hf : ∀ᶠ n in atTop, f n≤n) :
      Tendsto (fun n : ℕ => (T n (f n):ℝ)/(B n (f n):ℝ)) atTop (𝓝 1) := by
    have hzero := tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ)<2)
    have herr : Tendsto (fun n : ℕ => 1+ (2*(C:ℝ))*(n^2/(2:ℝ)^n)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hzero.const_mul (2*(C:ℝ)))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ : ℕ => (1:ℝ)) tendsto_const_nhds herr
    · filter_upwards [hf] with n hn
      exact (one_le_div (by exact_mod_cast positive n (f n) hn)).2 (by exact_mod_cast lower n (f n))
    · filter_upwards [hf,eventually_ge_atTop 11] with n hn hlate
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
      let k := f (m+1)
      have hb : (0:ℝ)<B (m+1) k := by exact_mod_cast positive _ _ hn
      have e := (step m k).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hC m (by omega) k)) _)
      have h0 := Nat.mul_le_mul_left (2^m) e
      have h1 := Nat.mul_le_mul_left ((m+1)^2*C) (grow m k)
      have h2 : 2^m*T (m+1) k ≤ 2^m*B (m+1) k+(m+1)^2*C*B (m+1) k := by
        nlinarith only [h0,h1]
      have realH : (2:ℝ)^m*T (m+1) k ≤ 2^m*B (m+1) k+((m:ℝ)+1)^2*C*B (m+1) k := by exact_mod_cast h2
      change (T (m+1) k:ℝ)/(B (m+1) k:ℝ) ≤ _
      push_cast
      rw [pow_succ (2:ℝ) m]
      apply (div_le_iff₀ hb).2
      field_simp
      nlinarith only [realH]
  intro k
  have hk := normed (fun _ => k) (eventually_ge_atTop k)
  have hr := normed (fun n => n-k) (Eventually.of_forall fun _ => Nat.sub_le _ _)
  have h := hk.div hr (by norm_num)
  rw [div_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop k] with n hn
  simp only [Pi.div_apply]
  rw [symm n k hn]
  have hB : (B n k:ℝ)≠0 := by exact_mod_cast (positive n k hn).ne'
  field_simp

end Critzer

namespace Critzer

theorem baseline_grow (n k : ℕ) : 2^n * B n k ≤ B (n+1) k := by
  rw [B_formula, B_formula]
  calc 2^n * (n.choose k * D n) = n.choose k * (2^n * D n) := by ring
       _ ≤ (n+1).choose k * D (n+1) :=
         Nat.mul_le_mul (Nat.choose_le_choose k (Nat.le_succ n)) (D_growth n)

theorem baseline_pos (n k : ℕ) (hk : k ≤ n) : 0 < B n k := by
  rw [B_formula]
  exact Nat.mul_pos (Nat.choose_pos hk) (D_pos n)

end Critzer

theorem OMA.solution : type_of% @OMA.S_oeis_a366141.main :=
  Critzer.complementary_limit OMA.S_oeis_a366141.T Critzer.B Critzer.base_le_count
    Critzer.twin_bound Critzer.baseline_grow Critzer.baseline_pos Critzer.B_symm
    (fun _ _ h => Critzer.count_zero h)
