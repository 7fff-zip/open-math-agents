import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R3.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1: Ruzsa modelling lemma: send Z^r to Z by a generic polynomial evaluation, multiply by a good unit mod a large prime q, keep the fullest of 2s residue intervals and reduce mod n = 2|sA-sA|, which Pluennecke-Ruzsa bounds by 2K^(2s)|A|.
-- Credit: @Sebastian-J-U

namespace RuzsaModelSJU

open scoped Pointwise Finset

/-- coefficients of an integer vector as a polynomial -/
noncomputable def vpoly {r : ℕ} (x : Fin r → ℤ) : Polynomial ℤ :=
  ∑ i : Fin r, Polynomial.C (x i) * Polynomial.X ^ (i : ℕ)

lemma vpoly_coeff {r : ℕ} (x : Fin r → ℤ) (j : Fin r) : (vpoly x).coeff (j : ℕ) = x j := by
  unfold vpoly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [if_neg]
    intro h
    exact hij (Fin.ext h.symm)
  · intro h
    exact absurd (Finset.mem_univ j) h

lemma vpoly_ne_zero {r : ℕ} {x : Fin r → ℤ} (hx : x ≠ 0) : vpoly x ≠ 0 := by
  intro h0
  apply hx
  funext j
  have h := vpoly_coeff x j
  rw [h0, Polynomial.coeff_zero] at h
  exact h.symm

/-- evaluation of the coefficient polynomial at t, an additive map to Z -/
noncomputable def vevalHom (r : ℕ) (t : ℤ) : (Fin r → ℤ) →+ ℤ where
  toFun x := (vpoly x).eval t
  map_zero' := by simp [vpoly]
  map_add' x y := by simp [vpoly, add_mul, Finset.sum_add_distrib]

lemma exists_sep {r : ℕ} (D : Finset (Fin r → ℤ)) :
    ∃ e : (Fin r → ℤ) →+ ℤ, ∀ x ∈ D, x ≠ 0 → e x ≠ 0 := by
  classical
  obtain ⟨t, ht⟩ := (D.biUnion fun x => (vpoly x).roots.toFinset).exists_notMem
  refine ⟨vevalHom r t, fun x hx hx0 h => ht ?_⟩
  rw [Finset.mem_biUnion]
  refine ⟨x, hx, ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (vpoly_ne_zero hx0)]
  exact h

lemma msum_mem_nsmul {G : Type*} [AddCommMonoid G] [DecidableEq G] (A : Finset G)
    (T : Multiset G) (hT : ∀ x ∈ T, x ∈ A) : T.sum ∈ Multiset.card T • A := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a T ih =>
    rw [Multiset.card_cons, succ_nsmul, Multiset.sum_cons, add_comm a]
    exact Finset.add_mem_add (ih fun x hx => hT x (Multiset.mem_cons_of_mem hx))
      (hT a (by simp))

lemma card_bad_le {q : ℕ} [Fact q.Prime] [NeZero q] (M : ℕ) (d : ZMod q) (hd : d ≠ 0) :
    #(Finset.univ.filter fun l : ZMod q => M ∣ (l * d).val) ≤ q / M + 1 := by
  calc #(Finset.univ.filter fun l : ZMod q => M ∣ (l * d).val)
      ≤ #(Finset.range (q / M + 1)) := by
        apply Finset.card_le_card_of_injOn (fun l : ZMod q => (l * d).val / M)
        · intro l _
          simp only [Finset.mem_coe, Finset.mem_range]
          exact Nat.lt_succ_of_le (Nat.div_le_div_right (ZMod.val_lt (l * d)).le)
        · intro l hl m hm hlm
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hl hm
          have h1 : (l * d).val = (m * d).val := by
            rw [← Nat.mul_div_cancel' hl, ← Nat.mul_div_cancel' hm]
            simp only at hlm
            rw [hlm]
          exact mul_right_cancel₀ hd (ZMod.val_injective q h1)
    _ = q / M + 1 := Finset.card_range _

lemma exists_good {q M : ℕ} [Fact q.Prime] [NeZero q] (S : Finset ℤ)
    (hS : ∀ d ∈ S, (d : ZMod q) ≠ 0) (hcount : #S * (q / M + 1) < q) :
    ∃ l : ZMod q, ∀ d ∈ S, ¬ M ∣ (l * (d : ZMod q)).val := by
  classical
  let Bad := S.biUnion fun d => Finset.univ.filter fun l : ZMod q => M ∣ (l * (d : ZMod q)).val
  have hBad : #Bad < #(Finset.univ : Finset (ZMod q)) := by
    rw [Finset.card_univ, ZMod.card]
    calc #Bad ≤ ∑ d ∈ S, #(Finset.univ.filter fun l : ZMod q => M ∣ (l * (d : ZMod q)).val) :=
          Finset.card_biUnion_le
      _ ≤ ∑ d ∈ S, (q / M + 1) := Finset.sum_le_sum fun d hd => card_bad_le M _ (hS d hd)
      _ = #S * (q / M + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ < q := hcount
  obtain ⟨l, -, hl⟩ := Finset.exists_mem_notMem_of_card_lt_card hBad
  refine ⟨l, fun d hd hdvd => hl ?_⟩
  exact Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdvd⟩⟩

lemma sum_bounds {α : Type*} (g : α → ℕ) (lo hi : ℕ) (T : Multiset α)
    (h : ∀ a ∈ T, lo ≤ g a ∧ g a < hi) :
    Multiset.card T * lo ≤ (T.map g).sum ∧
      (T.map g).sum + Multiset.card T ≤ Multiset.card T * hi := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a T ih =>
    have ha := h a (by simp)
    have ih2 := ih (fun b hb => h b (Multiset.mem_cons_of_mem hb))
    have ha2 : g a + 1 ≤ hi := ha.2
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
    constructor <;> nlinarith [ha.1, ha2, ih2.1, ih2.2]

lemma exists_big_fiber {α : Type*} [DecidableEq α] (A : Finset α) (hA : A.Nonempty)
    (k : ℕ) (hk : 0 < k) (g : α → ℕ) (hg : ∀ a ∈ A, g a < k) :
    ∃ c, #A ≤ k * #(A.filter fun a => g a = c) := by
  have hpos := hA.card_pos
  have h0 : k * ((#A - 1) / k) ≤ #A - 1 := Nat.mul_div_le (#A - 1) k
  obtain ⟨c, -, hc⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := A) (t := Finset.range k) (f := g) (n := (#A - 1) / k)
    (fun a ha => Finset.mem_range.mpr (hg a ha)) (by rw [Finset.card_range]; omega)
  refine ⟨c, ?_⟩
  have h1 : #A - 1 < k * ((#A - 1) / k + 1) := Nat.lt_mul_div_succ (#A - 1) hk
  have h2 : k * ((#A - 1) / k + 1) ≤ k * #(A.filter fun a => g a = c) :=
    Nat.mul_le_mul_left k hc
  omega

lemma map_cast_sum {α R : Type*} [AddCommMonoidWithOne R] (g : α → ℕ) (T : Multiset α) :
    (T.map fun a => ((g a : ℕ) : R)).sum = (((T.map g).sum : ℕ) : R) := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons a T ih => simp only [Multiset.map_cons, Multiset.sum_cons, Nat.cast_add, ih]

lemma core_le {G : Type*} [AddCommGroup G] [DecidableEq G] {A J : Finset G} {s q n L c : ℕ}
    [NeZero q] (e : G →+ ℤ) (lam : ZMod q) (rep : G → ℕ)
    (hrep : ∀ a, ((rep a : ℕ) : ZMod q) = lam * ((e a : ℤ) : ZMod q))
    (hJA : J ⊆ A) (hJ : ∀ a ∈ J, c * L ≤ rep a ∧ rep a < (c + 1) * L)
    (hsL : s * L < q)
    (hgood : ∀ x ∈ s • A - s • A, x ≠ 0 → ¬ n ∣ (lam * ((e x : ℤ) : ZMod q)).val)
    {T U : Multiset G} (hT : ∀ x ∈ T, x ∈ J) (hU : ∀ x ∈ U, x ∈ J)
    (hTc : Multiset.card T = s) (hUc : Multiset.card U = s)
    (hle : (U.map rep).sum ≤ (T.map rep).sum) :
    (((T.map rep).sum : ℕ) : ZMod n) = (((U.map rep).sum : ℕ) : ZMod n) ↔ T.sum = U.sum := by
  have bT := sum_bounds rep (c * L) ((c + 1) * L) T (fun a ha => hJ a (hT a ha))
  have bU := sum_bounds rep (c * L) ((c + 1) * L) U (fun a ha => hJ a (hU a ha))
  rw [hTc] at bT
  rw [hUc] at bU
  have e1 : s * ((c + 1) * L) = s * (c * L) + s * L := by ring
  have hδ : (T.map rep).sum - (U.map rep).sum < q := by omega
  have hcastq : ∀ V : Multiset G,
      (((V.map rep).sum : ℕ) : ZMod q) = lam * ((e V.sum : ℤ) : ZMod q) := by
    intro V
    induction V using Multiset.induction_on with
    | empty => simp
    | cons a V ih => simp [ih, hrep, mul_add]
  have hTs : T.sum ∈ s • A := by
    have := msum_mem_nsmul A T (fun x hx => hJA (hT x hx))
    rwa [hTc] at this
  have hUs : U.sum ∈ s • A := by
    have := msum_mem_nsmul A U (fun x hx => hJA (hU x hx))
    rwa [hUc] at this
  constructor
  · intro hmod
    by_contra hne
    have hx : T.sum - U.sum ∈ s • A - s • A := Finset.sub_mem_sub hTs hUs
    have hx0 : T.sum - U.sum ≠ 0 := sub_ne_zero.mpr hne
    apply hgood _ hx hx0
    have hcast : ((((T.map rep).sum - (U.map rep).sum : ℕ) : ℕ) : ZMod q) =
        lam * ((e (T.sum - U.sum) : ℤ) : ZMod q) := by
      rw [Nat.cast_sub hle, hcastq, hcastq, map_sub, Int.cast_sub, mul_sub]
    have hval : (lam * ((e (T.sum - U.sum) : ℤ) : ZMod q)).val =
        (T.map rep).sum - (U.map rep).sum := by
      rw [← hcast, ZMod.val_natCast_of_lt hδ]
    rw [hval]
    exact (Nat.modEq_iff_dvd' hle).mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp hmod.symm)
  · intro hsum
    have h1 : (((T.map rep).sum : ℕ) : ZMod q) = (((U.map rep).sum : ℕ) : ZMod q) := by
      rw [hcastq, hcastq, hsum]
    have h2 : q ∣ (T.map rep).sum - (U.map rep).sum :=
      (Nat.modEq_iff_dvd' hle).mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp h1.symm)
    have h3 : (T.map rep).sum - (U.map rep).sum = 0 := Nat.eq_zero_of_dvd_of_lt h2 hδ
    have h4 : (T.map rep).sum = (U.map rep).sum := by omega
    rw [h4]

lemma core {G : Type*} [AddCommGroup G] [DecidableEq G] {A J : Finset G} {s q n L c : ℕ}
    [NeZero q] (e : G →+ ℤ) (lam : ZMod q) (rep : G → ℕ)
    (hrep : ∀ a, ((rep a : ℕ) : ZMod q) = lam * ((e a : ℤ) : ZMod q))
    (hJA : J ⊆ A) (hJ : ∀ a ∈ J, c * L ≤ rep a ∧ rep a < (c + 1) * L)
    (hsL : s * L < q)
    (hgood : ∀ x ∈ s • A - s • A, x ≠ 0 → ¬ n ∣ (lam * ((e x : ℤ) : ZMod q)).val)
    (T U : Multiset G) (hT : ∀ x ∈ T, x ∈ J) (hU : ∀ x ∈ U, x ∈ J)
    (hTc : Multiset.card T = s) (hUc : Multiset.card U = s) :
    (T.map fun a => ((rep a : ℕ) : ZMod n)).sum = (U.map fun a => ((rep a : ℕ) : ZMod n)).sum ↔
      T.sum = U.sum := by
  rw [map_cast_sum, map_cast_sum]
  rcases le_total (U.map rep).sum (T.map rep).sum with h | h
  · exact core_le e lam rep hrep hJA hJ hsL hgood hT hU hTc hUc h
  · rw [eq_comm, eq_comm (a := T.sum)]
    exact core_le e lam rep hrep hJA hJ hsL hgood hU hT hUc hTc h

lemma model_exists {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G)
    (hA : A.Nonempty) (s : ℕ) (hs : 0 < s) (e : G →+ ℤ)
    (he : ∀ x ∈ s • A - s • A, x ≠ 0 → e x ≠ 0)
    (htf : ∀ a b : G, s • a = s • b → a = b) :
    ∃ (J : Finset G) (f : G → ZMod (2 * #(s • A - s • A))), J ⊆ A ∧ #A ≤ 2 * s * #J ∧
      IsAddFreimanIso s (J : Set G) ((J.image f : Finset _) : Set (ZMod (2 * #(s • A - s • A)))) f := by
  have hDne : (s • A - s • A).Nonempty := (hA.nsmul).sub (hA.nsmul)
  have hN : 0 < #(s • A - s • A) := hDne.card_pos
  obtain ⟨q, hq1, hqp⟩ := Nat.exists_infinite_primes
    (2 * #(s • A - s • A) + 2 * s + (s • A - s • A).sup (fun x => (e x).natAbs) + 1)
  haveI : Fact q.Prime := ⟨hqp⟩
  haveI : NeZero q := ⟨hqp.ne_zero⟩
  let S : Finset ℤ := ((s • A - s • A).filter fun x => e x ≠ 0).image e
  have hS : ∀ d ∈ S, (d : ZMod q) ≠ 0 := by
    intro d hd h0
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
    rw [Finset.mem_filter] at hx
    have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd (e x) q).mp h0
    have hle : (e x).natAbs ≤ (s • A - s • A).sup (fun x => (e x).natAbs) :=
      Finset.le_sup (f := fun x => (e x).natAbs) hx.1
    have hlt : (e x).natAbs < (q : ℤ).natAbs := by
      rw [Int.natAbs_natCast]
      omega
    exact hx.2 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd hlt)
  have hSN : #S ≤ #(s • A - s • A) := Finset.card_image_le.trans (Finset.card_filter_le _ _)
  have hcount : #S * (q / (2 * #(s • A - s • A)) + 1) < q := by
    have h1 : 2 * #(s • A - s • A) * (q / (2 * #(s • A - s • A))) ≤ q :=
      Nat.mul_div_le q (2 * #(s • A - s • A))
    have h2 : #S * (q / (2 * #(s • A - s • A)) + 1) ≤
        #(s • A - s • A) * (q / (2 * #(s • A - s • A)) + 1) := Nat.mul_le_mul_right _ hSN
    nlinarith
  obtain ⟨lam, hlam⟩ := exists_good (M := 2 * #(s • A - s • A)) S hS hcount
  have hgood : ∀ x ∈ s • A - s • A, x ≠ 0 →
      ¬ (2 * #(s • A - s • A)) ∣ (lam * ((e x : ℤ) : ZMod q)).val := fun x hx hx0 =>
    hlam (e x) (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx, he x hx hx0⟩))
  have hq2s : q < 2 * s * (q / (2 * s) + 1) := Nat.lt_mul_div_succ q (by omega)
  have hsL : s * (q / (2 * s) + 1) < q := by
    have h1 : 2 * s * (q / (2 * s)) ≤ q := Nat.mul_div_le q (2 * s)
    nlinarith
  obtain ⟨c, hc⟩ := exists_big_fiber A hA (2 * s) (by omega)
    (fun a => (lam * ((e a : ℤ) : ZMod q)).val / (q / (2 * s) + 1)) (by
      intro a _
      rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos _)]
      exact (ZMod.val_lt _).trans hq2s)
  let J := A.filter fun a => (lam * ((e a : ℤ) : ZMod q)).val / (q / (2 * s) + 1) = c
  have hJA : J ⊆ A := Finset.filter_subset _ _
  have hJ : ∀ a ∈ J, c * (q / (2 * s) + 1) ≤ (lam * ((e a : ℤ) : ZMod q)).val ∧
      (lam * ((e a : ℤ) : ZMod q)).val < (c + 1) * (q / (2 * s) + 1) := by
    intro a ha
    have hac := (Finset.mem_filter.mp ha).2
    constructor
    · rw [← hac]
      exact Nat.div_mul_le_self _ _
    · rw [← hac]
      have := Nat.lt_mul_div_succ ((lam * ((e a : ℤ) : ZMod q)).val)
        (show 0 < q / (2 * s) + 1 from Nat.succ_pos _)
      exact lt_of_lt_of_eq this (Nat.mul_comm _ _)
  have key := core (n := 2 * #(s • A - s • A)) e lam (fun a => (lam * ((e a : ℤ) : ZMod q)).val)
    (fun a => ZMod.natCast_zmod_val _) hJA hJ hsL hgood
  refine ⟨J, fun a => (((lam * ((e a : ℤ) : ZMod q)).val : ℕ) : ZMod (2 * #(s • A - s • A))),
    hJA, hc, ?_⟩
  refine ⟨⟨fun a ha => Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp ha)),
    ?_, fun b hb => ?_⟩, ?_⟩
  · intro a ha b hb hab
    have h := (key (Multiset.replicate s a) (Multiset.replicate s b)
      (fun x hx => by rw [Multiset.eq_of_mem_replicate hx]; exact ha)
      (fun x hx => by rw [Multiset.eq_of_mem_replicate hx]; exact hb)
      (Multiset.card_replicate _ _) (Multiset.card_replicate _ _)).mp (by
        simp only [Multiset.map_replicate, Multiset.sum_replicate]
        exact congrArg (fun z => s • z) hab)
    simp only [Multiset.sum_replicate] at h
    exact htf a b h
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    exact ⟨a, Finset.mem_coe.mpr ha, rfl⟩
  · intro T U hT hU hTc hUc
    exact key T U (fun x hx => hT hx) (fun x hx => hU hx) hTc hUc

lemma pi_nsmul_inj {r s : ℕ} (hs : 0 < s) (a b : Fin r → ℤ) (h : s • a = s • b) : a = b := by
  funext i
  have hi := congrFun h i
  simp only [Pi.smul_apply, nsmul_eq_mul] at hi
  exact mul_left_cancel₀ (by exact_mod_cast hs.ne') hi

end RuzsaModelSJU

open scoped Pointwise Finset in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1
  intro r s A hA hs
  obtain ⟨e, he⟩ := RuzsaModelSJU.exists_sep (s • A - s • A)
  obtain ⟨J, f, hJA, hJ, hiso⟩ := RuzsaModelSJU.model_exists A hA s hs e he
    (RuzsaModelSJU.pi_nsmul_inj hs)
  have hN : 0 < #(s • A - s • A) := ((hA.nsmul).sub (hA.nsmul)).card_pos
  refine ⟨⟨2 * #(s • A - s • A), by omega⟩, J, f, hJA, hJ, hiso, ?_⟩
  have hP := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hA A s s
  have h2 : ((#(s • A - s • A) : ℚ≥0) : ℝ) ≤
      ((((#(A - A) : ℚ≥0) / #A) ^ (s + s) * #A : ℚ≥0) : ℝ) := by
    exact_mod_cast hP
  push_cast at h2
  have hk : 2 * s = s + s := two_mul s
  rw [hk]
  show ((2 * #(s • A - s • A) : ℕ) : ℝ) ≤ _
  push_cast
  linarith
