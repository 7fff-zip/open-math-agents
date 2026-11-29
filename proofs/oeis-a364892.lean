import OMAStatements.S_oeis_a364892

namespace OMA.S_oeis_a364892

open Filter Topology Classical
open scoped BigOperators

/-! ### Part 1: Elementary partition combinatorics and monotonicity of `d(n) = p(n) - p(n-1)` -/

private noncomputable def pNat (n : ℕ) : ℕ :=
  Fintype.card (Nat.Partition n)

private noncomputable def noOne (n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter fun q => (1 : ℕ) ∉ q.parts

private noncomputable def dNat (n : ℕ) : ℕ :=
  (noOne n).card

private lemma pNat_zero : pNat 0 = 1 := by
  unfold pNat
  have huniq : Unique (Nat.Partition 0) :=
    { default := ⟨0, fun h => by simp at h, rfl⟩
      uniq := fun q => by
        ext1
        by_contra hne
        obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
        have hpos : 0 < x := q.parts_pos hx
        have hle : x ≤ q.parts.sum := Multiset.le_sum_of_mem hx
        rw [q.parts_sum] at hle
        omega }
  exact Fintype.card_unique

private lemma pNat_pos (n : ℕ) : 0 < pNat n := by
  unfold pNat
  have hne : Nonempty (Nat.Partition n) :=
    ⟨⟨Multiset.replicate n 1, fun hx => by
        rw [Multiset.mem_replicate] at hx; omega, by simp⟩⟩
  exact Fintype.card_pos

private lemma dNat_one : dNat 1 = 0 := by
  unfold dNat noOne
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro q _ hnot
  by_cases h0 : q.parts = 0
  · have := q.parts_sum; rw [h0] at this; simp at this
  · obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero h0
    have hpos : 0 < x := q.parts_pos hx
    have hne1 : x ≠ 1 := fun h => hnot (h ▸ hx)
    have hle : x ≤ q.parts.sum := Multiset.le_sum_of_mem hx
    rw [q.parts_sum] at hle
    omega

private lemma pNat_succ (n : ℕ) : pNat (n + 1) = pNat n + dNat (n + 1) := by
  unfold pNat dNat noOne
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Nat.Partition (n + 1)))) (p := fun q => (1 : ℕ) ∈ q.parts)
  rw [Finset.card_univ] at hsplit
  rw [← hsplit]
  congr 1
  rw [← Finset.card_univ]
  refine Finset.card_bij'
    (fun q hq =>
      ⟨q.parts.erase 1,
        fun hx => q.parts_pos (Multiset.mem_of_mem_erase hx),
        by
          have h1 : (1 : ℕ) ∈ q.parts := (Finset.mem_filter.mp hq).2
          have hsum := q.parts_sum
          rw [← Multiset.cons_erase h1, Multiset.sum_cons] at hsum
          omega⟩)
    (fun μ _ =>
      ⟨1 ::ₘ μ.parts,
        fun hx => by
          rcases Multiset.mem_cons.mp hx with rfl | hx'
          · norm_num
          · exact μ.parts_pos hx',
        by simp [μ.parts_sum, add_comm]⟩)
    ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro μ _; simp
  · intro q hq
    have h1 : (1 : ℕ) ∈ q.parts := (Finset.mem_filter.mp hq).2
    ext1
    exact Multiset.cons_erase h1
  · intro μ _
    ext1
    exact Multiset.erase_cons_head 1 μ.parts

private lemma dNat_le_succ (m : ℕ) (hm : 1 ≤ m) : dNat m ≤ dNat (m + 1) := by
  by_cases hm1 : m = 1
  · subst hm1; rw [dNat_one]; exact Nat.zero_le _
  · unfold dNat
    have hm2 : 2 ≤ m := by omega
    have hne_parts : ∀ q : Nat.Partition m, q.parts.toFinset.Nonempty := by
      intro q
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : q.parts = 0 := by
        rw [Multiset.eq_zero_iff_forall_notMem]
        intro x hx
        have : x ∈ q.parts.toFinset := Multiset.mem_toFinset.mpr hx
        rw [hempty] at this
        simp at this
      have := q.parts_sum; rw [h0] at this; simp at this; omega
    let maxP (q : Nat.Partition m) : ℕ := q.parts.toFinset.max' (hne_parts q)
    have hmax_mem : ∀ q : Nat.Partition m, maxP q ∈ q.parts := fun q =>
      Multiset.mem_toFinset.mp (Finset.max'_mem _ (hne_parts q))
    have hle_max : ∀ (q : Nat.Partition m) {x : ℕ}, x ∈ q.parts → x ≤ maxP q := fun q _ hx =>
      Finset.le_max' _ _ (Multiset.mem_toFinset.mpr hx)
    refine Finset.card_le_card_of_injOn
      (fun q =>
        ⟨(maxP q + 1) ::ₘ q.parts.erase (maxP q),
          fun hx => by
            rcases Multiset.mem_cons.mp hx with rfl | hx'
            · omega
            · exact q.parts_pos (Multiset.mem_of_mem_erase hx'),
          by
            have hsum := q.parts_sum
            rw [← Multiset.cons_erase (hmax_mem q), Multiset.sum_cons] at hsum
            rw [Multiset.sum_cons]
            omega⟩)
      ?_ ?_
    · intro q hq
      simp only [Finset.mem_coe, noOne, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      intro h1
      rcases Multiset.mem_cons.mp h1 with h1eq | h1er
      · have := q.parts_pos (hmax_mem q); omega
      · exact hq (Multiset.mem_of_mem_erase h1er)
    · intro q1 h1 q2 h2 heq
      have hparts : (maxP q1 + 1) ::ₘ q1.parts.erase (maxP q1) =
          (maxP q2 + 1) ::ₘ q2.parts.erase (maxP q2) := congrArg Nat.Partition.parts heq
      have hle12 : maxP q1 ≤ maxP q2 := by
        have hmem : maxP q1 + 1 ∈ (maxP q2 + 1) ::ₘ q2.parts.erase (maxP q2) := by
          rw [← hparts]; exact Multiset.mem_cons_self _ _
        rcases Multiset.mem_cons.mp hmem with h | h
        · omega
        · have := hle_max q2 (Multiset.mem_of_mem_erase h); omega
      have hle21 : maxP q2 ≤ maxP q1 := by
        have hmem : maxP q2 + 1 ∈ (maxP q1 + 1) ::ₘ q1.parts.erase (maxP q1) := by
          rw [hparts]; exact Multiset.mem_cons_self _ _
        rcases Multiset.mem_cons.mp hmem with h | h
        · omega
        · have := hle_max q1 (Multiset.mem_of_mem_erase h); omega
      have hmeq : maxP q1 = maxP q2 := le_antisymm hle12 hle21
      rw [hmeq] at hparts
      have her : q1.parts.erase (maxP q2) = q2.parts.erase (maxP q2) :=
        (Multiset.cons_inj_right (maxP q2 + 1)).mp hparts
      ext1
      rw [← Multiset.cons_erase (hmax_mem q1), hmeq, her, Multiset.cons_erase (hmax_mem q2)]

private lemma dNat_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : dNat m ≤ dNat n := by
  induction hmn with
  | refl => exact le_rfl
  | @step k hmk ih => exact le_trans ih (dNat_le_succ k (le_trans hm hmk))

/-! ### Part 2: Elementary proof that `d(n) / p(n) → 0` -/

private lemma mem_finset_sum_ms {α β : Type*} [DecidableEq α] (s : Finset α)
    (f : α → Multiset β) {x : β} (hx : x ∈ ∑ i ∈ s, f i) : ∃ i ∈ s, x ∈ f i := by
  induction s using Finset.induction_on with
  | empty => simp at hx
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hx
    rcases Multiset.mem_add.mp hx with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · rcases ih h2 with ⟨i, hi, hfi⟩
      exact ⟨i, Finset.mem_insert_of_mem hi, hfi⟩

private lemma pNat_ge_pow (M : ℕ) (n : ℕ) :
    (n / (M + 2) ^ 2) ^ M ≤ pNat n := by
  set B := n / (M + 2) ^ 2
  unfold pNat
  have hcard : Fintype.card (Fin M → Fin B) = B ^ M := by
    simp [Fintype.card_pi, Fintype.card_fin]
  rw [← hcard]
  let S (c : Fin M → Fin B) : ℕ := ∑ i : Fin M, (i.val + 2) * (c i).val
  have hS_le : ∀ c : Fin M → Fin B, S c ≤ n := by
    intro c
    have h1 : S c ≤ ∑ _i : Fin M, (M + 2) * B := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact Nat.mul_le_mul (by omega) (le_of_lt (c i).isLt)
    rw [Finset.sum_const, Finset.card_fin, smul_eq_mul] at h1
    have h2 : M * ((M + 2) * B) ≤ (M + 2) ^ 2 * B := by
      have : M * (M + 2) ≤ (M + 2) ^ 2 := by nlinarith
      nlinarith
    have h3 : (M + 2) ^ 2 * B ≤ n := Nat.mul_div_le n ((M + 2) ^ 2)
    omega
  let mkMS (c : Fin M → Fin B) : Multiset ℕ :=
    Multiset.replicate (n - S c) 1 + ∑ i : Fin M, Multiset.replicate (c i).val (i.val + 2)
  let mkPart (c : Fin M → Fin B) : Nat.Partition n :=
    ⟨mkMS c,
      fun {x} hx => by
        dsimp only [mkMS] at hx
        rcases Multiset.mem_add.mp hx with h1 | h2
        · rw [Multiset.mem_replicate] at h1; omega
        · rcases mem_finset_sum_ms Finset.univ _ h2 with ⟨i, _, hi⟩
          rw [Multiset.mem_replicate] at hi
          omega,
      by
        dsimp only [mkMS]
        rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one, Multiset.sum_sum]
        have hsum_eq : ∑ i : Fin M, (Multiset.replicate (c i).val (i.val + 2)).sum = S c := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Multiset.sum_replicate, smul_eq_mul, mul_comm]
        rw [hsum_eq]
        exact Nat.sub_add_cancel (hS_le c)⟩
  refine Fintype.card_le_of_injective mkPart ?_
  intro c1 c2 heq
  have hms : mkMS c1 = mkMS c2 := congrArg Nat.Partition.parts heq
  funext i
  have hcnt : ∀ c : Fin M → Fin B, Multiset.count (i.val + 2) (mkMS c) = (c i).val := by
    intro c
    dsimp only [mkMS]
    rw [Multiset.count_add, Multiset.count_replicate, if_neg (by omega), zero_add]
    rw [Multiset.count_sum']
    rw [Finset.sum_eq_single i]
    · rw [Multiset.count_replicate, if_pos rfl]
    · intro j _ hji
      rw [Multiset.count_replicate, if_neg]
      intro h; exact hji (Fin.ext (by omega))
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hval : (c1 i).val = (c2 i).val := by
    rw [← hcnt c1, ← hcnt c2, hms]
  exact Fin.ext hval

private lemma card_noOne_small_supp (K n : ℕ) :
    ((noOne n).filter fun q => q.parts.toFinset.card < K).card ≤ (n + 1) ^ (2 * K) := by
  have hcard_cod : Fintype.card (Fin K → Fin (n + 1) × Fin (n + 1)) = (n + 1) ^ (2 * K) := by
    simp [Fintype.card_pi, Fintype.card_prod, Fintype.card_fin, pow_mul, sq]
  rw [← hcard_cod, ← Finset.card_univ]
  let encode (q : Nat.Partition n) : Fin K → Fin (n + 1) × Fin (n + 1) :=
    let L := q.parts.toFinset.sort (· ≤ ·)
    fun i =>
      if h : i.val < L.length then
        let x := L[i.val]'h
        have hx_mem : x ∈ q.parts := by
          have : x ∈ L := List.getElem_mem h
          exact Multiset.mem_toFinset.mp ((Finset.mem_sort (· ≤ ·)).mp this)
        have hx_le : x ≤ n := by
          have := Multiset.le_sum_of_mem hx_mem; rw [q.parts_sum] at this; exact this
        have hc_le : Multiset.count x q.parts ≤ n := by
          set c := Multiset.count x q.parts
          have h1 : c * x ≤ q.parts.sum := by
            have hle : Multiset.replicate c x ≤ q.parts :=
              Multiset.le_count_iff_replicate_le.mp le_rfl
            obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hle
            have hsum : (Multiset.replicate c x).sum ≤ q.parts.sum := by
              rw [ht, Multiset.sum_add]; exact Nat.le_add_right _ _
            simpa [Multiset.sum_replicate, smul_eq_mul] using hsum
          have hx_pos : 1 ≤ x := q.parts_pos hx_mem
          rw [q.parts_sum] at h1
          nlinarith
        (⟨x, Nat.lt_succ_of_le hx_le⟩, ⟨Multiset.count x q.parts, Nat.lt_succ_of_le hc_le⟩)
      else
        (⟨0, Nat.succ_pos n⟩, ⟨0, Nat.succ_pos n⟩)
  refine Finset.card_le_card_of_injOn encode (fun _ _ => Finset.mem_univ _) ?_
  intro q1 h1 q2 h2 heq
  simp only [Finset.mem_coe, Finset.mem_filter] at h1 h2
  have hrecover : ∀ (q : Nat.Partition n), q.parts.toFinset.card < K → ∀ y : ℕ, 0 < y →
      Multiset.count y q.parts =
        ∑ i : Fin K, if (encode q i).1.val = y then (encode q i).2.val else 0 := by
    intro q hlt y hy
    set L := q.parts.toFinset.sort (· ≤ ·)
    have hL_len : L.length < K := by simpa [L] using hlt
    have hL_nodup : L.Nodup := Finset.sort_nodup _ _
    by_cases hymem : y ∈ q.parts
    · have hyL : y ∈ L := (Finset.mem_sort (· ≤ ·)).mpr (Multiset.mem_toFinset.mpr hymem)
      obtain ⟨idx, hidx, hLy⟩ := List.getElem_of_mem hyL
      let i0 : Fin K := ⟨idx, lt_trans hidx hL_len⟩
      rw [Finset.sum_eq_single i0]
      · have henc : (encode q i0).1.val = y ∧ (encode q i0).2.val = Multiset.count y q.parts := by
          constructor
          · dsimp only [encode]; rw [dif_pos hidx]; exact hLy
          · dsimp only [encode]; rw [dif_pos hidx]; dsimp only; rw [hLy]
        rw [if_pos henc.1, henc.2]
      · intro i _ hi
        by_cases h : i.val < L.length
        · have henc1 : (encode q i).1.val = L[i.val]'h := by
            dsimp only [encode]; rw [dif_pos h]
          rw [henc1, if_neg]
          intro hi_eq
          have hdup : i.val = idx := congrArg Fin.val
            ((List.nodup_iff_injective_getElem.mp hL_nodup)
              (a₁ := ⟨i.val, h⟩) (a₂ := ⟨idx, hidx⟩) (by simpa [hLy] using hi_eq))
          exact hi (Fin.ext hdup)
        · have henc0 : (encode q i).1.val = 0 := by
            dsimp only [encode]; rw [dif_neg h]
          rw [henc0, if_neg (by omega)]
      · intro hi0; exact absurd (Finset.mem_univ i0) hi0
    · rw [Multiset.count_eq_zero.mpr hymem]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases h : i.val < L.length
      · have henc1 : (encode q i).1.val = L[i.val]'h := by
          dsimp only [encode]; rw [dif_pos h]
        rw [henc1, if_neg]
        intro hi_eq
        have hmemL : L[i.val]'h ∈ L := List.getElem_mem h
        have hmem : L[i.val]'h ∈ q.parts :=
          Multiset.mem_toFinset.mp ((Finset.mem_sort (· ≤ ·)).mp hmemL)
        rw [hi_eq] at hmem
        exact hymem hmem
      · have henc0 : (encode q i).1.val = 0 := by
          dsimp only [encode]; rw [dif_neg h]
        rw [henc0, if_neg (by omega)]
  ext1
  rw [Multiset.ext]
  intro y
  by_cases hy : y = 0
  · subst hy
    have h01 : (0 : ℕ) ∉ q1.parts := fun h => by have := q1.parts_pos h; omega
    have h02 : (0 : ℕ) ∉ q2.parts := fun h => by have := q2.parts_pos h; omega
    rw [Multiset.count_eq_zero.mpr h01, Multiset.count_eq_zero.mpr h02]
  · rw [hrecover q1 h1.2 y (by omega), hrecover q2 h2.2 y (by omega), heq]

private lemma card_noOne_large_supp (K n : ℕ) :
    K * ((noOne n).filter fun q => K ≤ q.parts.toFinset.card).card ≤ pNat n := by
  set S := (noOne n).filter fun q => K ≤ q.parts.toFinset.card
  set Sig := S.sigma fun q => q.parts.toFinset
  have h1 : K * S.card ≤ Sig.card := by
    rw [Finset.card_sigma, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun q hq => (Finset.mem_filter.mp hq).2
  have h2 : Sig.card ≤ pNat n := by
    unfold pNat
    rw [← Finset.card_univ]
    refine Finset.card_le_card_of_injOn
      (fun x : Σ _ : Nat.Partition n, ℕ =>
        if h : x.2 ∈ x.1.parts then
          ⟨Multiset.replicate x.2 1 + x.1.parts.erase x.2,
            fun hx => by
              rcases Multiset.mem_add.mp hx with h1 | h2
              · rw [Multiset.mem_replicate] at h1; omega
              · exact x.1.parts_pos (Multiset.mem_of_mem_erase h2),
            by
              have hsum := x.1.parts_sum
              rw [← Multiset.cons_erase h, Multiset.sum_cons] at hsum
              rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
              omega⟩
        else x.1)
      (fun _ _ => Finset.mem_univ _) ?_
    intro x1 hx1 x2 hx2 heq
    simp only [Finset.mem_coe, Sig, Finset.mem_sigma, S, Finset.mem_filter, noOne,
      Finset.mem_univ, true_and, Multiset.mem_toFinset] at hx1 hx2
    have hm1 : x1.2 ∈ x1.1.parts := hx1.2
    have hm2 : x2.2 ∈ x2.1.parts := hx2.2
    dsimp only at heq
    rw [dif_pos hm1, dif_pos hm2] at heq
    have hms : Multiset.replicate x1.2 1 + x1.1.parts.erase x1.2 =
        Multiset.replicate x2.2 1 + x2.1.parts.erase x2.2 :=
      congrArg Nat.Partition.parts heq
    have hnot1 : (1 : ℕ) ∉ x1.1.parts.erase x1.2 := fun h => hx1.1.1 (Multiset.mem_of_mem_erase h)
    have hnot2 : (1 : ℕ) ∉ x2.1.parts.erase x2.2 := fun h => hx2.1.1 (Multiset.mem_of_mem_erase h)
    have hp_eq : x1.2 = x2.2 := by
      have hcnt1 := congrArg (Multiset.count 1) hms
      simp [Multiset.count_add, Multiset.count_eq_zero.mpr hnot1,
        Multiset.count_eq_zero.mpr hnot2] at hcnt1
      exact hcnt1
    have her_eq : x1.1.parts.erase x2.2 = x2.1.parts.erase x2.2 := by
      rw [hp_eq] at hms
      exact add_left_cancel hms
    have hq_eq : x1.1 = x2.1 := by
      ext1
      rw [← Multiset.cons_erase hm1, ← Multiset.cons_erase hm2, hp_eq, her_eq]
    rcases x1 with ⟨q1, p1⟩
    rcases x2 with ⟨q2, p2⟩
    dsimp only at hq_eq hp_eq
    subst hq_eq; subst hp_eq; rfl
  exact le_trans h1 h2

private lemma tendsto_dNat_div_pNat :
    Tendsto (fun n : ℕ => (dNat n : ℝ) / (pNat n : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
  have hK1 : 1 ≤ K := by
    by_contra h
    have h0 : K = 0 := by omega
    subst h0; simp at hK; linarith [div_pos (by norm_num : (0 : ℝ) < 2) hε]
  set M := 2 * K + 1
  set D := (M + 2) ^ 2
  have hD_pos : 0 < D := by positivity
  set C : ℝ := (2 * (D : ℝ)) ^ (2 * K)
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * C / ε)
  refine ⟨max (2 * D) (D * (N0 + 1)), fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hsplit : dNat n =
      ((noOne n).filter fun q => q.parts.toFinset.card < K).card +
      ((noOne n).filter fun q => K ≤ q.parts.toFinset.card).card := by
    unfold dNat
    have := Finset.card_filter_add_card_filter_not (s := noOne n)
      (p := fun q => q.parts.toFinset.card < K)
    simpa [not_lt] using this.symm
  have hlarge : ((noOne n).filter fun q => K ≤ q.parts.toFinset.card).card ≤ pNat n / K := by
    rw [Nat.le_div_iff_mul_le (by omega), mul_comm]
    exact card_noOne_large_supp K n
  have hlarge_R : (((noOne n).filter fun q => K ≤ q.parts.toFinset.card).card : ℝ) / (pNat n : ℝ) ≤
      1 / (K : ℝ) := by
    have hp : (0 : ℝ) < (pNat n : ℝ) := by exact_mod_cast pNat_pos n
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
    rw [div_le_div_iff₀ hp hKpos, one_mul]
    have hmul : (K : ℝ) * (((noOne n).filter fun q => K ≤ q.parts.toFinset.card).card : ℝ) ≤
        (pNat n : ℝ) := by exact_mod_cast card_noOne_large_supp K n
    linarith
  have hK_eps : 1 / (K : ℝ) < ε / 2 := by
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
    rw [div_lt_div_iff₀ hKpos (by norm_num : (0 : ℝ) < 2)]
    have := (div_lt_iff₀ hε).mp hK
    linarith
  have hB_ge : N0 + 1 ≤ n / D := by
    rw [Nat.le_div_iff_mul_le hD_pos, mul_comm]
    exact le_trans (le_max_right _ _) hn
  have hB_pos : 0 < n / D := by omega
  have hB_R : (0 : ℝ) < ((n / D : ℕ) : ℝ) := by exact_mod_cast hB_pos
  have hn1_le : ((n + 1 : ℕ) : ℝ) ≤ (2 * (D : ℝ)) * ((n / D : ℕ) : ℝ) := by
    have h1 : n + 1 ≤ 2 * D * (n / D) := by
      have hdiv := Nat.lt_div_mul_add (a := n) (b := D) hD_pos
      have h2D : 2 * D ≤ n := le_trans (le_max_left _ _) hn
      have hB1 : 1 ≤ n / D := by
        rw [Nat.le_div_iff_mul_le hD_pos]; omega
      nlinarith
    exact_mod_cast h1
  have hsmall_R :
      (((noOne n).filter fun q => q.parts.toFinset.card < K).card : ℝ) / (pNat n : ℝ) < ε / 2 := by
    have hp_ge : (((n / D : ℕ) : ℝ)) ^ M ≤ (pNat n : ℝ) := by
      exact_mod_cast pNat_ge_pow M n
    have hsm_le : (((noOne n).filter fun q => q.parts.toFinset.card < K).card : ℝ) ≤
        ((n + 1 : ℕ) : ℝ) ^ (2 * K) := by
      exact_mod_cast card_noOne_small_supp K n
    have hp_pos : (0 : ℝ) < (pNat n : ℝ) := by exact_mod_cast pNat_pos n
    have hpow_le : ((n + 1 : ℕ) : ℝ) ^ (2 * K) ≤ C * ((n / D : ℕ) : ℝ) ^ (2 * K) := by
      calc ((n + 1 : ℕ) : ℝ) ^ (2 * K)
          ≤ ((2 * (D : ℝ)) * ((n / D : ℕ) : ℝ)) ^ (2 * K) :=
            pow_le_pow_left₀ (by positivity) hn1_le _
        _ = C * ((n / D : ℕ) : ℝ) ^ (2 * K) := by rw [mul_pow]
    have hdiv_le : (((noOne n).filter fun q => q.parts.toFinset.card < K).card : ℝ) / (pNat n : ℝ) ≤
        C / ((n / D : ℕ) : ℝ) := by
      have hpowM : ((n / D : ℕ) : ℝ) ^ M = ((n / D : ℕ) : ℝ) ^ (2 * K) * ((n / D : ℕ) : ℝ) := by
        dsimp only [M]; rw [pow_succ]
      rw [div_le_div_iff₀ hp_pos hB_R]
      calc (((noOne n).filter fun q => q.parts.toFinset.card < K).card : ℝ) * ((n / D : ℕ) : ℝ)
          ≤ (C * ((n / D : ℕ) : ℝ) ^ (2 * K)) * ((n / D : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right (hsm_le.trans hpow_le) (le_of_lt hB_R)
        _ = C * ((n / D : ℕ) : ℝ) ^ M := by rw [hpowM]; ring
        _ ≤ C * (pNat n : ℝ) := mul_le_mul_of_nonneg_left hp_ge (by positivity)
    have hC_lt : C / ((n / D : ℕ) : ℝ) < ε / 2 := by
      rw [div_lt_div_iff₀ hB_R (by norm_num : (0 : ℝ) < 2)]
      have hN0_le : (N0 : ℝ) < ((n / D : ℕ) : ℝ) := by exact_mod_cast (show N0 < n / D by omega)
      have h1 := (div_lt_iff₀ hε).mp hN0
      nlinarith
    linarith
  have hd_cast : (dNat n : ℝ) / (pNat n : ℝ) =
      (((noOne n).filter fun q => q.parts.toFinset.card < K).card : ℝ) / (pNat n : ℝ) +
      (((noOne n).filter fun q => K ≤ q.parts.toFinset.card).card : ℝ) / (pNat n : ℝ) := by
    rw [hsplit, Nat.cast_add, add_div]
  linarith

/-! ### Part 3: Exact triangular-block decomposition of `a(n)` and `1/4` limit -/

private def tri (r : ℕ) : ℕ := r * (r + 1) / 2

private lemma tri_zero : tri 0 = 0 := rfl

private lemma tri_succ (r : ℕ) : tri (r + 1) = tri r + (r + 1) := by
  unfold tri
  rcases (Nat.even_mul_succ_self r).two_dvd with ⟨a, ha⟩
  rcases (Nat.even_mul_succ_self (r + 1)).two_dvd with ⟨b, hb⟩
  have h1 : r * (r + 1) / 2 = a := by rw [ha]; omega
  have h2 : (r + 1) * (r + 1 + 1) / 2 = b := by rw [hb]; omega
  have heq : (r + 1) * (r + 1 + 1) = r * (r + 1) + 2 * (r + 1) := by ring
  rw [h1, h2]
  omega

private lemma tri_mono : Monotone tri := by
  refine monotone_nat_of_le_succ fun r => ?_
  rw [tri_succ]; omega

private lemma tri_two_mul (j : ℕ) : (tri (2 * j) : ℤ) = (j : ℤ) * (2 * (j : ℤ) + 1) := by
  have h : tri (2 * j) = j * (2 * j + 1) := by
    unfold tri
    have : 2 * j * (2 * j + 1) = 2 * (j * (2 * j + 1)) := by ring
    omega
  exact_mod_cast h

private lemma tri_two_mul_add_one (j : ℕ) :
    (tri (2 * j + 1) : ℤ) = ((j : ℤ) + 1) * (2 * (j : ℤ) + 1) := by
  have h : tri (2 * j + 1) = (j + 1) * (2 * j + 1) := by
    unfold tri
    have : (2 * j + 1) * (2 * j + 1 + 1) = 2 * ((j + 1) * (2 * j + 1)) := by ring
    omega
  exact_mod_cast h

private lemma tri_gt_of_ge (n r : ℕ) (hn : 2 ≤ n) (hr : n ≤ r) : n < tri r := by
  have h1 : tri n ≤ tri r := tri_mono hr
  have h2 : n < tri n := by
    unfold tri
    rcases (Nat.even_mul_succ_self n).two_dvd with ⟨a, ha⟩
    have : 2 * n < n * (n + 1) := by nlinarith
    omega
  omega

private lemma P_neg_eq_zero {m : ℤ} (hm : m < 0) : P m = 0 := by
  unfold P; rw [if_pos hm]

private lemma P_nonneg_eq (m : ℕ) : P (m : ℤ) = (pNat m : ℤ) := by
  unfold P pNat
  rw [if_neg (by omega)]
  rfl

private def B (n r : ℕ) : ℤ :=
  P ((n : ℤ) - (tri r : ℤ)) - P ((n : ℤ) - (tri (r + 1) : ℤ))

private lemma B_eq_zero_of_ge (n r : ℕ) (hn : 2 ≤ n) (hr : n ≤ r) : B n r = 0 := by
  unfold B
  have h1 : (n : ℤ) - (tri r : ℤ) < 0 := by
    have := tri_gt_of_ge n r hn hr; omega
  have h2 : (n : ℤ) - (tri (r + 1) : ℤ) < 0 := by
    have := tri_gt_of_ge n (r + 1) hn (by omega); omega
  rw [P_neg_eq_zero h1, P_neg_eq_zero h2, sub_self]

private lemma sum_neg_one_pow_Icc (j n : ℕ) (hjn : j < n) :
    (-1 : ℤ) ^ j * ∑ k ∈ Finset.Icc (j + 1) n, (-1 : ℤ) ^ (k - 1) =
      if (n - j) % 2 = 1 then 1 else 0 := by
  have hshift :
      ∑ k ∈ Finset.Icc (j + 1) n, (-1 : ℤ) ^ (k - 1) =
      (-1 : ℤ) ^ j * ∑ t ∈ Finset.range (n - j), (-1 : ℤ) ^ t := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij (fun k => k - (j + 1)) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; exact Finset.mem_range.mpr (by omega)
    · intro k1 h1 k2 h2 h
      dsimp only at h; simp only [Finset.mem_coe, Finset.mem_Icc] at h1 h2; omega
    · intro t ht
      simp only [Finset.mem_coe, Finset.mem_range] at ht
      exact ⟨t + (j + 1), Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by simp⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [← pow_add, show j + (k - (j + 1)) = k - 1 by omega]
  rw [hshift, ← mul_assoc, ← pow_add, show j + j = 2 * j by ring, pow_mul]
  norm_num
  split_ifs with h1 h2
  · simp [Nat.even_iff] at h1; omega
  · rfl
  · rfl
  · simp [Nat.even_iff] at h1; omega

private lemma a_eq_sum_filter (n : ℕ) :
    a n = ∑ j ∈ Finset.range n, (if (n - j) % 2 = 1 then B n (2 * j) else 0) := by
  unfold a
  have h1 :
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (k - 1) *
        ∑ j ∈ Finset.range k, (-1 : ℤ) ^ j *
          (P ((n : ℤ) - (j : ℤ) * (2 * (j : ℤ) + 1)) -
            P ((n : ℤ) - ((j : ℤ) + 1) * (2 * (j : ℤ) + 1))) =
      ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range k,
        (-1 : ℤ) ^ (k - 1) * ((-1 : ℤ) ^ j * B n (2 * j)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold B
    rw [tri_two_mul, tri_two_mul_add_one]
  rw [h1]
  have hswap :
      ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range k,
        (-1 : ℤ) ^ (k - 1) * ((-1 : ℤ) ^ j * B n (2 * j)) =
      ∑ j ∈ Finset.range n,
        ((-1 : ℤ) ^ j * ∑ k ∈ Finset.Icc (j + 1) n, (-1 : ℤ) ^ (k - 1)) * B n (2 * j) := by
    have hL := Finset.sum_sigma' (Finset.Icc 1 n) (fun k => Finset.range k)
      (fun k j => (-1 : ℤ) ^ (k - 1) * ((-1 : ℤ) ^ j * B n (2 * j)))
    have hR :
        ∑ j ∈ Finset.range n,
          ((-1 : ℤ) ^ j * ∑ k ∈ Finset.Icc (j + 1) n, (-1 : ℤ) ^ (k - 1)) * B n (2 * j) =
        ∑ j ∈ Finset.range n, ∑ k ∈ Finset.Icc (j + 1) n,
          (-1 : ℤ) ^ (k - 1) * ((-1 : ℤ) ^ j * B n (2 * j)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hR, hL]
    rw [Finset.sum_sigma' (Finset.range n) (fun j => Finset.Icc (j + 1) n)
      (fun j k => (-1 : ℤ) ^ (k - 1) * ((-1 : ℤ) ^ j * B n (2 * j)))]
    refine Finset.sum_nbij' (fun x => ⟨x.2, x.1⟩) (fun y => ⟨y.2, y.1⟩) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hx ⊢
      omega
    · intro y hy
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hy ⊢
      omega
    · intro x _; rcases x with ⟨k, j⟩; rfl
    · intro y _; rcases y with ⟨j, k⟩; rfl
    · intro x _; rfl
  rw [hswap]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [sum_neg_one_pow_Icc j n hj]
  split_ifs <;> ring

private lemma a_eq_sum_residue (n : ℕ) (hn : 2 ≤ n) :
    a n = ∑ r ∈ Finset.range n, B n (4 * r + (if n % 2 = 1 then 0 else 2)) := by
  rw [a_eq_sum_filter]
  set c := if n % 2 = 1 then 0 else 2
  have hfilt :
      ∑ j ∈ Finset.range n, (if (n - j) % 2 = 1 then B n (2 * j) else 0) =
      ∑ j ∈ (Finset.range n).filter (fun j => (n - j) % 2 = 1), B n (2 * j) := by
    rw [Finset.sum_filter]
  rw [hfilt]
  have hR :
      ∑ r ∈ Finset.range n, B n (4 * r + c) =
      ∑ r ∈ (Finset.range n).filter (fun r => 2 * r + c / 2 < n), B n (4 * r + c) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun r hr hnot => ?_
    simp only [Finset.mem_filter, not_and, not_lt] at hnot
    have hge : n ≤ 2 * r + c / 2 := hnot hr
    have h4 : n ≤ 4 * r + c := by dsimp only [c] at hge ⊢; split_ifs at hge ⊢ <;> omega
    exact B_eq_zero_of_ge n (4 * r + c) hn h4
  rw [hR]
  refine Finset.sum_nbij' (fun j => j / 2) (fun r => 2 * r + c / 2) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    dsimp only [c]
    split_ifs <;> omega
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
    dsimp only [c] at hr ⊢
    split_ifs at hr ⊢ <;> omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    dsimp only [c]
    split_ifs <;> omega
  · intro r hr
    dsimp only [c]
    split_ifs <;> omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    dsimp only [c]
    congr 1
    split_ifs <;> omega

private noncomputable def dExt (z : ℤ) : ℕ :=
  if z ≤ 0 then 0 else dNat z.toNat

private lemma dExt_mono : Monotone dExt := by
  intro a b hab
  unfold dExt
  split_ifs with ha hb hb
  · exact le_rfl
  · exact Nat.zero_le _
  · omega
  · exact dNat_mono (by omega) (by omega)

private lemma P_sub_P_pred (z : ℤ) :
    P z - P (z - 1) = (dExt z : ℤ) + (if z = 0 then 1 else 0) := by
  unfold dExt
  by_cases hz : z < 0
  · have hz1 : z - 1 < 0 := by omega
    rw [P_neg_eq_zero hz, P_neg_eq_zero hz1, if_pos (by omega), if_neg (by omega)]
    norm_num
  · by_cases hz0 : z = 0
    · subst hz0
      have hP0 : P 0 = (pNat 0 : ℤ) := by simpa using P_nonneg_eq 0
      rw [hP0, pNat_zero, P_neg_eq_zero (by omega), if_pos (by omega), if_pos rfl]
      norm_num
    · have hz_pos : 1 ≤ z := by omega
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, z = (m + 1 : ℕ) := ⟨(z - 1).toNat, by omega⟩
      have hpred : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
      have hto : ((m + 1 : ℕ) : ℤ).toNat = m + 1 := Int.toNat_natCast (m + 1)
      rw [hpred, P_nonneg_eq (m + 1), P_nonneg_eq m, pNat_succ m,
        if_neg (by omega), if_neg (by omega), hto]
      push_cast
      ring

private noncomputable def Bstar (n k : ℕ) : ℕ :=
  ∑ t ∈ Finset.range (k + 1), dExt ((n : ℤ) - (tri k : ℤ) - (t : ℤ))

private lemma B_eq_Bstar_add (n k : ℕ) :
    B n k = (Bstar n k : ℤ) + (if tri k ≤ n ∧ n < tri (k + 1) then 1 else 0) := by
  unfold B Bstar
  have htele :
      P ((n : ℤ) - (tri k : ℤ)) - P ((n : ℤ) - (tri (k + 1) : ℤ)) =
      ∑ t ∈ Finset.range (k + 1),
        (P ((n : ℤ) - (tri k : ℤ) - (t : ℤ)) - P ((n : ℤ) - (tri k : ℤ) - (t : ℤ) - 1)) := by
    have haux : ∀ L : ℕ,
        ∑ t ∈ Finset.range L,
          (P ((n : ℤ) - (tri k : ℤ) - (t : ℤ)) - P ((n : ℤ) - (tri k : ℤ) - (t : ℤ) - 1)) =
        P ((n : ℤ) - (tri k : ℤ)) - P ((n : ℤ) - (tri k : ℤ) - (L : ℤ)) := by
      intro L
      induction L with
      | zero => simp
      | succ L ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        have : (n : ℤ) - (tri k : ℤ) - ((L : ℤ) + 1) = (n : ℤ) - (tri k : ℤ) - (L : ℤ) - 1 := by ring
        rw [this]; ring
    rw [haux (k + 1), tri_succ]
    push_cast
    have : (n : ℤ) - ((tri k : ℤ) + ((k : ℤ) + 1)) = (n : ℤ) - (tri k : ℤ) - ((k : ℤ) + 1) := by ring
    rw [this]
  rw [htele]
  have hrew :
      ∑ t ∈ Finset.range (k + 1),
        (P ((n : ℤ) - (tri k : ℤ) - (t : ℤ)) - P ((n : ℤ) - (tri k : ℤ) - (t : ℤ) - 1)) =
      ∑ t ∈ Finset.range (k + 1),
        ((dExt ((n : ℤ) - (tri k : ℤ) - (t : ℤ)) : ℤ) +
          if (n : ℤ) - (tri k : ℤ) - (t : ℤ) = 0 then 1 else 0) :=
    Finset.sum_congr rfl fun t _ => P_sub_P_pred _
  rw [hrew, Finset.sum_add_distrib, Nat.cast_sum]
  congr 1
  have htri1 : tri (k + 1) = tri k + (k + 1) := tri_succ k
  by_cases h : tri k ≤ n ∧ n < tri (k + 1)
  · rw [if_pos h]
    rw [Finset.sum_eq_single (n - tri k)]
    · rw [if_pos (by omega)]
    · intro t _ hne; rw [if_neg (by omega)]
    · intro hnot; rw [Finset.mem_range] at hnot; omega
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun t ht => ?_
    rw [Finset.mem_range] at ht
    rw [if_neg (by omega)]

private lemma sum_Bstar_eq (n : ℕ) (hn : 2 ≤ n) :
    ∑ k ∈ Finset.range (4 * n), Bstar n k = pNat n - 1 := by
  have hsumB : ∑ k ∈ Finset.range (4 * n), B n k = (pNat n : ℤ) := by
    have htele : ∀ L : ℕ, ∑ k ∈ Finset.range L, B n k = P (n : ℤ) - P ((n : ℤ) - (tri L : ℤ)) := by
      intro L
      induction L with
      | zero => simp [tri_zero]
      | succ L ih => rw [Finset.sum_range_succ, ih]; unfold B; ring
    rw [htele (4 * n), P_nonneg_eq n, P_neg_eq_zero]
    · ring
    · have := tri_gt_of_ge n (4 * n) hn (by omega); omega
  have hsumInd :
      ∑ k ∈ Finset.range (4 * n), (if tri k ≤ n ∧ n < tri (k + 1) then (1 : ℤ) else 0) = 1 := by
    -- Find unique k with tri k ≤ n < tri (k + 1)
    let S := (Finset.range (4 * n)).filter fun k => tri k ≤ n
    have h0 : 0 ∈ S := by simp [S, tri_zero]; omega
    have hne : S.Nonempty := ⟨0, h0⟩
    set k0 := S.max' hne
    have hk0_mem : k0 ∈ S := Finset.max'_mem S hne
    simp only [S, Finset.mem_filter, Finset.mem_range] at hk0_mem
    have hk0_lt : k0 + 1 < 4 * n := by
      by_contra hge
      have := tri_gt_of_ge n k0 hn (by omega)
      omega
    have hlt_next : n < tri (k0 + 1) := by
      by_contra hle
      push Not at hle
      have hmem : k0 + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk0_lt, hle⟩
      have := Finset.le_max' S (k0 + 1) hmem
      omega
    rw [Finset.sum_eq_single k0]
    · rw [if_pos ⟨hk0_mem.2, hlt_next⟩]
    · intro k _ hkne
      rw [if_neg]
      rintro ⟨h1, h2⟩
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · have := tri_mono (show k + 1 ≤ k0 by omega); omega
      · have := tri_mono (show k0 + 1 ≤ k by omega); omega
    · intro hnot; exact absurd (Finset.mem_range.mpr hk0_mem.1) hnot
  have hcast :
      (∑ k ∈ Finset.range (4 * n), (Bstar n k : ℤ)) + 1 = (pNat n : ℤ) := by
    rw [← hsumInd, ← Finset.sum_add_distrib]
    calc ∑ k ∈ Finset.range (4 * n),
            ((Bstar n k : ℤ) + if tri k ≤ n ∧ n < tri (k + 1) then 1 else 0)
        = ∑ k ∈ Finset.range (4 * n), B n k :=
          Finset.sum_congr rfl fun k _ => (B_eq_Bstar_add n k).symm
      _ = (pNat n : ℤ) := hsumB
  have hpos := pNat_pos n
  rw [← Nat.cast_sum] at hcast
  omega

private lemma sum_ind_residue_le_one (n c : ℕ) (_hc : c < 4) :
    0 ≤ ∑ r ∈ Finset.range n,
      (if tri (4 * r + c) ≤ n ∧ n < tri (4 * r + c + 1) then (1 : ℤ) else 0) ∧
    ∑ r ∈ Finset.range n,
      (if tri (4 * r + c) ≤ n ∧ n < tri (4 * r + c + 1) then (1 : ℤ) else 0) ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  · by_cases hex : ∃ r ∈ Finset.range n, tri (4 * r + c) ≤ n ∧ n < tri (4 * r + c + 1)
    · rcases hex with ⟨r0, hr0, hcond0⟩
      rw [Finset.sum_eq_single r0]
      · rw [if_pos hcond0]
      · intro r _ hne
        rw [if_neg]
        rintro ⟨h1, h2⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := tri_mono (show 4 * r + c + 1 ≤ 4 * r0 + c by omega); omega
        · have := tri_mono (show 4 * r0 + c + 1 ≤ 4 * r + c by omega); omega
      · intro hnot; exact absurd hr0 hnot
    · push Not at hex
      have h0 : ∑ r ∈ Finset.range n,
          (if tri (4 * r + c) ≤ n ∧ n < tri (4 * r + c + 1) then (1 : ℤ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        rw [if_neg]
        intro h; exact absurd h.2 (not_lt.mpr (hex r hr h.1))
      omega

private noncomputable def mu (n k : ℕ) : ℝ :=
  (Bstar n k : ℝ) / ((k + 1 : ℕ) : ℝ)

private lemma mu_nonneg (n k : ℕ) : 0 ≤ mu n k := by
  unfold mu; positivity

private lemma mu_zero (n : ℕ) (hn : 1 ≤ n) : mu n 0 = (dNat n : ℝ) := by
  unfold mu Bstar dExt
  simp only [Finset.sum_range_one, tri_zero, Nat.cast_zero, sub_zero, zero_add, Nat.cast_one, div_one]
  rw [if_neg (by omega), Int.toNat_natCast]

private lemma mu_antitone (n : ℕ) : Antitone (mu n) := by
  refine antitone_nat_of_succ_le fun k => ?_
  unfold mu Bstar
  have h1 : (k + 1) * dExt ((n : ℤ) - (tri (k + 1) : ℤ) + 1) ≤
      ∑ t ∈ Finset.range (k + 1), dExt ((n : ℤ) - (tri k : ℤ) - (t : ℤ)) := by
    calc (k + 1) * dExt ((n : ℤ) - (tri (k + 1) : ℤ) + 1)
        = ∑ _t ∈ Finset.range (k + 1), dExt ((n : ℤ) - (tri (k + 1) : ℤ) + 1) := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ ∑ t ∈ Finset.range (k + 1), dExt ((n : ℤ) - (tri k : ℤ) - (t : ℤ)) := by
            refine Finset.sum_le_sum fun t ht => ?_
            rw [Finset.mem_range] at ht
            have hts := tri_succ k
            exact dExt_mono (by omega)
  have h2 : ∑ t ∈ Finset.range (k + 2), dExt ((n : ℤ) - (tri (k + 1) : ℤ) - (t : ℤ)) ≤
      (k + 2) * dExt ((n : ℤ) - (tri (k + 1) : ℤ)) := by
    calc ∑ t ∈ Finset.range (k + 2), dExt ((n : ℤ) - (tri (k + 1) : ℤ) - (t : ℤ))
        ≤ ∑ _t ∈ Finset.range (k + 2), dExt ((n : ℤ) - (tri (k + 1) : ℤ)) :=
            Finset.sum_le_sum fun t _ => dExt_mono (by omega)
      _ = (k + 2) * dExt ((n : ℤ) - (tri (k + 1) : ℤ)) := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hmid : dExt ((n : ℤ) - (tri (k + 1) : ℤ)) ≤ dExt ((n : ℤ) - (tri (k + 1) : ℤ) + 1) :=
    dExt_mono (by omega)
  have h1R : ((k + 1 : ℕ) : ℝ) * (dExt ((n : ℤ) - (tri (k + 1) : ℤ) + 1) : ℝ) ≤
      ((∑ t ∈ Finset.range (k + 1), dExt ((n : ℤ) - (tri k : ℤ) - (t : ℤ)) : ℕ) : ℝ) := by
    exact_mod_cast h1
  have h2R : ((∑ t ∈ Finset.range (k + 2), dExt ((n : ℤ) - (tri (k + 1) : ℤ) - (t : ℤ)) : ℕ) : ℝ) ≤
      ((k + 2 : ℕ) : ℝ) * (dExt ((n : ℤ) - (tri (k + 1) : ℤ)) : ℝ) := by
    exact_mod_cast h2
  have hmidR : (dExt ((n : ℤ) - (tri (k + 1) : ℤ)) : ℝ) ≤
      (dExt ((n : ℤ) - (tri (k + 1) : ℤ) + 1) : ℝ) := by exact_mod_cast hmid
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hmul1 := mul_le_mul_of_nonneg_left h1R (by positivity : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ))
  have hmul2 := mul_le_mul_of_nonneg_left h2R (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))
  have hmul3 := mul_le_mul_of_nonneg_left hmidR
    (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ))
  linarith

private lemma sum_four_blocks (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (4 * n), f k =
      (∑ r ∈ Finset.range n, f (4 * r)) +
      (∑ r ∈ Finset.range n, f (4 * r + 1)) +
      (∑ r ∈ Finset.range n, f (4 * r + 2)) +
      (∑ r ∈ Finset.range n, f (4 * r + 3)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 4 * (n + 1) = 4 * n + 4 by ring]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    ring

private lemma residue_diff_le (n c : ℕ) (hc : c < 4) :
    |(∑ r ∈ Finset.range n, (Bstar n (4 * r + c) : ℝ)) -
      (∑ r ∈ Finset.range n, (Bstar n (4 * r) : ℝ))| ≤
      4 * ∑ k ∈ Finset.range (4 * n), mu n k := by
  by_cases hc0 : c = 0
  · subst hc0
    simp only [add_zero, sub_self, abs_zero]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => mu_nonneg n _)
  set E := ∑ k ∈ Finset.range (4 * n), mu n k
  have hBmu : ∀ k : ℕ, (Bstar n k : ℝ) = ((k + 1 : ℕ) : ℝ) * mu n k := by
    intro k; unfold mu; field_simp
  have hE_split := sum_four_blocks (mu n) n
  have hE_sub : ∀ d < 4, ∑ r ∈ Finset.range n, mu n (4 * r + d) ≤ E := by
    intro d hd
    have h0 : 0 ≤ ∑ r ∈ Finset.range n, mu n (4 * r) := Finset.sum_nonneg fun _ _ => mu_nonneg n _
    have h1 : 0 ≤ ∑ r ∈ Finset.range n, mu n (4 * r + 1) := Finset.sum_nonneg fun _ _ => mu_nonneg n _
    have h2 : 0 ≤ ∑ r ∈ Finset.range n, mu n (4 * r + 2) := Finset.sum_nonneg fun _ _ => mu_nonneg n _
    have h3 : 0 ≤ ∑ r ∈ Finset.range n, mu n (4 * r + 3) := Finset.sum_nonneg fun _ _ => mu_nonneg n _
    interval_cases d
    · simp only [add_zero]; linarith
    · linarith
    · linarith
    · linarith
  have hupper :
      (∑ r ∈ Finset.range n, (Bstar n (4 * r + c) : ℝ)) ≤
      (∑ r ∈ Finset.range n, (Bstar n (4 * r) : ℝ)) + 4 * E := by
    have hstep :
        ∑ r ∈ Finset.range n, (Bstar n (4 * r + c) : ℝ) ≤
        ∑ r ∈ Finset.range n, ((Bstar n (4 * r) : ℝ) + 4 * mu n (4 * r)) := by
      refine Finset.sum_le_sum fun r _ => ?_
      rw [hBmu (4 * r + c), hBmu (4 * r)]
      have hle : mu n (4 * r + c) ≤ mu n (4 * r) := mu_antitone n (by omega)
      have hnn := mu_nonneg n (4 * r)
      have hcR : (c : ℝ) ≤ 4 := by exact_mod_cast (le_of_lt hc)
      push_cast
      nlinarith
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hstep
    have h0 := hE_sub 0 (by omega)
    simp only [add_zero] at h0
    linarith
  have hlower :
      (∑ r ∈ Finset.range n, (Bstar n (4 * r) : ℝ)) ≤
      (∑ r ∈ Finset.range n, (Bstar n (4 * r + c) : ℝ)) + 4 * E := by
    cases n with
    | zero => simp [E]
    | succ m =>
      rw [Finset.sum_range_succ']
      have htail :
          ∑ s ∈ Finset.range m, (Bstar (m + 1) (4 * (s + 1)) : ℝ) ≤
          ∑ s ∈ Finset.range m, ((Bstar (m + 1) (4 * s + c) : ℝ) + 4 * mu (m + 1) (4 * s + c)) := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [hBmu (4 * (s + 1)), hBmu (4 * s + c)]
        have hle : mu (m + 1) (4 * (s + 1)) ≤ mu (m + 1) (4 * s + c) := mu_antitone (m + 1) (by omega)
        have hnn := mu_nonneg (m + 1) (4 * s + c)
        push_cast
        nlinarith
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at htail
      have hB0 : (Bstar (m + 1) (4 * 0) : ℝ) = mu (m + 1) 0 := by
        rw [hBmu 0]; norm_num
      have hlast_nn : 0 ≤ (Bstar (m + 1) (4 * m + c) : ℝ) := by positivity
      have hsum_c_le :
          ∑ s ∈ Finset.range m, (Bstar (m + 1) (4 * s + c) : ℝ) ≤
          ∑ r ∈ Finset.range (m + 1), (Bstar (m + 1) (4 * r + c) : ℝ) := by
        rw [Finset.sum_range_succ]; linarith
      have hmu_le :
          mu (m + 1) 0 + 4 * ∑ s ∈ Finset.range m, mu (m + 1) (4 * s + c) ≤ 4 * E := by
        have h0_le : mu (m + 1) 0 ≤ ∑ r ∈ Finset.range (m + 1), mu (m + 1) (4 * r) := by
          rw [Finset.sum_range_succ']
          have hnn : 0 ≤ ∑ s ∈ Finset.range m, mu (m + 1) (4 * (s + 1)) :=
            Finset.sum_nonneg fun _ _ => mu_nonneg _ _
          simpa using hnn
        have hc_le : ∑ s ∈ Finset.range m, mu (m + 1) (4 * s + c) ≤
            ∑ r ∈ Finset.range (m + 1), mu (m + 1) (4 * r + c) := by
          rw [Finset.sum_range_succ]; linarith [mu_nonneg (m + 1) (4 * m + c)]
        have hnn : ∀ j < 4, 0 ≤ ∑ r ∈ Finset.range (m + 1), mu (m + 1) (4 * r + j) := fun j _ =>
          Finset.sum_nonneg fun r _ => mu_nonneg _ _
        have hdisj :
            (∑ r ∈ Finset.range (m + 1), mu (m + 1) (4 * r)) +
            (∑ r ∈ Finset.range (m + 1), mu (m + 1) (4 * r + c)) ≤ E := by
          interval_cases c
          · omega
          · linarith [hnn 2 (by omega), hnn 3 (by omega)]
          · linarith [hnn 1 (by omega), hnn 3 (by omega)]
          · linarith [hnn 1 (by omega), hnn 2 (by omega)]
        linarith
      linarith
  rw [abs_le]
  constructor <;> linarith

private lemma main_error_bound (n R : ℕ) (hn : 2 ≤ n) (hR : 1 ≤ R) :
    |(a n : ℝ) / (pNat n : ℝ) - 1 / 4| ≤
      8 * (R : ℝ) * ((dNat n : ℝ) / (pNat n : ℝ)) +
      8 / ((R + 1 : ℕ) : ℝ) + 2 / (pNat n : ℝ) := by
  set c := if n % 2 = 1 then 0 else 2
  have hc : c < 4 := by dsimp only [c]; split_ifs <;> omega
  set S : ℕ → ℝ := fun j => ∑ r ∈ Finset.range n, (Bstar n (4 * r + j) : ℝ)
  set E : ℝ := ∑ k ∈ Finset.range (4 * n), mu n k
  have hS_sum : S 0 + S 1 + S 2 + S 3 = (pNat n : ℝ) - 1 := by
    have h1 := sum_four_blocks (fun k => (Bstar n k : ℝ)) n
    have h2 : ∑ k ∈ Finset.range (4 * n), (Bstar n k : ℝ) = ((pNat n - 1 : ℕ) : ℝ) := by
      rw [← Nat.cast_sum, sum_Bstar_eq n hn]
    have hpos := pNat_pos n
    rw [Nat.cast_sub hpos, Nat.cast_one] at h2
    dsimp only [S]
    simpa only [add_zero] using h1.symm.trans h2
  have hdiff : ∀ j < 4, |S j - S 0| ≤ 4 * E := fun j hj => by
    have := residue_diff_le n j hj
    dsimp only [S, E]
    simpa only [add_zero] using this
  have hSc_err : |4 * S c - ((pNat n : ℝ) - 1)| ≤ 32 * E := by
    have hrew : 4 * S c - ((pNat n : ℝ) - 1) =
        (S c - S 0) + (S c - S 1) + (S c - S 2) + (S c - S 3) := by linarith
    rw [hrew]
    have hpair : ∀ j < 4, |S c - S j| ≤ 8 * E := fun j hj => by
      have : S c - S j = (S c - S 0) - (S j - S 0) := by ring
      rw [this]
      exact (abs_sub _ _).trans (by linarith [hdiff c hc, hdiff j hj])
    calc |(S c - S 0) + (S c - S 1) + (S c - S 2) + (S c - S 3)|
        ≤ |(S c - S 0) + (S c - S 1) + (S c - S 2)| + |S c - S 3| := abs_add_le _ _
      _ ≤ |(S c - S 0) + (S c - S 1)| + |S c - S 2| + |S c - S 3| := by
          linarith [abs_add_le ((S c - S 0) + (S c - S 1)) (S c - S 2)]
      _ ≤ |S c - S 0| + |S c - S 1| + |S c - S 2| + |S c - S 3| := by
          linarith [abs_add_le (S c - S 0) (S c - S 1)]
      _ ≤ 32 * E := by
          linarith [hpair 0 (by omega), hpair 1 (by omega), hpair 2 (by omega), hpair 3 (by omega)]
  have ha_close : |(a n : ℝ) - S c| ≤ 1 := by
    rw [a_eq_sum_residue n hn]
    have hrew :
        ∑ r ∈ Finset.range n, B n (4 * r + c) =
        (∑ r ∈ Finset.range n, (Bstar n (4 * r + c) : ℤ)) +
        (∑ r ∈ Finset.range n,
          if tri (4 * r + c) ≤ n ∧ n < tri (4 * r + c + 1) then (1 : ℤ) else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => B_eq_Bstar_add n (4 * r + c)
    rw [hrew]
    push_cast
    obtain ⟨hlo, hhi⟩ := sum_ind_residue_le_one n c hc
    have hloR : (0 : ℝ) ≤ ((∑ r ∈ Finset.range n,
        if tri (4 * r + c) ≤ n ∧ n < tri (4 * r + c + 1) then (1 : ℤ) else 0 : ℤ) : ℝ) := by
      exact_mod_cast hlo
    have hhiR : ((∑ r ∈ Finset.range n,
        if tri (4 * r + c) ≤ n ∧ n < tri (4 * r + c + 1) then (1 : ℤ) else 0 : ℤ) : ℝ) ≤ 1 := by
      exact_mod_cast hhi
    dsimp only [S]
    have hsub :
        ((∑ r ∈ Finset.range n, (Bstar n (4 * r + c) : ℝ)) +
          ∑ r ∈ Finset.range n,
            if tri (4 * r + c) ≤ n ∧ n < tri (4 * r + c + 1) then (1 : ℝ) else 0) -
        ∑ r ∈ Finset.range n, (Bstar n (4 * r + c) : ℝ) =
        ((∑ r ∈ Finset.range n,
          if tri (4 * r + c) ≤ n ∧ n < tri (4 * r + c + 1) then (1 : ℤ) else 0 : ℤ) : ℝ) := by
      push_cast; ring
    rw [hsub, abs_le]
    constructor <;> linarith
  -- Bound E ≤ R * dNat n + pNat n / (R + 1)
  have hE_bound : E ≤ (R : ℝ) * (dNat n : ℝ) + (pNat n : ℝ) / ((R + 1 : ℕ) : ℝ) := by
    have hsplit : E =
        (∑ k ∈ (Finset.range (4 * n)).filter (fun k => k < R), mu n k) +
        (∑ k ∈ (Finset.range (4 * n)).filter (fun k => ¬ k < R), mu n k) := by
      exact (Finset.sum_filter_add_sum_filter_not (Finset.range (4 * n)) (fun k => k < R) (mu n)).symm
    have hhead : ∑ k ∈ (Finset.range (4 * n)).filter (fun k => k < R), mu n k ≤
        (R : ℝ) * (dNat n : ℝ) := by
      calc ∑ k ∈ (Finset.range (4 * n)).filter (fun k => k < R), mu n k
          ≤ ∑ _k ∈ (Finset.range (4 * n)).filter (fun k => k < R), mu n 0 :=
            Finset.sum_le_sum fun k _ => mu_antitone n (Nat.zero_le k)
        _ = (((Finset.range (4 * n)).filter (fun k => k < R)).card : ℝ) * mu n 0 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (R : ℝ) * (dNat n : ℝ) := by
            rw [mu_zero n (by omega)]
            gcongr
            have hsub : (Finset.range (4 * n)).filter (fun k => k < R) ⊆ Finset.range R :=
              fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
            have hcard := Finset.card_le_card hsub
            rw [Finset.card_range] at hcard
            exact_mod_cast hcard
    have htail : ∑ k ∈ (Finset.range (4 * n)).filter (fun k => ¬ k < R), mu n k ≤
        (pNat n : ℝ) / ((R + 1 : ℕ) : ℝ) := by
      have h1 :
          ∑ k ∈ (Finset.range (4 * n)).filter (fun k => ¬ k < R), mu n k ≤
          ∑ k ∈ (Finset.range (4 * n)).filter (fun k => ¬ k < R),
            (Bstar n k : ℝ) / ((R + 1 : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Finset.mem_filter, not_lt] at hk
        unfold mu
        gcongr
        exact_mod_cast (show R ≤ k by omega)
      have h2 :
          ∑ k ∈ (Finset.range (4 * n)).filter (fun k => ¬ k < R),
            (Bstar n k : ℝ) / ((R + 1 : ℕ) : ℝ) ≤
          ∑ k ∈ Finset.range (4 * n), (Bstar n k : ℝ) / ((R + 1 : ℕ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      have h3 :
          ∑ k ∈ Finset.range (4 * n), (Bstar n k : ℝ) / ((R + 1 : ℕ) : ℝ) =
          ((pNat n - 1 : ℕ) : ℝ) / ((R + 1 : ℕ) : ℝ) := by
        rw [← Finset.sum_div, ← Nat.cast_sum, sum_Bstar_eq n hn]
      have h4 : ((pNat n - 1 : ℕ) : ℝ) / ((R + 1 : ℕ) : ℝ) ≤ (pNat n : ℝ) / ((R + 1 : ℕ) : ℝ) := by
        gcongr
        exact_mod_cast Nat.sub_le (pNat n) 1
      linarith
    linarith
  have hp_pos : (0 : ℝ) < (pNat n : ℝ) := by exact_mod_cast pNat_pos n
  have h4a : |4 * (a n : ℝ) - (pNat n : ℝ)| ≤ 32 * E + 5 := by
    have hrew : 4 * (a n : ℝ) - (pNat n : ℝ) =
        4 * ((a n : ℝ) - S c) + (4 * S c - ((pNat n : ℝ) - 1)) - 1 := by ring
    rw [hrew]
    have h1 := abs_sub (4 * ((a n : ℝ) - S c) + (4 * S c - ((pNat n : ℝ) - 1))) 1
    have h2 := abs_add_le (4 * ((a n : ℝ) - S c)) (4 * S c - ((pNat n : ℝ) - 1))
    have h3 : |4 * ((a n : ℝ) - S c)| = 4 * |(a n : ℝ) - S c| := by
      rw [abs_mul, abs_of_pos (by norm_num)]
    norm_num at h1
    linarith
  have hdiv : |(a n : ℝ) / (pNat n : ℝ) - 1 / 4| =
      |4 * (a n : ℝ) - (pNat n : ℝ)| / (4 * (pNat n : ℝ)) := by
    have hsub : (a n : ℝ) / (pNat n : ℝ) - 1 / 4 =
        (4 * (a n : ℝ) - (pNat n : ℝ)) / (4 * (pNat n : ℝ)) := by
      field_simp [ne_of_gt hp_pos]
    rw [hsub, abs_div, abs_of_pos (mul_pos (by norm_num) hp_pos)]
  rw [hdiv]
  have hstep1 : |4 * (a n : ℝ) - (pNat n : ℝ)| / (4 * (pNat n : ℝ)) ≤
      (32 * E + 5) / (4 * (pNat n : ℝ)) :=
    div_le_div_of_nonneg_right h4a (le_of_lt (mul_pos (by norm_num) hp_pos))
  have hstep2 : (32 * E + 5) / (4 * (pNat n : ℝ)) =
      8 * (E / (pNat n : ℝ)) + 5 / (4 * (pNat n : ℝ)) := by
    field_simp [ne_of_gt hp_pos]
    ring
  have hstep3 : E / (pNat n : ℝ) ≤
      (R : ℝ) * ((dNat n : ℝ) / (pNat n : ℝ)) + 1 / ((R + 1 : ℕ) : ℝ) := by
    have h1 := div_le_div_of_nonneg_right hE_bound (le_of_lt hp_pos)
    have h2 : ((R : ℝ) * (dNat n : ℝ) + (pNat n : ℝ) / ((R + 1 : ℕ) : ℝ)) / (pNat n : ℝ) =
        (R : ℝ) * ((dNat n : ℝ) / (pNat n : ℝ)) + 1 / ((R + 1 : ℕ) : ℝ) := by
      field_simp [ne_of_gt hp_pos]
    linarith
  have h54 : 5 / (4 * (pNat n : ℝ)) ≤ 2 / (pNat n : ℝ) := by
    rw [div_le_div_iff₀ (mul_pos (by norm_num) hp_pos) hp_pos]
    linarith
  have h8div : 8 * (1 / ((R + 1 : ℕ) : ℝ)) = 8 / ((R + 1 : ℕ) : ℝ) := by ring
  linarith

private theorem main_proof :
    Tendsto (fun n : ℕ => (a n : ℝ) / (Fintype.card (Nat.Partition n) : ℝ))
      atTop (𝓝 (1 / 4 : ℝ)) := by
  change Tendsto (fun n : ℕ => (a n : ℝ) / (pNat n : ℝ)) atTop (𝓝 (1 / 4 : ℝ))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R, hR⟩ := exists_nat_gt (24 / ε)
  have hR1 : 1 ≤ R := by
    by_contra h
    have h0 : R = 0 := by omega
    subst h0; simp at hR; linarith [div_pos (by norm_num : (0 : ℝ) < 24) hε]
  have hR_eps : 8 / ((R + 1 : ℕ) : ℝ) < ε / 3 := by
    have hRpos : (0 : ℝ) < ((R + 1 : ℕ) : ℝ) := by positivity
    rw [div_lt_div_iff₀ hRpos (by norm_num : (0 : ℝ) < 3)]
    have h1 := (div_lt_iff₀ hε).mp hR
    push_cast
    nlinarith
  have h8R_pos : (0 : ℝ) < 8 * (R : ℝ) := by positivity
  obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp tendsto_dNat_div_pNat) (ε / (3 * (8 * (R : ℝ))))
    (by positivity)
  obtain ⟨N2, hN2⟩ := exists_nat_gt (6 / ε)
  refine ⟨max 2 (max N1 (9 * (N2 + 1))), fun n hn => ?_⟩
  rw [Real.dist_eq]
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hbound := main_error_bound n R hn2 hR1
  have hd_lt : 8 * (R : ℝ) * ((dNat n : ℝ) / (pNat n : ℝ)) < ε / 3 := by
    have h1 := hN1 n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
    have h2 := mul_lt_mul_of_pos_left h1 h8R_pos
    have hsimp : 8 * (R : ℝ) * (ε / (3 * (8 * (R : ℝ)))) = ε / 3 := by
      field_simp [ne_of_gt h8R_pos]
    linarith
  have hp_lt : 2 / (pNat n : ℝ) < ε / 3 := by
    have hp_ge : n / 9 ≤ pNat n := by
      have := pNat_ge_pow 1 n
      simpa using this
    have h9 : N2 + 1 ≤ n / 9 := by
      rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 9)]
      have := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
      omega
    have hp_gt : (N2 : ℝ) < (pNat n : ℝ) := by exact_mod_cast (show N2 < pNat n by omega)
    have hp_pos : (0 : ℝ) < (pNat n : ℝ) := by exact_mod_cast pNat_pos n
    rw [div_lt_div_iff₀ hp_pos (by norm_num : (0 : ℝ) < 3)]
    have h1 := (div_lt_iff₀ hε).mp hN2
    nlinarith
  linarith

end OMA.S_oeis_a364892

theorem OMA.solution : type_of% @OMA.S_oeis_a364892.main := OMA.S_oeis_a364892.main_proof
