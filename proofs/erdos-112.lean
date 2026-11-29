import OMAStatements.S_erdos_112
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

-- Problem: Erdős Problem 112
-- Upstream: formal-conjectures statements/erdos-112.lean:0 (declaration OMA.S_erdos_112.main)
-- Credit: @parker-spec

namespace Erdos112Proof

open OMA.S_erdos_112

/-- `U` contains an independent set of size `n` in `G`. -/
private def HasIndepIn {V : Type*} (G : Digraph V) (U : Finset V) (n : ℕ) : Prop :=
  ∃ S : Finset V, S ⊆ U ∧ S.card = n ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ G.Adj u v

/-- `U` contains a transitive tournament of size `m` in `G`. -/
private def HasTTIn {V : Type*} (G : Digraph V) (U : Finset V) (m : ℕ) : Prop :=
  ∃ f : Fin m ↪ V, (∀ i : Fin m, f i ∈ U) ∧ ∀ i j : Fin m, i < j → G.Adj (f i) (f j)

private lemma hasIndepIn_mono {V : Type*} {G : Digraph V} {U₁ U₂ : Finset V} {n : ℕ}
    (hsub : U₁ ⊆ U₂) (h : HasIndepIn G U₁ n) : HasIndepIn G U₂ n := by
  rcases h with ⟨S, hSU, hcard, hind⟩
  exact ⟨S, hSU.trans hsub, hcard, hind⟩

private lemma hasTTIn_mono {V : Type*} {G : Digraph V} {U₁ U₂ : Finset V} {m : ℕ}
    (hsub : U₁ ⊆ U₂) (h : HasTTIn G U₁ m) : HasTTIn G U₂ m := by
  rcases h with ⟨f, hfU, hfAdj⟩
  exact ⟨f, fun i => hsub (hfU i), hfAdj⟩

private lemma hasIndepIn_one {V : Type*} (G : Digraph V) {U : Finset V} (hU : 1 ≤ U.card) :
    HasIndepIn G U 1 := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
  refine ⟨{v}, Finset.singleton_subset_iff.mpr hv, Finset.card_singleton v, ?_⟩
  intro x hx y hy hxy
  rw [Finset.mem_singleton] at hx hy
  exact absurd (hx.trans hy.symm) hxy

private lemma hasTTIn_one {V : Type*} (G : Digraph V) {U : Finset V} (hU : 1 ≤ U.card) :
    HasTTIn G U 1 := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
  refine ⟨⟨fun _ => v, fun a b _ => Subsingleton.elim a b⟩, fun _ => hv, ?_⟩
  intro i j hij
  exact absurd hij (by omega)

private lemma hasTTIn_two_of_adj {V : Type*} {G : Digraph V} {U : Finset V} {x y : V}
    (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y) (hadj : G.Adj x y) :
    HasTTIn G U 2 := by
  let g : Fin 2 → V := fun i => if i.val = 0 then x else y
  have hg_inj : Function.Injective g := by
    intro a b hab
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
    · exact Fin.ext (by omega)
    · simp only [g, ha, hb, ↓reduceIte] at hab
      exact absurd hab hxy
    · simp only [g, ha, hb, ↓reduceIte] at hab
      exact absurd hab.symm hxy
    · exact Fin.ext (by omega)
  refine ⟨⟨g, hg_inj⟩, ?_, ?_⟩
  · intro i
    change g i ∈ U
    by_cases hi : i.val = 0
    · simp only [g, hi, ↓reduceIte]; exact hx
    · simp only [g, hi, ↓reduceIte]; exact hy
  · intro i j hij
    change G.Adj (g i) (g j)
    have hi : i.val = 0 := by
      have : i.val < j.val := hij
      omega
    have hj : j.val ≠ 0 := by
      have : i.val < j.val := hij
      omega
    simp only [g, hi, hj, ↓reduceIte]
    exact hadj

/-- Strict out-neighborhood of `v` within `U`. -/
private noncomputable def outN {V : Type*} (G : Digraph V) (U : Finset V) (v : V) : Finset V := by
  classical
  exact U.filter (fun w => w ≠ v ∧ G.Adj v w)

/-- Strict in-neighborhood of `v` within `U`. -/
private noncomputable def inN {V : Type*} (G : Digraph V) (U : Finset V) (v : V) : Finset V := by
  classical
  exact U.filter (fun w => w ≠ v ∧ G.Adj w v)

private lemma mem_outN {V : Type*} {G : Digraph V} {U : Finset V} {v w : V} :
    w ∈ outN G U v ↔ w ∈ U ∧ w ≠ v ∧ G.Adj v w := by
  classical
  simp only [outN, Finset.mem_filter]

private lemma mem_inN {V : Type*} {G : Digraph V} {U : Finset V} {v w : V} :
    w ∈ inN G U v ↔ w ∈ U ∧ w ≠ v ∧ G.Adj w v := by
  classical
  simp only [inN, Finset.mem_filter]

private lemma outN_subset {V : Type*} (G : Digraph V) (U : Finset V) (v : V) :
    outN G U v ⊆ U := by
  intro w hw
  exact (mem_outN.mp hw).1

private lemma inN_subset {V : Type*} (G : Digraph V) (U : Finset V) (v : V) :
    inN G U v ⊆ U := by
  intro w hw
  exact (mem_inN.mp hw).1

private lemma outN_mono {V : Type*} (G : Digraph V) {U₁ U₂ : Finset V} (hsub : U₁ ⊆ U₂) (v : V) :
    outN G U₁ v ⊆ outN G U₂ v := by
  intro w hw
  rcases mem_outN.mp hw with ⟨h1, h2, h3⟩
  exact mem_outN.mpr ⟨hsub h1, h2, h3⟩

private lemma inN_mono {V : Type*} (G : Digraph V) {U₁ U₂ : Finset V} (hsub : U₁ ⊆ U₂) (v : V) :
    inN G U₁ v ⊆ inN G U₂ v := by
  intro w hw
  rcases mem_inN.mp hw with ⟨h1, h2, h3⟩
  exact mem_inN.mpr ⟨hsub h1, h2, h3⟩

private lemma hasTTIn_succ_of_outN {V : Type*} {G : Digraph V} {U : Finset V} {v : V} {m : ℕ}
    (hv : v ∈ U) (h : HasTTIn G (outN G U v) m) : HasTTIn G U (m + 1) := by
  rcases h with ⟨f, hfU, hfAdj⟩
  have hf_mem : ∀ i : Fin m, f i ∈ U ∧ f i ≠ v ∧ G.Adj v (f i) :=
    fun i => mem_outN.mp (hfU i)
  let g : Fin (m + 1) → V := fun i =>
    if hi : i.val = 0 then v else f ⟨i.val - 1, by omega⟩
  have hg_inj : Function.Injective g := by
    intro a b hab
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
    · exact Fin.ext (by omega)
    · simp only [g, ha, hb, ↓reduceDIte] at hab
      exact absurd hab.symm (hf_mem ⟨b.val - 1, by omega⟩).2.1
    · simp only [g, ha, hb, ↓reduceDIte] at hab
      exact absurd hab (hf_mem ⟨a.val - 1, by omega⟩).2.1
    · simp only [g, ha, hb, ↓reduceDIte] at hab
      have h' := f.injective hab
      have hval : a.val - 1 = b.val - 1 := congrArg Fin.val h'
      exact Fin.ext (by omega)
  refine ⟨⟨g, hg_inj⟩, ?_, ?_⟩
  · intro i
    change g i ∈ U
    by_cases hi : i.val = 0
    · simp only [g, hi, ↓reduceDIte]; exact hv
    · simp only [g, hi, ↓reduceDIte]; exact (hf_mem ⟨i.val - 1, by omega⟩).1
  · intro i j hij
    change G.Adj (g i) (g j)
    have hlt : i.val < j.val := hij
    by_cases hi : i.val = 0
    · have hj : j.val ≠ 0 := by omega
      simp only [g, hi, hj, ↓reduceDIte]
      exact (hf_mem ⟨j.val - 1, by omega⟩).2.2
    · have hj : j.val ≠ 0 := by omega
      simp only [g, hi, hj, ↓reduceDIte]
      apply hfAdj
      show i.val - 1 < j.val - 1
      omega

private lemma hasTTIn_succ_of_inN {V : Type*} {G : Digraph V} {U : Finset V} {v : V} {m : ℕ}
    (hv : v ∈ U) (h : HasTTIn G (inN G U v) m) : HasTTIn G U (m + 1) := by
  rcases h with ⟨f, hfU, hfAdj⟩
  have hf_mem : ∀ i : Fin m, f i ∈ U ∧ f i ≠ v ∧ G.Adj (f i) v :=
    fun i => mem_inN.mp (hfU i)
  let g : Fin (m + 1) → V := fun i =>
    if hi : i.val < m then f ⟨i.val, hi⟩ else v
  have hg_inj : Function.Injective g := by
    intro a b hab
    by_cases ha : a.val < m <;> by_cases hb : b.val < m
    · simp only [g, ha, hb, ↓reduceDIte] at hab
      have h' := f.injective hab
      exact Fin.ext (Fin.mk.inj h')
    · simp only [g, ha, hb, ↓reduceDIte] at hab
      exact absurd hab (hf_mem ⟨a.val, ha⟩).2.1
    · simp only [g, ha, hb, ↓reduceDIte] at hab
      exact absurd hab.symm (hf_mem ⟨b.val, hb⟩).2.1
    · exact Fin.ext (by omega)
  refine ⟨⟨g, hg_inj⟩, ?_, ?_⟩
  · intro i
    change g i ∈ U
    by_cases hi : i.val < m
    · simp only [g, hi, ↓reduceDIte]; exact (hf_mem ⟨i.val, hi⟩).1
    · simp only [g, hi, ↓reduceDIte]; exact hv
  · intro i j hij
    change G.Adj (g i) (g j)
    have hlt : i.val < j.val := hij
    have hi : i.val < m := by omega
    by_cases hj : j.val < m
    · simp only [g, hi, hj, ↓reduceDIte]
      exact hfAdj ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
    · simp only [g, hi, hj, ↓reduceDIte]
      exact (hf_mem ⟨i.val, hi⟩).2.2

/-- Extending an independent set `S'` outside `{v} ∪ outN v ∪ inN v` by inserting `v`. -/
private lemma hasIndepIn_insert_nonneighbors {V : Type*} {G : Digraph V} {U : Finset V}
    {v : V} {r : ℕ} (hv : v ∈ U)
    (h : HasIndepIn G (by classical exact U \ insert v (outN G U v ∪ inN G U v)) r) :
    HasIndepIn G U (r + 1) := by
  classical
  rcases h with ⟨S', hS'sub, hS'card, hS'ind⟩
  have hv_not : v ∉ S' := by
    intro hmem
    have := hS'sub hmem
    simp only [Finset.mem_sdiff, Finset.mem_insert, true_or, not_true_eq_false, and_false] at this
  refine ⟨insert v S', ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hv
    · exact (Finset.mem_sdiff.mp (hS'sub hx')).1
  · rw [Finset.card_insert_of_notMem hv_not, hS'card]
  · intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hx' <;>
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact absurd rfl hxy
    · have hy_sdiff := Finset.mem_sdiff.mp (hS'sub hy')
      intro hadj
      apply hy_sdiff.2
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (mem_outN.mpr ⟨hy_sdiff.1, hxy.symm, hadj⟩))
    · have hx_sdiff := Finset.mem_sdiff.mp (hS'sub hx')
      intro hadj
      apply hx_sdiff.2
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (mem_inN.mpr ⟨hx_sdiff.1, hxy, hadj⟩))
    · exact hS'ind x hx' y hy' hxy

/-- Greedy extraction of an independent set of size `r + 1` when all in- and out-degrees
are at most `d`. -/
private lemma exists_indep_of_deg_bound {V : Type*} (G : Digraph V) (d : ℕ) :
    ∀ (r : ℕ) (U : Finset V),
      (∀ v ∈ U, (outN G U v).card ≤ d ∧ (inN G U v).card ≤ d) →
      r * (2 * d + 1) + 1 ≤ U.card →
      HasIndepIn G U (r + 1)
  | 0, U, _, hcard => hasIndepIn_one G (by simpa using hcard)
  | r + 1, U, hdeg, hcard => by
    classical
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
    let B : Finset V := insert v (outN G U v ∪ inN G U v)
    have hB : B.card ≤ 2 * d + 1 := by
      have h1 : B.card ≤ (outN G U v ∪ inN G U v).card + 1 := Finset.card_insert_le _ _
      have h2 : (outN G U v ∪ inN G U v).card ≤ (outN G U v).card + (inN G U v).card :=
        Finset.card_union_le _ _
      have hdv := hdeg v hv
      omega
    let U' : Finset V := U \ B
    have hU'sub : U' ⊆ U := Finset.sdiff_subset
    have hU'card : r * (2 * d + 1) + 1 ≤ U'.card := by
      have hsd : U.card - B.card ≤ U'.card := Finset.le_card_sdiff B U
      have hmul : (r + 1) * (2 * d + 1) = r * (2 * d + 1) + (2 * d + 1) := by ring
      omega
    have hdeg' : ∀ w ∈ U', (outN G U' w).card ≤ d ∧ (inN G U' w).card ≤ d := by
      intro w hw
      have hwU := hU'sub hw
      exact ⟨(Finset.card_le_card (outN_mono G hU'sub w)).trans (hdeg w hwU).1,
             (Finset.card_le_card (inN_mono G hU'sub w)).trans (hdeg w hwU).2⟩
    have ih := exists_indep_of_deg_bound G d r U' hdeg' hU'card
    exact hasIndepIn_insert_nonneighbors hv ih

/-- Recursive Erdős–Rado upper bound `er n j` for `k(n, j + 1)`. -/
private def er (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => (n - 1) * (2 * (er n j - 1) + 1) + 1

private lemma er_pos (n j : ℕ) : 1 ≤ er n j := by
  cases j <;> simp [er]

/-- Closed-form polynomial identity for `er n j` when `n ≥ 2`. -/
private lemma er_identity (n : ℕ) (hn : 2 ≤ n) :
    ∀ j : ℕ, (2 * n - 3) * er n j = 2 ^ j * (n - 1) ^ (j + 1) + n - 2
  | 0 => by
    simp only [er, pow_zero, zero_add, pow_one, one_mul]
    omega
  | j + 1 => by
    have ih := er_identity n hn j
    have hpos : 1 ≤ er n j := er_pos n j
    have hpow : 1 ≤ 2 ^ (j + 1) * (n - 1) ^ (j + 2) := by
      have h1 : 1 ≤ 2 ^ (j + 1) := Nat.one_le_pow _ _ (by omega)
      have h2 : 1 ≤ (n - 1) ^ (j + 2) := Nat.one_le_pow _ _ (by omega)
      exact Nat.mul_pos h1 h2
    have hpow_j : 1 ≤ 2 ^ j * (n - 1) ^ (j + 1) := by
      have h1 : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by omega)
      have h2 : 1 ≤ (n - 1) ^ (j + 1) := Nat.one_le_pow _ _ (by omega)
      exact Nat.mul_pos h1 h2
    simp only [er]
    zify [hn, hpos, hpow, hpow_j,
      (by omega : 3 ≤ 2 * n), (by omega : 1 ≤ n), (by omega : 2 ≤ 2 ^ j * (n - 1) ^ (j + 1) + n),
      (by omega : 2 ≤ 2 ^ (j + 1) * (n - 1) ^ (j + 2) + n)] at ih ⊢
    calc
      (2 * (n : ℤ) - 3) * (((n : ℤ) - 1) * (2 * ((er n j : ℤ) - 1) + 1) + 1)
          = 2 * ((n : ℤ) - 1) * ((2 * (n : ℤ) - 3) * (er n j : ℤ)) -
              (2 * (n : ℤ) - 3) * ((n : ℤ) - 2) := by ring
      _ = 2 * ((n : ℤ) - 1) * (2 ^ j * ((n : ℤ) - 1) ^ (j + 1) + (n : ℤ) - 2) -
              (2 * (n : ℤ) - 3) * ((n : ℤ) - 2) := by rw [ih]
      _ = 2 ^ (j + 1) * ((n : ℤ) - 1) ^ (j + 2) + (n : ℤ) - 2 := by ring

/-- Erdős–Rado forcing theorem on any vertex subset `U`. -/
private lemma er_forcing {V : Type*} (G : Digraph V) (n : ℕ) (hn : 1 ≤ n) :
    ∀ (j : ℕ) (U : Finset V), er n j ≤ U.card →
      HasIndepIn G U n ∨ HasTTIn G U (j + 1)
  | 0, U, hcard => Or.inr (hasTTIn_one G (by simpa [er] using hcard))
  | j + 1, U, hcard => by
    by_cases hout : ∃ v ∈ U, er n j ≤ (outN G U v).card
    · rcases hout with ⟨v, hv, hvc⟩
      rcases er_forcing G n hn j (outN G U v) hvc with hind | htt
      · exact Or.inl (hasIndepIn_mono (outN_subset G U v) hind)
      · exact Or.inr (hasTTIn_succ_of_outN hv htt)
    · by_cases hin : ∃ v ∈ U, er n j ≤ (inN G U v).card
      · rcases hin with ⟨v, hv, hvc⟩
        rcases er_forcing G n hn j (inN G U v) hvc with hind | htt
        · exact Or.inl (hasIndepIn_mono (inN_subset G U v) hind)
        · exact Or.inr (hasTTIn_succ_of_inN hv htt)
      · push Not at hout hin
        have hdeg : ∀ v ∈ U, (outN G U v).card ≤ er n j - 1 ∧ (inN G U v).card ≤ er n j - 1 := by
          intro v hv
          have h1 := hout v hv
          have h2 := hin v hv
          omega
        have hres := exists_indep_of_deg_bound G (er n j - 1) (n - 1) U hdeg (by simpa [er] using hcard)
        have hn' : n - 1 + 1 = n := by omega
        rw [hn'] at hres
        exact Or.inl hres

/-- Larson–Mitchell forcing theorem for transitive triangles: `k(n, 3) ≤ n^2`. -/
private lemma lm_forcing {V : Type*} (G : Digraph V) :
    ∀ (r : ℕ) (U : Finset V), (r + 1) ^ 2 ≤ U.card →
      HasIndepIn G U (r + 1) ∨ HasTTIn G U 3
  | 0, U, hcard => Or.inl (hasIndepIn_one G (by simpa using hcard))
  | r + 1, U, hcard => by
    classical
    have hpos : 0 < U.card := by
      have h1 : 1 ≤ (r + 1 + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    by_cases hout_edge : ∃ x ∈ outN G U v, ∃ y ∈ outN G U v, x ≠ y ∧ G.Adj x y
    · rcases hout_edge with ⟨x, hx, y, hy, hxy, hadj⟩
      exact Or.inr (hasTTIn_succ_of_outN hv (hasTTIn_two_of_adj hx hy hxy hadj))
    · by_cases hin_edge : ∃ x ∈ inN G U v, ∃ y ∈ inN G U v, x ≠ y ∧ G.Adj x y
      · rcases hin_edge with ⟨x, hx, y, hy, hxy, hadj⟩
        exact Or.inr (hasTTIn_succ_of_inN hv (hasTTIn_two_of_adj hx hy hxy hadj))
      · push Not at hout_edge hin_edge
        by_cases hout_big : r + 2 ≤ (outN G U v).card
        · obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hout_big
          refine Or.inl ⟨S, hSsub.trans (outN_subset G U v), hScard, ?_⟩
          intro x hx y hy hxy
          exact hout_edge x (hSsub hx) y (hSsub hy) hxy
        · by_cases hin_big : r + 2 ≤ (inN G U v).card
          · obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hin_big
            refine Or.inl ⟨S, hSsub.trans (inN_subset G U v), hScard, ?_⟩
            intro x hx y hy hxy
            exact hin_edge x (hSsub hx) y (hSsub hy) hxy
          · let B : Finset V := insert v (outN G U v ∪ inN G U v)
            have hB : B.card ≤ 2 * r + 3 := by
              have h1 : B.card ≤ (outN G U v ∪ inN G U v).card + 1 := Finset.card_insert_le _ _
              have h2 : (outN G U v ∪ inN G U v).card ≤ (outN G U v).card + (inN G U v).card :=
                Finset.card_union_le _ _
              omega
            let U' : Finset V := U \ B
            have hU'card : (r + 1) ^ 2 ≤ U'.card := by
              have hsd : U.card - B.card ≤ U'.card := Finset.le_card_sdiff B U
              have hsq : (r + 1 + 1) ^ 2 = (r + 1) ^ 2 + (2 * r + 3) := by ring
              omega
            rcases lm_forcing G r U' hU'card with hind | htt
            · exact Or.inl (hasIndepIn_insert_nonneighbors hv hind)
            · exact Or.inr (hasTTIn_mono Finset.sdiff_subset htt)

private lemma forces_of_fin {n m K : ℕ}
    (h : ∀ G : Digraph (Fin K), HasIndepIn G Finset.univ n ∨ HasTTIn G Finset.univ m) :
    Forces n m K := by
  intro G
  rcases h G with ⟨S, _, hcard, hind⟩ | ⟨f, _, hfAdj⟩
  · exact Or.inl ⟨S, hcard, hind⟩
  · exact Or.inr ⟨f, hfAdj⟩

private lemma forces_er (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    Forces n m (er n (m - 1)) := by
  apply forces_of_fin
  intro G
  have h := er_forcing G n hn (m - 1) Finset.univ (by simp)
  have hm' : m - 1 + 1 = m := by omega
  rw [hm'] at h
  exact h

private lemma forces_lm (n : ℕ) (hn : 1 ≤ n) :
    Forces n 3 (n ^ 2) := by
  apply forces_of_fin
  intro G
  have h := lm_forcing G (n - 1) Finset.univ (by simp [show n - 1 + 1 = n by omega])
  have hn' : n - 1 + 1 = n := by omega
  rw [hn'] at h
  exact h

end Erdos112Proof

theorem OMA.solution : type_of% @OMA.S_erdos_112.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n m hn hm
    have hne : {K : ℕ | OMA.S_erdos_112.Forces n m K}.Nonempty :=
      ⟨Erdos112Proof.er n (m - 1), Erdos112Proof.forces_er n m hn hm⟩
    exact Nat.sInf_mem hne
  · intro n m hn hm
    have hle : OMA.S_erdos_112.k n m ≤ Erdos112Proof.er n (m - 1) :=
      Nat.sInf_le (Erdos112Proof.forces_er n m (by omega) hm)
    have hmul : (2 * n - 3) * OMA.S_erdos_112.k n m ≤ (2 * n - 3) * Erdos112Proof.er n (m - 1) :=
      Nat.mul_le_mul_left (2 * n - 3) hle
    have hid := Erdos112Proof.er_identity n hn (m - 1)
    have hm' : m - 1 + 1 = m := by omega
    rw [hm'] at hid
    omega
  · intro n hn
    exact Nat.sInf_le (Erdos112Proof.forces_lm n hn)
