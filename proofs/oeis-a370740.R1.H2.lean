import OMAReductions.R_oeis_a370740_R1
import Mathlib

namespace A370740H2Proof

open OMA.S_oeis_a370740

lemma terms_succ (k : ℕ) : terms (k + 1) = terms k ++ [next (terms k)] := rfl

lemma terms_length (k : ℕ) : (terms k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [terms_succ, List.length_append, ih]; rfl

lemma terms_prefix (k m : ℕ) : terms k <+: terms (k + m) := by
  induction m with
  | zero => exact List.prefix_refl _
  | succ m ih =>
    rw [← Nat.add_assoc, terms_succ]
    exact ih.trans (List.prefix_append _ _)

lemma terms_prefix_of_le {k l : ℕ} (h : k ≤ l) : terms k <+: terms l := by
  have := terms_prefix k (l - k)
  rwa [Nat.add_sub_cancel' h] at this

lemma one_mem_terms (k : ℕ) : 1 ∈ terms k := by
  have h0 : (1 : ℕ) ∈ terms 0 := by simp [terms]
  exact (terms_prefix_of_le (Nat.zero_le k)).subset h0

lemma a_one : a 1 = 1 := rfl

lemma a_succ_succ (k : ℕ) : a (k + 2) = next (terms k) := by
  unfold a
  rw [show k + 2 - 1 = k + 1 by omega, show k + 2 = (k + 1) + 1 by omega, terms_succ, terms_succ]
  rw [List.getD_append _ _ _ _ (by rw [List.length_append, terms_length]; simp)]
  rw [List.getD_append_right _ _ _ _ (by rw [terms_length])]
  simp [terms_length]

lemma a_mem_terms (i k : ℕ) (hi : 1 ≤ i) (hik : i - 1 ≤ k) : a i ∈ terms k := by
  have hlen : i - 1 < (terms i).length := by rw [terms_length]; omega
  have hlen' : i - 1 < (terms (i - 1)).length := by rw [terms_length]; omega
  have hp : terms (i - 1) <+: terms i := terms_prefix_of_le (by omega)
  unfold a
  rw [List.getD_eq_getElem _ _ hlen, ← hp.getElem hlen']
  exact (terms_prefix_of_le hik).subset (List.getElem_mem _)

/-- The key fact: a primorial produced by `next` is the least primorial missing from the list. -/
lemma next_primorial (L : List ℕ) (h1 : 1 ∈ L) (hP : IsPrimorial (next L)) :
    next L ∉ L ∧ ∀ q, IsPrimorial q → q ∉ L → next L ≤ q := by
  set Q := sInf {q : ℕ | IsPrimorial q ∧ q ∉ L} with hQ
  set S := {k : ℕ | 0 < k ∧ k ∉ L ∧ rad (k * L.getLastD 1) = Q} with hS
  obtain ⟨m, hm⟩ := hP
  have hPpos : 0 < next L := by rw [hm]; exact primorial_pos m
  have hSne : S.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have : next L = 0 := by
      show sInf S = 0
      rw [hne]; exact Nat.sInf_empty
    omega
  have hmem : next L ∈ S := Nat.sInf_mem hSne
  obtain ⟨_, hnotin, hrad⟩ := hmem
  have hradpos : ∀ x, 0 < rad x := fun x =>
    Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have hTne : {q : ℕ | IsPrimorial q ∧ q ∉ L}.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hQ0 : Q = 0 := by rw [hQ, hne]; exact Nat.sInf_empty
    have := hradpos (next L * L.getLastD 1)
    omega
  obtain ⟨_, hQnotin⟩ : Q ∈ {q : ℕ | IsPrimorial q ∧ q ∉ L} := Nat.sInf_mem hTne
  have hQle : ∀ q, IsPrimorial q → q ∉ L → Q ≤ q := fun q hq hqL => Nat.sInf_le ⟨hq, hqL⟩
  -- the last element is nonzero
  have hlast : L.getLastD 1 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hrad
    have : rad 0 = 1 := by simp [rad]
    rw [this] at hrad
    exact hQnotin (hrad ▸ h1)
  -- next L divides Q
  have hdvd : next L ∣ Q := by
    rw [← hrad, hm]
    unfold rad primorial
    apply Finset.prod_dvd_prod_of_subset
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [Nat.mem_primeFactors]
    refine ⟨hp.2, ?_, ?_⟩
    · apply Dvd.dvd.mul_right
      exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr hp)
    · exact mul_ne_zero (primorial_pos m).ne' hlast
  have hQpos : 0 < Q := by rw [← hrad]; exact hradpos _
  have hle1 : next L ≤ Q := Nat.le_of_dvd hQpos hdvd
  have hle2 : Q ≤ next L := hQle _ ⟨m, hm⟩ hnotin
  refine ⟨hnotin, fun q hq hqL => ?_⟩
  exact le_trans hle1 (hQle q hq hqL)

lemma h2_holds : OMA.R_oeis_a370740_R1.H2 := by
  intro i j hi hij hPi hPj
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
  rw [a_succ_succ] at hPj ⊢
  have hjk := next_primorial (terms k) (one_mem_terms k) hPj
  have hai : a i ∈ terms k := a_mem_terms i k hi (by omega)
  have hne : a i ≠ next (terms k) := fun h => hjk.1 (h ▸ hai)
  rcases Nat.lt_or_ge i 2 with h2 | h2
  · have : i = 1 := by omega
    subst this
    obtain ⟨m, hm⟩ := hPj
    have := primorial_pos m
    rw [a_one] at hne ⊢
    omega
  · obtain ⟨l, rfl⟩ : ∃ l, i = l + 2 := ⟨i - 2, by omega⟩
    rw [a_succ_succ] at hPi hne ⊢
    have hil := next_primorial (terms l) (one_mem_terms l) hPi
    have hsub : terms l <+: terms k := terms_prefix_of_le (by omega)
    have hle : next (terms l) ≤ next (terms k) :=
      hil.2 _ hPj (fun h => hjk.1 (hsub.subset h))
    omega

end A370740H2Proof

theorem OMA.solution : OMA.R_oeis_a370740_R1.H2 := by
  exact A370740H2Proof.h2_holds
