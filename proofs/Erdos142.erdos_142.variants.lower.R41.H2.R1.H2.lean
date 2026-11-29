import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H2_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R41.H2.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R41.H2.R1
-- Credit: @futurum-dev

/-! Cut [1, N] into q = N / M + 1 blocks of length M; the part of a progression-free set in each block
translates into [1, M], so r k N <= q * r k M, and M q <= N + M. For k <= 1 one has r k n = n.

Source: the lemmas in namespace A below (interval covering submultiplicativity of r) are taken from the
merged proof file proofs/Erdos142.erdos_142.variants.lower.R3.H2.R2.H1.R3.H1.lean of this repository,
by that file's author. -/

namespace A

open Erdos142 Finset

lemma af {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, tt⟩
    let f (i : ℕ) := a + i * d
    let T := (range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x; simp [T, f]
    have zc : T.card = k := by simp [T, card_image_of_injective _ hf]
    have zs : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      exact tt i (mem_range.1 hi)
    exact hk'.not_ge (hA _ zs ⟨a, d, by simp [zc], hT⟩)
  · intro hno T zs hT
    obtain ⟨a, d, zc, tt⟩ := hT
    have zm (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [tt]; exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [tt, he]; rintro _ ⟨i, -, rfl⟩; simp
        · apply Set.singleton_subset_iff.2; simpa using zm 0 (by omega)
      rw [hs] at zc
      exact hk'.ne (by simpa using zc)
    exact (hno ⟨a, d, hd, fun i hi => zs (zm i hi)⟩).elim

lemma em {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      r k N = S.card := by
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
  have hz : 0 ∈ C := by
    refine ⟨∅, empty_subset _, (af hk).2 ?_, rfl⟩
    rintro ⟨a, d, -, h⟩
    simpa using h 0 (by omega)
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using card_le_card hS
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨S, hS, hf, he.symm⟩

lemma cr {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using card_le_card hU

lemma rm {k : ℕ} (hk : 1 < k) : Monotone (r k) := by
  intro M N hMN
  obtain ⟨S, hS, hf, zc⟩ := em hk M
  rw [zc]
  exact cr (hS.trans (Icc_subset_Icc_right hMN)) hf

lemma ra {k : ℕ} (hk : 1 < k) (M N : ℕ) :
    r k (M + N) ≤ r k M + r k N := by
  classical
  obtain ⟨S, hS, hf, zc⟩ := em hk (M + N)
  let L := S.filter (· ≤ M)
  let R := S.filter (fun x => ¬ x ≤ M)
  let U := (Icc 1 N).filter (fun x => M + x ∈ S)
  have hL : L.card ≤ r k M := by
    apply cr
    · intro x hx
      obtain ⟨hxS, hxM⟩ := mem_filter.1 hx
      exact mem_Icc.2 ⟨(mem_Icc.1 (hS hxS)).1, hxM⟩
    · exact fun T hT hAP => hf T (hT.trans (filter_subset _ _)) hAP
  have hU : U.card ≤ r k N := by
    apply cr (filter_subset _ _)
    rw [af hk] at hf ⊢
    rintro ⟨a, d, hd, h⟩
    refine hf ⟨M + a, d, hd, fun i hi => ?_⟩
    have hm := (mem_filter.1 (h i hi)).2
    simpa [Nat.add_assoc] using hm
  have hRU : R.card ≤ U.card := by
    have hinj : Set.InjOn (fun x : ℕ => x - M) (R : Set ℕ) := by
      intro x hx y hy hxy
      dsimp at hxy
      have hxM : ¬ x ≤ M := (mem_filter.1 hx).2
      have hyM : ¬ y ≤ M := (mem_filter.1 hy).2
      omega
    rw [← card_image_of_injOn hinj]
    apply card_le_card
    intro z hz
    obtain ⟨x, hxR, rfl⟩ := mem_image.1 hz
    obtain ⟨hxS, hxM⟩ := mem_filter.1 hxR
    have hxI := mem_Icc.1 (hS hxS)
    refine mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
    have hadd : M + (x - M) = x := by omega
    rwa [hadd]
  have zp : S.card = L.card + R.card :=
    (card_filter_add_card_filter_not (· ≤ M)).symm
  omega

theorem rl {k q M N : ℕ} (hk : 2 ≤ k) (hN : N ≤ q * M) :
    r k N ≤ q * r k M := by
  have hk1 : 1 < k := by omega
  have zq : ∀ m : ℕ, r k (m * M) ≤ m * r k M := by
    intro m
    induction m with
    | zero =>
      simp
      obtain ⟨S, hS, -, zc⟩ := em hk1 0
      have hemp : S = ∅ := by
        ext x
        simp only [notMem_empty, iff_false]
        intro hx
        have := mem_Icc.1 (hS hx)
        omega
      rw [zc, hemp]
      rfl
    | succ m ih =>
      calc
        r k ((m + 1) * M) = r k (m * M + M) := by ring
        _ ≤ r k (m * M) + r k M := ra hk1 (m * M) M
        _ ≤ m * r k M + r k M := Nat.add_le_add_right ih _
        _ = (m + 1) * r k M := by ring
  exact (rm hk1 hN).trans (zq q)

end A

theorem dens_block_aux (k M N : ℕ) (hM : 0 < M) :
    M * Erdos142.r k N ≤ (N + M) * Erdos142.r k M := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  · have h1 : ∀ n, Erdos142.r k n = n := by
      intro n
      interval_cases k
      · exact Set.IsAPOfLengthFree.maxCard_zero n
      · exact Set.IsAPOfLengthFree.maxCard_one n
    rw [h1 N, h1 M]
    nlinarith [Nat.zero_le (M * M)]
  · have h := A.rl (k := k) (q := N / M + 1) (M := M) (N := N) hk (by
      rw [Nat.add_mul, one_mul]
      exact (Nat.lt_div_mul_add hM).le)
    calc M * Erdos142.r k N ≤ M * ((N / M + 1) * Erdos142.r k M) := Nat.mul_le_mul_left _ h
      _ = (M * (N / M) + M) * Erdos142.r k M := by ring
      _ ≤ (N + M) * Erdos142.r k M :=
          Nat.mul_le_mul_right _ (by have := Nat.mul_div_le N M; omega)

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R1.H2 := by
  intro k M N _ hM hMN
  have h := le_trans (dens_block_aux k M N hM)
    (Nat.mul_le_mul_right _ (by omega : N + M ≤ 2 * N))
  have hR : (M : ℝ) * (Erdos142.r k N : ℝ) ≤ 2 * N * (Erdos142.r k M : ℝ) := by exact_mod_cast h
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hNR : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [div_le_iff₀ hNR]
  have e : 2 * ((Erdos142.r k M : ℝ) / M) * N = (2 * N * (Erdos142.r k M : ℝ)) / M := by ring
  rw [e, le_div_iff₀ hMR]
  linarith
