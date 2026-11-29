import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4

/-! After the initial two, a path with distinct vertices can meet each repeated odd prime
at most once. The gaps between these primes consist of descending chains of simple primes. -/

-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4_H2_R1

/-- Bound the number of odd square divisors with prime base under the branching bound. -/
def H1 : Prop :=
  ∀ b : ℕ, ∃ k : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ r ∈ n.primeFactors,
      ((n.primeFactors.erase 2).filter fun p => p ∣ 1 + r ^ n.factorization r).card ≤ b) →
    ((n.primeFactors.erase 2).filter fun p => 2 ≤ n.factorization p).card ≤ k

/-- Bound the length of descending chains of odd primes occurring to the first power,
where each successive prime divides one plus its predecessor. -/
def H2 : Prop :=
  ∀ b : ℕ, ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 ≤ n.factorization p) →
    (∀ r ∈ n.primeFactors,
      ((n.primeFactors.erase 2).filter fun p => p ∣ 1 + r ^ n.factorization r).card ≤ b) →
    ∀ (m : ℕ) (v : ℕ → ℕ),
      (∀ t ≤ m, v t ∈ n.primeFactors.erase 2 ∧ n.factorization (v t) = 1) →
      (∀ t < m, v (t+1) < v t ∧ v (t+1) ∣ 1 + v t) → m ≤ L

lemma block_lt {i j s t : ℕ} (hij : i < j) (ht : t < s) :
    i*s + t < j*s := by
  calc
    i*s + t < i*s + s := Nat.add_lt_add_left ht _
    _ = (i+1)*s := (Nat.succ_mul i s).symm
    _ ≤ j*s := Nat.mul_le_mul_right s hij

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4.H2 := by
  classical
  intro hcount hchain b
  obtain ⟨k, hk⟩ := hcount b
  obtain ⟨L, hL⟩ := hchain b
  let s := L+2
  let d := (k+1)*s
  refine ⟨d, ?_⟩
  intro n hn hrep hb w hw0 hmem hedge hhalf
  by_contra hbad
  have hdistinct {i j : ℕ} (hij : i < j) (hj : j ≤ d+1) : w i ≠ w j :=
    fun he => hbad ⟨i, j, hij, hj, Or.inl he⟩
  let P := (n.primeFactors.erase 2).filter fun p => 2 ≤ n.factorization p
  let pos := fun i t : ℕ => 1 + (i*s + t)
  have hpos {i t : ℕ} (hi : i ≤ k) (ht : t < s) : pos i t ≤ d := by
    have h := block_lt (Nat.lt_succ_of_le hi) ht
    change i*s + t < d at h
    change 1 + (i*s + t) ≤ d
    omega
  have hodd {i t : ℕ} (hi : i ≤ k) (ht : t < s) : w (pos i t) ∈ n.primeFactors.erase 2 := by
    have hm := hpos hi ht
    have hz : 0 < pos i t := by dsimp [pos]; omega
    exact Finset.mem_erase.mpr ⟨by simpa [hw0, ne_comm] using hdistinct hz (by omega),
      hmem _ (by omega)⟩
  -- Each disjoint block after the initial 2 contains a prime whose square divides n.
  have hit (i : ℕ) (hi : i ≤ k) : ∃ t < s, w (pos i t) ∈ P := by
    by_contra! hmiss
    have hsimple (t : ℕ) (ht : t ≤ L+1) :
        w (pos i t) ∈ n.primeFactors.erase 2 ∧ n.factorization (w (pos i t)) = 1 := by
      have hts : t < s := by dsimp [s]; omega
      have hm := hodd hi hts
      have hne := Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase hm)
      have hp := hne.1.factorization_pos_of_dvd hne.2.2 hne.2.1
      have hsmall : ¬ 2 ≤ n.factorization (w (pos i t)) :=
        fun h => hmiss t hts (Finset.mem_filter.mpr ⟨hm, h⟩)
      exact ⟨hm, by omega⟩
    have h := hL n hn hrep hb (L+1) (fun t => w (pos i t)) hsimple (by
      intro t ht
      obtain ⟨hm, he⟩ := hsimple t (by omega)
      have hp := (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hm)).two_le
      have hts : t < s := by dsimp [s]; omega
      have hindex := hpos hi hts
      have hstep := hhalf (pos i t) (by omega) (Finset.mem_erase.mp hm).1 he
      have hdvd := hedge (pos i t) (by omega)
      have hsucc : pos i (t+1) = pos i t + 1 := by dsimp [pos]; omega
      rw [hsucc]
      exact ⟨by omega, by simpa [he] using hdvd⟩)
    omega
  choose t ht hprime using hit
  let offset := fun i => if hi : i ≤ k then t i hi else 0
  have hoff (i : ℕ) (hi : i ≤ k) : offset i < s := by simpa [offset, hi] using ht i hi
  have hmap : Set.MapsTo (fun i => w (pos i (offset i))) (Finset.range (k+1)) P := by
    intro i hi
    have hik := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    simpa [offset, hik] using hprime i hik
  have hcard : P.card < (Finset.range (k+1)).card := by
    rw [Finset.card_range]
    exact Nat.lt_succ_of_le (hk n hn hb)
  obtain ⟨i, hi, j, hj, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmap
  have sep {a c : ℕ} (hac : a < c) (ha : a ≤ k) :
      pos a (offset a) < pos c (offset c) := by
    have h := block_lt hac (hoff a ha)
    dsimp [pos]
    omega
  rw [Finset.mem_range] at hi hj
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact hdistinct (sep hij (by omega)) (Nat.le_succ_of_le (hpos (by omega) (hoff j (by omega)))) heq
  · exact hdistinct (sep hji (by omega)) (Nat.le_succ_of_le (hpos (by omega) (hoff i (by omega)))) heq.symm

end OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R4_H2_R1
