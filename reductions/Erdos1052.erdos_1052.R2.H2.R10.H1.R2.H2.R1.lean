import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R2

/-! Eightfold jumps and sieved Cunningham chains for the residual balance. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R2_H2_R1

/-- Bound Cunningham runs whose starting prime is one modulo 3, 5 and 19. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ (a : ℕ) (P : Finset ℕ), 5 ≤ a →
    (∀ q ∈ P, q.Prime ∧ q ∉ ({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ)) →
    (2^a+1)*2^21*(∏ q ∈ P, (q+1)) = 2^(a+1)*1565001*(∏ q ∈ P, q) →
    ∀ d k : ℕ, 285 ∣ d → (∀ j ≤ k, 2^j*d+1 ∈ P) → k ≤ B

/-- Count only jumps of multiplier at least eight between primes one modulo three. -/
def H2 : Prop :=
  ∃ E : ℕ, ∀ (a : ℕ) (P : Finset ℕ), 5 ≤ a →
    (∀ q ∈ P, q.Prime ∧ q ∉ ({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ)) →
    (2^a+1)*2^21*(∏ q ∈ P, (q+1)) = 2^(a+1)*1565001*(∏ q ∈ P, q) →
    ∀ (n : ℕ) (f : ℕ → ℕ), (∀ i ≤ n, f i ∈ P) →
      (∀ i < n, f i ∣ f (i+1)+1) →
      ((Finset.range n).filter fun i =>
        f i % 3 = 1 ∧ f (i+1) % 3 = 1 ∧ 8*f i ≤ f (i+1)+1).card ≤ E

lemma three_budget {a : ℕ} {P : Finset ℕ}
    (hp : ∀ q ∈ P, q.Prime ∧ q ≠ 3)
    (bal : (2^a+1)*2^21*(∏ q ∈ P, (q+1)) = 2^(a+1)*1565001*(∏ q ∈ P, q)) :
    (P.filter fun q => q % 3 = 2).card ≤ 4 := by
  let T := P.filter fun q => q % 3 = 2
  have div : 3^T.card ∣ ∏ q ∈ T, (q+1) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro q hq
    have := (Finset.mem_filter.mp hq).2
    omega
  have allDiv := div.trans (Finset.prod_dvd_prod_of_subset T P (fun q => q+1) (Finset.filter_subset _ _))
  have onRight := allDiv.mul_left ((2^a+1)*2^21)
  rw [bal, mul_comm (2^(a+1)) 1565001, mul_assoc] at onRight
  have cop : Nat.Coprime 3 (2^(a+1) * ∏ q ∈ P, q) := by
    apply Nat.Coprime.mul_right ((by decide : Nat.Coprime 3 2).pow_right _)
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    exact (Nat.coprime_primes Nat.prime_three (hp q hq).1).mpr (hp q hq).2.symm
  have budget := (cop.pow_left T.card).dvd_of_dvd_mul_right onRight
  change T.card ≤ 4
  by_contra! h
  exact (by decide : ¬ (3:ℕ)^5 ∣ 1565001) ((pow_dvd_pow 3 h).trans budget)

lemma run_sieve {P : Finset ℕ} {d k : ℕ} (hk : 17 ≤ k)
    (chain : ∀ j ≤ k, 2^j*d+1 ∈ P) (hp : ∀ q ∈ P, q.Prime)
    (absent : ∀ p ∈ ({3,5,19} : Finset ℕ), p ∉ P) : 285 ∣ d := by
  have lock (p : ℕ) (pp : p.Prime) (ban : p ∉ P)
      (cover : ∀ r : Fin p, r.val ≠ 0 → ∃ j : Fin 18, (2^j.val*r.val+1) % p = 0) : p ∣ d := by
    by_contra h
    obtain ⟨j,hj⟩ := cover ⟨d%p, Nat.mod_lt _ pp.pos⟩ (fun he => h (Nat.dvd_of_mod_eq_zero he))
    have cong := ((Nat.mod_modEq d p).mul_left (2^j.val)).add_right 1
    have divides : p ∣ 2^j.val*d+1 := Nat.dvd_of_mod_eq_zero (Eq.trans (Eq.symm cong) hj)
    have mem := chain j.val (by have := j.isLt; omega)
    exact ban (((Nat.prime_dvd_prime_iff_eq pp (hp _ mem)).mp divides) ▸ mem)
  have h3 := lock 3 (by decide) (absent _ (by decide)) (by decide)
  have h5 := lock 5 (by decide) (absent _ (by decide)) (by decide)
  have h19 := lock 19 (by decide) (absent _ (by decide)) (by decide)
  omega

/-- Track the length of the last unbroken run while counting the breaks. -/
lemma length_from_breaks (D : Finset ℕ) (n B : ℕ)
    (run : ∀ s k, s+k ≤ n → (∀ j < k, s+j ∉ D) → k ≤ B) :
    n ≤ (B+1)*D.card+B := by
  have initial (m : ℕ) (hm : m ≤ n) : ∃ s t : ℕ, s+t=m ∧
      (∀ j < t, s+j ∉ D) ∧ m ≤ (B+1)*((Finset.range m).filter (· ∈ D)).card+t := by
    induction m with
    | zero => exact ⟨0,0,rfl,by simp,by simp⟩
    | succ m ih =>
      obtain ⟨s,t,hs,inside,hlen⟩ := ih (by omega)
      have fresh : m ∉ (Finset.range m).filter (· ∈ D) := by simp
      by_cases hd : m ∈ D
      · have ht := run s t (by omega) inside
        refine ⟨m+1,0, by omega, by simp, ?_⟩
        simp only [Finset.range_add_one, Finset.filter_insert, if_pos hd,
          Finset.card_insert_of_notMem fresh, mul_add, mul_one, Nat.add_zero]
        omega
      · refine ⟨s,t+1, by omega, ?_, ?_⟩
        · intro j hj
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
          · exact inside _ h
          · simpa only [hs] using hd
        · simp only [Finset.range_add_one, Finset.filter_insert, if_neg hd]
          omega
  obtain ⟨s,t,hs,inside,hlen⟩ := initial n le_rfl
  have ht := run s t hs.le inside
  have hc : ((Finset.range n).filter (· ∈ D)).card ≤ D.card :=
    Finset.card_le_card fun i hi => (Finset.mem_filter.mp hi).2
  exact hlen.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hc) ht)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R2.H2 := by
  rintro ⟨B, blocks⟩ ⟨E, jumps⟩
  let C := max B 17
  refine ⟨(C+1)*(E+8)+C, ?_⟩
  intro a P ha hp bal n f path edges
  have prime (q) (h : q ∈ P) := (hp q h).1
  have ne2 (q) (h : q ∈ P) : q ≠ 2 := by
    rintro rfl
    exact (hp 2 h).2 (by decide)
  have absent (p : ℕ) (h : p ∈ ({3,5,19} : Finset ℕ)) : p ∉ P := by
    intro hm
    apply (hp p hm).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
    tauto
  have h3 := three_budget (fun q h => ⟨prime q h, fun eq => absent 3 (by decide) (eq ▸ h)⟩) bal
  have oddAt (i) (hi : i ≤ n) : Odd (f i) :=
    (prime _ (path i hi)).odd_of_ne_two (ne2 _ (path i hi))
  have mult (i) (hi : i < n) : ∃ k : ℕ, 0 < k ∧ Even k ∧ f (i+1)+1 = f i*k := by
    obtain ⟨k,hk⟩ := edges i hi
    have ev : Even (f i*k) := by
      rw [← hk]
      obtain ⟨t,ht⟩ := oddAt (i+1) (by omega)
      exact ⟨t+1, by omega⟩
    exact ⟨k, Nat.pos_of_ne_zero (by rintro rfl; simp at hk),
      (Nat.even_mul.mp ev).resolve_left (Nat.not_even_iff_odd.mpr (oddAt i (by omega))), hk⟩
  have mono : StrictMonoOn f (Set.Iic n) := by
    apply strictMonoOn_Iic_of_lt_succ
    intro i hi
    obtain ⟨k,hk,⟨t,ht⟩,he⟩ := mult i hi
    have hge := Nat.mul_le_mul_left (f i) (show 2 ≤ k by omega)
    have := (prime _ (path i (by omega))).two_le
    change f i < f (i+1)
    omega
  let A := fun t : ℕ => (Finset.range n).filter fun i => f (i+t) % 3 = 2
  have small (t : ℕ) (ht : t ≤ 1) : (A t).card ≤ 4 := by
    apply le_trans _ h3
    apply Finset.card_le_card_of_injOn (fun i => f (i+t))
    · intro i hi
      obtain ⟨hm,hr⟩ := Finset.mem_filter.mp hi
      have hi' := Finset.mem_range.mp hm
      exact Finset.mem_filter.mpr ⟨path _ (by omega),hr⟩
    · intro i hi j hj eq
      have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      have := mono.injOn (x₁ := i+t) (x₂ := j+t)
        (show i+t ≤ n by omega) (show j+t ≤ n by omega) eq
      omega
  let J := (Finset.range n).filter fun i =>
    f i % 3 = 1 ∧ f (i+1) % 3 = 1 ∧ 8*f i ≤ f (i+1)+1
  let D := J ∪ A 0 ∪ A 1
  have hcard : D.card ≤ E+8 := by
    have hJ : J.card ≤ E := jumps a P ha hp bal n f path edges
    have h0 := small 0 (by decide)
    have h1 := small 1 (by decide)
    have h01 := Finset.card_union_le J (A 0)
    have hD := Finset.card_union_le (J ∪ A 0) (A 1)
    dsimp only [D]
    omega
  have res (i : ℕ) (hi : i ≤ n) (h : f i % 3 ≠ 2) : f i % 3 = 1 := by
    have nd : ¬ 3 ∣ f i := by
      intro hd
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (prime _ (path i hi))).mp hd
      exact absent 3 (by decide) (eq ▸ path i hi)
    omega
  have regular (i) (hi : i < n) (hd : i ∉ D) : f (i+1)+1 = 2*f i := by
    have mem := Finset.mem_range.mpr hi
    have a0 : i ∉ A 0 := fun h => hd (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have a1 : i ∉ A 1 := fun h => hd (Finset.mem_union_right _ h)
    have r := res i (by omega) (fun h => a0 (Finset.mem_filter.mpr ⟨mem,by simpa using h⟩))
    have s := res (i+1) (by omega) (fun h => a1 (Finset.mem_filter.mpr ⟨mem,h⟩))
    have low : ¬ 8*f i ≤ f (i+1)+1 := fun h =>
      hd (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem,r,s,h⟩)))
    obtain ⟨k,hk,⟨t,ht⟩,he⟩ := mult i hi
    have less : k < 8 := by
      by_contra! h
      exact low (by simpa only [he, mul_comm] using Nat.mul_le_mul_left (f i) h)
    have casesK : k=2 ∨ k=4 ∨ k=6 := by omega
    rcases casesK with rfl | rfl | rfl <;> omega
  apply le_trans (length_from_breaks D n C ?_)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ hcard) _)
  intro s k bound inside
  by_cases long : 17 ≤ k
  · let d := f s - 1
    have form (j : ℕ) (hj : j ≤ k) : f (s+j) = 2^j*d+1 := by
      induction j with
      | zero =>
        have := (prime _ (path s (by omega))).two_le
        simp only [Nat.add_zero, pow_zero, one_mul, d]
        omega
      | succ j ih =>
        have prev := ih (by omega)
        have next := regular (s+j) (by omega) (inside j (by omega))
        rw [prev] at next
        rw [pow_succ, Nat.mul_right_comm]
        change f (s+j+1) = _
        omega
    have chain (j) (hj : j ≤ k) : 2^j*d+1 ∈ P := form j hj ▸ path (s+j) (by omega)
    exact (blocks a P ha hp bal d k (run_sieve long chain prime absent) chain).trans (le_max_left _ _)
  · exact (show k ≤ 17 by omega).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R2_H2_R1
