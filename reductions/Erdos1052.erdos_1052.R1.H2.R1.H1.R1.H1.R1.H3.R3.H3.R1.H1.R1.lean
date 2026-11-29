import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R3_H3_R1

/-! Separate primes with a single predecessor from genuine branching. Each prime at least five
can divide only one component of the unitary balance. In particular the primes supplied by the
two exponential factors consume no edge in the forest of simple primes. Counting the remaining
edges bounds the number of branching vertices by the excess of smooth leaves over seed primes.
The unique-supply observation is due to @tylerdegroff (desk notes 268282 and 279456). -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R3_H3_R1_H1_R1

private lemma forest_budget (P K : Finset ℕ) (parents : ℕ → Finset ℕ)
    (hK : K ⊆ P) (disj : (P : Set ℕ).PairwiseDisjoint parents)
    (fits : ∀ q ∈ P, parents q ⊆ P \ K) :
    (P.filter (fun q => 2 ≤ (parents q).card)).card + K.card ≤
      (P.filter (fun q => (parents q).card = 0)).card := by
  classical
  have unionSub : P.biUnion parents ⊆ P \ K := by
    intro p hp
    obtain ⟨q,hq,inside⟩ := Finset.mem_biUnion.mp hp
    exact fits q hq inside
  have edges := Finset.card_le_card unionSub
  rw [Finset.card_biUnion disj, Finset.card_sdiff_of_subset hK] at edges
  have hk := Finset.card_le_card hK
  have point := Finset.sum_le_sum (s := P) (f := fun q => 1 + (if 2 ≤ (parents q).card then 1 else 0 : ℕ))
    (g := fun q => (parents q).card + (if (parents q).card = 0 then 1 else 0 : ℕ))
    (fun q _ => by split_ifs <;> omega)
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.sum_boole, Nat.cast_id] at point
  omega

private lemma forest_counts {n : ℕ} (hn : n ≠ 0)
    (bal : ∏ t ∈ n.primeFactors, (1 + t ^ n.factorization t) = 2*n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (h2 : 2 ∈ n.primeFactors) (h3 : 3 ∈ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun r => r≠3)
    let R := fun q : ℕ => ((q+1).primeFactors.erase 2).erase 3
    let K := P.filter (fun p => p ∣ (1+2^n.factorization 2)*(1+3^n.factorization 3))
    (P.filter (fun q => 2 ≤ (R q).card)).card + K.card ≤
      (P.filter (fun q => (R q).card = 0)).card := by
  classical
  let P := (n.primeFactors.erase 2).filter (fun r => r≠3)
  let R := fun q : ℕ => ((q+1).primeFactors.erase 2).erase 3
  let K := P.filter (fun p => p ∣ (1+2^n.factorization 2)*(1+3^n.factorization 3))
  have info {p} (hp : p ∈ P) : p ∈ n.primeFactors ∧ p≠2 ∧ p≠3 ∧ n.factorization p=1 := by
    obtain ⟨he,ne3⟩ := Finset.mem_filter.mp hp
    obtain ⟨ne2,mem⟩ := Finset.mem_erase.mp he
    have pr := Nat.prime_of_mem_primeFactors mem
    have pos := pr.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors mem)
    refine ⟨mem,ne2,ne3,?_⟩
    by_contra bad
    exact ne3 ((rep p).mp ⟨pr,ne2,(pr.pow_dvd_iff_le_factorization hn).mpr (by omega)⟩)
  have factor {q p} (hp : p ∈ R q) : p.Prime ∧ p≠2 ∧ p≠3 ∧ p ∣ q+1 := by
    obtain ⟨ne3,he⟩ := Finset.mem_erase.mp hp
    obtain ⟨ne2,mem⟩ := Finset.mem_erase.mp he
    exact ⟨Nat.prime_of_mem_primeFactors mem,ne2,ne3,Nat.dvd_of_mem_primeFactors mem⟩
  have edge {q p} (hq : q ∈ P) (hp : p ∈ R q) : p ∣ 1+q^n.factorization q := by
    rw [(info hq).2.2.2, pow_one, Nat.add_comm]
    exact (factor hp).2.2.2
  have unique {p r s : ℕ} (hp : p.Prime) (h2p : p≠2) (h3p : p≠3)
      (hr : r ∈ n.primeFactors) (hs : s ∈ n.primeFactors) (hrs : r≠s)
      (d : p ∣ 1+r^n.factorization r) (e : p ∣ 1+s^n.factorization s) : False := by
    have sub : ({r,s} : Finset ℕ) ⊆ n.primeFactors := by
      intro t ht
      rcases Finset.mem_insert.mp ht with eq | mem
      · exact eq ▸ hr
      · exact (Finset.mem_singleton.mp mem) ▸ hs
    have h := Finset.prod_dvd_prod_of_subset ({r,s} : Finset ℕ) n.primeFactors
      (fun i => 1+i^n.factorization i) sub
    rw [Finset.prod_pair hrs, bal] at h
    have sq : p^2 ∣ 2*n := by rw [pow_two]; exact (mul_dvd_mul d e).trans h
    have cop : p.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (fun w =>
      h2p ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp w).symm)).symm
    exact h3p ((rep p).mp ⟨hp,h2p,(cop.pow_left 2).dvd_of_dvd_mul_left sq⟩)
  apply forest_budget P K R (Finset.filter_subset _ _)
  · intro q hq r hr hqr
    apply Finset.disjoint_left.mpr
    intro p h1 h2'
    exact unique (factor h1).1 (factor h1).2.1 (factor h1).2.2.1
      (info hq).1 (info hr).1 hqr (edge hq h1) (edge hr h2')
  · intro q hq p hp
    obtain ⟨pr,ne2,ne3,dv⟩ := factor hp
    have d := edge hq hp
    have dn : p ∣ 2*n := by rw [← bal]; exact d.trans (Finset.dvd_prod_of_mem _ (info hq).1)
    have dp := (pr.dvd_mul.mp dn).resolve_left (fun h => ne2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h))
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ne2,
      Nat.mem_primeFactors.mpr ⟨pr,dp,hn⟩⟩,ne3⟩,?_⟩
    intro hk
    obtain one | two := pr.dvd_mul.mp (Finset.mem_filter.mp hk).2
    · exact unique pr ne2 ne3 (info hq).1 h2 (info hq).2.1 d one
    · exact unique pr ne2 ne3 (info hq).1 h3 (info hq).2.2.1 d two

private lemma forest_cover (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) :
    let R := fun q : ℕ => ((q+1).primeFactors.erase 2).erase 3
    (P.filter (fun q => (∃ p ∈ P, p ∣ q+1) ∧ (4 ∣ q+1 ∨ 3 ≤ (q+1).primeFactors.card))).card ≤
    (P.filter (fun q => (R q).card=1 ∧ (4 ∣ q+1 ∨ 3 ∣ q+1))).card +
    (P.filter (fun q => 2 ≤ (R q).card)).card := by
  classical
  let R := fun q : ℕ => ((q+1).primeFactors.erase 2).erase 3
  refine le_trans (Finset.card_le_card (t := (P.filter (fun q => (R q).card=1 ∧ (4 ∣ q+1 ∨ 3 ∣ q+1))) ∪
    (P.filter (fun q => 2 ≤ (R q).card))) ?_) (Finset.card_union_le _ _)
  intro q hh
  obtain ⟨hq,⟨p,hp,hd⟩,kind⟩ := Finset.mem_filter.mp hh
  obtain ⟨pr,ne2,ne3⟩ := hP p hp
  have mem : p ∈ R q := Finset.mem_erase.mpr ⟨ne3,Finset.mem_erase.mpr ⟨ne2,
    Nat.mem_primeFactors.mpr ⟨pr,hd,by omega⟩⟩⟩
  have pos := Finset.card_pos.mpr ⟨p,mem⟩
  by_cases large : 2 ≤ (R q).card
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq,large⟩)
  have hu : 4 ∣ q+1 ∨ 3 ∣ q+1 := by
    rcases kind with four | three
    · exact Or.inl four
    · right
      by_contra h
      have sub : (q+1).primeFactors ⊆ insert 2 (R q) := by
        intro t ht
        by_cases ht2 : t=2
        · simp [ht2]
        · have ht3 : t≠3 := fun eq => h (eq ▸ Nat.dvd_of_mem_primeFactors ht)
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ht3,Finset.mem_erase.mpr ⟨ht2,ht⟩⟩)
      have bound := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
      omega
  exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq,by omega,hu⟩)

-- Unary exceptions have one prime factor outside {2,3} in the shift, and 3 or 4 divides the shift.
def H1 : Prop := ∃ J : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    200 < n.factorization 3 →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37,
        38, 39, 41, 43, 44, 46, 47, 49, 52, 53, 55, 57, 58, 59, 61, 62, 64, 65, 67, 68, 71, 73,
        74, 76, 77, 79, 82, 83, 86, 89, 91, 92, 94, 95, 97, 101, 103, 106, 107, 109, 113, 116,
        118, 121, 122, 124, 127, 128, 131, 133, 134, 137, 139, 142, 143, 146, 148, 149, 151, 157,
        158, 163, 164, 166, 167, 169, 172, 173, 178, 179, 181, 188, 191, 193, 194, 197, 199} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    35∣n →
    let P := (n.primeFactors.erase 2).filter (fun r => r≠3)
    (P.filter (fun q => (((q+1).primeFactors.erase 2).erase 3).card = 1 ∧
      (4 ∣ q+1 ∨ 3 ∣ q+1))).card ≤ J

-- A smooth leaf has no prime outside {2,3} in its shift.
def H2 : Prop := ∃ J : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    200 < n.factorization 3 →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37,
        38, 39, 41, 43, 44, 46, 47, 49, 52, 53, 55, 57, 58, 59, 61, 62, 64, 65, 67, 68, 71, 73,
        74, 76, 77, 79, 82, 83, 86, 89, 91, 92, 94, 95, 97, 101, 103, 106, 107, 109, 113, 116,
        118, 121, 122, 124, 127, 128, 131, 133, 134, 137, 139, 142, 143, 146, 148, 149, 151, 157,
        158, 163, 164, 166, 167, 169, 172, 173, 178, 179, 181, 188, 191, 193, 194, 197, 199} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    35∣n →
    let P := (n.primeFactors.erase 2).filter (fun r => r≠3)
    (P.filter (fun q => (((q+1).primeFactors.erase 2).erase 3).card = 0)).card ≤
      (P.filter (fun p => p ∣ (1+2^n.factorization 2)*(1+3^n.factorization 3))).card + J

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R3_H3_R1.H1 := by
  rintro ⟨A, unary⟩ ⟨B, leaves⟩
  refine ⟨A+B, ?_⟩
  intro n hn rep high ex3 ex2 h35
  let P := (n.primeFactors.erase 2).filter (fun r => r≠3)
  let R := fun q : ℕ => ((q+1).primeFactors.erase 2).erase 3
  let K := P.filter (fun p => p ∣ (1+2^n.factorization 2)*(1+3^n.factorization 3))
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  have d3 : 3 ∣ n := (dvd_pow_self 3 (by decide : (2 : ℕ)≠0)).trans ((rep 3).mpr rfl).2.2
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,d3,hn.2.ne'⟩
  have diff := forest_counts hn.2.ne' (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn) rep h2 h3
  have cov := forest_cover P (by
    intro p hp
    obtain ⟨he,ne3⟩ := Finset.mem_filter.mp hp
    obtain ⟨ne2,mem⟩ := Finset.mem_erase.mp he
    exact ⟨Nat.prime_of_mem_primeFactors mem,ne2,ne3⟩)
  have a := unary n hn rep high ex3 ex2 h35
  have b := leaves n hn rep high ex3 ex2 h35
  dsimp only [P] at diff cov a b ⊢
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R3_H3_R1_H1_R1
