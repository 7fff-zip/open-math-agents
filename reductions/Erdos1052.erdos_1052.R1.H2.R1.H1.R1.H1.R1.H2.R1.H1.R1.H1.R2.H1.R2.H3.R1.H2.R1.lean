import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H3_R1

/-!
# Prime and composite residual cofactors

The budget of the smaller root has a square bound in either case.
The composite cofactor is squarefree, so two roots in its residue
class give a stronger spacing bound and a cube bound on the budget.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H3_R1_H2_R1

/-- The smaller seed uses a bounded multiple of its own size in the shared budget. -/
theorem smaller_budget {p q K a b : ℕ} (hp : 19 ≤ p)
    (ha : a ≤ p - 11) (hb : b ≤ 6) (hseed : 2 ^ p + 1 = 3 * q * K)
    (hK : K ≤ 2 ^ (p - 11 - a) * 3 ^ (6 - b)) :
    2048 * (2 ^ a * 3 ^ b) < 2187 * q := by
  have hab : (2 ^ a * 3 ^ b) * (2 ^ (p - 11 - a) * 3 ^ (6 - b)) =
      2 ^ (p - 11) * 3 ^ 6 := by
    rw [mul_mul_mul_comm, ← pow_add, ← pow_add]
    congr 2 <;> omega
  have hpowers : (2 : ℕ) ^ p = 2 ^ (p - 11) * 2048 := by
    have hx := pow_add (2 : ℕ) (p - 11) 11
    rw [show p - 11 + 11 = p by omega] at hx
    norm_num at hx
    exact hx
  have hs : 3 * (q * K) = 2 ^ p + 1 := by
    simpa only [mul_assoc] using hseed.symm
  have hlt : 2048 * ((2 ^ a * 3 ^ b) * (2 ^ (p - 11 - a) * 3 ^ (6 - b))) < 2187 * (q * K) := by
    rw [hab]
    apply Nat.lt_of_mul_lt_mul_left (a := 3)
    norm_num [hpowers] at hs ⊢
    omega
  apply Nat.lt_of_mul_lt_mul_right (a := K)
  have hle := Nat.mul_le_mul_left (2048 * (2 ^ a * 3 ^ b)) hK
  exact hle.trans_lt (by simpa only [mul_assoc] using hlt)

theorem smaller_power_bounds {p q K A : ℕ} (hp : 19 ≤ p) (hqK : q < K)
    (hseed : 2 ^ p + 1 = 3 * q * K) (hA : 8 * A < 9 * q) :
    A ^ 2 < 2 ^ (p - 1) ∧ (q ^ 2 ≤ K → A ^ 3 < 2 ^ (p - 1)) := by
  have hs : 3 * (q * K) = 2 ^ p + 1 := by
    simpa only [mul_assoc] using hseed.symm
  have hx : 32 ≤ (2 : ℕ) ^ p := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ p by omega)
  have he : (2 : ℕ) ^ p = 2 ^ (p - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p)]
  constructor
  · have h := Nat.pow_lt_pow_left hA (by decide : 2 ≠ 0)
    simp only [mul_pow] at h
    norm_num at h
    have hq : q ^ 2 ≤ q * K := by
      rw [pow_two]
      exact Nat.mul_le_mul_left q hqK.le
    have hscaled := (h.trans_le (Nat.mul_le_mul_left 81 hq))
    exact Nat.lt_of_mul_lt_mul_left (a := 192) (by omega)
  · intro hqK'
    have h := Nat.pow_lt_pow_left hA (by decide : 3 ≠ 0)
    simp only [mul_pow] at h
    norm_num at h
    have hq : q ^ 3 ≤ q * K := by
      calc
        q ^ 3 = q * q ^ 2 := by ring
        _ ≤ q * K := Nat.mul_le_mul_left q hqK'
    have hscaled := (h.trans_le (Nat.mul_le_mul_left 729 hq))
    exact Nat.lt_of_mul_lt_mul_left (a := 1536) (by omega)

/-- The balance can pay for each large prime at most once. -/
theorem cofactor_squarefree {q K k b : ℕ} {V : Finset ℕ}
    (hq : 14 < q) (hK : q < K)
    (hfac : ∀ r, r.Prime → r ∣ K → q ≤ r ∧ 2 * k ∣ r - 1)
    (hV : ∀ r∈V, r.Prime ∧ 3 < r) {j : ℕ}
    (hv : K * (∏ r∈V, (r + 1)) = 2 ^ j * 3 ^ b * (∏ r∈V, r)) :
    Squarefree K := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro r hr hd
  have hrK : r ∣ K := (dvd_mul_right r r).trans hd
  have hrlo := (hfac r hr hrK).1
  have h2 : r ≠ 2 := by omega
  have h3 : r ≠ 3 := by omega
  have hnz : K ≠ 0 := by omega
  have hdepth :=
    congrArg (fun x : ℕ => x.factorization r) hv
  rw [Nat.factorization_mul hnz
      (Finset.prod_ne_zero_iff.mpr (fun x _ => Nat.succ_ne_zero x)), Finsupp.add_apply,
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H3_R1.right_depth V hV] at hdepth
  have hpow : r ^ 2 ∣ K := by simpa only [pow_two] using hd
  have hlarge := (hr.pow_dvd_iff_le_factorization hnz).mp hpow
  by_cases hm : r ∈ V <;> simp only [h2, h3, hm, if_false, if_true, zero_add] at hdepth <;> omega

/-- Two distinct cofactor primes lie beyond successive terms of the root progression. -/
theorem composite_cofactor_spacing {p q K : ℕ} (hq : 14 < q) (hK : q < K)
    (hprime : ¬ K.Prime) (hsq : Squarefree K) (hqn : ¬ q ∣ K) (hqmod : 2 * p ∣ q - 1)
    (hfac : ∀ r, r.Prime → r ∣ K → q ≤ r ∧ 2 * p ∣ r - 1) :
    (q + 2 * p) * (q + 4 * p) ≤ K := by
  obtain ⟨r, hr, hrK⟩ := Nat.exists_prime_and_dvd (by omega : K ≠ 1)
  obtain ⟨s, hs⟩ := hrK
  have hne1 : s ≠ 1 := by
    intro h
    apply hprime
    rwa [hs, h, mul_one]
  have hspos : 0 < s := by
    by_contra! h
    rw [show s = 0 by omega, mul_zero] at hs
    omega
  obtain ⟨t, ht, hts⟩ := Nat.exists_prime_and_dvd hne1
  have htK : t ∣ K := by rw [hs]; exact hts.mul_left r
  have hrt : r ≠ t := by
    intro h
    subst t
    apply Nat.squarefree_iff_prime_squarefree.mp hsq r hr
    rw [hs]
    exact Nat.mul_dvd_mul_left r hts
  have hrl := hfac r hr ⟨s, hs⟩
  have htl := hfac t ht htK
  have hqr : q < r := lt_of_le_of_ne hrl.1 (fun h => hqn (h.symm ▸ (show r ∣ K from ⟨s, hs⟩)))
  have hqt : q < t := lt_of_le_of_ne htl.1 (fun h => hqn (h.symm ▸ htK))
  have htS := Nat.le_of_dvd hspos hts
  have step {x y : ℕ} (hx : 0 < x) (hxy : x < y)
      (hdx : 2 * p ∣ x - 1) (hdy : 2 * p ∣ y - 1) : x + 2 * p ≤ y := by
    have hd := Nat.dvd_sub hdy hdx
    have hlo := Nat.le_of_dvd (by omega : 0 < y - 1 - (x - 1)) hd
    omega
  have hqr' := step (by omega : 0 < q) hqr hqmod hrl.2
  have hqt' := step (by omega : 0 < q) hqt hqmod htl.2
  rw [hs]
  rcases lt_or_gt_of_ne hrt with h | h
  · have hrt' := step (by omega : 0 < r) h hrl.2 htl.2
    exact Nat.mul_le_mul hqr' (by omega)
  · have htr' := step (by omega : 0 < t) h htl.2 hrl.2
    rw [mul_comm r s]
    exact Nat.mul_le_mul (hqt'.trans htS) (by omega)


def H1 : Prop := ∃ L : ℕ, ∀ p q K a b : ℕ, 19 ≤ p → p.Prime → p%3=1 →
    q.Prime → q < K → 2*p∣q-1 → 2^p+1=3*q*K → ¬3∣K → ¬q∣K →
    (∀r : ℕ, r.Prime → r∣K → q ≤ r ∧ 2*p∣r-1) →
    a ≤ p-11 → b ≤ 6 →
    ∀ U V : Finset ℕ, Disjoint U V → q∈U →
    (∀r∈U∪V, r.Prime ∧ 14 < r ∧ r∉({7,17,67,83,331,661}:Finset ℕ)) →
    q*(∏r∈U,(r+1))=2^a*3^b*(∏r∈U,r) →
    K*(∏r∈V,(r+1))=2^(p-11-a)*3^(6-b)*(∏r∈V,r) → K.Prime → K ∈ V → 2048 * (2 ^ a * 3 ^ b) < 2187 * q →
    (2 ^ a * 3 ^ b) ^ 2 < 2 ^ (p - 1) → p ≤ L

def H2 : Prop := ∃ L : ℕ, ∀ p q K a b : ℕ, 19 ≤ p → p.Prime → p%3=1 →
    q.Prime → q < K → 2*p∣q-1 → 2^p+1=3*q*K → ¬3∣K → ¬q∣K →
    (∀r : ℕ, r.Prime → r∣K → q ≤ r ∧ 2*p∣r-1) →
    a ≤ p-11 → b ≤ 6 →
    ∀ U V : Finset ℕ, Disjoint U V → q∈U →
    (∀r∈U∪V, r.Prime ∧ 14 < r ∧ r∉({7,17,67,83,331,661}:Finset ℕ)) →
    q*(∏r∈U,(r+1))=2^a*3^b*(∏r∈U,r) →
    K*(∏r∈V,(r+1))=2^(p-11-a)*3^(6-b)*(∏r∈V,r) → ¬ K.Prime → Squarefree K → (q + 2 * p) * (q + 4 * p) ≤ K →
    2048 * (2 ^ a * 3 ^ b) < 2187 * q → (2 ^ a * 3 ^ b) ^ 3 < 2 ^ (p - 1) → p ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H3_R1.H2 := by
  intro h1 h2
  obtain ⟨L1, h1⟩ := h1
  obtain ⟨L2, h2⟩ := h2
  refine ⟨max L1 L2, ?_⟩
  intro p q K a b hp hpp hpm hqp hqK hqmod hseed hthree hqnot hfac ha hb U V hd hqU hpr hu hv
  have hql : 14 < q := (hpr q (Finset.mem_union_left _ hqU)).2.1
  have hV : ∀ r∈V, r.Prime ∧ 3 < r := by
    intro r hr
    obtain ⟨hprime, hl, _⟩ := hpr r (Finset.mem_union_right _ hr)
    exact ⟨hprime, by omega⟩
  have hprPos : 0 < ∏ r∈V, r := Finset.prod_pos (fun r hr => (hV r hr).1.pos)
  have hprod : ∏ r∈V, r ≤ ∏ r∈V, (r + 1) := Finset.prod_le_prod' (fun r _ => Nat.le_succ r)
  have hKbudget := Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left K hprod).trans_eq hv) hprPos
  have hsmall := smaller_budget hp ha hb hseed hKbudget
  have hA : 8 * (2 ^ a * 3 ^ b) < 9 * q := by omega
  have hpow := smaller_power_bounds hp hqK hseed hA
  by_cases hK : K.Prime
  · have hKmem := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H3_R1.ledger_data (D := K) (by omega) hV hv).1
      K hK (by omega) (dvd_refl _)
    exact (h1 p q K a b hp hpp hpm hqp hqK hqmod hseed hthree hqnot hfac ha hb
      U V hd hqU hpr hu hv hK hKmem hsmall hpow.1).trans (le_max_left _ _)
  · have hsq := cofactor_squarefree hql hqK hfac hV hv
    have hspace := composite_cofactor_spacing hql hqK hK hsq hqnot hqmod hfac
    have hq2 : q ^ 2 ≤ K := by
      rw [pow_two]
      exact (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_right _ _)).trans hspace
    exact (h2 p q K a b hp hpp hpm hqp hqK hqmod hseed hthree hqnot hfac ha hb
      U V hd hqU hpr hu hv hK hsq hspace hsmall (hpow.2 hq2)).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R2_H3_R1_H2_R1
