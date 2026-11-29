import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2
import Mathlib

/-! Unique pairs of prime factors in a window of eighteen consecutive integers. -/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H1_R2

open Finset
open scoped Classical BigOperators

private def band (l u : ℕ) := (Ioc l u).filter Nat.Prime

private def score (b : ℕ) : ℚ :=
  ((∑ p ∈ band (b^4) (b^5), (1:ℚ)/p) *
   (∑ q ∈ band (b^5) (b^6), (1:ℚ)/q))^18

private def boxes (b : ℕ) :=
  Fintype.piFinset (fun _ : Fin 18 => (band (b^4) (b^5)).product (band (b^5) (b^6)))

private def occurs (b : ℕ) (z : Fin 18 → ℕ × ℕ) (s : ℕ) : Prop :=
  1 ≤ s ∧ s+17 < b^12 ∧ ∀ j : Fin 18, ∃ u : ℕ, 0 < u ∧ u ≤ b^4 ∧
    s+j.val = (z j).1 * ((z j).2 * u)

private noncomputable def hits (b : ℕ) :=
  (boxes b).filter fun z => ∃ s, occurs b z s

private theorem factor_cases {p q u r : ℕ} (pp : p.Prime) (pq : q.Prime)
    (pu : 0 < u) (pr : r.Prime) (dvd : r ∣ p*(q*u)) : r=p ∨ r=q ∨ r ≤ u := by
  rcases pr.dvd_mul.mp dvd with a | a
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq pr pp).mp a)
  rcases pr.dvd_mul.mp a with a | a
  · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq pr pq).mp a))
  · exact Or.inr (Or.inr (Nat.le_of_dvd pu a))

private theorem location {b : ℕ} {z : Fin 18 → ℕ × ℕ} (hz : z ∈ hits b) (j : Fin 18) :
    ((z j).1.Prime ∧ b^4 < (z j).1 ∧ (z j).1 ≤ b^5) ∧
    ((z j).2.Prime ∧ b^5 < (z j).2 ∧ (z j).2 ≤ b^6) := by
  have h := (Fintype.mem_piFinset.mp (mem_filter.mp hz).1) j
  obtain ⟨ha,hc⟩ := mem_product.mp h
  obtain ⟨ha,pa⟩ := mem_filter.mp ha
  obtain ⟨hc,pc⟩ := mem_filter.mp hc
  exact ⟨⟨pa,mem_Ioc.mp ha⟩, ⟨pc,mem_Ioc.mp hc⟩⟩

private theorem unique_at {b s : ℕ} {z w : Fin 18 → ℕ × ℕ}
    (hz : z ∈ hits b) (hw : w ∈ hits b) (sz : occurs b z s) (sw : occurs b w s) :
    z=w := by
  funext j
  obtain ⟨⟨pz,zl,zu⟩,⟨qz,zl',zu'⟩⟩ := location hz j
  obtain ⟨⟨pw,wl,wu⟩,⟨qw,wl',wu'⟩⟩ := location hw j
  obtain ⟨u,hu,hbu,eu⟩ := sz.2.2 j
  obtain ⟨v,_,_,ev⟩ := sw.2.2 j
  have dp : (w j).1 ∣ (z j).1*((z j).2*u) := ⟨(w j).2*v, eu.symm.trans ev⟩
  have dq : (w j).2 ∣ (z j).1*((z j).2*u) := by
    refine ⟨(w j).1*v, ?_⟩
    calc
      _ = s+j.val := eu.symm
      _ = (w j).1*((w j).2*v) := ev
      _ = _ := by ac_rfl
  have a := factor_cases pz qz hu pw dp
  have c := factor_cases pz qz hu qw dq
  exact Prod.ext (by omega) (by omega)

private theorem hits_le (b : ℕ) (hb : 2 ≤ b) :
    (hits b).card ≤ ((range (b^12)).filter (fun m => 9 ≤ m ∧ m+9 < b^12 ∧
      ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ, p.Prime → 17 < p →
        b^12 < p^2 → p ∣ t → p ∣ t.centralBinom)).card := by
  classical
  let s (z : Fin 18 → ℕ × ℕ) := if h : ∃ a, occurs b z a then h.choose else 0
  have spec {z} (hz : z ∈ hits b) : occurs b z (s z) := by
    have ex := (mem_filter.mp hz).2
    simpa only [s,dif_pos ex] using ex.choose_spec
  have hb45 : b^4 ≤ b^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have hb56 : b^5 ≤ b^6 := Nat.pow_le_pow_right (by omega) (by decide)
  apply Finset.card_le_card_of_injOn (fun z => s z+8)
  · intro z hz
    have h := spec hz
    obtain ⟨hs,he,hspec⟩ := h
    change s z + 8 ∈ (range (b^12)).filter _
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, by omega, ?_⟩
    intro t ht p hp _ hlarge hd
    change t ∈ Icc ((s z + 8) - 8) ((s z + 8) + 9) at ht
    obtain ⟨ht1,ht2⟩ := mem_Icc.mp ht
    let j : Fin 18 := ⟨t-s z,by omega⟩
    have htj : s z+j.val = t := by dsimp [j]; omega
    obtain ⟨u,hu,hbu,eu⟩ := hspec j
    obtain ⟨⟨pp,_,up⟩,⟨pq,_,uq⟩⟩ := location hz j
    have extent := factor_cases pp pq hu hp (show p ∣ (z j).1*((z j).2*u) by
      rw [← eu,htj]; exact hd)
    have small : p ≤ b^6 := by omega
    have sq : p^2 ≤ b^12 := calc
      p^2 = p*p := by rw [pow_two]
      _ ≤ b^6*b^6 := Nat.mul_le_mul small small
      _ = b^12 := by ring
    omega
  · intro z hz w hw eq
    have same : s z=s w := by change s z+8 = s w+8 at eq; omega
    exact unique_at hz hw (spec hz) (same.symm ▸ spec hw)

/-- A lower bound for the reciprocal mass of the two prime intervals. -/
def H1 : Prop :=
  ∃ D : ℕ, 0 < D ∧ ∃ B : ℕ, ∀ b ≥ B,
    let A := (Ioc (b^4) (b^5)).filter Nat.Prime
    let J := (Ioc (b^5) (b^6)).filter Nat.Prime
    (1:ℚ) ≤ (D:ℚ)*((∑ p ∈ A, (1:ℚ)/p) * (∑ q ∈ J, (1:ℚ)/q))^18

/-- Count the choices of 36 primes for which the specified factorisations occur in one interval. -/
def H2 : Prop :=
  ∃ E : ℕ, 0 < E ∧ ∀ L : ℕ, ∃ b ≥ L,
    let A := (Ioc (b^4) (b^5)).filter Nat.Prime
    let J := (Ioc (b^5) (b^6)).filter Nat.Prime
    let Z := Fintype.piFinset (fun _ : Fin 18 => A.product J)
    let T := Z.filter fun z => ∃ s : ℕ, 1 ≤ s ∧ s+17 < b^12 ∧
      ∀ j : Fin 18, ∃ u : ℕ, 0 < u ∧ u ≤ b^4 ∧ s+j.val = (z j).1*((z j).2*u)
    ((b^12 : ℕ):ℚ)*((∑ p ∈ A, (1:ℚ)/p) * (∑ q ∈ J, (1:ℚ)/q))^18 ≤ (E:ℚ)*(T.card:ℚ)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2.H1 := by
  rintro ⟨D,hD,B,first⟩ ⟨E,hE,second⟩
  refine ⟨D*E+1, ?_, ?_⟩
  · have := Nat.mul_pos hD hE
    omega
  intro L
  obtain ⟨b,hb,localBound⟩ := second (max (max L B) 2)
  have hB : B ≤ b := (le_max_right L B).trans ((le_max_left _ _).trans hb)
  have hL : L ≤ b := (le_max_left L B).trans ((le_max_left _ _).trans hb)
  have hb2 : 2 ≤ b := (le_max_right _ _).trans hb
  have mass : (1:ℚ) ≤ D * score b := first b hB
  change ((b^12:ℕ):ℚ) * score b ≤ (E:ℚ) * (hits b).card at localBound
  have countQ : ((b^12 : ℕ) : ℚ) ≤ ((D*E*(hits b).card : ℕ) : ℚ) := calc
    _ = ((b^12 : ℕ) : ℚ)*1 := by ring
    _ ≤ ((b^12 : ℕ) : ℚ)*(D*score b) := mul_le_mul_of_nonneg_left mass (by positivity)
    _ = D*(((b^12 : ℕ) : ℚ)*score b) := by ring
    _ ≤ D*((E:ℚ)*(hits b).card) := mul_le_mul_of_nonneg_left localBound (by positivity)
    _ = _ := by push_cast; ring
  have count : b^12 ≤ D*E*(hits b).card := by exact_mod_cast countQ
  have pos : 0 < (hits b).card := by
    by_contra! hn
    have z : (hits b).card=0 := by omega
    rw [z,mul_zero] at count
    have : 0 < b^12 := pow_pos (by omega) _
    omega
  have hbnd : b ≤ b^12 := by
    simpa using (Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 1 ≤ 12))
  refine ⟨b^12,hL.trans hbnd, ?_⟩
  calc
    b^12 ≤ D*E*(hits b).card := count
    _ < (D*E+1)*(hits b).card := by rw [Nat.add_mul,one_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_left _ (hits_le b hb2)

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H1_R2
