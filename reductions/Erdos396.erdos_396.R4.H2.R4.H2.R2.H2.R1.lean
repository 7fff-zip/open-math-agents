import OMAReductions.R_Erdos396_erdos_396_R4_H2_R4_H2_R2

/-! Eliminate the shift witnesses by optimizing the allowable exponent using
prime multiplicities and the required budget using Kummer valuations. -/

-- Credit: @bennybuoy

namespace OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R2_H2_R1

open Finset

/-- The gcd of the prime multiplicities gives the largest power exponent.
Intersecting its divisors with those of X still gives a largest exponent,
and that exponent optimizes the inverse totient ratio. -/
def H1 : Prop := ∀ X a u : ℕ, 0 < X → 1 < a →
  let g := X.gcd (a.primeFactors.gcd fun q => a.factorization q)
  (∃ r y : ℕ, 0 < r ∧ 2 ≤ y ∧ r ∣ X ∧ a = y^r ∧ 2*(u+1)*r.totient ≤ r) ↔
    2*(u+1)*g.totient ≤ g

/-- A finite test on X alone. For each shift the supremum computes the
least budget required by its prime factors outside X. The gcd computes
the largest usable power exponent for that shift. -/
def H2 : Prop := ∀ L : ℕ, ∃ X : ℕ, L < X ∧ ∀ d : ℕ, 0 < d → d ≤ L →
  d ∣ X ∧
    let a := X/d
    let g := X.gcd (a.primeFactors.gcd fun q => a.factorization q)
    let S := (X-d).primeFactors.filter fun p => ¬ p ∣ X
    let u := max 2 (S.sup fun p => Nat.log p (X-d) / ((X-1).centralBinom.factorization p + 1) + 1)
    2*(u+1)*g.totient ≤ g

private theorem totient_mul_le (b a : ℕ) : (b*a).totient ≤ b*a.totient := by
  induction b using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul p b hp ih =>
    rw [Nat.mul_assoc, Nat.mul_assoc]
    by_cases hd : p ∣ b*a
    · rw [Nat.totient_mul_of_prime_of_dvd hp hd]
      exact Nat.mul_le_mul_left _ ih
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp hd]
      exact Nat.mul_le_mul (by omega) ih

theorem optimal_exponent : H1 := by
  intro X a u hX ha g
  have hgX : g ∣ X := Nat.gcd_dvd_left ..
  have hg : 0 < g := Nat.pos_of_dvd_of_pos hgX hX
  constructor
  · rintro ⟨r,y,hr,_,hrX,hy,hbound⟩
    have hd : r ∣ g := Nat.dvd_gcd hrX (Finset.dvd_gcd_iff.mpr fun q _ => by
      rw [hy,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
      exact dvd_mul_right ..)
    obtain ⟨b,hb⟩ := hd
    rw [hb, Nat.mul_comm r b]
    calc
      _ ≤ 2*(u+1)*(b*r.totient) := Nat.mul_le_mul_left _ (totient_mul_le b r)
      _ = b*(2*(u+1)*r.totient) := by ring
      _ ≤ b*r := Nat.mul_le_mul_left b hbound
  · intro hbound
    let y := ∏ q ∈ a.primeFactors, q^(a.factorization q / g)
    have he : a = y^g := by
      calc
        a = ∏ q ∈ a.primeFactors, q^a.factorization q :=
          Nat.prod_primeFactors_pow_factorization (by omega)
        _ = y^g := by
          dsimp only [y]
          rw [← Finset.prod_pow]
          apply Finset.prod_congr rfl
          intro q hq
          have hd : g ∣ a.factorization q :=
            (Nat.gcd_dvd_right ..).trans (Finset.gcd_dvd hq)
          rw [← pow_mul,Nat.div_mul_cancel hd]
    have hy : 2 ≤ y := by
      by_contra! h
      rcases (show y = 0 ∨ y = 1 by omega) with h | h <;> simp [h,hg.ne'] at he <;> omega
    exact ⟨g,y,hg,hy,hgX,he,hbound⟩

private theorem budget_iff (l v u : ℕ) (hu : 0 < u) :
    l / (v+1) + 1 ≤ u ↔ l/u ≤ v := by
  calc
    _ ↔ l/(v+1) < u := Nat.succ_le_iff
    _ ↔ l < u*(v+1) := Nat.div_lt_iff_lt_mul (by omega)
    _ ↔ l/u < v+1 := by rw [Nat.div_lt_iff_lt_mul hu,Nat.mul_comm u]
    _ ↔ _ := Nat.lt_succ_iff

private theorem digit_difference {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (p-1)*n.centralBinom.factorization p =
      2*(p.digits n).sum - (p.digits (2*n)).sum := by
  let : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp, Nat.centralBinom_eq_two_mul_choose, two_mul,
    sub_one_mul_padicValNat_choose_eq_sub_sum_digits']
  omega

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R2.H2 := by
  intro roots select k M
  have hM : 0 < M := OMA.R_Erdos396_erdos_396_R4_H2_R4.primorial_pow_pos k
  obtain ⟨X,hX,h⟩ := select (k+1+M)
  refine ⟨X,by omega,(h M hM (by omega)).1,?_⟩
  intro d hd hdk
  obtain ⟨hdX,cap⟩ := h d hd (by omega)
  let S := (X-d).primeFactors.filter fun p => ¬ p ∣ X
  let need := fun p => Nat.log p (X-d) / ((X-1).centralBinom.factorization p + 1) + 1
  let u := max 2 (S.sup need)
  have hu : 2 ≤ u := le_max_left ..
  have hmul : d*(X/d) = X := Nat.mul_div_cancel' hdX
  have ha : 1 < X/d := by
    by_contra! small
    have := Nat.mul_le_mul_left d small
    simp only [hmul,mul_one] at this
    omega
  obtain ⟨r,y,hr,hy,hrX,shape,ratio⟩ := (roots X (X/d) u (by omega) ha).mpr cap
  refine ⟨u,r,y,hu,hr,hy,hrX,ratio,hmul.symm.trans (congrArg (d*·) shape),?_⟩
  intro p hp _ residue hpow
  have hpX : ¬ p ∣ X := fun h => by rw [Nat.mod_eq_zero_of_dvd h] at residue; omega
  have hpd : p ∣ X-d := by
    have he := Nat.mod_add_div X p
    rw [residue] at he
    exact ⟨X/p,by omega⟩
  have hmem : p ∈ S := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hpd,by omega⟩,hpX⟩
  have hn : need p ≤ u := (Finset.le_sup (f := need) hmem).trans (le_max_right ..)
  have hv := (budget_iff _ _ _ (by omega : 0 < u)).mp hn
  have hb := Nat.mul_le_mul_left (p-1) hv
  rw [digit_difference hp] at hb
  have hl := Nat.le_log_of_pow_le hp.one_lt hpow
  have hq := (Nat.le_div_iff_mul_le (by omega : 0 < u)).mpr (by simpa using hl : 1*u ≤ Nat.log p (X-d))
  have hpos := Nat.mul_pos (show 0 < p-1 by have := hp.two_le; omega) (show 0 < Nat.log p (X-d)/u by omega)
  omega

/-- Conversely, every solution supplies the finite test, even when the
digit inequality at a prime is vacuous. Thus optimizing both witnesses
preserves exactly the original existence assertion. -/
theorem necessary (select : OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R2.H2) : H2 := by
  intro L
  obtain ⟨X,hX,_,window⟩ := select L
  refine ⟨X,by omega,?_⟩
  intro d hd hL
  obtain ⟨u,r,y,hu,hr,hy,hrX,cap,shape,digits⟩ := window d hd (by omega)
  have hdiv : X/d = y^r := by rw [shape,Nat.mul_div_cancel_left _ hd]
  have ha : 1 < X/d := hdiv ▸ Nat.one_lt_pow hr.ne' (by omega)
  refine ⟨⟨y^r,shape⟩,?_⟩
  apply (optimal_exponent X (X/d) _ (by omega) ha).mp
  refine ⟨r,y,hr,hy,hrX,hdiv,le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.add_le_add_right ?_ 1))) cap⟩
  apply max_le hu
  apply Finset.sup_le
  intro p hmem
  obtain ⟨hpd,hpX⟩ := mem_filter.mp hmem
  obtain ⟨hp,hdvd,hnz⟩ := Nat.mem_primeFactors.mp hpd
  have hlarge : L+1 < p := by
    by_contra! small
    obtain ⟨_,r',y',_,_,_,_,_,he,_⟩ := window p hp.pos small
    exact hpX ⟨_,he⟩
  have hres : X%p = d := by
    obtain ⟨q,hq⟩ := hdvd
    have he : X = p*q+d := by omega
    rw [he,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega : d < p)]
  apply (budget_iff _ _ _ (by omega : 0 < u)).mpr
  by_cases hpow : p^u ≤ X-d
  · have hh := digits p hp hlarge hres hpow
    apply Nat.le_of_mul_le_mul_left _ (show 0 < p-1 by have := hp.two_le; omega)
    rw [digit_difference hp]
    omega
  · have hl := Nat.log_lt_of_lt_pow hnz (lt_of_not_ge hpow)
    simp [Nat.div_eq_of_lt hl]

end OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R2_H2_R1
