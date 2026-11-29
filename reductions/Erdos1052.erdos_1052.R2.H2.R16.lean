import OMAReductions.R_Erdos1052_erdos_1052_R2

/-! # Odd binary exponents at the exact odd powerful core 3⁷

Every odd 2-adic exponent at this core is prime. The partition of the seed and
the neutral Mersenne bound use the argument of @ubuwaits. The path bound is
due to Graham. The small-exponent elimination specializes the shift and
primality certificates of @adammcarter from the exponent-seven sieve. The two
positive group denominators, 3 and 9, are independently excluded here by exact
finite computations in the Lean kernel. -/

namespace Core1594323Support

namespace NinthRouting

theorem split_support (R : Finset ℕ) {A B D : ℕ} (hR : (∀ q ∈ R, q.Prime ∧ q ≠ 2))
    (hbal : A * B * (∏ q ∈ R, ordCompl[2] (1+q) : ℕ) = D * (∏ q ∈ R, q : ℕ)) : (∃ T U : Finset ℕ, ∃ d e : ℕ, Disjoint T U ∧ T ∪ U = R ∧ d*e=D ∧
    A*(∏ q ∈ T, ordCompl[2] (1+q) : ℕ)=d*(∏ q ∈ T, q : ℕ) ∧ B*(∏ q ∈ U, ordCompl[2] (1+q) : ℕ)=e*(∏ q ∈ U, q : ℕ)) := by
  induction R using Finset.strongInductionOn generalizing A B with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with hr | hr
    · subst R
      exact ⟨∅, ∅, A, B, by simp, by simp, by simpa using hbal, by simp, by simp⟩
    let p := R.max' hr
    have hp : p ∈ R := Finset.max'_mem R hr
    have hprime := (hR p hp).1
    have hnot : ¬ p ∣ (∏ q ∈ R, ordCompl[2] (1+q) : ℕ) := by
      intro h
      apply OMA.R_Erdos1052_erdos_1052_R2.max_not_dvd_shift hr hR
      exact h.trans (Finset.prod_dvd_prod_of_dvd _ _ fun q _ => Nat.ordCompl_dvd (1+q) 2)
    have hdiv : p ∣ A * B := by
      have h : p ∣ D * (∏ q ∈ R, q : ℕ) := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q : ℕ => q) hp) D
      rw [← hbal] at h
      exact (hprime.dvd_mul.mp h).resolve_right hnot
    have leftCase (a b : ℕ) (hb : a * b * (∏ q ∈ R, ordCompl[2] (1+q) : ℕ) = D * (∏ q ∈ R, q : ℕ)) (hpa : p ∣ a) :
        (∃ T U : Finset ℕ, ∃ d e : ℕ, Disjoint T U ∧ T ∪ U = R ∧ d*e=D ∧
    a*(∏ q ∈ T, ordCompl[2] (1+q) : ℕ)=d*(∏ q ∈ T, q : ℕ) ∧ b*(∏ q ∈ U, ordCompl[2] (1+q) : ℕ)=e*(∏ q ∈ U, q : ℕ)) := by
      obtain ⟨w, rfl⟩ := hpa
      have hrem : w * (ordCompl[2] (1+p)) * b * (∏ q ∈ (R.erase p), ordCompl[2] (1+q) : ℕ) = D * (∏ q ∈ (R.erase p), q : ℕ) := by
        apply Nat.eq_of_mul_eq_mul_left hprime.pos
        calc p * (w * (ordCompl[2] (1+p)) * b * (∏ q ∈ (R.erase p), ordCompl[2] (1+q) : ℕ))
            = (p*w) * b * ((ordCompl[2] (1+p)) * (∏ q ∈ (R.erase p), ordCompl[2] (1+q) : ℕ)) := by ac_rfl
          _ = (p*w) * b * (∏ q ∈ R, ordCompl[2] (1+q) : ℕ) := by rw [Finset.mul_prod_erase R (fun q : ℕ => ordCompl[2] (1+q)) hp]
          _ = D * (∏ q ∈ R, q : ℕ) := hb
          _ = p * (D * (∏ q ∈ (R.erase p), q : ℕ)) := by
            rw [show (∏ q ∈ R, q : ℕ) = p * (∏ q ∈ (R.erase p), q : ℕ) from
              (Finset.mul_prod_erase R (fun q : ℕ => q) hp).symm]
            ac_rfl
      obtain ⟨T,U,d,e,hdis,heq,hde,ht,hu⟩ := ih (R.erase p) (Finset.erase_ssubset hp)
        (fun q hq => hR q (Finset.mem_of_mem_erase hq)) hrem
      have hout : p ∉ T ∪ U := by simp [heq]
      have hT : p ∉ T := fun h => hout (Finset.mem_union_left U h)
      have hU : p ∉ U := fun h => hout (Finset.mem_union_right T h)
      refine ⟨insert p T,U,d,e,Finset.disjoint_insert_left.mpr ⟨hU,hdis⟩, ?_,hde, ?_,hu⟩
      · rw [Finset.insert_union, heq, Finset.insert_erase hp]
      · rw [Finset.prod_insert hT, Finset.prod_insert hT]
        change p*w * ((ordCompl[2] (1+p)) * (∏ q ∈ T, ordCompl[2] (1+q) : ℕ)) = d * (p * (∏ q ∈ T, q : ℕ))
        calc p*w * ((ordCompl[2] (1+p)) * (∏ q ∈ T, ordCompl[2] (1+q) : ℕ)) = p * (w * (ordCompl[2] (1+p)) * (∏ q ∈ T, ordCompl[2] (1+q) : ℕ)) := by ac_rfl
          _ = p * (d * (∏ q ∈ T, q : ℕ)) := by rw [ht]
          _ = d * (p * (∏ q ∈ T, q : ℕ)) := by ac_rfl
    rcases hprime.dvd_mul.mp hdiv with ha | hb
    · exact leftCase A B hbal ha
    · obtain ⟨T,U,d,e,hd,he,hde,ht,hu⟩ := leftCase B A (by simpa [mul_comm B A] using hbal) hb
      exact ⟨U,T,e,d,hd.symm, (Finset.union_comm U T).trans he, (Nat.mul_comm e d).trans hde, hu, ht⟩

theorem gain_one_le (q : ℕ) : 1 ≤ (1+1/(q:ℚ)) :=
  le_add_of_nonneg_right (by positivity)

private theorem cross {S : Finset ℕ} (hp : (∀ q ∈ S, q.Prime ∧ q ≠ 2)) :
    (∏ q ∈ S, (1+1/(q:ℚ))) * ((∏ q ∈ S, q : ℕ) : ℚ) = ((∏ q ∈ S, (1+q) : ℕ) : ℚ) := by
  simp only [Nat.cast_prod, Nat.cast_add, Nat.cast_one]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have H : (q : ℚ) ≠ 0 := by exact_mod_cast (hp q hq).1.ne_zero
  field_simp
  ring

theorem group_ratio {S : Finset ℕ} (hp : (∀ q ∈ S, q.Prime ∧ q ≠ 2)) {A d : ℕ}
    (hb : A * (∏ q ∈ S, ordCompl[2] (1+q) : ℕ) = d * (∏ q ∈ S, q : ℕ)) :
    (A : ℚ) * (∏ q ∈ S, (1+1/(q:ℚ))) = (2:ℚ)^(∑ q ∈ S, (1+q).factorization 2) * d := by
  have h : (A : ℚ) * ((∏ q ∈ S, ordCompl[2] (1+q) : ℕ) : ℚ) = (d:ℚ) * ((∏ q ∈ S, q : ℕ) : ℚ) := by exact_mod_cast hb
  have hz : (∏ q ∈ S, q : ℕ) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hp q hq).1.ne_zero)
  have hzn : ((∏ q ∈ S, q : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hz
  have shift : (∏ q ∈ S, (1+q)) = 2^(∑ q ∈ S, (1+q).factorization 2) * (∏ q ∈ S, ordCompl[2] (1+q) : ℕ) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun q _ => (Nat.ordProj_mul_ordCompl_eq_self (1+q) 2).symm)
  apply mul_right_cancel₀ hzn
  rw [mul_assoc, cross hp, shift, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc (A : ℚ) * (2 ^ (∑ q ∈ S, (1+q).factorization 2) * ((∏ q ∈ S, ordCompl[2] (1+q) : ℕ) : ℚ)) = 2 ^ (∑ q ∈ S, (1+q).factorization 2) * (A * ((∏ q ∈ S, ordCompl[2] (1+q) : ℕ) : ℚ)) := by ring
    _ = _ := by rw [h]; ring
end NinthRouting

namespace Core19181Capacity
/- The criterion holds for any collection of roots, including the full
canonical root set. It places a joint bound on their multiplicities. -/
theorem root_family_dvd {R L : Finset ℕ} {D : ℕ} (hcap : (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) R D)
    (hR : ∀ r ∈ R, r.Prime) (hL : L ⊆ R)
    (hroot : ∀ q ∈ L, ∀ r ∈ R, ¬ r ∣ q+1) :
    (∏ q ∈ L, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D := by
  have hd := (Finset.prod_dvd_prod_of_subset L R (fun q : ℕ => ordCompl[2] (q+1)) hL).trans hcap
  have hcop : (∏ q ∈ L, (fun q : ℕ => ordCompl[2] (q+1)) q).Coprime (∏ r ∈ R, r) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro q hq
    apply Nat.coprime_prod_right_iff.mpr
    intro r hr
    refine ((hR r hr).coprime_iff_not_dvd.mpr ?_).symm
    intro h
    exact hroot q hq r hr (h.trans (Nat.ordCompl_dvd (q+1) 2))
  exact hcop.dvd_of_dvd_mul_right hd

theorem root_dvd {R : Finset ℕ} {D q : ℕ} (hcap : (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) R D)
    (hR : ∀ r ∈ R, r.Prime) (hq : q ∈ R) (hroot : ∀ r ∈ R, ¬ r ∣ q+1) :
    (fun q : ℕ => ordCompl[2] (q+1)) q ∣ D := by
  have hs : ({q} : Finset ℕ) ⊆ R := Finset.singleton_subset_iff.mpr hq
  have hd := root_family_dvd hcap hR hs (by
    intro x hx
    rw [Finset.mem_singleton.mp hx]
    exact hroot)
  simpa only [Finset.prod_singleton] using hd

/- Every true root is among the forms 2^b*d−1 with d dividing the
state's donor product. The exponent and odd divisor here are canonical. -/
theorem root_form {R : Finset ℕ} {D q : ℕ} (hcap : (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) R D)
    (hR : ∀ r ∈ R, r.Prime ∧ r ≠ 2) (hq : q ∈ R)
    (hroot : ∀ r ∈ R, ¬ r ∣ q+1) :
    1 ≤ (q+1).factorization 2 ∧ (fun q : ℕ => ordCompl[2] (q+1)) q ∣ D ∧
    q+1 = 2^(q+1).factorization 2 * (fun q : ℕ => ordCompl[2] (q+1)) q := by
  have hodd := (hR q hq).1.eq_two_or_odd.resolve_left (hR q hq).2
  have heven : 2 ∣ q+1 := by omega
  refine ⟨Nat.prime_two.factorization_pos_of_dvd (by omega) heven,
    root_dvd hcap (fun p h => (hR p h).1) hq hroot, ?_⟩
  exact (Nat.ordProj_mul_ordCompl_eq_self (q+1) 2).symm

/- Reflect a present-root update when the enumeration has produced a
factorization of the donor list into the used and unused factors. -/
theorem take_root {R : Finset ℕ} {D D' q : ℕ} (hcap : (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) R D)
    (hq : q ∈ R) (hsplit : D = (fun q : ℕ => ordCompl[2] (q+1)) q * D') :
    (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) (R.erase q) (D'*q) := by
  have hd : (fun q : ℕ => ordCompl[2] (q+1)) q * (∏ r ∈ R.erase q, (fun q : ℕ => ordCompl[2] (q+1)) r) ∣
      (fun q : ℕ => ordCompl[2] (q+1)) q * ((D'*q) * ∏ r ∈ R.erase q, r) := by
    change (∏ r ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) r) ∣ D * (∏ r ∈ R, r) at hcap
    rw [← Finset.mul_prod_erase R (fun q : ℕ => ordCompl[2] (q+1)) hq,
      ← Finset.mul_prod_erase R (fun r : ℕ => r) hq, hsplit] at hcap
    simpa only [Nat.mul_assoc] using hcap
  exact Nat.dvd_of_mul_dvd_mul_left (Nat.ordCompl_pos 2 (by omega : q+1 ≠ 0)) hd

/- The update can also be expressed by exact natural division. -/
theorem charge_card {R T : Finset ℕ} {D p : ℕ} (hcap : (fun (R : Finset ℕ) (D : ℕ) => (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D * ∏ q ∈ R, q) R D)
    (hD : D ≠ 0) (hp : p.Prime) (hR : ∀ r ∈ R, r.Prime) (hT : T ⊆ R)
    (hroot : ∀ q ∈ T, ∀ r ∈ R, ¬ r ∣ q+1) (hcharge : ∀ q ∈ T, p ∣ (fun q : ℕ => ordCompl[2] (q+1)) q) :
    T.card ≤ D.factorization p := by
  have hd : p^T.card ∣ ∏ q ∈ T, (fun q : ℕ => ordCompl[2] (q+1)) q := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd (s := T) (fun _ => p) (fun q : ℕ => ordCompl[2] (q+1)) hcharge
  exact (hp.pow_dvd_iff_le_factorization hD).mp (hd.trans (root_family_dvd hcap hR hT hroot))
end Core19181Capacity

namespace Core19181Reflection
private theorem B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ p + 1 := by exact_mod_cast hp
  have h1 : (0 : ℚ) < c - 1 := by linarith
  have h2 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h3 : (0 : ℚ) < c := by linarith
  have e : (1 + 1 / (c : ℚ)) = ((c : ℚ) + 1) / c := by field_simp
  rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos h3 h2) h1]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1) (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

private theorem one_add_le_B {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have e : (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / p := by field_simp
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem path_bound (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p) →
    (∀ p ∈ P, g p ∈ P → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p)) →
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
      have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith [hβ p hp]
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    have key : (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, (1 + 1 / (p : ℚ))
        = (1 + 1 / (q : ℚ)) * ∏ p ∈ P.erase q, (1 + 1 / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p : ℕ => (1 + 1 / (p : ℚ))) hqP).symm
      _ ≤ (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q := Finset.mul_prod_erase _ β hqL

private theorem two_mul_le {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)

private theorem product_times_gap (P : Finset ℕ) (x : ℕ → ℚ)
    (hx : ∀ p ∈ P, 0 ≤ x p) :
    (∏ p ∈ P, (1 + x p)) * (1 - ∑ p ∈ P, x p) ≤ 1 := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert p P hmem ih =>
    have hx0 := hx p (Finset.mem_insert_self p P)
    have hrest : ∀ q ∈ P, 0 ≤ x q := fun q hq => hx q (Finset.mem_insert_of_mem hq)
    have hs : 0 ≤ ∑ q ∈ P, x q := Finset.sum_nonneg hrest
    have hp : 0 ≤ ∏ q ∈ P, (1 + x q) := Finset.prod_nonneg fun q hq => by linarith [hrest q hq]
    rw [Finset.prod_insert hmem, Finset.sum_insert hmem]
    calc
      (1 + x p) * (∏ q ∈ P, (1+x q)) * (1 - (x p + ∑ q ∈ P, x q)) =
          (∏ q ∈ P, (1+x q)) * ((1+x p)*(1-(x p + ∑ q ∈ P, x q))) := by ring
      _ ≤ (∏ q ∈ P, (1+x q)) * (1 - ∑ q ∈ P, x q) := by
        apply mul_le_mul_of_nonneg_left _ hp
        nlinarith [mul_nonneg hx0 (add_nonneg hx0 hs)]
      _ ≤ 1 := ih hrest

/- A root has no unknown simple prime in its successor. -/


/- For a proposed threshold it suffices to rule out smaller roots. -/
theorem root_floor {R : Finset ℕ} (hp : ∀ p ∈ R, p.Prime ∧ p ≠ 2)
    {N : ℕ} (hN : ∀ q ∈ (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R, N ≤ q) : ∀ p ∈ R, N ≤ p := by
  intro p hpr
  have hne : R.Nonempty := ⟨p,hpr⟩
  let q := R.min' hne
  have hq : q ∈ R := Finset.min'_mem R hne
  have hr : q ∈ (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R := by
    refine Finset.mem_filter.mpr ⟨hq, ?_⟩
    intro r hr hd
    have hmin : q ≤ r := Finset.min'_le R r hr
    have hg := two_mul_le (hp r hr).1 (hp r hr).2 (hp q hq).1 (hp q hq).2 hd
    have h2 := (hp r hr).1.two_le
    omega
  exact (hN q hr).trans (Finset.min'_le R p hpr)

/- All residual abundance is bounded by the canonical root weights. -/
theorem root_product {R : Finset ℕ} (hp : ∀ p ∈ R, p.Prime ∧ p ≠ 2)
    (uniq : ∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q) :
    (∏ p ∈ R, (1+1/(p:ℚ))) ≤ ∏ q ∈ (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R, (1 + (fun q : ℕ => 2 / ((q:ℚ)-1)) q) := by
  classical
  let B := fun p : ℕ => ((p : ℚ)+1)/((p : ℚ)-1)
  let g := fun (q : ℕ) => if h : ∃ r ∈ R, r ∣ q+1 then Classical.choose h else 0
  have spec {q : ℕ} (h : ∃ r ∈ R, r ∣ q+1) : g q ∈ R ∧ g q ∣ q+1 := by
    simpa only [g, dif_pos h] using Classical.choose_spec h
  have edge {q : ℕ} (hg : g q ∈ R) : g q ∣ q+1 := by
    by_cases h : ∃ r ∈ R, r ∣ q+1
    · exact (spec h).2
    · have hz : 0 ∈ R := by simpa only [g, dif_neg h] using hg
      exact (Nat.not_prime_zero (hp 0 hz).1).elim
  have grow {p : ℕ} (hp' : p ∈ R) (hg : g p ∈ R) : 2*g p ≤ p+1 :=
    two_mul_le (hp _ hg).1 (hp _ hg).2 (hp _ hp').1 (hp _ hp').2 (edge hg)
  have hr := path_bound g B R.card R rfl (fun p h => (hp p h).1.pos)
    (fun p h hg => by have := grow h hg; have := (hp _ hg).1.two_le; omega)
    (fun p h r hr hg he => uniq _ hg p h r hr (edge hg) (by rw [he]; exact edge (he ▸ hg)))
    (fun p h => one_add_le_B (hp p h).1.two_le)
    (fun p h hg => B_step (hp _ hg).1.two_le (grow h hg))
  have hset : R.filter (fun q => g q ∉ R) = (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R := by
    ext q
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hq,hg⟩
      exact ⟨hq,fun r hr hd => hg (spec ⟨r,hr,hd⟩).1⟩
    · rintro ⟨hq,hg⟩
      exact ⟨hq,fun he => hg (g q) he (edge he)⟩
  rw [hset] at hr
  refine hr.trans (le_of_eq (Finset.prod_congr rfl ?_))
  intro q hq
  have hqp := hp q (Finset.mem_filter.mp hq).1
  have hv : (1:ℚ) < q := by exact_mod_cast hqp.1.one_lt
  dsimp only [B]
  field_simp [ne_of_gt (sub_pos.mpr hv)] <;> ring

/- Bound charged root masses using the number of available copies of
each donor. The finite map permits both single-use and repeated donors. -/
theorem charge_bound (R D : Finset ℕ) (donor : ℕ → ℕ) (cap : ℕ → ℕ)
    (cost : ℕ → ℚ) (hmap : ∀ q ∈ R, donor q ∈ D)
    (hcap : ∀ d ∈ D, (R.filter fun q => donor q = d).card ≤ cap d)
    (hcost : ∀ d ∈ D, 0 ≤ cost d)
    (hroot : ∀ q ∈ R, (fun q : ℕ => 2 / ((q:ℚ)-1)) q ≤ cost (donor q)) :
    (∑ q ∈ R, (fun q : ℕ => 2 / ((q:ℚ)-1)) q) ≤ ∑ d ∈ D, (cap d : ℚ)*cost d := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := donor) (t := D) hmap]
  refine Finset.sum_le_sum (fun d hd => ?_)
  calc
    ∑ q ∈ R.filter (fun q => donor q = d), (fun q : ℕ => 2 / ((q:ℚ)-1)) q ≤
        ∑ _q ∈ R.filter (fun q => donor q = d), cost d := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨hqR,hlabel⟩ := Finset.mem_filter.mp hq
      simpa only [hlabel] using hroot q hqR
    _ = ((R.filter fun q => donor q = d).card : ℚ) * cost d := by simp [nsmul_eq_mul]
    _ ≤ (cap d : ℚ) * cost d :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcap d hd) (hcost d hd)

/- Sound rejection of one deficient node. W bounds the fixed, binary
and previously selected factors, and M bounds the residual root mass. -/
theorem reject_node {R : Finset ℕ} (hp : ∀ p ∈ R, p.Prime ∧ p ≠ 2)
    (uniq : ∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
    {W M : ℚ} (hW : 0 ≤ W) (hbal : 2 ≤ W * ∏ p ∈ R, (1+1/(p:ℚ)))
    (hcost : (∑ q ∈ (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R, (fun q : ℕ => 2 / ((q:ℚ)-1)) q) ≤ M) (hM : M < 1)
    (checked : W < 2*(1-M)) : False := by
  have hmass (q : ℕ) (hq : q ∈ (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R) : 0 ≤ (fun q : ℕ => 2 / ((q:ℚ)-1)) q := by
    have hh : (1:ℚ) < q := by exact_mod_cast (hp q (Finset.mem_filter.mp hq).1).1.one_lt
    exact div_nonneg (by norm_num) (sub_nonneg.mpr hh.le)
  have hnprod : 0 ≤ ∏ q ∈ (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R, (1+(fun q : ℕ => 2 / ((q:ℚ)-1)) q) :=
    Finset.prod_nonneg (fun q hq => by linarith [hmass q hq])
  have hprod : (∏ q ∈ (fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R, (1+(fun q : ℕ => 2 / ((q:ℚ)-1)) q))*(1-M) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hcost 1) hnprod).trans
      (product_times_gap ((fun R : Finset ℕ => R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1) R) (fun q : ℕ => 2 / ((q:ℚ)-1)) hmass)
  have htwo := hbal.trans (mul_le_mul_of_nonneg_left (root_product hp uniq) hW)
  have h2 := mul_le_mul_of_nonneg_right htwo (sub_nonneg.mpr hM.le)
  rw [mul_assoc] at h2
  exact (not_lt_of_ge (h2.trans (by simpa using mul_le_mul_of_nonneg_left hprod hW))) checked
end Core19181Reflection

namespace Core19181MersenneTail
private theorem powers_separated {q r : ℕ} (hqr : q < r)
    (hq : ∃ b : ℕ, q + 1 = 2 ^ b) (hr : ∃ b : ℕ, r + 1 = 2 ^ b) :
    2 * (q + 1) ≤ r + 1 := by
  obtain ⟨b, hb⟩ := hq
  obtain ⟨e, he⟩ := hr
  have hbe : b < e := by
    by_contra h
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show e ≤ b by omega)
    omega
  have hh : 2 ^ (b + 1) ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) hbe
  rw [pow_succ, ← hb, ← he] at hh
  omega

/- The cutoff `x` need not be a power of two. For an empty set the estimate
still requires `x>2` so that the proposed upper bound is nonnegative. -/
theorem mersenne_tail (R : Finset ℕ) {x : ℕ} (hx : 2 < x)
    (hlo : ∀ q ∈ R, x ≤ q + 1) (hp : ∀ q ∈ R, ∃ b : ℕ, q + 1 = 2 ^ b) :
    ∑ q ∈ R, 2 / ((q : ℚ) - 1) ≤ 4 / ((x : ℚ) - 2) := by
  suffices main : ∀ (n : ℕ) (T : Finset ℕ) (y : ℕ), T.card = n → 2 < y →
      (∀ q ∈ T, y ≤ q + 1) → (∀ q ∈ T, ∃ b : ℕ, q + 1 = 2 ^ b) →
      ∑ q ∈ T, 2 / ((q : ℚ) - 1) ≤ 4 / ((y : ℚ) - 2) from
    main _ R x rfl hx hlo hp
  intro n
  induction n with
  | zero =>
    intro T y hcard hy _ _
    have hy' : (2 : ℚ) < y := by exact_mod_cast hy
    rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty]
    exact div_nonneg (by norm_num) (by linarith)
  | succ n ih =>
    intro T y hcard hy hmin hpure
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    let q := T.min' hne
    have hq : q ∈ T := Finset.min'_mem T hne
    have hnext : ∀ r ∈ T.erase q, 2 * (q + 1) ≤ r + 1 := by
      intro r hr
      have hrT := Finset.mem_of_mem_erase hr
      have hle : q ≤ r := Finset.min'_le T r hrT
      have hlt : q < r := lt_of_le_of_ne hle (Finset.ne_of_mem_erase hr).symm
      exact powers_separated hlt (hpure q hq) (hpure r hrT)
    have hyq := hmin q hq
    have hi := ih (T.erase q) (2 * (q + 1))
      (by rw [Finset.card_erase_of_mem hq, hcard]; rfl) (by omega) hnext
      (fun p hp => hpure p (Finset.mem_of_mem_erase hp))
    have hy' : (2 : ℚ) < y := by exact_mod_cast hy
    have hyq' : (y : ℚ) ≤ q + 1 := by exact_mod_cast hyq
    have hq' : (0 : ℚ) < q - 1 := by linarith
    have hhalf : 4 / (((2 * (q + 1) : ℕ) : ℚ) - 2) ≤ 2 / ((q : ℚ) - 1) := by
      push_cast
      rw [div_le_div_iff₀ (by linarith) hq']
      linarith
    rw [← Finset.add_sum_erase T _ hq]
    calc
      2 / ((q : ℚ) - 1) + ∑ r ∈ T.erase q, 2 / ((r : ℚ) - 1) ≤
          2 / ((q : ℚ) - 1) + 2 / ((q : ℚ) - 1) :=
        add_le_add le_rfl (hi.trans hhalf)
      _ = 4 / ((q : ℚ) - 1) := by ring
      _ ≤ 4 / ((y : ℚ) - 2) := by
        rw [div_le_div_iff₀ hq' (by linarith)]
        linarith

/- `E` enumerates a superset of the pure roots in the closed interval
`[N,H]`. Extra candidates, for instance pseudoprimes, may only increase
the mass if they are at least two. -/
theorem mersenne_interval_tail_of_cutoff (R E : Finset ℕ) {N H x : ℕ}
    (hx : 2 < x) (hN : ∀ q ∈ R, N ≤ q)
    (hp : ∀ q ∈ R, ∃ b : ℕ, q + 1 = 2 ^ b)
    (hE : ∀ q ∈ E, 2 ≤ q)
    (cover : ∀ q ∈ R, N ≤ q → q ≤ H → q ∈ E)
    (cutoff : ∀ q ∈ R, H < q → x ≤ q + 1) :
    ∑ q ∈ R, 2 / ((q : ℚ) - 1) ≤
      (∑ q ∈ E, 2 / ((q : ℚ) - 1)) + 4 / ((x : ℚ) - 2) := by
  have hsub : R.filter (fun q => q ≤ H) ⊆ E := by
    intro q hq
    obtain ⟨hr, hhi⟩ := Finset.mem_filter.mp hq
    exact cover q hr (hN q hr) hhi
  have hsmall : ∑ q ∈ R.filter (fun q => q ≤ H), 2 / ((q : ℚ) - 1) ≤
      ∑ q ∈ E, 2 / ((q : ℚ) - 1) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro q hq _
    have hq' : (2 : ℚ) ≤ q := by exact_mod_cast hE q hq
    exact div_nonneg (by norm_num) (by linarith)
  have hlarge := mersenne_tail (R.filter (fun q => ¬q ≤ H)) hx
    (fun q hq => cutoff q (Finset.mem_filter.mp hq).1 (lt_of_not_ge (Finset.mem_filter.mp hq).2))
    (fun q hq => hp q (Finset.mem_filter.mp hq).1)
  rw [← Finset.sum_filter_add_sum_filter_not R (fun q => q ≤ H)
    (fun q => 2 / ((q : ℚ) - 1))]
  exact add_le_add hsmall hlarge

/- In the doubling scan let `2^(j+1)` be the first power beyond `H+1`.
Only the lower bracket `2^j ≤ H+1` is needed for an upper bound. -/
theorem mersenne_interval_tail (R E : Finset ℕ) {N H j : ℕ}
    (hj : 1 ≤ j) (hprev : 2 ^ j ≤ H + 1) (hN : ∀ q ∈ R, N ≤ q)
    (hp : ∀ q ∈ R, ∃ b : ℕ, q + 1 = 2 ^ b)
    (hE : ∀ q ∈ E, 2 ≤ q)
    (cover : ∀ q ∈ R, N ≤ q → q ≤ H → q ∈ E) :
    ∑ q ∈ R, 2 / ((q : ℚ) - 1) ≤
      (∑ q ∈ E, 2 / ((q : ℚ) - 1)) + 4 / ((2 : ℚ) ^ (j + 1) - 2) := by
  have hx : 2 < 2 ^ (j + 1) := by
    have : (2 : ℕ) ^ 2 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hcut : ∀ q ∈ R, H < q → 2 ^ (j + 1) ≤ q + 1 := by
    intro q hq hH
    obtain ⟨b, hb⟩ := hp q hq
    have hjb : j < b := by
      by_contra h
      have : 2 ^ b ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [hb]
    exact Nat.pow_le_pow_right (by norm_num) hjb
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    mersenne_interval_tail_of_cutoff R E hx hN hp hE cover hcut
end Core19181MersenneTail

namespace Sparse139

theorem unique_consumers {D : ℕ} {R : Finset ℕ} (hr : ∀ r ∈ R, r.Prime ∧ r ≠ 2 ∧ ¬r ∣ D)
    (capacity : (∏ q ∈ R, (fun q : ℕ => ordCompl[2] (q+1)) q) ∣ D*∏ q ∈ R,q) : ∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q := by
  intro r hR p hp q hq hd he
  by_contra hne
  have hprime := (hr r hR).1
  have h2 : ¬2 ∣ r := fun h =>
    (hr r hR).2.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hprime).mp h).symm
  have hsub : ({p,q} : Finset ℕ) ⊆ R := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hp
    · rwa [Finset.mem_singleton.mp hx]
  have hpair : (fun q : ℕ => ordCompl[2] (q+1)) p*(fun q : ℕ => ordCompl[2] (q+1)) q ∣ ∏ v ∈ R,(fun q : ℕ => ordCompl[2] (q+1)) v := by
    have h := Finset.prod_dvd_prod_of_subset _ _ (fun q : ℕ => ordCompl[2] (q+1)) hsub
    simpa only [Finset.prod_pair hne] using h
  have rr : r*r ∣ D*∏ v ∈ R,v :=
    ((mul_dvd_mul (Nat.dvd_ordCompl_of_dvd_not_dvd hd h2)
      (Nat.dvd_ordCompl_of_dvd_not_dvd he h2)).trans hpair).trans capacity
  rw [← Finset.mul_prod_erase R (fun v : ℕ => v) hR,mul_left_comm] at rr
  have leftover := Nat.dvd_of_mul_dvd_mul_left hprime.pos rr
  rcases hprime.dvd_mul.mp leftover with h | h
  · exact (hr r hR).2.2 h
  · obtain ⟨v,hv,hdiv⟩ := (hprime.prime.dvd_finsetProd_iff (fun v:ℕ=>v)).mp h
    exact (Finset.ne_of_mem_erase hv) ((Nat.prime_dvd_prime_iff_eq hprime (hr v (Finset.mem_of_mem_erase hv)).1).mp hdiv).symm
end Sparse139

namespace CompositeNeutral

-- Neutral-layer path argument from @ubuwaits's fixed-core note, sections 5–6.
-- The R9 root-product and geometric-tail lemmas cover the entire group.

private theorem loss_window {x y b : ℚ} (hx : 16≤x) (hy : x≤y)
    (hb : (x+1)*b=x*y+1) :
    0<b ∧ y/b < 1+1/x ∧ 2*b/y<2*(1-4/(5*x)) := by
  have hx0 : 0<x := by linarith
  have hy0 : 0<y := by linarith
  have hb0 : 0<b := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0≤x+1) h
    linarith [mul_pos hx0 hy0]
  refine ⟨hb0,?_,?_⟩
  · have h := (div_lt_div_iff₀ hb0 hx0).mpr (show y*x < (x+1)*b by linarith)
    rwa [add_div,div_self hx0.ne'] at h
  · have hv : 5*x*b < (5*x-4)*y := by
      apply (mul_lt_mul_iff_right₀ (by linarith : 0<x+1)).mp
      calc
        (x+1)*(5*x*b) = 5*x*((x+1)*b) := by ring
        _ = 5*x*(x*y+1) := by rw [hb]
        _ < (x+1)*((5*x-4)*y) := by nlinarith [mul_nonneg (show 0≤x-16 by linarith) hy0.le]
    have h : b/y < (5*x-4)/(5*x) := (div_lt_div_iff₀ hy0 (by positivity)).mpr (by linarith)
    rw [sub_div,div_self (show 5*x≠0 by positivity)] at h
    simpa only [mul_div_assoc] using mul_lt_mul_of_pos_left h (by norm_num : 0<(2:ℚ))

private theorem root_cost {t : ℕ} (ht : 15≤t) (ho : Odd t) {T : Finset ℕ}
    (hp : ∀ q ∈ T, q.Prime) (floor : ∀ q ∈ T,2^t<q)
    (powers : ∀ q ∈ T, ∃ k : ℕ, q+1=2^k) :
    ∑ q ∈ T, 2/((q:ℚ)-1) ≤ 4/(5*(2:ℚ)^t) := by
  let x := 2^t
  have hx : 16≤x := (show 2^4≤2^t from Nat.pow_le_pow_right (by decide) (by omega))
  have h4 : 2^(t+2)=4*x := by dsimp only [x]; rw [pow_add]; ring
  have h16 : 2^(t+4)=16*x := by dsimp only [x]; rw [pow_add]; ring
  have shape (q : ℕ) (hq : q∈T) : q=4*x-1 ∨ 16*x≤q+1 := by
    obtain ⟨k,hk⟩ := powers q hq
    have prior : t<k := by
      by_contra! bad
      have := Nat.pow_le_pow_right (by decide : 0<2) bad
      have := floor q hq
      omega
    have mq : mersenne k=q := by unfold mersenne; omega
    have pk : k.Prime := Nat.Prime.of_mersenne (mq ▸ hp q hq)
    have ok := pk.odd_of_ne_two (by omega)
    by_cases h : k=t+2
    · rw [h,h4] at hk
      exact Or.inl (by omega)
    · have htodd := Nat.odd_iff.mp ho
      have hkodd := Nat.odd_iff.mp ok
      have hle : t+4≤k := by omega
      have := Nat.pow_le_pow_right (by decide : 0<2) hle
      exact Or.inr (by omega)
  have th := Core19181MersenneTail.mersenne_interval_tail_of_cutoff T {4*x-1}
    (N:=0) (H:=16*x-2) (x:=16*x) (by omega) (fun _ _ => Nat.zero_le _) powers
    (by intro q hq; have := Finset.mem_singleton.mp hq; omega)
    (by intro q hq _ hi; apply Finset.mem_singleton.mpr; rcases shape q hq with h|h <;> omega)
    (by intro q _ hi; omega)
  simp only [Finset.sum_singleton] at th
  have hxq : (16:ℚ)≤x := by exact_mod_cast hx
  have cast4 : ((4*x-1 : ℕ):ℚ) = 4*(x:ℚ)-1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [cast4] at th
  push_cast at th
  have small : 2/(4*(x:ℚ)-1-1)≤8/(15*x) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  have tail : 4/(16*(x:ℚ)-2)≤4/(15*x) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  have hx0 : (x:ℚ)≠0 := by linarith
  calc
    _ ≤ 8/(15*(x:ℚ))+4/(15*x) := th.trans (add_le_add small tail)
    _ = 4/(5*(x:ℚ)) := by field_simp; ring
    _ = _ := by simp [x]

/-- A neutral group for the layer (2^(m*t)+1)/(2^t+1) is impossible at odd t≥15. -/
theorem excluded {m t B : ℕ} {T : Finset ℕ} (ht : 15≤t) (ho : Odd t) (hm : 3 ≤ m)
    (hp : ∀ q ∈ T,q.Prime ∧ q≠2)
    (seed : 2^(m*t)+1=(2^t+1)*B)
    (hb : B*(∏ q ∈ T,ordCompl[2](q+1))=∏ q ∈ T,q)
    (gain : (B:ℚ)*(∏ q ∈ T,(1+1/(q:ℚ)))=(2:ℚ)^((m-1)*t)) : False := by
  let x : ℚ := 2^t
  let y : ℚ := 2^((m-1)*t)
  have hx : 16≤x := by
    change (2:ℚ)^4≤2^t
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hy : x≤y := by
    apply pow_le_pow_right₀ (by norm_num)
    exact Nat.le_mul_of_pos_left t (by omega)
  have idx : m*t=t+(m-1)*t := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
    simp [Nat.succ_mul,Nat.add_comm]
  have rel : (x+1)*(B:ℚ)=x*y+1 := by
    have s : (2:ℚ)^(m*t)+1=((2:ℚ)^t+1)*B := by exact_mod_cast seed
    rwa [idx,pow_add,eq_comm] at s
  obtain ⟨bpos,hi,checked⟩ := loss_window hx hy rel
  have y0 : y≠0 := by linarith
  have g : (∏ q ∈ T,(1+1/(q:ℚ)))=y/B := (eq_div_iff bpos.ne').mpr (by linarith [gain])
  have cap : (∏ q ∈ T,ordCompl[2](q+1))∣1*(∏ q ∈ T,q) := by
    rw [one_mul,← hb]
    exact dvd_mul_left _ _
  have un := Sparse139.unique_consumers (D:=1) (fun q hq =>
    ⟨(hp q hq).1,(hp q hq).2,fun hd => (hp q hq).1.ne_one (Nat.dvd_one.mp hd)⟩) cap
  have floor (q : ℕ) (hq : q∈T) : 2^t<q := by
    have rest : 1≤∏ r ∈ T.erase q,(1+1/(r:ℚ)) :=
      Finset.one_le_prod (fun r _ => NinthRouting.gain_one_le r)
    have lower : 1+1/(q:ℚ) ≤ ∏ r ∈ T,(1+1/(r:ℚ)) := by
      rw [← Finset.mul_prod_erase T (fun r : ℕ => 1+1/(r:ℚ)) hq]
      exact le_mul_of_one_le_right ((NinthRouting.gain_one_le q).trans' zero_le_one) rest
    rw [g] at lower
    have recip : 1/(q:ℚ)<1/x := by linarith
    have qq : 0<(q:ℚ) := by exact_mod_cast (hp q hq).1.pos
    have bound := (div_lt_div_iff₀ qq (by linarith : 0<x)).mp recip
    have yy : (2:ℚ)^t<q := by change x<(q:ℚ); linarith
    exact_mod_cast yy
  let L := T.filter fun q => ∀ r ∈ T, ¬r∣q+1
  have pure (q : ℕ) (hq : q∈L) : ∃ k : ℕ,q+1=2^k := by
    obtain ⟨hmem,hroot⟩ := Finset.mem_filter.mp hq
    obtain ⟨_,hodd,form⟩ := Core19181Capacity.root_form cap hp hmem hroot
    exact ⟨_,by simpa only [Nat.dvd_one.mp hodd,mul_one] using form⟩
  have cost := root_cost ht ho (fun q (hq : q∈L) => (hp q (Finset.mem_filter.mp hq).1).1)
    (fun q hq => floor q (Finset.mem_filter.mp hq).1) pure
  apply Core19181Reflection.reject_node hp un (W:=2*B/y) (M:=4/(5*x))
    (div_nonneg (by positivity) (by linarith)) _ cost _ checked
  · have eqn : (2*(B:ℚ)/y)*(∏ q ∈ T,(1+1/(q:ℚ))) = 2 := by
      calc _ = 2*((B:ℚ)*(∏ q ∈ T,(1+1/(q:ℚ))))/y := by ring
           _ = 2*y/y := by rw [gain]
           _ = 2 := by field_simp
    exact eqn.ge
  · exact (div_lt_iff₀ (by linarith : 0<5*x)).mpr (by linarith)

end CompositeNeutral

end Core1594323Support

open Core1594323Support

namespace Core2187Seed

theorem block_subset {a : ℕ} {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime)
    (E : (2^a+1)*(1+3^7)*(∏ p ∈ S, (p+1)) =
      2^(a+1)*(3^7)*(∏ p ∈ S,p)) :
    ({23,137,547} : Finset ℕ) ⊆ S := by
  have force (q : ℕ) (hpr : q.Prime) (h2 : q ≠ 2) (hc : ¬q ∣ (3^7 : ℕ))
      (hd : q ∣ (2^a+1)*(1+3^7)*(∏ p ∈ S, (p+1))) : q ∈ S := by
    rw [E] at hd
    rcases hpr.dvd_mul.mp hd with h|h
    · rcases hpr.dvd_mul.mp h with h|h
      · exact (h2 ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp (hpr.dvd_of_dvd_pow h))).elim
      · exact (hc h).elim
    · obtain ⟨r,hr,hdq⟩ := (Prime.dvd_finsetProd_iff hpr.prime _).mp h
      rwa [(Nat.prime_dvd_prime_iff_eq hpr (hp r hr)).mp hdq]
  have source (q : ℕ) (hpr : q.Prime) (h2 : q ≠ 2) (hc : ¬q ∣ (3^7 : ℕ))
      (hd : q ∣ (1+3^7 : ℕ)) : q ∈ S :=
    force q hpr h2 hc ((hd.mul_left _).mul_right _)
  have shift (r q : ℕ) (hr : r ∈ S) (hpr : q.Prime) (h2 : q ≠ 2)
      (hc : ¬q ∣ (3^7 : ℕ)) (hd : q ∣ r+1) : q ∈ S :=
    force q hpr h2 hc ((hd.trans (Finset.dvd_prod_of_mem (fun p => p+1) hr)).mul_left _)
  have h547 := source 547 (by norm_num1) (by decide) (by decide) (by decide)
  have h137 := shift 547 137 h547 (by norm_num1) (by decide) (by decide) (by decide)
  have h23 := shift 137 23 h137 (by norm_num1) (by decide) (by decide) (by decide)
  simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro h23 ⟨h137,h547⟩

theorem nat_balance {a : ℕ} {S : Finset ℕ}
    (E : (2^a+1)*(1+3^7)*(∏ p ∈ S, (p+1)) =
      2^(a+1)*(3^7)*(∏ p ∈ S,p))
    (hf : ({23,137,547} : Finset ℕ) ⊆ S) :
    let P := S \ {23,137,547}
    (2^a+1)*2^8*(∏ q ∈ P,(q+1)) = 2^(a+1)*243*(∏ q ∈ P,q) := by
  let F : Finset ℕ := {23,137,547}
  let P := S \ F
  change F ⊆ S at hf
  rw [← Finset.prod_sdiff hf (f := fun p => p+1),
      ← Finset.prod_sdiff hf (f := fun p => p)] at E
  change (2^a+1)*(1+3^7)*((∏ p ∈ P, (p+1))*(∏ p ∈ F, (p+1))) =
    2^(a+1)*(3^7)*((∏ p ∈ P,p)*(∏ p ∈ F,p)) at E
  rw [show (∏ p ∈ F, (p+1)) = 1814976 by decide,
      show (∏ p ∈ F,p) = 1723597 by decide] at E
  change (2^a+1)*2^8*(∏ p ∈ P, (p+1)) = 2^(a+1)*243*(∏ p ∈ P,p)
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 15512373)
  calc
    _ = (2^a+1)*(1+3^7)*((∏ p ∈ P, (p+1))*1814976) := by ring
    _ = 2^(a+1)*(3^7)*((∏ p ∈ P,p)*1723597) := E
    _ = _ := by ring

theorem residual_prime {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) :
    ∀ q ∈ S \ ({23,137,547} : Finset ℕ),
      q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({23,137,547} : Finset ℕ) := by
  intro q hq
  obtain ⟨hS,hF⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨h1,h2,h3⟩ := hp q hS
  exact ⟨h1,h2,h3,hF⟩

theorem residual_odd {a : ℕ} {P : Finset ℕ} (ha : 0 < a)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*2^8*(∏ q ∈ P,(q+1)) = 2^(a+1)*243*(∏ q ∈ P,q)) :
    (2^a+1)*(∏ q ∈ P,ordCompl[2] (q+1)) = 243*(∏ q ∈ P,q) := by
  have odd_map (A : Finset ℕ) (f : ℕ → ℕ) :
      ordCompl[2] (∏ q ∈ A, f q) = ∏ q ∈ A, ordCompl[2] (f q) := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert x A hx ih => simp only [Finset.prod_insert hx, Nat.ordCompl_mul, ih]
  have hd : 2 ∣ 2^a := dvd_pow_self _ ha.ne'
  have ho : ordCompl[2] (2^a+1) = 2^a+1 :=
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr (by omega))
  have hD : ordCompl[2] (243 : ℕ) = 243 :=
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr (by decide))
  have hprod : (∏ p ∈ P,ordCompl[2] p) = ∏ p ∈ P,p := by
    apply Finset.prod_congr rfl
    intro p h
    refine (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr ?_)
    exact fun hd => (hp p h).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hp p h).1).mp hd).symm
  simpa only [Nat.ordCompl_mul, Nat.ordCompl_self_pow Nat.prime_two, ho, hD, odd_map, hprod,
    mul_one, one_mul] using congrArg (fun x : ℕ => ordCompl[2] x) E

theorem residual_mass_exact {a : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, 0 < p)
    (E : (2^a+1)*2^8*(∏ q ∈ P,(q+1)) = 2^(a+1)*243*(∏ q ∈ P,q)) :
    (∏ q ∈ P,((q:ℚ)+1)/(q:ℚ)) = (2*243/((2:ℚ)^8))*((2:ℚ)^a/((2:ℚ)^a+1)) := by
  have hcast : ((2:ℚ)^a+1)*2^8*(∏ q ∈ P,((q:ℚ)+1)) =
      (2:ℚ)^(a+1)*243*(∏ q ∈ P,(q:ℚ)) := by
    simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat,
      Nat.cast_one] using congrArg (Nat.cast : ℕ → ℚ) E
  have hprod : (0:ℚ) < ∏ p ∈ P,(p:ℚ) := Finset.prod_pos fun q h => by exact_mod_cast hp q h
  rw [pow_succ (2 : ℚ) a] at hcast
  rw [Finset.prod_div_distrib]
  have ha : 0 < (2:ℚ)^a+1 := by positivity
  field_simp [hprod.ne',ha.ne']
  linear_combination hcast / 2

theorem residual_mass_lt {a : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, 0 < p)
    (E : (2^a+1)*2^8*(∏ q ∈ P,(q+1)) = 2^(a+1)*243*(∏ q ∈ P,q)) :
    (∏ q ∈ P,((q:ℚ)+1)/(q:ℚ)) < 2 / (256/243 : ℚ) := by
  rw [residual_mass_exact hp E]
  have h : (2:ℚ)^a / ((2:ℚ)^a+1) < 1 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  calc
    _ < (2*243/((2:ℚ)^8))*1 := mul_lt_mul_of_pos_left h (by positivity)
    _ = _ := by norm_num

theorem mass_add_inv {P : Finset ℕ} (hp : ∀ p ∈ P, 0 < p) :
    (∏ q ∈ P,(1+1/(q:ℚ))) = ∏ q ∈ P,((q:ℚ)+1)/(q:ℚ) := by
  apply Finset.prod_congr rfl
  intro q hq
  have hpos : (0:ℚ) < q := by exact_mod_cast hp q hq
  field_simp [hpos.ne']

theorem residual_mass_add_inv_lt {a : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, 0 < p)
    (E : (2^a+1)*2^8*(∏ q ∈ P,(q+1)) = 2^(a+1)*243*(∏ q ∈ P,q)) :
    (∏ q ∈ P,(1+1/(q:ℚ))) < 2 / (256/243 : ℚ) := by
  rw [mass_add_inv hp]
  exact residual_mass_lt hp E

/-- All initial data for the support partition and the finite small-exponent check. -/
theorem residual {a : ℕ} {S : Finset ℕ} (ha : 0 < a)
    (hp : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (E : (2^a+1)*(1+3^7)*(∏ p ∈ S, (p+1)) =
      2^(a+1)*(3^7)*(∏ p ∈ S,p)) :
    let F : Finset ℕ := {23,137,547}
    let P := S \ F
    F ⊆ S ∧ Disjoint P F ∧
      (∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ F) ∧
      (2^a+1)*2^8*(∏ q ∈ P,(q+1)) = 2^(a+1)*243*(∏ q ∈ P,q) ∧
      (2^a+1)*(∏ q ∈ P,ordCompl[2] (q+1)) = 243*(∏ q ∈ P,q) ∧
      (∏ q ∈ P,(1+1/(q:ℚ))) < 2 / (256/243 : ℚ) := by
  intro F P
  have hF : F ⊆ S := block_subset (fun p h => (hp p h).1) E
  have hdis : Disjoint P F := Finset.disjoint_left.mpr fun _ h => (Finset.mem_sdiff.mp h).2
  have hP := residual_prime hp
  have hnat := nat_balance E hF
  exact ⟨hF,hdis,hP,hnat,residual_odd ha (fun q h => ⟨(hP q h).1,(hP q h).2.1⟩) hnat,
    residual_mass_add_inv_lt (fun q h => (hP q h).1.pos) hnat⟩

/-- Counting the binary valuations in the stripped natural balance. -/
theorem binary_ledger {a : ℕ} {P : Finset ℕ} (ha : 0<a) (hp : ∀q∈P,q.Prime ∧ q≠2)
    (E : (2^a+1)*2^8*(∏q∈P,(q+1))=2^(a+1)*243*(∏q∈P,q)) :
    8+(∑q∈P,(q+1).factorization 2)=a+1 := by
  have hn : ∀p∈P,p≠0 := fun p h => (hp p h).1.ne_zero
  have hz : ∑q∈P,q.factorization 2=0 := Finset.sum_eq_zero fun q h =>
    Nat.factorization_eq_zero_of_not_dvd (fun d => (hp q h).2
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hp q h).1).mp d).symm)
  have ae : 2∣2^a := dvd_pow_self 2 ha.ne'
  have e0 : (2^a+1).factorization 2=0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
  have d0 : (243:ℕ).factorization 2=0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  have v := congrArg (fun x:ℕ => x.factorization 2) E
  change ((2^a+1)*2^8*(∏q∈P,(q+1))).factorization 2 =
    (2^(a+1)*243*(∏q∈P,q)).factorization 2 at v
  have sn : ∀q∈P,q+1≠0 := fun _ _ => by omega
  rw [Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr sn),
      Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr hn),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by decide)] at v
  simpa only [Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_prod_apply sn,Nat.factorization_prod_apply hn,hz,e0,d0,zero_add,add_zero] using v

theorem core_sum :
    (∏p∈(3^7:ℕ).primeFactors,(1+p^(3^7:ℕ).factorization p))=1+3^7 := by
  rw [Nat.primeFactors_prime_pow (by decide) Nat.prime_three,Finset.prod_singleton,
    Nat.factorization_pow_self Nat.prime_three]

theorem sigma {a:ℕ} (ha:0<a) :
    (∏p∈(2^a*3^7:ℕ).primeFactors,(1+p^(2^a*3^7:ℕ).factorization p))=(2^a+1)*(1+3^7) := by
  have e2 : (2:ℕ)^a≠0 := by positivity
  have e3 : (3:ℕ)^7≠0 := by decide
  rw [Nat.primeFactors_mul e2 e3,Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Nat.primeFactors_prime_pow (by decide) Nat.prime_three,Finset.singleton_union,
    Finset.prod_pair (by decide : (2:ℕ)≠3), Nat.factorization_mul e2 e3,
    Nat.prime_two.factorization_pow,Nat.prime_three.factorization_pow]
  simp only [Finsupp.add_apply,Finsupp.single_apply,if_true,
    if_neg (by decide : (2:ℕ)≠3),if_neg (by decide : (3:ℕ)≠2),zero_add,add_zero]
  rw [Nat.add_comm 1 (2^a)]

end Core2187Seed


namespace Core2187Mass

open Core19181Capacity Core19181Reflection Core19181MersenneTail

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
theorem excluded (nine : Bool) :
  let gain (R : Finset ℕ) : ℚ := ∏ p ∈ R, (1+1/(p:ℚ))
  let Eligible (q : ℕ) : Prop := q ∉ ({3,23,137,547} : Finset ℕ)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let initialL : List ℕ := if nine then [3,3] else [3]
  let target : ℚ := if nine then 9/8 else 3/2
  ∀ {R : Finset ℕ} (hp : ∀ q ∈ R,q.Prime ∧ q≠2)
      (he : ∀ q ∈ R,Eligible q) (hc : Capacity R initialL.prod)
      (hlo : target*(1-1/1152921504606846976) ≤ gain R)
      (hhi : gain R < target*(1+1/1152921504606846976)),
    False := by
  intro gain Eligible oddPart Capacity initialL target
  let coefficient : ℕ := if nine then 9223372036854775808 else 2305843009213693952
  let lin (B : ℕ) := coefficient * 2^B
  let low (D : ℕ) := 1152921504606846975*D
  let high (D : ℕ) := 1152921504606846977*D
  let invariant (B D : ℕ) (R : Finset ℕ) : Prop := low D*(∏ p ∈ R,p) ≤ lin B*(∏ p ∈ R,(p+1)) ∧ lin B*(∏ p ∈ R,(p+1)) < high D*(∏ p ∈ R,p)
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let Step := Sum Bool (Sum St (Hit × St × St))
  let proper (q d : ℕ) : Bool := decide (1 < d ∧ d < q ∧ q % d = 0)
  let trialPrimes : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,47,59,71,79,83,89,113,211,233,1447,1531,2239,2693]
  let screen (q : ℕ) : Bool := decide (Eligible q) && !(trialPrimes.any (proper q))
  let subProducts (L : List ℕ) : List ℕ := L.foldr (fun p (xs : List ℕ) => xs ++ xs.map (p * ·)) [1]
  let start (N t : ℕ) : ℕ := max 1 ((N/t).log2+1)
  let row (N t : ℕ) : List Hit := if 64*N+1 < 2*t then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if N ≤ q ∧ q ≤ 64*N ∧ screen q = true then some (q,t,b) else none
  let hits (N : ℕ) (L : List ℕ) : List Hit := (subProducts L).flatMap (row N)
  let label (L : List ℕ) (t : ℕ) : ℕ := (L.reverse.find? (fun p => t%p == 0)).getD 0
  let lower (N : ℕ) (L : List ℕ) (v : List Hit) (p : ℕ) : ℕ := v.foldl (fun a h => if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a) (64*N+1)
  let pick (x : Option Hit) (h : Hit) : Option Hit := match x with
    | none => some h
    | some prev => if h.1 < prev.1 then some h else x
  let firstHit (v : List Hit) : Option Hit := v.foldl pick none
  let debit (L : List ℕ) : ℕ → List ℕ := L.foldr (fun p (f : ℕ → List ℕ) t => if t%p=0 then f (t/p) else p::f t) (fun _ => [])
  let den (s : St) : ℕ := s.2.1.prod
  let cutoff (s : St) : ℕ := max s.1 ((lin s.2.2)/(high (den s)-lin s.2.2)+1)
  let scale : ℕ := 2^96
  let rounded (k d : ℕ) : ℕ := (k*scale+d-1)/d
  let tailPower (N : ℕ) : ℕ := 2^((64*N+1).log2+1)
  let mersenneCost (N : ℕ) : ℕ := ((row N 1).map (fun h => rounded 2 (h.1-1))).sum + rounded 4 (tailPower N-2)
  let totalCost (N : ℕ) (L : List ℕ) (hs : List Hit) : ℕ := mersenneCost N + (L.map (fun p => rounded 2 (lower N L hs p-1))).sum
  let below (s : St) (m : ℕ) : Bool := decide (lin s.2.2*scale < low (den s)*(scale-m))
  let skip (s : St) (q : ℕ) : St := (q+1,s.2.1,s.2.2)
  let take (s : St) (r : Hit) : St := (r.1+1,debit s.2.1 r.2.1 ++ [r.1],s.2.2+r.2.2)
  let step (s : St) : Step := if high (den s) ≤ lin s.2.2 then .inl true else
      let N := cutoff s
      let v := hits N s.2.1
      if below s (totalCost N s.2.1 v) then .inl false else
        match firstHit v with
        | none => .inr (.inl (skip s (64*N)))
        | some h => .inr (.inr (h,skip s h.1,take s h))
  let accepted (k : ℕ) : St → Bool := Nat.rec (motive := fun _ => St → Bool) (fun _ => false) (fun _ recurse s =>
      match step s with
      | .inl _ => true
      | .inr (.inl v) => recurse v
      | .inr (.inr (_,v,w)) => recurse v && recurse w) k
  let roots (R : Finset ℕ) : Finset ℕ := R.filter fun q => ∀ r ∈ R, ¬ r ∣ q+1
  let mass (q : ℕ) : ℚ := 2/((q:ℚ)-1)
  let lowerStep (L : List ℕ) (p a : ℕ) (h : Hit) : ℕ := if h.2.1 ≠ 1 ∧ label L h.2.1 = p then min a h.1 else a
  let StateBalance (B D : ℕ) (R : Finset ℕ) : Prop := invariant B D R
  let Model (s : St) (R : Finset ℕ) : Prop := StateBalance s.2.2 s.2.1.prod R ∧ Capacity R s.2.1.prod ∧
    (∀ p ∈ R, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ s.2.1, p.Prime ∧ p ≠ 2) ∧
    (∀ p ∈ s.2.1, p ∉ R) ∧ (∀ p ∈ R, Eligible p) ∧
    (∀ p ∈ R, s.1 ≤ p) ∧ 3 ≤ s.1 ∧
    (∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q)
  let AtMost (x : Option Hit) (b : ℕ) : Prop := ∃ r, x = some r ∧ r.1 ≤ b

  have take_interval {B D q t D' b : ℕ} {R : Finset ℕ} (E : invariant B D R)
      (hq : q ∈ R) (ht : 0 < t) (hform : q+1 = 2^b*t) (hD : D=t*D') :
      invariant (B+b) (D'*q) (R.erase q) := by
    have EQ (f : ℕ) : t*((f*(D'*q))*(∏ p ∈ R.erase q,p)) = f*D*(∏ p ∈ R,p) := by
      rw [hD,← Finset.mul_prod_erase R (fun r : ℕ => r) hq]
      ac_rfl
    have EC : t*(lin (B+b)*(∏ p ∈ R.erase q,(p+1))) = lin B*(∏ p ∈ R,(p+1)) := by
      rw [← Finset.mul_prod_erase R (fun r : ℕ => r+1) hq,hform]
      simp only [lin,pow_add]
      ac_rfl
    constructor
    · exact Nat.le_of_mul_le_mul_left (c := t) (by rw [EC]; exact (EQ _).trans_le E.1) ht
    · apply Nat.lt_of_mul_lt_mul_left (a := t)
      rw [EC]
      exact E.2.trans_eq (EQ _).symm
  have residual_le (R : Finset ℕ) : (∏ p ∈ R,p) ≤ ∏ p ∈ R,(p+1) := Finset.prod_le_prod' (fun p _ => Nat.le_succ p)
  have state_head {B D : ℕ} {R : Finset ℕ} (E : invariant B D R) : lin B < high D := by
    by_contra! h
    exact (not_lt_of_ge (Nat.mul_le_mul h (residual_le R))) E.2
  have cutoff_floor {B D : ℕ} {R : Finset ℕ} (E : invariant B D R) {p : ℕ} (hp : p ∈ R) :
      (lin B)/(high D-lin B)+1 ≤ p := by
    have hd := state_head E
    have e := E.2
    rw [← Finset.mul_prod_erase R (fun r => r+1) hp,
      ← Finset.mul_prod_erase R (fun r : ℕ => r) hp] at e
    have h : lin B*(p+1) < high D*p := by
      by_contra! hn
      apply (not_lt_of_ge ?_) e
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul hn (residual_le (R.erase p))
    have hg : lin B*(p+1) = lin B*p+lin B := by ring
    have hg' : high D*p = lin B*p + p*(high D-lin B) := by
      have hsum : lin B+(high D-lin B) = high D := by omega
      calc _ = (lin B+(high D-lin B))*p := congrArg (·*p) hsum.symm
           _ = _ := by ring
    apply Nat.succ_le_of_lt
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    omega
  have gain_cross {R : Finset ℕ} (hp : ∀ p ∈ R, 0 < p) :
      gain R * (∏ p ∈ R,(p:ℚ)) = ∏ p ∈ R,((p:ℚ)+1) := by
    dsimp only [gain]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p h
    have hq : (p:ℚ) ≠ 0 := by exact_mod_cast (hp p h).ne'
    field_simp
  have lower_gain {B D : ℕ} {R : Finset ℕ} (E : invariant B D R) (hD : 0 < D)
      (hp : ∀ p ∈ R, 0 < p) : (2 : ℚ) ≤ (2*lin B/(low D:ℚ))*gain R := by
    have hL : (0:ℚ)<(low D:ℚ) := by exact_mod_cast (Nat.mul_pos (by decide : 0<1152921504606846975) hD)
    have hP : (0:ℚ)<∏ p ∈ R,(p:ℚ) := Finset.prod_pos fun p h => by exact_mod_cast hp p h
    have h1 : (low D:ℚ)*(∏ p ∈ R,(p:ℚ)) ≤ (lin B:ℚ)*(∏ p ∈ R,((p:ℚ)+1)) := by
      have z := (Nat.cast_le (α := ℚ)).mpr E.1
      simpa only [Nat.cast_mul,Nat.cast_prod,Nat.cast_add,Nat.cast_one] using z
    rw [← gain_cross hp] at h1
    have hx : (low D:ℚ) ≤ (lin B:ℚ)*gain R := by
      apply le_of_mul_le_mul_right ?_ hP
      simpa only [mul_assoc] using h1
    rw [div_mul_eq_mul_div,le_div_iff₀ hL]
    linarith
  have checked_below {B D scale m : ℕ} (hs : 0 < scale)
      (E : lin B*scale < low D*(scale-m)) :
      m < scale ∧ 2*(lin B:ℚ)/(low D:ℚ) < 2*(1-(m:ℚ)/(scale:ℚ)) := by
    have hm : m < scale := by
      by_contra! hz
      rw [Nat.sub_eq_zero_of_le hz,mul_zero] at E
      omega
    have hd : 0 < low D := by
      by_contra! h
      rw [show low D = 0 by omega,zero_mul] at E
      omega
    have hq : (lin B:ℚ)*(scale:ℚ)<(low D:ℚ)*((scale:ℚ)-(m:ℚ)) := by
      have h := (show ((lin B*scale:ℕ):ℚ)<((low D*(scale-m):ℕ):ℚ) from by exact_mod_cast E)
      simpa only [Nat.cast_mul,Nat.cast_sub hm.le] using h
    refine ⟨hm,?_⟩
    have hd' : 0<(low D:ℚ) := by exact_mod_cast hd
    have hs' : 0<(scale:ℚ) := by exact_mod_cast hs
    apply (div_lt_iff₀ hd').mpr
    apply (lt_of_mul_lt_mul_right _ hs'.le)
    field_simp [hs'.ne']
    linarith
  have debit_prod (L : List ℕ) (t : ℕ) (hL : ∀ p ∈ L, Nat.Prime p)
      (ht : t ∣ L.prod) : L.prod = t * (debit L t).prod := by
    induction L generalizing t with
    | nil =>
      have ht' : t = 1 := Nat.dvd_one.mp (by simpa using ht)
      simp [ht',debit]
    | cons p ps ih =>
      have hp := hL p List.mem_cons_self
      have hps : ∀ q ∈ ps, Nat.Prime q := fun q hq => hL q (List.mem_cons_of_mem _ hq)
      have deq (a : ℕ) : debit (p::ps) a =
          (if a%p=0 then debit ps (a/p) else p::debit ps a) := rfl
      rw [List.prod_cons] at ht ⊢
      by_cases h : p ∣ t
      · obtain ⟨v,rfl⟩ := h
        have hdiv : p ∣ p*v := dvd_mul_right p v
        have hv : v ∣ ps.prod := Nat.dvd_of_mul_dvd_mul_left hp.pos ht
        have hv' : (p*v)/p = v := by
          apply Nat.eq_of_mul_eq_mul_left hp.pos
          rw [mul_comm p ((p*v)/p),Nat.div_mul_cancel hdiv]
        have hind : ps.prod = v*(debit ps v).prod := by apply ih <;> assumption
        rw [deq,if_pos (Nat.mod_eq_zero_of_dvd hdiv),hv',hind]
        ring
      · have hcop := ((Nat.Prime.coprime_iff_not_dvd hp).mpr h).symm
        have hv : t ∣ ps.prod := Nat.Coprime.dvd_of_dvd_mul_right hcop (by simpa [mul_comm] using ht)
        have hn : ¬ t%p = 0 := fun hz => h (Nat.dvd_of_mod_eq_zero hz)
        have hind : ps.prod = t*(debit ps t).prod := by apply ih <;> assumption
        rw [deq,if_neg hn,List.prod_cons,hind]
        ring
  have mem_of_mem_debit {L : List ℕ} {t p : ℕ} (h : p ∈ debit L t) : p ∈ L := by
    induction L generalizing t with
    | nil => simp [debit] at h
    | cons a xs ih =>
      have deq : debit (a::xs) t =
          (if t%a=0 then debit xs (t/a) else a::debit xs t) := rfl
      by_cases he : t%a=0
      · apply List.mem_cons_of_mem
        apply ih (t := t/a)
        simpa only [deq,if_pos he] using h
      · rw [deq,if_neg he,List.mem_cons] at h
        rcases h with ha | hx
        · exact List.mem_cons.mpr (Or.inl ha)
        · exact List.mem_cons_of_mem _ (ih (t := t) hx)
  have rounded_upper {k d : ℕ} (hd : 0 < d) :
      (k : ℚ)/d ≤ (rounded k d : ℚ)/scale := by
    have hpos : (0:ℚ) < (scale:ℚ) := by norm_num [scale]
    apply (div_le_div_iff₀ (by exact_mod_cast hd) hpos).mpr
    have hnat : k*scale ≤ d*rounded k d := by
      unfold rounded
      have h1 := Nat.div_add_mod (k*scale+d-1) d
      have h2 := Nat.mod_lt (k*scale+d-1) hd
      omega
    exact_mod_cast (hnat.trans_eq (Nat.mul_comm _ _))
  have lowerWalk_top (L : List ℕ) (p : ℕ) (v : List Hit) (a : ℕ) :
      v.foldl (lowerStep L p) a ≤ a := by
    induction v generalizing a with
    | nil => exact le_rfl
    | cons h v ih =>
      apply (ih (lowerStep L p a h)).trans
      by_cases e : h.2.1 ≠ 1 ∧ label L h.2.1 = p
      · simpa only [lowerStep,if_pos e] using min_le_left a h.1
      · simp [lowerStep,e]
  have lower_le_cap (N : ℕ) (L : List ℕ) (v : List Hit) (p : ℕ) :
      lower N L v p ≤ 64*N+1 := lowerWalk_top L p v _
  have lowerWalk_hit (L : List ℕ) (p : ℕ) (v : List Hit) (a : ℕ) {r : Hit}
      (hr : r ∈ v) (e : r.2.1 ≠ 1 ∧ label L r.2.1 = p) :
      v.foldl (lowerStep L p) a ≤ r.1 := by
    induction v generalizing a with
    | nil => simp at hr
    | cons h v ih =>
      rcases List.mem_cons.mp hr with hr | hr
      · subst h
        apply (lowerWalk_top L p v (lowerStep L p a r)).trans
        simpa only [lowerStep,if_pos e] using min_le_right a r.1
      · exact ih (lowerStep L p a h) hr
  have lower_le_hit {N : ℕ} {L : List ℕ} {v : List Hit} {r : Hit}
      (hr : r ∈ v) (e : r.2.1 ≠ 1) :
      lower N L v (label L r.2.1) ≤ r.1 := lowerWalk_hit L _ v _ hr ⟨e,rfl⟩
  have lowerWalk_floor (L : List ℕ) (p : ℕ) (v : List Hit) (a b : ℕ)
      (ha : b ≤ a) (hv : ∀ r ∈ v, b ≤ r.1) : b ≤ v.foldl (lowerStep L p) a := by
    induction v generalizing a with
    | nil => exact ha
    | cons h v ih =>
      apply ih (lowerStep L p a h)
      · by_cases e : h.2.1 ≠ 1 ∧ label L h.2.1 = p
        · simpa only [lowerStep,if_pos e] using le_min ha (hv h List.mem_cons_self)
        · simpa only [lowerStep,if_neg e] using ha
      · exact fun r hr => hv r (List.mem_cons_of_mem _ hr)
  have lower_range {N : ℕ} {L : List ℕ} {v : List Hit} (p : ℕ)
      (hv : ∀ r ∈ v, N ≤ r.1) : N ≤ lower N L v p := lowerWalk_floor L p v _ _ (by omega) hv
  have prime_mem_of_dvd_list {p : ℕ} (hp : p.Prime) {L : List ℕ}
      (hL : ∀ d ∈ L, d.Prime) (hd : p ∣ L.prod) : p ∈ L := by
    induction L with
    | nil => exact (hp.ne_one (Nat.dvd_one.mp hd)).elim
    | cons d ds ih =>
      rw [List.prod_cons] at hd
      rcases hp.dvd_mul.mp hd with h | h
      · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp
          (hL d List.mem_cons_self)).mp h))
      · exact List.mem_cons_of_mem _ (ih (fun e he => hL e (List.mem_cons_of_mem _ he)) h)
  have find_donor (v : List ℕ) (t : ℕ) (hd : ∃ p ∈ v, p ∣ t) :
      ∃ p ∈ v, p ∣ t ∧ v.find? (fun p => t%p == 0) = some p := by
    induction v with
    | nil =>
      obtain ⟨p,hm,_⟩ := hd
      simp at hm
    | cons p ps ih =>
      by_cases e : p ∣ t
      · refine ⟨p,List.mem_cons_self,e,?_⟩
        simp [List.find?,Nat.mod_eq_zero_of_dvd e]
      · obtain ⟨d,hd,he⟩ := hd
        rcases List.mem_cons.mp hd with h | h
        · subst d
          exact (e he).elim
        · obtain ⟨s,hm,hs,hf⟩ := ih ⟨d,h,he⟩
          refine ⟨s,List.mem_cons_of_mem _ hm,hs,?_⟩
          have hz : ¬ t%p = 0 := fun hh => e (Nat.dvd_of_mod_eq_zero hh)
          have hb : (t % p == 0) = false := by simpa using hz
          simpa only [List.find?,hb] using hf
  have label_dvd_mem {t : ℕ} {L : List ℕ} (hne : t ≠ 1) (hd : t ∣ L.prod)
      (hp : ∀ p ∈ L, Nat.Prime p) : label L t ∈ L ∧ label L t ∣ t := by
    have hm := prime_mem_of_dvd_list (Nat.minFac_prime hne) hp ((Nat.minFac_dvd t).trans hd)
    obtain ⟨p,hp',hd',hf⟩ := find_donor L.reverse t
      ⟨t.minFac,by simpa using hm,Nat.minFac_dvd t⟩
    have hl : label L t = p := by simp [label,hf]
    rw [hl]
    exact ⟨by simpa using hp',hd'⟩
  have divisor_sublist {L : List ℕ} {d : ℕ}
      (hprime : ∀ p ∈ L, Nat.Prime p) (hd : d ∣ L.prod) :
      ∃ S : List ℕ, S.Sublist L ∧ S.prod = d ∧ d ∈ subProducts L := by
    induction L generalizing d with
    | nil =>
      have hone : d = 1 := Nat.dvd_one.mp (by simpa using hd)
      subst d
      exact ⟨[], .slnil, rfl, by simp [subProducts]⟩
    | cons p ps ih =>
      have hp : Nat.Prime p := hprime p (by simp)
      have hps : ∀ r ∈ ps, Nat.Prime r := fun r hr => hprime r (by simp [hr])
      change d ∣ p * ps.prod at hd
      by_cases hpd : p ∣ d
      · obtain ⟨e, rfl⟩ := hpd
        obtain ⟨S,hS,hprod,hrow⟩ :=
          ih hps (Nat.dvd_of_mul_dvd_mul_left hp.pos hd)
        refine ⟨p :: S, ?_, by simpa [hprod], ?_⟩
        · first | exact .cons_cons p hS | exact .cons₂ p hS
        · change p * e ∈ subProducts ps ++ (subProducts ps).map (p * ·)
          exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨e,hrow,rfl⟩))
      · have hd' : d ∣ ps.prod :=
          (hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hd
        obtain ⟨S,hS,hprod,hrow⟩ := ih hps hd'
        refine ⟨S,.cons p hS,hprod,?_⟩
        change d ∈ subProducts ps ++ (subProducts ps).map (p * ·)
        exact List.mem_append.mpr (Or.inl hrow)
  have exponent_in_row {N q b t : ℕ} (ht : 0 < t) (hb : 1 ≤ b)
      (heq : q + 1 = 2 ^ b * t) (hlo : N ≤ q) (hhi : q ≤ 64 * N) :
      ∃ j ∈ List.range 7, start N t + j = b := by
    have hquot : N / t < 2 ^ b := (Nat.div_lt_iff_lt_mul ht).mpr (by omega)
    have hstart_eq : start N t = Nat.log 2 (N / t) + 1 := by
      dsimp only [start]
      rw [Nat.log2_eq_log_two, max_eq_right (by omega)]
    have hstart_le : start N t ≤ b := by
      rw [hstart_eq]
      by_cases hz : N / t = 0
      · simpa [hz] using hb
      · have := Nat.log_lt_of_lt_pow hz hquot
        omega
    have hfirst : N < 2 ^ start N t * t := by
      apply (Nat.div_lt_iff_lt_mul ht).mp
      rw [hstart_eq]
      exact Nat.lt_pow_succ_log_self (by decide) _
    have hlast : b < start N t + 7 := by
      by_contra! h
      have hbig := Nat.mul_le_mul_right t
        (Nat.pow_le_pow_right (by decide : 0 < 2) h)
      have hscale : 2 ^ (start N t + 7) * t = 128 * (2 ^ start N t * t) := by
        rw [pow_add]
        ring
      rw [hscale, ← heq] at hbig
      omega
    refine ⟨b - start N t, List.mem_range.mpr (by omega), by omega⟩
  have proper_prime {q : ℕ} (hq : Nat.Prime q) (d : ℕ) : proper q d = false := by
    have h : ¬ (1 < d ∧ d < q ∧ q % d = 0) := by
      rintro ⟨hd,hdq,hm⟩
      exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hm) hd hdq hq
    exact decide_eq_false h
  have screen_prime {q : ℕ} (hq : Nat.Prime q) (he : Eligible q) :
      screen q = true := by
    have hany : trialPrimes.any (proper q) = false :=
      List.any_eq_false.mpr (fun d _ h => Bool.false_ne_true ((proper_prime hq d).symm.trans h))
    simp only [screen,decide_eq_true he,hany,Bool.not_false,Bool.and_self]
  have mem_row_of_form {N q b t : ℕ} (ht : 0 < t) (hb : 1 ≤ b)
      (heq : q + 1 = 2 ^ b * t) (hlo : N ≤ q) (hhi : q ≤ 64 * N)
      (hs : screen q = true) : (⟨q,t,b⟩ : Hit) ∈ row N t := by
    obtain ⟨j,hj,hjb⟩ := exponent_in_row ht hb heq hlo hhi
    have hpow : 2 ≤ 2 ^ b := by
      simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hb)
    have hmul := Nat.mul_le_mul_right t hpow
    have hguard : ¬64*N+1 < 2*t := by omega
    have hq : 2^b*t-1 = q := by omega
    simp only [row, if_neg hguard]
    apply List.mem_filterMap.mpr
    refine ⟨j,hj,?_⟩
    try dsimp only
    rw [hjb, hq]
    simp [hlo, hhi, hs]
  have root_mem_hits {R : Finset ℕ} {L : List ℕ} {q N : ℕ}
      (hcap : Capacity R L.prod)
      (hR : ∀ r ∈ R, r.Prime ∧ r ≠ 2) (hL : ∀ p ∈ L, Nat.Prime p)
      (hq : q ∈ R) (hroot : ∀ r ∈ R, ¬r ∣ q+1) (he : Eligible q)
      (hlo : N ≤ q) (hhi : q ≤ 64*N) :
      (⟨q,oddPart q,(q+1).factorization 2⟩ : Hit) ∈ hits N L := by
    obtain ⟨hb,hd,hform⟩ := root_form hcap hR hq hroot
    obtain ⟨_,_,_,ht⟩ := divisor_sublist hL hd
    have hp : 0 < oddPart q := Nat.ordCompl_pos 2 (by omega : q+1 ≠ 0)
    exact List.mem_flatMap.mpr ⟨_,ht,
      mem_row_of_form hp hb hform hlo hhi (screen_prime (hR q hq).1 he)⟩
  have subProduct_closed {L : List ℕ} {t : ℕ} {P : ℕ → Prop}
      (hone : P 1) (hmul : ∀ x y, P x → P y → P (x*y))
      (hL : ∀ p ∈ L, P p) (ht : t ∈ subProducts L) : P t := by
    induction L generalizing t with
    | nil =>
      have he : t = 1 := by simpa [subProducts] using ht
      simpa only [he] using hone
    | cons p L ih =>
      have htail : ∀ r ∈ L, P r := fun r hr => hL r (List.mem_cons_of_mem _ hr)
      change t ∈ subProducts L ++ (subProducts L).map (p * ·) at ht
      rcases List.mem_append.mp ht with hx | hx
      · exact ih htail hx
      · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
        exact hmul p u (hL p (by simp)) (ih htail hu)
  have row_spec {N t : ℕ} {h : Hit} (ht : 0 < t) (hr : h ∈ row N t) :
      N ≤ h.1 ∧ h.1 ≤ 64*N ∧ h.2.1=t ∧ 1 ≤ h.2.2 ∧ h.1+1=2^h.2.2*t := by
    dsimp only [row] at hr
    split at hr
    · simp at hr
    · obtain ⟨j,_,hj⟩ := List.mem_filterMap.mp hr
      try dsimp only at hj
      split at hj
      next hwin =>
        have he := Option.some.inj hj
        subst h
        have hb : 1 ≤ start N t + j := by dsimp only [start]; omega
        have hpos := Nat.mul_pos (Nat.two_pow_pos (start N t+j)) ht
        exact ⟨hwin.1,hwin.2.1,rfl,hb,by dsimp only; omega⟩
      next _ => simp at hj
  have hits_spec {N : ℕ} {L : List ℕ} {h : Hit}
      (hpos : ∀ p ∈ L, 0 < p) (hh : h ∈ hits N L) :
      N ≤ h.1 ∧ h.1 ≤ 64*N ∧ h.2.1 ∈ subProducts L ∧ 1 ≤ h.2.2 ∧
        h.1+1 = 2^h.2.2*h.2.1 := by
    obtain ⟨t,ht,hr⟩ := List.mem_flatMap.mp hh
    have htpos : 0 < t := subProduct_closed (by decide : 0 < 1)
      (fun _ _ => Nat.mul_pos) hpos ht
    obtain ⟨hlo,hhi,ho,hb,hform⟩ := row_spec htpos hr
    exact ⟨hlo,hhi,by simpa only [ho] using ht,hb,by simpa only [ho] using hform⟩
  have hits_canonical {N : ℕ} {L : List ℕ} {h : Hit}
      (hL : ∀ p ∈ L, p.Prime ∧ p ≠ 2) (hh : h ∈ hits N L) :
      h.2.1 = oddPart h.1 ∧ h.2.2 = (h.1+1).factorization 2 := by
    obtain ⟨_,_,ht,_,hform⟩ := hits_spec (fun p hp => (hL p hp).1.pos) hh
    have hn : ¬ 2 ∣ h.2.1 := subProduct_closed (by decide : ¬ 2 ∣ (1:ℕ))
      (fun _ _ => Nat.prime_two.not_dvd_mul)
      (fun p hp hd => (hL p hp).2
        ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hL p hp).1).mp hd).symm) ht
    have ht0 : h.2.1 ≠ 0 := fun hz => hn (by simp [hz])
    have hv : (h.1+1).factorization 2 = h.2.2 := by
      rw [hform, Nat.factorization_mul (pow_ne_zero _ (by decide)) ht0,
        Finsupp.add_apply, Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hn, add_zero]
    refine ⟨Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos h.2.2) ?_,hv.symm⟩
    calc 2^h.2.2*h.2.1 = h.1+1 := hform.symm
         _ = 2^h.2.2*oddPart h.1 := by
           rw [← hv]
           exact (Nat.ordProj_mul_ordCompl_eq_self (h.1+1) 2).symm
  have ledger_pos {L : List ℕ} (hp : ∀ p ∈ L, Nat.Prime p) : 0 < L.prod := by
    induction L with
    | nil => simp
    | cons a L ih =>
      exact Nat.mul_pos (hp a (by simp)).pos (ih (fun p h => hp p (by simp [h])))
  have ledger_count {p : ℕ} (L : List ℕ) (hp : ∀ a ∈ L, Nat.Prime a) :
      L.prod.factorization p = L.count p := by
    induction L with
    | nil => simp
    | cons a L ih =>
      have ha := hp a (by simp)
      have hr : ∀ z ∈ L, Nat.Prime z := fun z hz => hp z (by simp [hz])
      have hf : a.factorization = Finsupp.single a 1 := ha.factorization
      rw [List.prod_cons, Nat.factorization_mul ha.ne_zero (ledger_pos hr).ne',
        Finsupp.add_apply, hf, ih hr]
      by_cases h : a = p
      · subst p
        simp [List.count_cons, Nat.add_comm]
      · simp [Finsupp.single_apply, List.count_cons, h, Ne.symm h]
  have ledger_sum (D : Finset ℕ) (w : ℕ → ℕ) (L : List ℕ)
      (inc : ∀ p ∈ L, p ∈ D) :
      (∑ p ∈ D, L.count p * w p) = (L.map w).sum := by
    induction L with
    | nil => simp
    | cons a L ih =>
      have ha := inc a (by simp)
      have hr : ∀ p ∈ L, p ∈ D := fun p h => inc p (by simp [h])
      have atom (p : ℕ) : (a :: L).count p * w p =
          (if p = a then w a else 0) + L.count p * w p := by
        by_cases h : p = a
        · subst p
          simp [List.count_cons, Nat.add_mul, Nat.add_comm]
        · simp [List.count_cons, h, Ne.symm h]
      rw [Finset.sum_congr rfl (fun p _ => atom p), Finset.sum_add_distrib, ih hr]
      simp [ha]
  have covered_sum (Q : Finset ℕ) (v : List ℕ) (w : ℕ → ℕ)
      (inc : ∀ q ∈ Q, q ∈ v) :
      ∑ q ∈ Q, w q ≤ (v.map w).sum := by
    have sub : Q ⊆ v.toFinset := fun q hq => List.mem_toFinset.mpr (inc q hq)
    calc
      ∑ q ∈ Q, w q ≤ ∑ q ∈ Q, v.count q * w q := by
        apply Finset.sum_le_sum
        intro q hq
        have hc : 0 < v.count q := List.count_pos_iff.mpr (inc q hq)
        simpa only [one_mul] using Nat.mul_le_mul_right (w q) (show 1 ≤ v.count q from hc)
      _ ≤ ∑ q ∈ v.toFinset, v.count q * w q :=
        Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
      _ = _ := ledger_sum v.toFinset w v (fun p h => List.mem_toFinset.mpr h)
  have atom_bound {q m : ℕ} (hm : 2 ≤ m) (hmq : m ≤ q) :
      mass q ≤ (rounded 2 (m-1) : ℚ) / scale := by
    have hm' : (2 : ℚ) ≤ m := by exact_mod_cast hm
    have hmq' : (m : ℚ) ≤ q := by exact_mod_cast hmq
    calc
      mass q ≤ 2 / ((m : ℚ)-1) := by
        dsimp only [mass]
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
      _ ≤ _ := by
        simpa only [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, Nat.cast_ofNat] using
          (rounded_upper (k:=2) (d:=m-1) (by omega))
  have pure_cost {N : ℕ} (Q : Finset ℕ) (hN : 2 ≤ N)
      (hfloor : ∀ q ∈ Q, N ≤ q) (hpow : ∀ q ∈ Q, ∃ b : ℕ, q+1 = 2^b)
      (coverage : ∀ q ∈ Q, q ≤ 64*N → q ∈ (row N 1).map (fun t : Hit => t.1)) :
      ∑ q ∈ Q, mass q ≤ (mersenneCost N : ℚ)/scale := by
    let E := Q.filter (fun q => q ≤ 64*N)
    let j := (64*N+1).log2
    have hj : 1 ≤ j := by
      dsimp only [j]
      rw [Nat.log2_eq_log_two]
      apply Nat.le_log_of_pow_le (by decide)
      simpa using (show 2 ≤ 64*N+1 by omega)
    have hprev : 2^j ≤ 64*N+1 := by
      dsimp only [j]
      rw [Nat.log2_eq_log_two]
      exact Nat.pow_log_le_self 2 (by omega)
    have hE : ∀ q ∈ E, 2 ≤ q := fun q hq => hN.trans (hfloor q (Finset.mem_filter.mp hq).1)
    have hs := mersenne_interval_tail Q E hj hprev hfloor hpow hE
      (fun q hq _ hhi => Finset.mem_filter.mpr ⟨hq,hhi⟩)
    let w := fun q : ℕ => rounded 2 (q-1)
    have hcnt := covered_sum E ((row N 1).map (fun t : Hit => t.1)) w
      (fun q hq => coverage q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2)
    have hsumNat : (∑ q ∈ E, w q) ≤ ((row N 1).map (fun r => rounded 2 (r.1-1))).sum := by
      simpa [w, List.map_map, Function.comp_def] using hcnt
    have hscale : (0 : ℚ) < scale := by norm_num [scale]
    have hlo : ∑ q ∈ E, mass q ≤
        (((row N 1).map (fun r => rounded 2 (r.1-1))).sum : ℚ)/scale := calc
      _ ≤ ∑ q ∈ E, (w q : ℚ)/scale :=
        Finset.sum_le_sum (fun q hq => atom_bound (hE q hq) le_rfl)
      _ = ((∑ q ∈ E, w q : ℕ) : ℚ)/scale := by
        simp only [Nat.cast_sum, Finset.sum_div]
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hsumNat) hscale.le
    have htp : 2 < tailPower N := by
      change 2 < 2^(j+1)
      have : (2:ℕ)^2 ≤ 2^(j+1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have htail : 4 / ((2:ℚ)^(j+1)-2) ≤ (rounded 4 (tailPower N-2) : ℚ)/scale := by
      have h := rounded_upper (k:=4) (d:=tailPower N-2) (by omega)
      rw [Nat.cast_sub (by omega : 2 ≤ tailPower N)] at h
      simpa only [tailPower, j, Nat.cast_pow, Nat.cast_ofNat] using h
    calc
      _ ≤ (∑ q ∈ E, mass q) + 4 / ((2:ℚ)^(j+1)-2) := hs
      _ ≤ _ := add_le_add hlo htail
      _ = (mersenneCost N : ℚ)/scale := by simp only [mersenneCost, Nat.cast_add, add_div]
  have node_mass {R : Finset ℕ} {L : List ℕ} {N : ℕ} (hN : 2 ≤ N)
      (hcap : Capacity R L.prod) (hR : ∀ r ∈ R, r.Prime ∧ r ≠ 2)
      (hL : ∀ p ∈ L, p.Prime ∧ p ≠ 2) (helig : ∀ q ∈ R, Eligible q)
      (hfloor : ∀ q ∈ R, N ≤ q) :
      (∑ q ∈ roots R, mass q) ≤ (totalCost N L (hits N L) : ℚ)/scale := by
    classical
    let P := (roots R).filter (fun q => oddPart q = 1)
    let M := (roots R).filter (fun q => ¬oddPart q = 1)
    let v := hits N L
    let donor := fun q => label L (oddPart q)
    let w := fun p => rounded 2 (lower N L v p-1)
    have hpL : ∀ p ∈ L, Nat.Prime p := fun p hp => (hL p hp).1
    have hD := ledger_pos hpL
    have hscale : (0 : ℚ) < scale := by norm_num [scale]
    have hqm (q : ℕ) (hq : q ∈ roots R) :
        q ∈ R ∧ ∀ r ∈ R, ¬r ∣ q+1 := Finset.mem_filter.mp hq
    have hform (q : ℕ) (hq : q ∈ roots R) :=
      root_form hcap hR (hqm q hq).1 (hqm q hq).2
    have hPow (q : ℕ) (hq : q ∈ P) : q+1 = 2^(q+1).factorization 2 := by
      obtain ⟨hr,ho⟩ := Finset.mem_filter.mp hq
      have h : q+1 = 2^(q+1).factorization 2 * oddPart q := (hform q hr).2.2
      simpa only [ho,mul_one] using h
    have pure : ∑ q ∈ P, mass q ≤ (mersenneCost N : ℚ)/scale := by
      apply pure_cost P hN (fun q hq => hfloor q (hqm q (Finset.mem_filter.mp hq).1).1)
        (fun q hq => ⟨_,hPow q hq⟩)
      intro q hq hH
      have hr := (Finset.mem_filter.mp hq).1
      have hm := (hqm q hr).1
      apply List.mem_map.mpr
      refine ⟨⟨q,1,(q+1).factorization 2⟩,?_,rfl⟩
      exact mem_row_of_form (by decide) (hform q hr).1 (by simpa using hPow q hq)
        (hfloor q hm) hH (screen_prime (hR q hm).1 (helig q hm))
    have hlabel (q : ℕ) (hq : q ∈ M) : donor q ∈ L ∧ donor q ∣ oddPart q := by
      obtain ⟨hr,ho⟩ := Finset.mem_filter.mp hq
      exact label_dvd_mem ho (hform q hr).2.1 hpL
    have hMsub : M ⊆ R := fun q hq => (hqm q (Finset.mem_filter.mp hq).1).1
    have count (p : ℕ) (hp : p ∈ L.toFinset) :
        (M.filter (fun q => donor q = p)).card ≤ L.count p := by
      let T := M.filter (fun q => donor q = p)
      have ht : T ⊆ R := fun q hq => hMsub (Finset.mem_filter.mp hq).1
      have hroots : ∀ q ∈ T, ∀ r ∈ R, ¬r ∣ q+1 :=
        fun q hq => (hqm q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2
      have hch : ∀ q ∈ T, p ∣ oddPart q := by
        intro q hq
        obtain ⟨hm,hd⟩ := Finset.mem_filter.mp hq
        simpa only [←hd] using (hlabel q hm).2
      have hk := charge_card hcap hD.ne' (hpL p (List.mem_toFinset.mp hp))
        (fun r hr => (hR r hr).1) ht hroots hch
      simpa only [ledger_count L hpL] using hk
    have hv : ∀ r ∈ v, N ≤ r.1 := fun r hr =>
      (hits_spec (fun p hp => (hpL p hp).pos) hr).1
    have hmixed (q : ℕ) (hq : q ∈ M) : mass q ≤ (w (donor q) : ℚ)/scale := by
      obtain ⟨hr,ho⟩ := Finset.mem_filter.mp hq
      have hm := hqm q hr
      have hle : lower N L v (donor q) ≤ q := by
        by_cases h : q ≤ 64*N
        · have hit := root_mem_hits hcap hR hpL hm.1 hm.2 (helig q hm.1) (hfloor q hm.1) h
          exact lower_le_hit hit ho
        · exact (lower_le_cap N L v (donor q)).trans (by omega)
      exact atom_bound (hN.trans (lower_range (donor q) hv)) hle
    have hm := charge_bound M L.toFinset donor (fun p => L.count p)
      (fun p => (w p : ℚ)/scale) (fun q hq => List.mem_toFinset.mpr (hlabel q hq).1)
      count (fun _ _ => div_nonneg (by positivity) hscale.le) hmixed
    have heq : (∑ p ∈ L.toFinset, (L.count p : ℚ) * ((w p : ℚ)/scale)) =
        ((L.map w).sum : ℚ)/scale := by
      rw [← ledger_sum L.toFinset w L (fun p hp => List.mem_toFinset.mpr hp)]
      simp only [Nat.cast_sum, Nat.cast_mul, Finset.sum_div, mul_div_assoc]
    rw [heq] at hm
    have hs := Finset.sum_filter_add_sum_filter_not (roots R) (fun q => oddPart q = 1) mass
    change (∑ q ∈ P, mass q) + (∑ q ∈ M, mass q) = _ at hs
    rw [←hs]
    calc
      _ ≤ (mersenneCost N : ℚ)/scale + ((L.map w).sum : ℚ)/scale := add_le_add pure hm
      _ = _ := by
        change _ = ((mersenneCost N + (L.map w).sum : ℕ) : ℚ)/scale
        have hs : ((mersenneCost N + (L.map w).sum : ℕ) : ℚ) =
            (mersenneCost N : ℚ) + ((L.map w).sum : ℚ) := Nat.cast_add _ _
        exact (add_div (mersenneCost N : ℚ) ((L.map w).sum : ℚ) (scale : ℚ)).symm.trans
          (congrArg (fun x : ℚ => x/(scale : ℚ)) hs.symm)
  have list_prod_pos {L : List ℕ} (hp : ∀ p ∈ L, 0 < p) : 0 < L.prod := by
    induction L with
    | nil => decide
    | cons r L ih =>
      exact Nat.mul_pos (hp r (by simp)) (ih (fun p h => hp p (List.mem_cons_of_mem _ h)))
  have pick_sources {x : Option Hit} {h r : Hit}
      (he : pick x h = some r) : r = h ∨ x = some r := by
    cases x with
    | none => exact Or.inl (Option.some.inj he).symm
    | some s =>
      by_cases hs : h.1 < s.1
      · exact Or.inl (Option.some.inj (by simpa only [pick,if_pos hs] using he)).symm
      · exact Or.inr (by simpa only [pick,if_neg hs] using he)
  have foldPick_sources {v : List Hit} {x : Option Hit} {r : Hit}
      (he : v.foldl pick x = some r) : r ∈ v ∨ x = some r := by
    induction v generalizing x with
    | nil => exact Or.inr he
    | cons h v ih =>
      rcases ih (x := pick x h) he with hr | hr
      · exact Or.inl (List.mem_cons_of_mem _ hr)
      · rcases pick_sources hr with hr | hx
        · exact Or.inl (List.mem_cons.mpr (Or.inl hr))
        · exact Or.inr hx
  have pick_keep {x : Option Hit} {b : ℕ} (h : Hit) (hx : AtMost x b) :
      AtMost (pick x h) b := by
    obtain ⟨s,rfl,hs⟩ := hx
    by_cases e : h.1 < s.1
    · exact ⟨h,by simp [pick,e],e.le.trans hs⟩
    · exact ⟨s,by simp [pick,e],hs⟩
  have pick_new {x : Option Hit} (h : Hit) : AtMost (pick x h) h.1 := by
    cases x with
    | none => exact ⟨h,rfl,le_rfl⟩
    | some s =>
      by_cases e : h.1 < s.1
      · exact ⟨h,by simp [pick,e],le_rfl⟩
      · exact ⟨s,by simp [pick,e],le_of_not_gt e⟩
  have foldPick_keep (v : List Hit) {x : Option Hit} {b : ℕ} (hx : AtMost x b) :
      AtMost (v.foldl pick x) b := by
    induction v generalizing x with
    | nil => exact hx
    | cons h v ih => exact ih (pick_keep h hx)
  have foldPick_new {v : List Hit} (x : Option Hit) {h : Hit} (hh : h ∈ v) :
      AtMost (v.foldl pick x) h.1 := by
    induction v generalizing x with
    | nil => simp at hh
    | cons r v ih =>
      rcases List.mem_cons.mp hh with hr | hr
      · subst r
        exact foldPick_keep v (pick_new h)
      · exact ih (pick x r) hr
  have firstHit_mem {v : List Hit} {r : Hit} (h : firstHit v = some r) : r ∈ v := by
    rcases foldPick_sources (v := v) (x := none) h with hr | hr
    · exact hr
    · cases hr
  have firstHit_min {v : List Hit} {r : Hit} (hr : firstHit v = some r)
      {h : Hit} (hh : h ∈ v) : r.1 ≤ h.1 := by
    obtain ⟨s,es,hs⟩ := foldPick_new none hh
    have he : some r = some s := hr.symm.trans es
    rw [Option.some.inj he]
    exact hs
  have firstHit_none {v : List Hit} (h : firstHit v = none) : ∀ r, r ∉ v := by
    intro r hr
    obtain ⟨s,es,_⟩ := foldPick_new none hr
    have : (none : Option Hit) = some s := h.symm.trans es
    cases this
  have accZero (s : St) : accepted 0 s = false := rfl
  have accSucc (k : ℕ) (s : St) : accepted (k+1) s =
      (match step s with
       | .inl _ => true
       | .inr (.inl v) => accepted k v
       | .inr (.inr (_,v,w)) => accepted k v && accepted k w) := rfl
  have accepted_sound (P : St → Prop)
      (move : ∀ s, P s → match step s with
        | .inl _ => False
        | .inr (.inl v) => P v
        | .inr (.inr (_,v,w)) => P v ∨ P w) :
      ∀ fuel s, accepted fuel s = true → ¬P s := by
    intro fuel
    induction fuel with
    | zero => intro s h; simp only [accZero, Bool.false_eq_true] at h
    | succ n ih =>
      intro s h hs
      have hm := move s hs
      rw [accSucc] at h
      cases he : step s with
      | inl flag => simpa only [he] using hm
      | inr rest =>
        cases rest with
        | inl v =>
          exact ih v (by simpa only [he] using h) (by simpa only [he] using hm)
        | inr c =>
          rcases c with ⟨r,v,w⟩
          have both : accepted n v = true ∧ accepted n w = true := by
            simpa only [he,Bool.and_eq_true] using h
          rcases (show P v ∨ P w by simpa only [he] using hm) with hv | hw
          · exact ih v both.1 hv
          · exact ih w both.2 hw
  have donor_pos {s : St} {R : Finset ℕ} (M : Model s R) :
      0 < s.2.1.prod := list_prod_pos (fun p hp => (M.2.2.2.1 p hp).1.pos)
  have state_cutoff_le {s : St} {R : Finset ℕ}
      (E : StateBalance s.2.2 s.2.1.prod R) (hN : ∀ p ∈ R,s.1 ≤ p) :
      ∀ p ∈ R, cutoff s ≤ p := fun p hp => max_le (hN p hp) (cutoff_floor E hp)
  have cutoff_six {s : St} {R : Finset ℕ} (M : Model s R) :
      3 ≤ cutoff s := M.2.2.2.2.2.2.2.1.trans (le_max_left _ _)
  have covered {s : St} {R : Finset ℕ} (M : Model s R)
      {p : ℕ} (hr : p ∈ roots R) (hhi : p ≤ 64*cutoff s) :
      (⟨p,oddPart p,(p+1).factorization 2⟩ : Hit) ∈ hits (cutoff s) s.2.1 := by
    obtain ⟨hp,hroot⟩ := Finset.mem_filter.mp hr
    exact root_mem_hits M.2.1 M.2.2.1 (fun t ht => (M.2.2.2.1 t ht).1)
      hp hroot (M.2.2.2.2.2.1 p hp) (state_cutoff_le (s:=s) M.1 M.2.2.2.2.2.2.1 p hp) hhi
  have first_le_residual {s : St} {R : Finset ℕ} {v : Hit}
      (M : Model s R) (hf : firstHit (hits (cutoff s) s.2.1) = some v) :
      ∀ p ∈ R, v.1 ≤ p := by
    have hbound := (hits_spec (fun x hx => (M.2.2.2.1 x hx).1.pos) (firstHit_mem hf)).2.1
    apply root_floor M.2.2.1
    intro p hp
    by_cases hi : p ≤ 64*cutoff s
    · exact firstHit_min hf (covered M hp hi)
    · omega
  have empty_window {s : St} {R : Finset ℕ} (M : Model s R)
      (hf : firstHit (hits (cutoff s) s.2.1) = none) :
      ∀ p ∈ R, 64*cutoff s+1 ≤ p := by
    apply root_floor M.2.2.1
    intro p hp
    by_contra! hl
    exact firstHit_none hf _ (covered M hp (by omega))
  have skip_model {k : ℕ} {s : St} {R : Finset ℕ} (M : Model s R)
      (hf : ∀ p ∈ R, k+1 ≤ p) (hk : 3 ≤ k+1) : Model (skip s k) R := ⟨M.1,M.2.1,M.2.2.1,M.2.2.2.1,M.2.2.2.2.1,M.2.2.2.2.2.1,hf,hk,M.2.2.2.2.2.2.2.2⟩
  have jump_model {s : St} {R : Finset ℕ} (M : Model s R)
      (hf : firstHit (hits (cutoff s) s.2.1) = none) :
      Model (skip s (64*cutoff s)) R := by
    have hc := cutoff_six M
    exact skip_model M (empty_window M hf) (by omega)
  have first_is_root {s : St} {R : Finset ℕ} {v : Hit}
      (M : Model s R) (hf : firstHit (hits (cutoff s) s.2.1) = some v)
      (hq : v.1 ∈ R) : ∀ r ∈ R, ¬r ∣ v.1+1 := by
    have hfloor := first_le_residual M hf
    have hodd := (M.2.2.1 v.1 hq).1.eq_two_or_odd.resolve_left (M.2.2.1 v.1 hq).2
    have heven : 2 ∣ v.1+1 := by omega
    intro r hr hd
    have hrp := M.2.2.1 r hr
    have hc : Nat.Coprime 2 r :=
      (Nat.coprime_primes Nat.prime_two hrp.1).mpr hrp.2.symm
    have hdbl := Nat.le_of_dvd (by omega : 0 < v.1+1) (hc.mul_dvd_of_dvd_of_dvd heven hd)
    have H := hfloor r hr
    have hp := hrp.1.two_le
    omega
  have present_model {s : St} {R : Finset ℕ} {v : Hit}
      (M : Model s R) (hf : firstHit (hits (cutoff s) s.2.1) = some v)
      (hq : v.1 ∈ R) : Model (take s v) (R.erase v.1) := by
    have hhit := firstHit_mem hf
    have hfloor := first_le_residual M hf
    have hcan := hits_canonical M.2.2.2.1 hhit
    obtain ⟨hlo,_,_,_,hform⟩ := hits_spec (fun x hx => (M.2.2.2.1 x hx).1.pos) hhit
    have ht : 0 < v.2.1 := by
      rw [hcan.1]
      exact Nat.ordCompl_pos 2 (by omega : v.1+1 ≠ 0)
    have hdiv : v.2.1 ∣ s.2.1.prod := by
      rw [hcan.1]
      exact root_dvd M.2.1 (fun p hp => (M.2.2.1 p hp).1) hq (first_is_root M hf hq)
    have hsplit := debit_prod s.2.1 v.2.1 (fun p hp => (M.2.2.2.1 p hp).1) hdiv
    have E := take_interval M.1 hq ht hform hsplit
    have C := take_root M.2.1 hq (D' := (debit s.2.1 v.2.1).prod)
      (hsplit.trans (congrArg (fun t => t * (debit s.2.1 v.2.1).prod) hcan.1))
    have old {p : ℕ} (hp : p ∈ R.erase v.1) : p ∈ R := Finset.mem_of_mem_erase hp
    have hcredit {p : ℕ} (hp : p ∈ (take s v).2.1) :
        p ∈ s.2.1 ∨ p = v.1 := by
      rcases List.mem_append.mp hp with hd | hq'
      · exact Or.inl (mem_of_mem_debit hd)
      · exact Or.inr (List.mem_singleton.mp hq')
    refine ⟨?_,?_,(fun p hp => M.2.2.1 p (old hp)),?_,?_,
      (fun p hp => M.2.2.2.2.2.1 p (old hp)),?_,?_,
      (fun r hr p hp q hq' => M.2.2.2.2.2.2.2.2 r (old hr) p (old hp) q (old hq'))⟩
    · simpa [take,List.prod_append] using E
    · simpa [take,List.prod_append] using C
    · intro p hp
      rcases hcredit hp with hold | rfl
      · exact M.2.2.2.1 p hold
      · exact M.2.2.1 _ hq
    · intro p hp hrem
      rcases hcredit hp with hold | heq
      · exact M.2.2.2.2.1 p hold (old hrem)
      · exact (Finset.ne_of_mem_erase hrem) heq
    · intro p hp
      have hn := hfloor p (old hp)
      have hne := Finset.ne_of_mem_erase hp
      change v.1+1 ≤ p
      omega
    · have hc := cutoff_six M
      change 3 ≤ v.1+1
      omega
  have fork_model {s : St} {R : Finset ℕ} {v : Hit} (M : Model s R)
      (hf : firstHit (hits (cutoff s) s.2.1) = some v) :
      Model (skip s v.1) R ∨ Model (take s v) (R.erase v.1) := by
    by_cases hq : v.1 ∈ R
    · exact Or.inr (present_model M hf hq)
    · left
      apply skip_model M
      · intro p hp
        have hle := first_le_residual M hf p hp
        have hne : p ≠ v.1 := by rintro rfl; exact hq hp
        omega
      · have hc := cutoff_six M
        have hlo := (hits_spec (fun p hp => (M.2.2.2.1 p hp).1.pos) (firstHit_mem hf)).1
        omega
  have step_model {s : St} {R : Finset ℕ} (M : Model s R)
      (hdef : below s (totalCost (cutoff s) s.2.1 (hits (cutoff s) s.2.1)) = true → False) :
      match step s with
      | .inl _ => False
      | .inr (.inl v) => Model v R
      | .inr (.inr (h,v,w)) => Model v R ∨ Model w (R.erase h.1) := by
    have habove : ¬high (den s) ≤ lin s.2.2 := not_le_of_gt (state_head M.1)
    by_cases hd : below s (totalCost (cutoff s) s.2.1 (hits (cutoff s) s.2.1)) = true
    · have hs : step s = .inl false := by simp only [step,if_neg habove,if_pos hd]
      simpa only [hs] using hdef hd
    · cases hf : firstHit (hits (cutoff s) s.2.1) with
      | none =>
        have hs : step s = .inr (.inl (skip s (64*cutoff s))) := by simp only [step,if_neg habove,if_neg hd,hf]
        simpa only [hs] using jump_model M hf
      | some v =>
        have hs : step s = .inr (.inr (v,skip s v.1,take s v)) := by
          simp only [step,if_neg habove,if_neg hd,hf]
        simpa only [hs] using fork_model M hf
  have move (s : St)
      (hs : ∃ R : Finset ℕ, Model s R) :
      match step s with
      | .inl _ => False
      | .inr (.inl v) => ∃ R : Finset ℕ, Model v R
      | .inr (.inr (_,v,w)) => (∃ R : Finset ℕ, Model v R) ∨ (∃ R : Finset ℕ, Model w R) := by
    obtain ⟨R,M⟩ := hs
    have sem := step_model M (by
      intro hdv
      have hN : 2 ≤ cutoff s := (show 2 ≤ s.1 by have := M.2.2.2.2.2.2.2.1; omega).trans (le_max_left _ _)
      have hmass := node_mass hN M.2.1 M.2.2.1 M.2.2.2.1 M.2.2.2.2.2.1
        (state_cutoff_le (s:=s) M.1 M.2.2.2.2.2.2.1)
      have hn : lin s.2.2*scale < low s.2.1.prod*(scale-totalCost (cutoff s) s.2.1 (hits (cutoff s) s.2.1)) := of_decide_eq_true hdv
      have hspos : (0:ℚ) < (scale:ℚ) := by norm_num [scale]
      obtain ⟨hscale,hchk⟩ := checked_below (by decide : 0 < scale) hn
      exact Core19181Reflection.reject_node M.2.2.1 M.2.2.2.2.2.2.2.2 (by positivity)
        (lower_gain M.1 (donor_pos M) (fun p hp => (M.2.2.1 p hp).1.pos)) hmass
        ((div_lt_one hspos).mpr (by exact_mod_cast hscale)) hchk)
    cases he : step s with
    | inl _ => simpa only [he] using sem
    | inr right =>
      cases right with
      | inl v => exact ⟨R, by simpa only [he] using sem⟩
      | inr branch =>
        obtain ⟨h,v,w⟩ := branch
        have alt : Model v R ∨ Model w (R.erase h.1) := by simpa only [he] using sem
        exact alt.elim (fun hv => Or.inl ⟨R,hv⟩) (fun hw => Or.inr ⟨R.erase h.1,hw⟩)
  have accepted_impossible {fuel : ℕ} {s : St} {R : Finset ℕ}
      (checked : accepted fuel s = true) (M : Model s R) : False := accepted_sound (fun s => ∃ R : Finset ℕ, Model s R) move
      fuel s checked ⟨R,M⟩
  have unique_consumers {D : ℕ} {R : Finset ℕ} (hr : ∀ r ∈ R, r.Prime ∧ r ≠ 2 ∧ ¬r ∣ D)
      (capacity : Capacity R D) : ∀ r ∈ R, ∀ p ∈ R, ∀ q ∈ R, r ∣ p+1 → r ∣ q+1 → p=q := by
    intro r hR p hp q hq hd he
    by_contra hne
    have hprime := (hr r hR).1
    have h2 : ¬2 ∣ r := fun h =>
      (hr r hR).2.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hprime).mp h).symm
    have hsub : ({p,q} : Finset ℕ) ⊆ R := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rwa [Finset.mem_singleton.mp hx]
    have hpair : oddPart p*oddPart q ∣ ∏ v ∈ R,oddPart v := by
      have h := Finset.prod_dvd_prod_of_subset _ _ oddPart hsub
      simpa only [Finset.prod_pair hne] using h
    have rr : r*r ∣ D*∏ v ∈ R,v :=
      ((mul_dvd_mul (Nat.dvd_ordCompl_of_dvd_not_dvd hd h2)
        (Nat.dvd_ordCompl_of_dvd_not_dvd he h2)).trans hpair).trans capacity
    rw [← Finset.mul_prod_erase R (fun v : ℕ => v) hR,mul_left_comm] at rr
    have leftover := Nat.dvd_of_mul_dvd_mul_left hprime.pos rr
    rcases hprime.dvd_mul.mp leftover with h | h
    · exact (hr r hR).2.2 h
    · obtain ⟨v,hv,hdiv⟩ := (hprime.prime.dvd_finsetProd_iff (fun v:ℕ=>v)).mp h
      exact (Finset.ne_of_mem_erase hv) ((Nat.prime_dvd_prime_iff_eq hprime (hr v (Finset.mem_of_mem_erase hv)).1).mp hdiv).symm
  have root_interval {R : Finset ℕ} (hp : ∀ p ∈ R,0<p) {D : ℕ}
      (l : (low D:ℚ) ≤ (lin 0:ℚ)*gain R)
      (u : (lin 0:ℚ)*gain R < (high D:ℚ)) : invariant 0 D R := by
    have pos : (0:ℚ) < ∏ p ∈ R,(p:ℚ) := Finset.prod_pos fun p h => by exact_mod_cast hp p h
    have l' := mul_le_mul_of_nonneg_right l pos.le
    have u' := mul_lt_mul_of_pos_right u pos
    rw [mul_assoc,gain_cross hp] at l' u'
    constructor
    · apply (Nat.cast_le (α := ℚ)).mp
      simpa only [Nat.cast_mul,Nat.cast_prod,Nat.cast_add,Nat.cast_one] using l'
    · apply (Nat.cast_lt (α := ℚ)).mp
      simpa only [Nat.cast_mul,Nat.cast_prod,Nat.cast_add,Nat.cast_one] using u'
  have calculation : ∃ fuel, accepted fuel (3,initialL,0) = true := by
    cases nine <;> refine ⟨40,?_⟩ <;> decide +kernel
  have from_root {R : Finset ℕ} (hp : ∀ q ∈ R,q.Prime ∧ q≠2)
      (he : ∀ q ∈ R,Eligible q) (hc : Capacity R initialL.prod)
      (hlo : target*(1-1/1152921504606846976) ≤ gain R)
      (hhi : gain R < target*(1+1/1152921504606846976)) : False := by
    obtain ⟨fuel,verified⟩ := calculation
    apply accepted_impossible verified (R := R)
    have supplies : ∀ q ∈ initialL, q.Prime ∧ q≠2 := by
      cases nine <;> simp [initialL] <;> norm_num
    have external : ∀ p ∈ initialL,p ∉ R := by
      intro p hP hR
      have ex := he p hR
      apply ex
      cases nine <;> simp only [initialL, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.mem_nil_iff, or_false] at hP <;>
        simp only [Finset.mem_insert,Finset.mem_singleton] <;> tauto
    have un : ∀ p ∈ R,p.Prime ∧ p ≠ 2 ∧ ¬p ∣ initialL.prod := by
      intro p hR
      refine ⟨(hp p hR).1,(hp p hR).2,?_⟩
      intro dvd
      exact external p (prime_mem_of_dvd_list (hp p hR).1 (fun q h => (supplies q h).1) dvd) hR
    have lower : (low initialL.prod : ℚ) ≤ (lin 0:ℚ)*gain R := by
      cases nine <;> norm_num [low,lin,coefficient,initialL,target] at hlo ⊢ <;> linarith
    have upper : (lin 0:ℚ)*gain R < (high initialL.prod : ℚ) := by
      cases nine <;> norm_num [high,lin,coefficient,initialL,target] at hhi ⊢ <;> linarith
    refine ⟨root_interval (fun q h => (hp q h).1.pos) lower upper,hc,hp,supplies,external,he,?_,(show 3 ≤ 3 from le_rfl),unique_consumers un hc⟩
    intro p h
    have x := (hp p h).1.two_le
    have y := (hp p h).2
    change 3 ≤ p
    omega
  exact @from_root


end Core2187Mass


namespace Core2187Groups

private theorem seed_windows {r t B : ℕ} (ht : 60≤t) (hr : 1≤r)
    (hb : 2^(r*t)+1=(2^t+1)*B) :
    0 < (B:ℚ) ∧ (1-1/1152921504606846976)*(B:ℚ)<(2:ℚ)^((r-1)*t) ∧
      (2:ℚ)^((r-1)*t)<(1+1/1152921504606846976)*(B:ℚ) ∧
      (1-1/1152921504606846976)*((2:ℚ)^t+1)<(2:ℚ)^t ∧ (2:ℚ)^t<(1+1/1152921504606846976)*((2:ℚ)^t+1) := by
  let x := (2:ℚ)^t
  let y := (2:ℚ)^((r-1)*t)
  have hx : (1152921504606846976:ℚ) ≤ x := by
    have h := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) ht
    norm_num at h
    exact h
  have hy : 1≤y := by dsimp only [y]; exact one_le_pow₀ (by norm_num)
  have hexp : r*t = t+(r-1)*t := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
    simp [Nat.succ_mul,Nat.add_comm]
  have hc : (2:ℚ)^(r*t)+1=((2:ℚ)^t+1)*B := by exact_mod_cast hb
  rw [hexp,pow_add] at hc
  change x*y+1=(x+1)*B at hc
  have hBnat : B≠0 := by rintro rfl; simp at hb
  have hB : (0:ℚ)<B := by exact_mod_cast (Nat.pos_of_ne_zero hBnat)
  have hbl : (B:ℚ)≤y := by
    apply le_of_mul_le_mul_left (a := x+1) _ (by linarith : 0 < x+1)
    linarith
  change 0<(B:ℚ) ∧ (1-1/1152921504606846976)*(B:ℚ)<y ∧ y<(1+1/1152921504606846976)*(B:ℚ) ∧
    (1-1/1152921504606846976)*(x+1)<x ∧ x<(1+1/1152921504606846976)*(x+1)
  refine ⟨hB,by linarith,?_,by linarith,by linarith⟩
  nlinarith [mul_nonneg (show 0≤x-1152921504606846976 by linarith) (sub_nonneg.mpr hbl)]

private theorem mem_prime {S : Finset ℕ} (hp : ∀q∈S, q.Prime ∧ q≠2) {p : ℕ}
    (h : p.Prime) (hd : p∣∏q∈S,q) : p∈S := by
  obtain ⟨q,hq,hdiv⟩ := (h.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hd
  simpa only [((hp q hq).1.dvd_iff_eq h.ne_one).mp hdiv] using hq

private theorem charge_three {S : Finset ℕ} {A d : ℕ} (hp : ∀q∈S, q.Prime ∧ q≠2)
    (h3 : 3∉S) (hb : A*(∏q∈S,ordCompl[2](q+1))=d*∏q∈S,q)
    (hn : 3∣ A*(∏q∈S,ordCompl[2](q+1))) : 3∣d := by
  rw [hb] at hn
  exact ((by decide : Nat.Prime 3).dvd_mul.mp hn).resolve_right (fun h => h3 (mem_prime hp (by decide) h))

private theorem exact_round {E l : ℕ} {A C z : ℚ}
    (hA : 0<A) (hC : 1≤C) (hcap : C<(2:ℚ)/(256/243))
    (hlo : (1-1/1152921504606846976)*A < (2:ℚ)^l) (hhi : (2:ℚ)^l < (1+1/1152921504606846976)*A)
    (hz : 0<z) (hs : z*(1+1/1152921504606846976)<2) (ht : (2:ℚ)/(256/243) < 2*z*(1-1/1152921504606846976))
    (rep : A*C=(2:ℚ)^E*z) :
    A*C=(2:ℚ)^l*z := by
  have lead : E=l := by
    rcases lt_trichotomy E l with h|h|h
    · have hh : (2:ℚ)^(E+1) ≤ 2^l := pow_le_pow_right₀ (by norm_num) h
      rw [pow_succ] at hh
      have h0 := mul_le_mul_of_nonneg_right hh hz.le
      have h1 := mul_lt_mul_of_pos_right hhi hz
      have h2 := mul_lt_mul_of_pos_left hs hA
      have h3 := mul_le_mul_of_nonneg_left hC hA.le
      nlinarith only [rep,h0,h1,h2,h3]
    · exact h
    · have hh : (2:ℚ)^(l+1) ≤ 2^E := pow_le_pow_right₀ (by norm_num) h
      rw [pow_succ] at hh
      have h0 := mul_le_mul_of_nonneg_right hh hz.le
      have h1 := mul_lt_mul_of_pos_right hlo (mul_pos (by norm_num : (0:ℚ)<2) hz)
      have h2 := mul_lt_mul_of_pos_left ht hA
      have h3 := mul_lt_mul_of_pos_left hcap hA
      nlinarith only [rep,h0,h1,h2,h3]
  simpa only [lead] using rep

private theorem round {E l : ℕ} {A C z : ℚ}
    (hA : 0<A) (hC : 1≤C) (hcap : C<(2:ℚ)/(256/243))
    (hlo : (1-1/1152921504606846976)*A < (2:ℚ)^l) (hhi : (2:ℚ)^l < (1+1/1152921504606846976)*A)
    (hz : 0<z) (hs : z*(1+1/1152921504606846976)<2) (ht : (2:ℚ)/(256/243) < 2*z*(1-1/1152921504606846976))
    (rep : A*C=(2:ℚ)^E*z) :
    z*(1-1/1152921504606846976)<C ∧ C<z*(1+1/1152921504606846976) := by
  have lead : E=l := by
    rcases lt_trichotomy E l with h|h|h
    · have hh : (2:ℚ)^(E+1) ≤ 2^l := pow_le_pow_right₀ (by norm_num) h
      rw [pow_succ] at hh
      have h0 := mul_le_mul_of_nonneg_right hh hz.le
      have h1 := mul_lt_mul_of_pos_right hhi hz
      have h2 := mul_lt_mul_of_pos_left hs hA
      have h3 := mul_le_mul_of_nonneg_left hC hA.le
      nlinarith only [rep,h0,h1,h2,h3]
    · exact h
    · have hh : (2:ℚ)^(l+1) ≤ 2^E := pow_le_pow_right₀ (by norm_num) h
      rw [pow_succ] at hh
      have h0 := mul_le_mul_of_nonneg_right hh hz.le
      have h1 := mul_lt_mul_of_pos_right hlo (mul_pos (by norm_num : (0:ℚ)<2) hz)
      have h2 := mul_lt_mul_of_pos_left ht hA
      have h3 := mul_lt_mul_of_pos_left hcap hA
      nlinarith only [rep,h0,h1,h2,h3]
  rw [lead] at rep
  constructor
  · apply lt_of_mul_lt_mul_left (a:=A) _ hA.le
    calc A*(z*(1-1/1152921504606846976)) = ((1-1/1152921504606846976)*A)*z := by ring
      _ < (2:ℚ)^l*z := mul_lt_mul_of_pos_right hlo hz
      _ = A*C := rep.symm
  · apply lt_of_mul_lt_mul_left (a:=A) _ hA.le
    calc A*C = (2:ℚ)^l*z := rep
      _ < ((1+1/1152921504606846976)*A)*z := mul_lt_mul_of_pos_right hhi hz
      _ = A*(z*(1+1/1152921504606846976)) := by ring

private theorem divisors {v : ℕ} (hd : v∣81) :
    v=1 ∨ v=3 ∨ v=9 ∨ v=27 ∨ v=81 := by
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp
    (show v∣3^4 from hd)
  interval_cases i <;> norm_num

/-- Split the binary seed and bound each group, including the full undebited
denominator on the second side. The neutral side has dyadic exponent exactly
(m−1)t and is handled by the Mersenne path estimate. -/
theorem incompatible {m t : ℕ} {P : Finset ℕ}
    (hm : 3≤ m) (oddm : Odd m) (ht : 60≤t)
    (hp : ∀q∈P,q.Prime∧q≠2) (he : ∀q∈P,q∉({3,23,137,547}:Finset ℕ))
    (hb : (2^(m*t)+1)*(∏q∈P,ordCompl[2](q+1))=243*(∏q∈P,q))
    (hmass : (∏q∈P,(1+1/(q:ℚ)))<(2:ℚ)/(256/243))
    (oddt : Odd t) : False := by
  have hmult := oddm.nat_add_dvd_pow_add_pow (2^t : ℕ) 1
  rw [one_pow,←pow_mul,Nat.mul_comm t m] at hmult
  obtain ⟨B,hseed⟩ := hmult
  have split := NinthRouting.split_support P hp (A:=2^t+1) (B:=B) (D:=243)
  simp only [Nat.add_comm 1] at split
  rw [hseed] at hb
  obtain ⟨T,U,d,e,dis,un,de,dt,eu⟩ := split hb
  have subT : T⊆P := un ▸ Finset.subset_union_left
  have subU : U⊆P := un ▸ Finset.subset_union_right
  have pT (q : ℕ) (h : q∈T) := hp q (subT h)
  have pU (q : ℕ) (h : q∈U) := hp q (subU h)
  have eT (q : ℕ) (h : q∈T) := he q (subT h)
  have eU (q : ℕ) (h : q∈U) := he q (subU h)
  have a3 : 3∣2^t+1 := by simpa using oddt.nat_add_dvd_pow_add_pow 2 1
  have d3 := charge_three pT (fun H => eT 3 H (by decide)) dt (dvd_mul_of_dvd_left a3 _)
  obtain ⟨v,rfl⟩ := d3
  have dve : v*e=81 := by nlinarith only [de]
  have dv : v∣81 := ⟨e,dve.symm⟩
  obtain ⟨bpos,blo,bhi,alo,ahi⟩ := seed_windows ht (by omega : 1≤ m) hseed
  have up {S : Finset ℕ} (s : S⊆P) := (Finset.prod_le_prod_of_subset_of_one_le s
    (fun q _ => zero_le_one.trans (NinthRouting.gain_one_le q)) (fun q _ _ => NinthRouting.gain_one_le q)).trans_lt hmass
  have capA := up subT
  have capB := up subU
  have unityA := Finset.one_le_prod fun q (_ : q∈T) => NinthRouting.gain_one_le q
  have unityB := Finset.one_le_prod fun q (_ : q∈U) => NinthRouting.gain_one_le q
  have capT : (∏q∈T,ordCompl[2](q+1)) ∣ (3*v)*(∏q∈T,q) := dt ▸ dvd_mul_left _ _
  have capU : (∏q∈U,ordCompl[2](q+1)) ∣ e*(∏q∈U,q) := eu ▸ dvd_mul_left _ _
  have ratioA := NinthRouting.group_ratio pT (A:=2^t+1) (d:=3*v)
  have ratioB := NinthRouting.group_ratio pU (A:=B) (d:=e)
  simp only [Nat.add_comm 1] at ratioA ratioB
  specialize ratioA dt
  specialize ratioB eu
  push_cast at ratioA ratioB
  have nearA {z:ℚ} {j:ℕ} (hj : z*2^j=3*v) (hz : 0<z) (hs : z*(1+1/1152921504606846976)<2)
      (hw : (2:ℚ)/(256/243)<2*z*(1-1/1152921504606846976)) :=
    round (by positivity) unityA capA alo ahi hz hs hw
      (show _ = (2:ℚ)^((∑q∈T,(q+1).factorization 2)+j)*z by rw [ratioA,←hj,pow_add];ring)
  have nearB {z:ℚ} {j:ℕ} (hj : z*2^j=e) (hz : 0<z) (hs : z*(1+1/1152921504606846976)<2)
      (hw : (2:ℚ)/(256/243)<2*z*(1-1/1152921504606846976)) :=
    round bpos unityB capB blo bhi hz hs hw
      (show _ = (2:ℚ)^((∑q∈U,(q+1).factorization 2)+j)*z by rw [ratioB,←hj,pow_add];ring)
  rcases divisors dv with rfl|rfl|rfl|rfl|rfl
  · have nn := nearA (z:=(3/2:ℚ)) (j:=1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact Core2187Mass.excluded false pT eT capT nn.1.le nn.2
  · have nn := nearA (z:=(9/8:ℚ)) (j:=3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact Core2187Mass.excluded true pT eT capT nn.1.le nn.2
  · have eqe : e=9 := by omega
    subst e
    have nn := nearB (z:=(9/8:ℚ)) (j:=3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact Core2187Mass.excluded true pU eU capU nn.1.le nn.2
  · have eqe : e=3 := by omega
    subst e
    have nn := nearB (z:=(3/2:ℚ)) (j:=1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact Core2187Mass.excluded false pU eU capU nn.1.le nn.2
  · have eqe : e=1 := by omega
    subst e
    have ne : (B:ℚ)*(∏q∈U,(1+1/(q:ℚ)))=(2:ℚ)^((m-1)*t)*1 := exact_round bpos unityB capB blo bhi (z:=1) (by norm_num) (by norm_num) (by norm_num) (by simpa using ratioB)
    exact CompositeNeutral.excluded (by omega) oddt hm pU hseed (by simpa only [one_mul] using eu) (by simpa using ne)

end Core2187Groups


/- This restricted cofactor sieve uses @adammcarter’s accepted shift and
factor-budget proofs for 3⁷ and their explicit primality certificates. -/
namespace Core2187Finite

theorem B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ p + 1 := by exact_mod_cast hp
  have h1 : (0 : ℚ) < c - 1 := by linarith
  have h2 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h3 : (0 : ℚ) < c := by linarith
  have e : (1 + 1 / (c : ℚ)) = ((c : ℚ) + 1) / c := by field_simp
  rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos h3 h2) h1]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1) (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

theorem B_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ((b : ℚ) + 1) / ((b : ℚ) - 1) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 1) := by
  have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem one_add_le_B {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have e : (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / p := by field_simp
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem path_bound (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p) →
    (∀ p ∈ P, g p ∈ P → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p)) →
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
      have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith [hβ p hp]
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    have key : (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, (1 + 1 / (p : ℚ))
        = (1 + 1 / (q : ℚ)) * ∏ p ∈ P.erase q, (1 + 1 / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p : ℕ => (1 + 1 / (p : ℚ))) hqP).symm
      _ ≤ (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q := Finset.mul_prod_erase _ β hqL

theorem tail_bound : ∀ (n : ℕ) (Q : Finset ℕ) (a : ℕ), Q.card = n → 4 ≤ a → (∀ q ∈ Q, a ≤ q) →
    (∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 2 * q + 1 ≤ q') →
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
  intro n
  induction n with
  | zero =>
    intro Q a hQ ha _ _
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    rw [Finset.card_eq_zero.mp hQ, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro Q a hcard ha hge hdbl
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqQ, hqmin⟩ : ∃ q ∈ Q, ∀ p ∈ Q, q ≤ p :=
      ⟨Q.min' hne, Finset.min'_mem Q hne, fun p hp => Finset.min'_le Q p hp⟩
    have haq : a ≤ q := hge q hqQ
    have ih' := ih (Q.erase q) (2 * q + 1) (by rw [Finset.card_erase_of_mem hqQ, hcard]; rfl)
      (by omega)
      (fun x hx => hdbl q hqQ x (Finset.mem_of_mem_erase hx)
        (lt_of_le_of_ne (hqmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hdbl x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    have haq' : (a : ℚ) ≤ q := by exact_mod_cast haq
    have hB0 : (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    rw [← Finset.mul_prod_erase Q _ hqQ]
    calc ((q : ℚ) + 1) / ((q : ℚ) - 1) * ∏ x ∈ Q.erase q, (((x : ℚ) + 1) / ((x : ℚ) - 1))
        ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) * ((((2 * q + 1 : ℕ) : ℚ) + 1) / (((2 * q + 1 : ℕ) : ℚ) - 3)) :=
          mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ ((q : ℚ) + 1) / ((q : ℚ) - 3) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
          nlinarith
      _ ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith

theorem mersenne_small {q k : ℕ} (hq : q.Prime) (hk : q + 1 = 2 ^ k) (hlt : q < 8191) :
    q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 := by
  have hk13 : k < 13 := by
    by_contra h
    have : 2 ^ 13 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> simp at hk <;> subst hk <;> first | omega | (norm_num at hq)

theorem two_mul_le {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)

theorem exists_child (N : Finset ℕ) : ∃ g : ℕ → ℕ, ∀ p : ℕ, g p ∣ p + 1 ∧
    (g p = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ N) ∧
    (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ∉ N) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ p + 1 → g p ≤ c) := by
  have key : ∀ p : ℕ, ∃ x : ℕ, x ∣ p + 1 ∧
      (x = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ N) ∧
      (x ≠ 1 → x.Prime ∧ x ≠ 2 ∧ x ∉ N) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ p + 1 → x ≤ c) := by
    intro p
    by_cases h : ∃ c : ℕ, c.Prime ∧ c ≠ 2 ∧ c ∉ N ∧ c ∣ p + 1
    · classical
      refine ⟨Nat.find h, (Nat.find_spec h).2.2.2, fun h1 => ?_,
        fun _ => ⟨(Nat.find_spec h).1, (Nat.find_spec h).2.1, (Nat.find_spec h).2.2.1⟩,
        fun c hc hc2 hcN hcd => Nat.find_min' h ⟨hc, hc2, hcN, hcd⟩⟩
      exact absurd (h1 ▸ (Nat.find_spec h).1) Nat.not_prime_one
    · refine ⟨1, one_dvd _, fun _ c hc hc2 hcd => ?_, fun h1 => absurd rfl h1,
        fun c hc hc2 hcN hcd => absurd ⟨c, hc, hc2, hcN, hcd⟩ h⟩
      by_contra hcN
      exact h ⟨c, hc, hc2, hcN, hcd⟩
  exact ⟨fun p => (key p).choose, fun p => (key p).choose_spec⟩

theorem mersenne_bound (β : ℕ → ℚ) (L : Finset ℕ) (hLp : ∀ q ∈ L, q.Prime)
    (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) :
    ∏ q ∈ L, β q ≤ (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q < 8191) β
  have hsmall : ∏ q ∈ L.filter (fun q => q < 8191), β q ≤ β 3 * β 7 * β 31 * β 127 := by
    have hsub : L.filter (fun q => q < 8191) ⊆ ({3, 7, 31, 127} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_small (hLp q hqL) hk hlt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (Finset.mem_filter.mp hi).1).1.le) (fun i hi _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2.1
      · exact h1.2.2.2)
    have e : ∏ q ∈ ({3, 7, 31, 127} : Finset ℕ), β q = β 3 * β 7 * β 31 * β 127 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rwa [e] at h
  have htail : ∏ q ∈ L.filter (fun q => ¬ q < 8191), β q ≤ 2048 / 2047 := by
    have hmemT : ∀ q ∈ L.filter (fun q => ¬ q < 8191), q ∈ L ∧ 8191 ≤ q := fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
      exact ⟨h1, by omega⟩
    have hle : ∏ q ∈ L.filter (fun q => ¬ q < 8191), β q ≤
        ∏ q ∈ L.filter (fun q => ¬ q < 8191), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q (hmemT q hq).1).1.le)
        (fun q hq => (hLβ q (hmemT q hq).1).2)
    have htb := tail_bound _ _ 8191 rfl (by norm_num) (fun q hq => (hmemT q hq).2)
      (fun q hq q' hq' hlt => by
        obtain ⟨k, hk⟩ := hLm q (hmemT q hq).1
        obtain ⟨k', hk'⟩ := hLm q' (hmemT q' hq').1
        have hkk : k < k' := by
          by_contra hcon
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega)
    refine hle.trans (htb.trans ?_)
    norm_num
  rw [← hsplit]
  refine mul_le_mul hsmall htail ?_ ?_
  · exact Finset.prod_nonneg fun q hq => (hLβ q (Finset.mem_filter.mp hq).1).1.le
  · obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    positivity

theorem S_mem {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N)
    (hd : c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]

theorem S_sq {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N) :
    ¬ c * c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by
  intro hd
  have hcP : c ∈ P := S_mem hP hK E hc hc2 hcz ((dvd_mul_right c c).trans hd)
  rw [E, ← Finset.mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ (m + 1) * K * ∏ p ∈ P.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p (Finset.mem_of_mem_erase hp)).1).mp hcp
    exact (Finset.ne_of_mem_erase hp) this.symm

theorem facts {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → ∀ p ∈ P, ¬ c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ¬ c * c ∣ 2 ^ m + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → ∀ p ∈ P, ¬ c ∣ p + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hcz p hp hd
    exact S_mem hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp p' hp' hd hd'
    by_contra hne
    apply S_sq hP hK E hc hc2 hcz
    have hsub : ({p, p'} : Finset ℕ) ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rw [Finset.mem_singleton.mp hx]; exact hp'
    have h1 : (p + 1) * (p' + 1) ∣ ∏ x ∈ P, (x + 1) := by
      have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
      rwa [Finset.prod_pair hne] at this
    exact ((mul_dvd_mul hd hd').trans h1).mul_left _
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left K'
    have e : K' * ((2 ^ m + 1) * ∏ p ∈ P, (p + 1)) = (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by ring
    rwa [e] at h
  · intro c hc hc2 hcz hd
    exact S_sq hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp hd
    exact S_sq hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_left _).mul_right _)
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left
      (2 ^ m + 1)
    rwa [← mul_assoc] at h

theorem master_gen {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hK0 : 0 < K)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c) :
    ∃ L : Finset ℕ, L ⊆ P ∧ (∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) ∧
      (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ q ∈ L, β q := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  refine ⟨P.filter (fun q => g q ∉ P), Finset.filter_subset _ _, hleaf, ?_⟩
  have hfac : (0 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) :=
    mul_nonneg (by positivity) (div_nonneg (Nat.cast_nonneg _) hKq.le)
  calc (2 : ℚ) = (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) := hEq.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hpath hfac

theorem two_pow_of_no_odd_prime {M : ℕ} (h : ∀ c : ℕ, c.Prime → c ≠ 2 → ¬ c ∣ M) :
    ∃ k, M = 2 ^ k := by
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd M with hk | ⟨p, hp, hpd, hodd⟩
  · exact hk
  · refine absurd hpd (h p hp ?_)
    rintro rfl
    exact absurd hodd (by decide)

theorem leaf3_size {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (h3 : 3 ∣ q + 1) :
    q % 6 = 5 := by
  rcases hq.eq_two_or_odd with h | h
  · exact absurd h hq2
  · omega

theorem not_two_pow_dvd {m K K' : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK2 : ¬ 2 ∣ K)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    ¬ 2 ^ (m + 2) ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by
  rw [E]
  intro h
  have e : 2 ^ (m + 2) = 2 ^ (m + 1) * 2 := pow_succ 2 (m + 1)
  rw [e, mul_assoc] at h
  have h2 : 2 ∣ K * ∏ p ∈ P, p := Nat.dvd_of_mul_dvd_mul_left (by positivity) h
  rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h2 with h | h
  · exact hK2 h
  · obtain ⟨p, hp, h2p⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp h
    exact (hP p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp).1).mp h2p).symm

theorem three_not_dvd_rhs {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P) :
    ¬ 3 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := by
  intro h3
  rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3 with h | h
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
      (Nat.prime_three.dvd_of_dvd_pow h)
    omega
  · obtain ⟨p, hp, h3p⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp h
    rw [(Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp h3p] at h3P
    exact h3P hp

theorem prime_dvd_three_pow {e : ℕ} : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
  fun _ hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp
    (hc.dvd_of_dvd_pow hd))

theorem prime_dvd_prime_pow {z e : ℕ} (hz : z.Prime) :
    ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) :=
  fun _ hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp
    (hc.dvd_of_dvd_pow hd))

theorem one_add_pow_dvd_of_odd_mul {z e0 e : ℕ} (h : e % (2 * e0) = e0) :
    1 + z ^ e0 ∣ 1 + z ^ e := by
  obtain ⟨t, rfl⟩ : ∃ t, e = e0 * (2 * t + 1) := ⟨e / (2 * e0), by
    have := Nat.div_add_mod e (2 * e0)
    rw [h] at this
    linarith [this]⟩
  have hd := Odd.nat_add_dvd_pow_add_pow (z ^ e0) 1 (n := 2 * t + 1) ⟨t, rfl⟩
  rw [one_pow, ← pow_mul] at hd
  simpa [add_comm] using hd

theorem zmod_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : ((c : ℕ) : ZMod p) ≠ 1 := by
  intro h'
  apply h
  have h2 : ((c : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h'
  exact (ZMod.natCast_eq_natCast_iff' c 1 p).mp h2

theorem two_pow_add_one_dvd_of_odd_mul {d m : ℕ} (h : m % (2 * d) = d) : 2 ^ d + 1 ∣ 2 ^ m + 1 := by
  have h1 := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := d) (e := m) h
  rwa [add_comm 1 (2 ^ d), add_comm 1 (2 ^ m)] at h1

theorem kill2_d25 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 25 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g4051 : 4051 ∈ P := S2 4051 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 4051 ∣ 2 ^ 25 + 1).trans hd)
  have g1013 : 1013 ∈ P := S1 1013 (by norm_num) (by norm_num) (hnz (by norm_num)) 4051 g4051 (by norm_num)
  exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 1013 g1013 (by norm_num)

theorem kill2_d27 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 27 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g19 : 19 ∈ P := S2 19 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 19 ∣ 2 ^ 27 + 1).trans hd)
  have g87211 : 87211 ∈ P := S2 87211 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 87211 ∣ 2 ^ 27 + 1).trans hd)
  have g21803 : 21803 ∈ P := S1 21803 (by norm_num) (by norm_num) (hnz (by norm_num)) 87211 g87211 (by norm_num)
  have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 21803 g21803 (by norm_num)
  have := S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 79 g79 (by norm_num) (by norm_num)
  omega

theorem kill2_d29 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 29 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g59 : 59 ∈ P := S2 59 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 59 ∣ 2 ^ 29 + 1).trans hd)
  have g3033169 : 3033169 ∈ P := S2 3033169 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 3033169 ∣ 2 ^ 29 + 1).trans hd)
  have := S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 59 g59 3033169 g3033169 (by norm_num) (by norm_num)
  omega

theorem kill2_d33 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 33 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g20857 : 20857 ∈ P := S2 20857 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 20857 ∣ 2 ^ 33 + 1).trans hd)
  have g10429 : 10429 ∈ P := S1 10429 (by norm_num) (by norm_num) (hnz (by norm_num)) 20857 g20857 (by norm_num)
  have g149 : 149 ∈ P := S1 149 (by norm_num) (by norm_num) (hnz (by norm_num)) 10429 g10429 (by norm_num)
  have := S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 10429 g10429 149 g149 (by norm_num) (by norm_num)
  omega

theorem kill2_d35 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 35 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g43 : 43 ∈ P := S2 43 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 43 ∣ 2 ^ 35 + 1).trans hd)
  exact S4 11 (by norm_num) (by norm_num) (hnz (by norm_num)) ((by norm_num : 11 ∣ 2 ^ 35 + 1).trans hd) 43 g43 (by norm_num)

theorem kill2_d37 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 37 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g1777 : 1777 ∈ P := S2 1777 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 1777 ∣ 2 ^ 37 + 1).trans hd)
  have g25781083 : 25781083 ∈ P := S2 25781083 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 25781083 ∣ 2 ^ 37 + 1).trans hd)
  have := S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1777 g1777 25781083 g25781083 (by norm_num) (by norm_num)
  omega

theorem kill2_d39 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 39 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g2731 : 2731 ∈ P := S2 2731 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 2731 ∣ 2 ^ 39 + 1).trans hd)
  have g683 : 683 ∈ P := S1 683 (by norm_num) (by norm_num) (hnz (by norm_num)) 2731 g2731 (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 683 g683 (by norm_num)
  have g22366891 : 22366891 ∈ P := S2 22366891 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 22366891 ∣ 2 ^ 39 + 1).trans hd)
  have g10039 : 10039 ∈ P := S1 10039 (by norm_num) (by norm_num) (hnz (by norm_num)) 22366891 g22366891 (by norm_num)
  have := S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 10039 g10039 (by norm_num) (by norm_num)
  omega

theorem kill2_d55 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 55 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  exact S5 11 (by norm_num) (by norm_num) (hnz (by norm_num)) ((by norm_num : 11 * 11 ∣ 2 ^ 55 + 1).trans hd)

theorem kill2_d59 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 59 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g37171 : 37171 ∈ P := S2 37171 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 37171 ∣ 2 ^ 59 + 1).trans hd)
  have g9293 : 9293 ∈ P := S1 9293 (by norm_num) (by norm_num) (hnz (by norm_num)) 37171 g37171 (by norm_num)
  have g1549 : 1549 ∈ P := S1 1549 (by norm_num) (by norm_num) (hnz (by norm_num)) 9293 g9293 (by norm_num)
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1549 g1549 (by norm_num)

theorem kill2_d65 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 65 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g131 : 131 ∈ P := S2 131 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 131 ∣ 2 ^ 65 + 1).trans hd)
  exact S4 11 (by norm_num) (by norm_num) (hnz (by norm_num)) ((by norm_num : 11 ∣ 2 ^ 65 + 1).trans hd) 131 g131 (by norm_num)

theorem kill2_d77 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 77 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g617 : 617 ∈ P := S2 617 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 617 ∣ 2 ^ 77 + 1).trans hd)
  have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (by norm_num)
  have g78233 : 78233 ∈ P := S2 78233 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 78233 ∣ 2 ^ 77 + 1).trans hd)
  have := S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 78233 g78233 (by norm_num) (by norm_num)
  omega

theorem kill2_d91 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 91 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g224771 : 224771 ∈ P := S2 224771 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 224771 ∣ 2 ^ 91 + 1).trans hd)
  have g18731 : 18731 ∈ P := S1 18731 (by norm_num) (by norm_num) (hnz (by norm_num)) 224771 g224771 (by norm_num)
  have g223 : 223 ∈ P := S1 223 (by norm_num) (by norm_num) (hnz (by norm_num)) 18731 g18731 (by norm_num)
  have := S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 18731 g18731 223 g223 (by norm_num) (by norm_num)
  omega

theorem kill2_d121 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 121 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g683 : 683 ∈ P := S2 683 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 683 ∣ 2 ^ 121 + 1).trans hd)
  have g117371 : 117371 ∈ P := S2 117371 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 117371 ∣ 2 ^ 121 + 1).trans hd)
  have g9781 : 9781 ∈ P := S1 9781 (by norm_num) (by norm_num) (hnz (by norm_num)) 117371 g117371 (by norm_num)
  have g73 : 73 ∈ P := S1 73 (by norm_num) (by norm_num) (hnz (by norm_num)) 9781 g9781 (by norm_num)
  have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 73 g73 (by norm_num)
  have := S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 683 g683 37 g37 (by norm_num) (by norm_num)
  omega

theorem kill2_d143 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 143 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g2731 : 2731 ∈ P := S2 2731 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 2731 ∣ 2 ^ 143 + 1).trans hd)
  exact S4 683 (by norm_num) (by norm_num) (hnz (by norm_num)) ((by norm_num : 683 ∣ 2 ^ 143 + 1).trans hd) 2731 g2731 (by norm_num)

theorem budget_kernel3 {m e : ℕ} {P S : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hS : S ⊆ P) (h : 3 ^ (e + 1) ∣ (2 ^ m + 1) * ∏ p ∈ S, (p + 1)) : False := by
  have h1 : (2 ^ m + 1) * ∏ p ∈ S, (p + 1) ∣ (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) := by
    have := mul_dvd_mul_left (2 ^ m + 1) (Finset.prod_dvd_prod_of_subset _ _ (fun p => p + 1) hS)
    exact this.trans ⟨1 + 3 ^ e, by ring⟩
  have h2 := h.trans h1
  rw [E, pow_succ] at h2
  have e1 : 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p = 3 ^ e * (2 ^ (m + 1) * ∏ p ∈ P, p) := by ring
  rw [e1] at h2
  exact three_not_dvd_rhs hP h3P (Nat.dvd_of_mul_dvd_mul_left (by positivity) h2)

theorem one_other_leaf3 {L : Finset ℕ} {β : ℕ → ℚ} (S : Finset ℕ)
    (hL : ∀ q ∈ L, q.Prime ∧ q ≠ 2 ∧ 3 ∣ q + 1)
    (hone : ∀ q ∈ L, ∀ q' ∈ L, q ∉ S → q' ∉ S → q = q')
    (hβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hβ5 : β 5 ≤ 4 / 3) :
    ∏ q ∈ L.filter (fun q => q ∉ S), β q ≤ 4 / 3 := by
  have hc : (L.filter (fun q => q ∉ S)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    exact hone a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
      (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h0 | h1
  · rw [Finset.card_eq_zero.mp h0, Finset.prod_empty]; norm_num
  · obtain ⟨q, hq⟩ := Finset.card_eq_one.mp h1
    rw [hq, Finset.prod_singleton]
    have hqL : q ∈ L := (Finset.mem_filter.mp (hq ▸ Finset.mem_singleton_self q)).1
    obtain ⟨hqp, hq2, hq3⟩ := hL q hqL
    by_cases h5 : q = 5
    · rw [h5]; exact hβ5
    · have h6 := leaf3_size hqp hq2 hq3
      have h11 : 11 ≤ q := by omega
      refine (hβ q hqL).2.trans ((B_anti (by norm_num) h11).trans ?_)
      norm_num

theorem two_leaves_budget {m e : ℕ} {P T : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (he : 1 ≤ e) (hT : T ⊆ P) (hTb : 3 ^ (e - 1) ∣ (2 ^ m + 1) * ∏ p ∈ T, (p + 1))
    {q q' : ℕ} (hq : q ∈ P) (hq' : q' ∈ P) (hqT : q ∉ T) (hqT' : q' ∉ T)
    (h3 : 3 ∣ q + 1) (h3' : 3 ∣ q' + 1) : q = q' := by
  by_contra hne
  have hS : insert q (insert q' T) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hx
    · exact hq
    · exact hq'
    · exact hT hx
  refine budget_kernel3 hP h3P E hS ?_
  have hq1 : q ∉ insert q' T := by
    simp only [Finset.mem_insert, not_or]; exact ⟨hne, hqT⟩
  rw [Finset.prod_insert hq1, Finset.prod_insert hqT']
  have e1 : (2 ^ m + 1) * ((q + 1) * ((q' + 1) * ∏ p ∈ T, (p + 1))) =
      ((q + 1) * (q' + 1)) * ((2 ^ m + 1) * ∏ p ∈ T, (p + 1)) := by ring
  have e2 : 3 ^ (e + 1) = (3 * 3) * 3 ^ (e - 1) := by
    rw [← pow_two, ← pow_add]; congr 1; omega
  rw [e1, e2]
  exact mul_dvd_mul (mul_dvd_mul h3 h3') hTb

theorem core3e7_eleven {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p)
    (hm : 15 ≤ m) (h331P : 331 ∈ P)
    (h11par : ∀ p ∈ P, 11 ∣ p + 1 → 43691 ≤ p)
    (h331sib : ∀ p ∈ P, 331 ∣ p + 1 → 11 ∣ p + 1)
    (hone : ∀ q ∈ P, ∀ q' ∈ P, q ≠ 11 → q' ≠ 11 → q ≠ 23 → q' ≠ 23 →
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({3} : Finset ℕ)) →
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q' + 1 → c ∈ ({3} : Finset ℕ)) →
      3 ∣ q + 1 → 3 ∣ q' + 1 → q = q') : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) := prime_dvd_three_pow
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have h547P : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) (by norm_num)
  have h137P : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hn3 (by norm_num)) 547 h547P (by norm_num)
  have h83P : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hn3 (by norm_num)) 331 h331P (by norm_num)
  let β : ℕ → ℚ := fun p => if p = 5 then 4 / 3 else if p = 7 then 8 / 7 * (84 / 83) * (332 / 331)
    else if p = 83 then 84 / 83 * (332 / 331) else if p = 331 then 332 / 331
    else if p = 11 then 12 / 11 * (43692 / 43690) else if p = 23 then 24 / 23 * (138 / 137) * (548 / 547)
    else if p = 137 then 138 / 137 * (548 / 547) else if p = 547 then 548 / 547
    else if p = 3 then 1 else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have b5 : β 5 = 4 / 3 := by simp [β]
  have b7 : β 7 = 8 / 7 * (84 / 83) * (332 / 331) := by simp [β]
  have b83 : β 83 = 84 / 83 * (332 / 331) := by simp [β]
  have b331 : β 331 = 332 / 331 := by simp [β]
  have b11 : β 11 = 12 / 11 * (43692 / 43690) := by simp [β]
  have b23 : β 23 = 24 / 23 * (138 / 137) * (548 / 547) := by simp [β]
  have b137 : β 137 = 138 / 137 * (548 / 547) := by simp [β]
  have b547 : β 547 = 548 / 547 := by simp [β]
  have b3 : β 3 = 1 := by simp [β]
  have bB : ∀ p : ℕ, p ≠ 5 → p ≠ 7 → p ≠ 83 → p ≠ 331 → p ≠ 11 → p ≠ 23 → p ≠ 137 → p ≠ 547 →
      p ≠ 3 → β p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := fun p h1 h2 h3 h4 h5 h6 h7 h8 h9 => by
    simp [β, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases c5 : p = 5
    · subst c5; rw [b5]; norm_num
    by_cases c7 : p = 7
    · subst c7; rw [b7]; norm_num
    by_cases c83 : p = 83
    · subst c83; rw [b83]; norm_num
    by_cases c331 : p = 331
    · subst c331; rw [b331]; norm_num
    by_cases c11 : p = 11
    · subst c11; rw [b11]; norm_num
    by_cases c23 : p = 23
    · subst c23; rw [b23]; norm_num
    by_cases c137 : p = 137
    · subst c137; rw [b137]; norm_num
    by_cases c547 : p = 547
    · subst c547; rw [b547]; norm_num
    have c3 : p ≠ 3 := fun h => h3P (h ▸ hp)
    rw [bB p c5 c7 c83 c331 c11 c23 c137 c547 c3]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen (N := {3}) hP hK (by norm_num) E β hB
    (fun p hp c hc hcp hleast hne => by
      have hpp := (hP p hp).1
      by_cases c5 : c = 5
      · subst c5
        have h19 : 19 ≤ p := by
          have hp9 : p ≠ 9 := by rintro rfl; norm_num at hpp
          have hodd : p % 2 = 1 := by
            rcases hpp.eq_two_or_odd with h | h
            · exact absurd h (hP p hp).2
            · exact h
          omega
        rw [b5]
        have := (hB p hp).2.trans (B_anti (by norm_num) h19)
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((5 : ℕ) : ℚ) := by norm_num
        have := mul_le_mul_of_nonneg_left this h0
        norm_num at this ⊢
        linarith
      by_cases c7 : c = 7
      · subst c7
        have : p = 83 := S3 7 (by norm_num) (by norm_num) (hn3 (by norm_num)) p hp 83 h83P hcp
          (by norm_num)
        subst this
        rw [b83, b7]; norm_num
      by_cases c83 : c = 83
      · subst c83
        have : p = 331 := S3 83 (by norm_num) (by norm_num) (hn3 (by norm_num)) p hp 331 h331P hcp
          (by norm_num)
        subst this
        rw [b331, b83]; norm_num
      by_cases c331 : c = 331
      · subst c331
        have := hleast 11 (by norm_num) (by norm_num) (hn3 (by norm_num)) (h331sib p hp hcp)
        omega
      by_cases c11 : c = 11
      · subst c11
        have h43 := h11par p hp hcp
        rw [b11]
        have := (hB p hp).2.trans (B_anti (by norm_num) h43)
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((11 : ℕ) : ℚ) := by norm_num
        have := mul_le_mul_of_nonneg_left this h0
        norm_num at this ⊢
        linarith
      by_cases c23 : c = 23
      · subst c23
        have : p = 137 := S3 23 (by norm_num) (by norm_num) (hn3 (by norm_num)) p hp 137 h137P hcp
          (by norm_num)
        subst this
        rw [b137, b23]; norm_num
      by_cases c137 : c = 137
      · subst c137
        have : p = 547 := S3 137 (by norm_num) (by norm_num) (hn3 (by norm_num)) p hp 547 h547P hcp
          (by norm_num)
        subst this
        rw [b547, b137]; norm_num
      by_cases c547 : c = 547
      · subst c547
        exact absurd hcp (S8 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) (by norm_num) p hp)
      · exact absurd (bB c c5 c7 c83 c331 c11 c23 c137 c547 (fun h => h3P (h ▸ hc))) hne)
  have hβpos : ∀ q ∈ L, 0 < β q := fun q hq => by
    have h0 : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
    linarith [(hB q (hLP hq)).1]
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => 3 ∣ q + 1) β
  have hL3 : ∀ q ∈ L.filter (fun q => 3 ∣ q + 1), q.Prime ∧ q ≠ 2 ∧ 3 ∣ q + 1 := fun q hq =>
    ⟨(hP q (hLP (Finset.mem_filter.mp hq).1)).1, (hP q (hLP (Finset.mem_filter.mp hq).1)).2,
      (Finset.mem_filter.mp hq).2⟩
  have hother := one_other_leaf3 (L := L.filter (fun q => 3 ∣ q + 1)) (β := β) {11, 23} hL3
    (fun q hq q' hq' h1 h2 => by
      obtain ⟨hqL, hq3⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqL', hq3'⟩ := Finset.mem_filter.mp hq'
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h1 h2
      exact hone q (hLP hqL) q' (hLP hqL') h1.1 h2.1 h1.2 h2.2 (hLleaf q hqL) (hLleaf q' hqL') hq3 hq3')
    (fun q hq => ⟨hβpos q (Finset.mem_filter.mp hq).1, (hB q (hLP (Finset.mem_filter.mp hq).1)).2⟩)
    (le_of_eq b5)
  have hpart : ∏ q ∈ (L.filter (fun q => 3 ∣ q + 1)).filter (fun q => ¬ q ∉ ({11, 23} : Finset ℕ)), β q
      ≤ 12 / 11 * (43692 / 43690) * (24 / 23 * (138 / 137) * (548 / 547)) := by
    have hsub : (L.filter (fun q => 3 ∣ q + 1)).filter (fun q => ¬ q ∉ ({11, 23} : Finset ℕ)) ⊆
        {11, 23} := fun q hq => by
      have := (Finset.mem_filter.mp hq).2
      simp only [not_not] at this
      exact this
    have hle : ∀ S : Finset ℕ, S ⊆ {11, 23} → ∏ q ∈ S, β q ≤
        12 / 11 * (43692 / 43690) * (24 / 23 * (138 / 137) * (548 / 547)) := by
      intro S hS
      have hpow : S ∈ ({11, 23} : Finset ℕ).powerset := Finset.mem_powerset.mpr hS
      have hps : ({11, 23} : Finset ℕ).powerset = {∅, {11}, {23}, {11, 23}} := by decide
      rw [hps] at hpow
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpow
      rcases hpow with rfl | rfl | rfl | rfl
      · rw [Finset.prod_empty]; norm_num
      · rw [Finset.prod_singleton, b11]; norm_num
      · rw [Finset.prod_singleton, b23]; norm_num
      · rw [Finset.prod_pair (by norm_num), b11, b23]
    exact hle _ hsub
  have h3leaves : ∏ q ∈ L.filter (fun q => 3 ∣ q + 1), β q ≤
      12 / 11 * (43692 / 43690) * (24 / 23 * (138 / 137) * (548 / 547)) * (4 / 3) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (L.filter (fun q => 3 ∣ q + 1))
      (fun q => ¬ q ∉ ({11, 23} : Finset ℕ))]
    have e1 : (L.filter (fun q => 3 ∣ q + 1)).filter (fun q => ¬ ¬ q ∉ ({11, 23} : Finset ℕ)) =
        (L.filter (fun q => 3 ∣ q + 1)).filter (fun q => q ∉ ({11, 23} : Finset ℕ)) := by
      simp only [not_not]
    rw [e1]
    exact mul_le_mul hpart hother (Finset.prod_nonneg fun q hq =>
      (hβpos q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).le) (by norm_num)
  have hmers : ∏ q ∈ L.filter (fun q => ¬ 3 ∣ q + 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    refine mersenne_bound β _ (fun q hq => (hP q (hLP (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (Finset.mem_filter.mp hq).1,
        (hB q (hLP (Finset.mem_filter.mp hq).1)).2⟩) ?_
    · obtain ⟨hqL, h3⟩ := Finset.mem_filter.mp hq
      refine two_pow_of_no_odd_prime (fun c hc hc2 hcd => ?_)
      rw [Finset.mem_singleton.mp (hLleaf q hqL c hc hc2 hcd)] at hcd
      exact h3 hcd
    · rw [b3, b7, bB 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        bB 127 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      norm_num
  have hvals : (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) =
      (8 / 7 * (84 / 83) * (332 / 331)) * (32 / 30) * (128 / 126) * (2048 / 2047) := by
    rw [b3, b7, bB 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      bB 127 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  rw [hvals] at hmers
  have hprod : ∏ q ∈ L, β q ≤ 12 / 11 * (43692 / 43690) * (24 / 23 * (138 / 137) * (548 / 547)) *
      (4 / 3) * ((8 / 7 * (84 / 83) * (332 / 331)) * (32 / 30) * (128 / 126) * (2048 / 2047)) := by
    rw [← hsplit]
    exact mul_le_mul h3leaves hmers
      (Finset.prod_nonneg fun q hq => (hβpos q (Finset.mem_filter.mp hq).1).le) (by norm_num)
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 32769 / 32768 := by
    have h2 : (2 : ℚ) ^ 15 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 15 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hK' : (((1 + 3 ^ 7 : ℕ) : ℚ) / ((3 ^ 7 : ℕ) : ℚ)) = 2188 / 2187 := by norm_num
  rw [hK'] at hmain
  have hfin : (2 : ℚ) ≤ 32769 / 32768 * (2188 / 2187) *
      (12 / 11 * (43692 / 43690) * (24 / 23 * (138 / 137) * (548 / 547)) * (4 / 3) *
      ((8 / 7 * (84 / 83) * (332 / 331)) * (32 / 30) * (128 / 126) * (2048 / 2047))) :=
    hmain.trans (mul_le_mul (mul_le_mul_of_nonneg_right hT (by norm_num)) hprod
      (Finset.prod_nonneg fun q hq => (hβpos q hq).le) (by norm_num))
  norm_num at hfin

theorem kill3e7w_d15 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p)
    (hd : 2 ^ 15 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) := prime_dvd_three_pow
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hm : 15 ≤ m := by
    by_contra hlt
    interval_cases m <;> norm_num at hd
  have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) (by norm_num)
  have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hn3 (by norm_num)) 547 g547 (by norm_num)
  have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hn3 (by norm_num)) 137 g137 (by norm_num)
  have d11 : 11 ∣ 2 ^ m + 1 := (by norm_num : 11 ∣ 2 ^ 15 + 1).trans hd
  have d331 : 331 ∣ 2 ^ m + 1 := (by norm_num : 331 ∣ 2 ^ 15 + 1).trans hd
  have d9 : 9 ∣ 2 ^ m + 1 := (by norm_num : 9 ∣ 2 ^ 15 + 1).trans hd
  have g331 : 331 ∈ P := S2 331 (by norm_num) (by norm_num) (hn3 (by norm_num)) d331
  have g11 : 11 ∈ P := S2 11 (by norm_num) (by norm_num) (hn3 (by norm_num)) d11
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hn3 (by norm_num)) 331 g331 (by norm_num)
  have hT : ({11, 83, 23, 137} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hTb : 3 ^ (7 - 1) ∣ (2 ^ m + 1) * ∏ p ∈ ({11, 83, 23, 137} : Finset ℕ), (p + 1) := by
    rw [Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_pair (by norm_num)]
    rw [show 3 ^ (7 - 1) = 9 * 81 by norm_num]
    exact mul_dvd_mul d9 (by norm_num)
  refine core3e7_eleven hP h3P E hm g331 (fun p hp h => absurd h (S4 11 (by norm_num) (by norm_num) (hn3 (by norm_num)) d11 p hp)) (fun p hp h => absurd h (S4 331 (by norm_num) (by norm_num) (hn3 (by norm_num)) d331 p hp))
    (fun q hq q' hq' h1 h2 h1' h2' hl hl' h3 h3' => by
      have nT : ∀ x, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c ∈ ({3} : Finset ℕ)) → x ≠ 11 → x ≠ 23 →
          x ∉ ({11, 83, 23, 137} : Finset ℕ) := fun x hl h1 h1' hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact h1 rfl
        · have := hl 7 (by norm_num) (by norm_num) (by norm_num); simp at this
        · exact h1' rfl
        · have := hl 23 (by norm_num) (by norm_num) (by norm_num); simp at this
      exact two_leaves_budget hP h3P E (by norm_num) hT hTb hq hq' (nT q hl h1 h1') (nT q' hl' h2 h2') h3 h3')

theorem kill3e7w_d17 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p)
    (hd : 2 ^ 17 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) := prime_dvd_three_pow
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hm : 15 ≤ m := by
    by_contra hlt
    interval_cases m <;> norm_num at hd
  have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) (by norm_num)
  have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hn3 (by norm_num)) 547 g547 (by norm_num)
  have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hn3 (by norm_num)) 137 g137 (by norm_num)
  have d3 : 3 ∣ 2 ^ m + 1 := (by norm_num : 3 ∣ 2 ^ 17 + 1).trans hd
  have gR : 43691 ∈ P := S2 43691 (by norm_num) (by norm_num) (hn3 (by norm_num))
    ((by norm_num : 43691 ∣ 2 ^ 17 + 1).trans hd)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hn3 (by norm_num)) 43691 gR (by norm_num)
  have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hn3 (by norm_num)) 43691 gR (by norm_num)
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hn3 (by norm_num)) 331 g331 (by norm_num)
  have hT : ({11, 83, 23, 137, 43691} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hTb : 3 ^ (7 - 1) ∣ (2 ^ m + 1) * ∏ p ∈ ({11, 83, 23, 137, 43691} : Finset ℕ), (p + 1) := by
    rw [Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_pair (by norm_num)]
    rw [show 3 ^ (7 - 1) = 3 * 243 by norm_num]
    exact mul_dvd_mul d3 (by norm_num)
  refine core3e7_eleven hP h3P E hm g331 (fun p hp h => by
      have := S3 11 (by norm_num) (by norm_num) (hn3 (by norm_num)) p hp 43691 gR h (by norm_num)
      omega) (fun p hp h => by
      have := S3 331 (by norm_num) (by norm_num) (hn3 (by norm_num)) p hp 43691 gR h (by norm_num)
      subst this; norm_num)
    (fun q hq q' hq' h1 h2 h1' h2' hl hl' h3 h3' => by
      have nT : ∀ x, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c ∈ ({3} : Finset ℕ)) → x ≠ 11 → x ≠ 23 →
          x ∉ ({11, 83, 23, 137, 43691} : Finset ℕ) := fun x hl h1 h1' hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact h1 rfl
        · have := hl 7 (by norm_num) (by norm_num) (by norm_num); simp at this
        · exact h1' rfl
        · have := hl 23 (by norm_num) (by norm_num) (by norm_num); simp at this
        · have := hl 11 (by norm_num) (by norm_num) (by norm_num); simp at this
      exact two_leaves_budget hP h3P E (by norm_num) hT hTb hq hq' (nT q hl h1 h1') (nT q' hl' h2 h2') h3 h3')

theorem kill3e7w_d19 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p)
    (hd : 2 ^ 19 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) := prime_dvd_three_pow
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hm : 15 ≤ m := by
    by_contra hlt
    interval_cases m <;> norm_num at hd
  have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) (by norm_num)
  have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hn3 (by norm_num)) 547 g547 (by norm_num)
  have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hn3 (by norm_num)) 137 g137 (by norm_num)
  have d3 : 3 ∣ 2 ^ m + 1 := (by norm_num : 3 ∣ 2 ^ 19 + 1).trans hd
  have gT : 174763 ∈ P := S2 174763 (by norm_num) (by norm_num) (hn3 (by norm_num))
    ((by norm_num : 174763 ∣ 2 ^ 19 + 1).trans hd)
  have gR : 43691 ∈ P := S1 43691 (by norm_num) (by norm_num) (hn3 (by norm_num)) 174763 gT (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hn3 (by norm_num)) 43691 gR (by norm_num)
  have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hn3 (by norm_num)) 43691 gR (by norm_num)
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hn3 (by norm_num)) 331 g331 (by norm_num)
  have hT : ({11, 83, 23, 137, 43691} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hTb : 3 ^ (7 - 1) ∣ (2 ^ m + 1) * ∏ p ∈ ({11, 83, 23, 137, 43691} : Finset ℕ), (p + 1) := by
    rw [Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num), Finset.prod_pair (by norm_num)]
    rw [show 3 ^ (7 - 1) = 3 * 243 by norm_num]
    exact mul_dvd_mul d3 (by norm_num)
  refine core3e7_eleven hP h3P E hm g331 (fun p hp h => by
      have := S3 11 (by norm_num) (by norm_num) (hn3 (by norm_num)) p hp 43691 gR h (by norm_num)
      omega) (fun p hp h => by
      have := S3 331 (by norm_num) (by norm_num) (hn3 (by norm_num)) p hp 43691 gR h (by norm_num)
      subst this; norm_num)
    (fun q hq q' hq' h1 h2 h1' h2' hl hl' h3 h3' => by
      have nT : ∀ x, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c ∈ ({3} : Finset ℕ)) → x ≠ 11 → x ≠ 23 →
          x ∉ ({11, 83, 23, 137, 43691} : Finset ℕ) := fun x hl h1 h1' hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact h1 rfl
        · have := hl 7 (by norm_num) (by norm_num) (by norm_num); simp at this
        · exact h1' rfl
        · have := hl 23 (by norm_num) (by norm_num) (by norm_num); simp at this
        · have := hl 11 (by norm_num) (by norm_num) (by norm_num); simp at this
      exact two_leaves_budget hP h3P E (by norm_num) hT hTb hq hq' (nT q hl h1 h1') (nT q' hl' h2 h2') h3 h3')

theorem prime_715827883 : Nat.Prime 715827883 := by
  refine lucas_primality 715827883 (5 : ZMod 715827883) ?_ (fun q hq hd => ?_)
  · rw [show 715827883 - 1 = 715827882 from by norm_num]
    reduce_mod_char
  · have e : 715827883 - 1 = [2 ^ 1, 3 ^ 1, 7 ^ 1, 11 ^ 1, 31 ^ 1, 151 ^ 1, 331 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (715827883 - 1) / 2 = 357913941 from by norm_num]
      have h2 : (5 : ZMod 715827883) ^ 357913941 = ((715827882 : ℕ) : ZMod 715827883) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (715827883 - 1) / 3 = 238609294 from by norm_num]
      have h2 : (5 : ZMod 715827883) ^ 238609294 = ((151888732 : ℕ) : ZMod 715827883) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (715827883 - 1) / 7 = 102261126 from by norm_num]
      have h2 : (5 : ZMod 715827883) ^ 102261126 = ((131416656 : ℕ) : ZMod 715827883) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (715827883 - 1) / 11 = 65075262 from by norm_num]
      have h2 : (5 : ZMod 715827883) ^ 65075262 = ((423957234 : ℕ) : ZMod 715827883) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (715827883 - 1) / 31 = 23091222 from by norm_num]
      have h2 : (5 : ZMod 715827883) ^ 23091222 = ((4096 : ℕ) : ZMod 715827883) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (715827883 - 1) / 151 = 4740582 from by norm_num]
      have h2 : (5 : ZMod 715827883) ^ 4740582 = ((451339760 : ℕ) : ZMod 715827883) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (715827883 - 1) / 331 = 2162622 from by norm_num]
      have h2 : (5 : ZMod 715827883) ^ 2162622 = ((446444286 : ℕ) : ZMod 715827883) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_8831418697 : Nat.Prime 8831418697 := by
  refine lucas_primality 8831418697 (15 : ZMod 8831418697) ?_ (fun q hq hd => ?_)
  · rw [show 8831418697 - 1 = 8831418696 from by norm_num]
    reduce_mod_char
  · have e : 8831418697 - 1 = [2 ^ 3, 3 ^ 2, 41 ^ 1, 2991673 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (8831418697 - 1) / 2 = 4415709348 from by norm_num]
      have h2 : (15 : ZMod 8831418697) ^ 4415709348 = ((8831418696 : ℕ) : ZMod 8831418697) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (8831418697 - 1) / 3 = 2943806232 from by norm_num]
      have h2 : (15 : ZMod 8831418697) ^ 2943806232 = ((5431831338 : ℕ) : ZMod 8831418697) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (8831418697 - 1) / 41 = 215400456 from by norm_num]
      have h2 : (15 : ZMod 8831418697) ^ 215400456 = ((8831287625 : ℕ) : ZMod 8831418697) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (8831418697 - 1) / 2991673 = 2952 from by norm_num]
      have h2 : (15 : ZMod 8831418697) ^ 2952 = ((2310795530 : ℕ) : ZMod 8831418697) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_2932031007403 : Nat.Prime 2932031007403 := by
  refine lucas_primality 2932031007403 (3 : ZMod 2932031007403) ?_ (fun q hq hd => ?_)
  · rw [show 2932031007403 - 1 = 2932031007402 from by norm_num]
    reduce_mod_char
  · have e : 2932031007403 - 1 = [2 ^ 1, 3 ^ 1, 7 ^ 2, 43 ^ 1, 127 ^ 1, 337 ^ 1, 5419 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2932031007403 - 1) / 2 = 1466015503701 from by norm_num]
      have h2 : (3 : ZMod 2932031007403) ^ 1466015503701 = ((2932031007402 : ℕ) : ZMod 2932031007403) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2932031007403 - 1) / 3 = 977343669134 from by norm_num]
      have h2 : (3 : ZMod 2932031007403) ^ 977343669134 = ((1616581872411 : ℕ) : ZMod 2932031007403) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2932031007403 - 1) / 7 = 418861572486 from by norm_num]
      have h2 : (3 : ZMod 2932031007403) ^ 418861572486 = ((622869028911 : ℕ) : ZMod 2932031007403) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2932031007403 - 1) / 43 = 68186767614 from by norm_num]
      have h2 : (3 : ZMod 2932031007403) ^ 68186767614 = ((2931494136491 : ℕ) : ZMod 2932031007403) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2932031007403 - 1) / 127 = 23086858326 from by norm_num]
      have h2 : (3 : ZMod 2932031007403) ^ 23086858326 = ((1610672779439 : ℕ) : ZMod 2932031007403) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2932031007403 - 1) / 337 = 8700388746 from by norm_num]
      have h2 : (3 : ZMod 2932031007403) ^ 8700388746 = ((1777987394008 : ℕ) : ZMod 2932031007403) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2932031007403 - 1) / 5419 = 541064958 from by norm_num]
      have h2 : (3 : ZMod 2932031007403) ^ 541064958 = ((2145654789947 : ℕ) : ZMod 2932031007403) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_165768537521 : Nat.Prime 165768537521 := by
  refine lucas_primality 165768537521 (3 : ZMod 165768537521) ?_ (fun q hq hd => ?_)
  · rw [show 165768537521 - 1 = 165768537520 from by norm_num]
    reduce_mod_char
  · have e : 165768537521 - 1 = [2 ^ 4, 5 ^ 1, 47 ^ 1, 2887 ^ 1, 15271 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (165768537521 - 1) / 2 = 82884268760 from by norm_num]
      have h2 : (3 : ZMod 165768537521) ^ 82884268760 = ((165768537520 : ℕ) : ZMod 165768537521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (165768537521 - 1) / 5 = 33153707504 from by norm_num]
      have h2 : (3 : ZMod 165768537521) ^ 33153707504 = ((68616265392 : ℕ) : ZMod 165768537521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (165768537521 - 1) / 47 = 3526990160 from by norm_num]
      have h2 : (3 : ZMod 165768537521) ^ 3526990160 = ((165734983089 : ℕ) : ZMod 165768537521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (165768537521 - 1) / 2887 = 57418960 from by norm_num]
      have h2 : (3 : ZMod 165768537521) ^ 57418960 = ((6910349427 : ℕ) : ZMod 165768537521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (165768537521 - 1) / 15271 = 10855120 from by norm_num]
      have h2 : (3 : ZMod 165768537521) ^ 10855120 = ((78255376458 : ℕ) : ZMod 165768537521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_4363953127297 : Nat.Prime 4363953127297 := by
  refine lucas_primality 4363953127297 (5 : ZMod 4363953127297) ?_ (fun q hq hd => ?_)
  · rw [show 4363953127297 - 1 = 4363953127296 from by norm_num]
    reduce_mod_char
  · have e : 4363953127297 - 1 = [2 ^ 7, 3 ^ 1, 7 ^ 2, 127 ^ 1, 337 ^ 1, 5419 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4363953127297 - 1) / 2 = 2181976563648 from by norm_num]
      have h2 : (5 : ZMod 4363953127297) ^ 2181976563648 = ((4363953127296 : ℕ) : ZMod 4363953127297) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4363953127297 - 1) / 3 = 1454651042432 from by norm_num]
      have h2 : (5 : ZMod 4363953127297) ^ 1454651042432 = ((3735730723197 : ℕ) : ZMod 4363953127297) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4363953127297 - 1) / 7 = 623421875328 from by norm_num]
      have h2 : (5 : ZMod 4363953127297) ^ 623421875328 = ((4329593388929 : ℕ) : ZMod 4363953127297) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4363953127297 - 1) / 127 = 34361835648 from by norm_num]
      have h2 : (5 : ZMod 4363953127297) ^ 34361835648 = ((741582913463 : ℕ) : ZMod 4363953127297) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4363953127297 - 1) / 337 = 12949415808 from by norm_num]
      have h2 : (5 : ZMod 4363953127297) ^ 12949415808 = ((551396850060 : ℕ) : ZMod 4363953127297) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4363953127297 - 1) / 5419 = 805305984 from by norm_num]
      have h2 : (5 : ZMod 4363953127297) ^ 805305984 = ((603965658536 : ℕ) : ZMod 4363953127297) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_67254877 : Nat.Prime 67254877 := by
  refine lucas_primality 67254877 (2 : ZMod 67254877) ?_ (fun q hq hd => ?_)
  · rw [show 67254877 - 1 = 67254876 from by norm_num]
    reduce_mod_char
  · have e : 67254877 - 1 = [2 ^ 2, 3 ^ 2, 13 ^ 1, 131 ^ 1, 1097 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67254877 - 1) / 2 = 33627438 from by norm_num]
      have h2 : (2 : ZMod 67254877) ^ 33627438 = ((67254876 : ℕ) : ZMod 67254877) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67254877 - 1) / 3 = 22418292 from by norm_num]
      have h2 : (2 : ZMod 67254877) ^ 22418292 = ((32183595 : ℕ) : ZMod 67254877) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67254877 - 1) / 13 = 5173452 from by norm_num]
      have h2 : (2 : ZMod 67254877) ^ 5173452 = ((19873645 : ℕ) : ZMod 67254877) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67254877 - 1) / 131 = 513396 from by norm_num]
      have h2 : (2 : ZMod 67254877) ^ 513396 = ((18959693 : ℕ) : ZMod 67254877) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67254877 - 1) / 1097 = 61308 from by norm_num]
      have h2 : (2 : ZMod 67254877) ^ 61308 = ((36918246 : ℕ) : ZMod 67254877) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_28059810762433 : Nat.Prime 28059810762433 := by
  refine lucas_primality 28059810762433 (5 : ZMod 28059810762433) ?_ (fun q hq hd => ?_)
  · rw [show 28059810762433 - 1 = 28059810762432 from by norm_num]
    reduce_mod_char
  · have e : 28059810762433 - 1 = [2 ^ 6, 3 ^ 1, 41 ^ 1, 53 ^ 1, 67254877 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (28059810762433 - 1) / 2 = 14029905381216 from by norm_num]
      have h2 : (5 : ZMod 28059810762433) ^ 14029905381216 = ((28059810762432 : ℕ) : ZMod 28059810762433) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (28059810762433 - 1) / 3 = 9353270254144 from by norm_num]
      have h2 : (5 : ZMod 28059810762433) ^ 9353270254144 = ((25962592041197 : ℕ) : ZMod 28059810762433) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (28059810762433 - 1) / 41 = 684385628352 from by norm_num]
      have h2 : (5 : ZMod 28059810762433) ^ 684385628352 = ((2428815610770 : ℕ) : ZMod 28059810762433) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (28059810762433 - 1) / 53 = 529430391744 from by norm_num]
      have h2 : (5 : ZMod 28059810762433) ^ 529430391744 = ((28059810762305 : ℕ) : ZMod 28059810762433) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_67254877).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (28059810762433 - 1) / 67254877 = 417216 from by norm_num]
      have h2 : (5 : ZMod 28059810762433) ^ 417216 = ((27349741008203 : ℕ) : ZMod 28059810762433) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_1275445943747 : Nat.Prime 1275445943747 := by
  refine lucas_primality 1275445943747 (2 : ZMod 1275445943747) ?_ (fun q hq hd => ?_)
  · rw [show 1275445943747 - 1 = 1275445943746 from by norm_num]
    reduce_mod_char
  · have e : 1275445943747 - 1 = [2 ^ 1, 13 ^ 1, 227 ^ 1, 12239 ^ 1, 17657 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1275445943747 - 1) / 2 = 637722971873 from by norm_num]
      have h2 : (2 : ZMod 1275445943747) ^ 637722971873 = ((1275445943746 : ℕ) : ZMod 1275445943747) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1275445943747 - 1) / 13 = 98111226442 from by norm_num]
      have h2 : (2 : ZMod 1275445943747) ^ 98111226442 = ((315239952175 : ℕ) : ZMod 1275445943747) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1275445943747 - 1) / 227 = 5618704598 from by norm_num]
      have h2 : (2 : ZMod 1275445943747) ^ 5618704598 = ((537351048113 : ℕ) : ZMod 1275445943747) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1275445943747 - 1) / 12239 = 104211614 from by norm_num]
      have h2 : (2 : ZMod 1275445943747) ^ 104211614 = ((804237427832 : ℕ) : ZMod 1275445943747) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1275445943747 - 1) / 17657 = 72234578 from by norm_num]
      have h2 : (2 : ZMod 1275445943747) ^ 72234578 = ((1261028853167 : ℕ) : ZMod 1275445943747) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_1221691517 : Nat.Prime 1221691517 := by
  refine lucas_primality 1221691517 (2 : ZMod 1221691517) ?_ (fun q hq hd => ?_)
  · rw [show 1221691517 - 1 = 1221691516 from by norm_num]
    reduce_mod_char
  · have e : 1221691517 - 1 = [2 ^ 2, 673 ^ 1, 453823 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1221691517 - 1) / 2 = 610845758 from by norm_num]
      have h2 : (2 : ZMod 1221691517) ^ 610845758 = ((1221691516 : ℕ) : ZMod 1221691517) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1221691517 - 1) / 673 = 1815292 from by norm_num]
      have h2 : (2 : ZMod 1221691517) ^ 1815292 = ((1173629453 : ℕ) : ZMod 1221691517) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1221691517 - 1) / 453823 = 2692 from by norm_num]
      have h2 : (2 : ZMod 1221691517) ^ 2692 = ((256891420 : ℕ) : ZMod 1221691517) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_4651012967 : Nat.Prime 4651012967 := by
  refine lucas_primality 4651012967 (5 : ZMod 4651012967) ?_ (fun q hq hd => ?_)
  · rw [show 4651012967 - 1 = 4651012966 from by norm_num]
    reduce_mod_char
  · have e : 4651012967 - 1 = [2 ^ 1, 17 ^ 1, 3943 ^ 1, 34693 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4651012967 - 1) / 2 = 2325506483 from by norm_num]
      have h2 : (5 : ZMod 4651012967) ^ 2325506483 = ((4651012966 : ℕ) : ZMod 4651012967) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4651012967 - 1) / 17 = 273588998 from by norm_num]
      have h2 : (5 : ZMod 4651012967) ^ 273588998 = ((1226657812 : ℕ) : ZMod 4651012967) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4651012967 - 1) / 3943 = 1179562 from by norm_num]
      have h2 : (5 : ZMod 4651012967) ^ 1179562 = ((231159441 : ℕ) : ZMod 4651012967) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4651012967 - 1) / 34693 = 134062 from by norm_num]
      have h2 : (5 : ZMod 4651012967) ^ 134062 = ((3498147279 : ℕ) : ZMod 4651012967) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_4929910764223610387 : Nat.Prime 4929910764223610387 := by
  refine lucas_primality 4929910764223610387 (5 : ZMod 4929910764223610387) ?_ (fun q hq hd => ?_)
  · rw [show 4929910764223610387 - 1 = 4929910764223610386 from by norm_num]
    reduce_mod_char
  · have e : 4929910764223610387 - 1 = [2 ^ 1, 13 ^ 2, 31 ^ 1, 101161 ^ 1, 4651012967 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4929910764223610387 - 1) / 2 = 2464955382111805193 from by norm_num]
      have h2 : (5 : ZMod 4929910764223610387) ^ 2464955382111805193 = ((4929910764223610386 : ℕ) : ZMod 4929910764223610387) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4929910764223610387 - 1) / 13 = 379223904940277722 from by norm_num]
      have h2 : (5 : ZMod 4929910764223610387) ^ 379223904940277722 = ((386776397614436881 : ℕ) : ZMod 4929910764223610387) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4929910764223610387 - 1) / 31 = 159029379491084206 from by norm_num]
      have h2 : (5 : ZMod 4929910764223610387) ^ 159029379491084206 = ((876272047249366236 : ℕ) : ZMod 4929910764223610387) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4929910764223610387 - 1) / 101161 = 48733313868226 from by norm_num]
      have h2 : (5 : ZMod 4929910764223610387) ^ 48733313868226 = ((1202432423557561686 : ℕ) : ZMod 4929910764223610387) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_4651012967).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4929910764223610387 - 1) / 4651012967 = 1059964958 from by norm_num]
      have h2 : (5 : ZMod 4929910764223610387) ^ 1059964958 = ((419207815607921260 : ℕ) : ZMod 4929910764223610387) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_2432188932809 : Nat.Prime 2432188932809 := by
  refine lucas_primality 2432188932809 (3 : ZMod 2432188932809) ?_ (fun q hq hd => ?_)
  · rw [show 2432188932809 - 1 = 2432188932808 from by norm_num]
    reduce_mod_char
  · have e : 2432188932809 - 1 = [2 ^ 3, 17 ^ 1, 19 ^ 1, 41 ^ 1, 22957307 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2432188932809 - 1) / 2 = 1216094466404 from by norm_num]
      have h2 : (3 : ZMod 2432188932809) ^ 1216094466404 = ((2432188932808 : ℕ) : ZMod 2432188932809) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2432188932809 - 1) / 17 = 143069937224 from by norm_num]
      have h2 : (3 : ZMod 2432188932809) ^ 143069937224 = ((250587381542 : ℕ) : ZMod 2432188932809) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2432188932809 - 1) / 19 = 128009943832 from by norm_num]
      have h2 : (3 : ZMod 2432188932809) ^ 128009943832 = ((1013065432818 : ℕ) : ZMod 2432188932809) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2432188932809 - 1) / 41 = 59321681288 from by norm_num]
      have h2 : (3 : ZMod 2432188932809) ^ 59321681288 = ((840301574809 : ℕ) : ZMod 2432188932809) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2432188932809 - 1) / 22957307 = 105944 from by norm_num]
      have h2 : (3 : ZMod 2432188932809) ^ 105944 = ((1624432081126 : ℕ) : ZMod 2432188932809) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_1050705618973489 : Nat.Prime 1050705618973489 := by
  refine lucas_primality 1050705618973489 (7 : ZMod 1050705618973489) ?_ (fun q hq hd => ?_)
  · rw [show 1050705618973489 - 1 = 1050705618973488 from by norm_num]
    reduce_mod_char
  · have e : 1050705618973489 - 1 = [2 ^ 4, 3 ^ 3, 2432188932809 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1050705618973489 - 1) / 2 = 525352809486744 from by norm_num]
      have h2 : (7 : ZMod 1050705618973489) ^ 525352809486744 = ((1050705618973488 : ℕ) : ZMod 1050705618973489) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1050705618973489 - 1) / 3 = 350235206324496 from by norm_num]
      have h2 : (7 : ZMod 1050705618973489) ^ 350235206324496 = ((930838502012717 : ℕ) : ZMod 1050705618973489) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_2432188932809).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1050705618973489 - 1) / 2432188932809 = 432 from by norm_num]
      have h2 : (7 : ZMod 1050705618973489) ^ 432 = ((820171737968308 : ℕ) : ZMod 1050705618973489) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem bud_cons {m j i q : ℕ} {P S : Finset ℕ}
    (h : S ⊆ P ∧ 3 ^ j ∣ (2 ^ m + 1) * ∏ p ∈ S, (p + 1)) (hq : q ∈ P) (hqS : q ∉ S)
    (h3 : 3 ^ i ∣ q + 1) :
    insert q S ⊆ P ∧ 3 ^ (j + i) ∣ (2 ^ m + 1) * ∏ p ∈ insert q S, (p + 1) := by
  refine ⟨Finset.insert_subset hq h.1, ?_⟩
  rw [Finset.prod_insert hqS, pow_add]
  have e1 : (2 ^ m + 1) * ((q + 1) * ∏ p ∈ S, (p + 1)) =
      ((2 ^ m + 1) * ∏ p ∈ S, (p + 1)) * (q + 1) := by ring
  rw [e1]
  exact mul_dvd_mul h.2 h3

theorem k18e7_d21 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p)
    (hd : 2 ^ 21 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g5419 : 5419 ∈ P := S2 5419 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 5419 ∣ 2 ^ 21 + 1).trans hd)
  have g5 : 5 ∈ P := S1 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5419 g5419 (by norm_num)
  have g43 : 43 ∈ P := S2 43 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 43 ∣ 2 ^ 21 + 1).trans hd)
  have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 (by norm_num)
  have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
  have g271 : 271 ∈ P := S1 271 (by norm_num) (by norm_num) (hnz (by norm_num)) 5419 g5419 (by norm_num)
  have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 271 g271 (by norm_num)
  have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 (by norm_num)
  have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 2 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
    ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (by norm_num : 3 ^ 2 ∣ 2 ^ 21 + 1).trans hd⟩
  have b1 := bud_cons b0 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
  have b2 := bud_cons b1 g11 (by simp) (by norm_num : 3 ^ 1 ∣ 11 + 1)
  have b3 := bud_cons b2 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
  have b4 := bud_cons b3 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
  have b5 := bud_cons b4 g23 (by simp) (by norm_num : 3 ^ 1 ∣ 23 + 1)
  exact budget_kernel3 hP h3P E b5.1 ((pow_dvd_pow 3 (by norm_num)).trans b5.2)

theorem k18e7_d23 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p)
    (hd : 2 ^ 23 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g2796203 : 2796203 ∈ P := S2 2796203 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((by norm_num : 2796203 ∣ 2 ^ 23 + 1).trans hd)
  have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
  have g5419 : 5419 ∈ P := S1 5419 (by norm_num) (by norm_num) (hnz (by norm_num)) 2796203 g2796203 (by norm_num)
  have g5 : 5 ∈ P := S1 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5419 g5419 (by norm_num)
  have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 2796203 g2796203 (by norm_num)
  have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 (by norm_num)
  have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 (by norm_num)
  have g271 : 271 ∈ P := S1 271 (by norm_num) (by norm_num) (hnz (by norm_num)) 5419 g5419 (by norm_num)
  have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 271 g271 (by norm_num)
  have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 1 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
    ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (by norm_num : 3 ^ 1 ∣ 2 ^ 23 + 1).trans hd⟩
  have b1 := bud_cons b0 g2796203 (by simp) (by norm_num : 3 ^ 1 ∣ 2796203 + 1)
  have b2 := bud_cons b1 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
  have b3 := bud_cons b2 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
  have b4 := bud_cons b3 g11 (by simp) (by norm_num : 3 ^ 1 ∣ 11 + 1)
  have b5 := bud_cons b4 g23 (by simp) (by norm_num : 3 ^ 1 ∣ 23 + 1)
  have b6 := bud_cons b5 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
  exact budget_kernel3 hP h3P E b6.1 ((pow_dvd_pow 3 (by norm_num)).trans b6.2)

theorem k18_d31 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 31 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g715827883 : 715827883 ∈ P := S2 715827883 prime_715827883 (by norm_num) (hnz (by norm_num))
    ((by norm_num : 715827883 ∣ 2 ^ 31 + 1).trans hd)
  have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 715827883 g715827883 (by norm_num)
  have g3033169 : 3033169 ∈ P := S1 3033169 (by norm_num) (by norm_num) (hnz (by norm_num)) 715827883 g715827883 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 59 g59 3033169 g3033169 (by norm_num) (by norm_num)) (by norm_num)

theorem k18_d41 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 41 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g8831418697 : 8831418697 ∈ P := S2 8831418697 prime_8831418697 (by norm_num) (hnz (by norm_num))
    ((by norm_num : 8831418697 ∣ 2 ^ 41 + 1).trans hd)
  have g252283 : 252283 ∈ P := S1 252283 (by norm_num) (by norm_num) (hnz (by norm_num)) 8831418697 g8831418697 (by norm_num)
  have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 252283 g252283 (by norm_num)
  have g1069 : 1069 ∈ P := S1 1069 (by norm_num) (by norm_num) (hnz (by norm_num)) 252283 g252283 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 59 g59 1069 g1069 (by norm_num) (by norm_num)) (by norm_num)

theorem k18_d43 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 43 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g2932031007403 : 2932031007403 ∈ P := S2 2932031007403 prime_2932031007403 (by norm_num) (hnz (by norm_num))
    ((by norm_num : 2932031007403 ∣ 2 ^ 43 + 1).trans hd)
  have g8831418697 : 8831418697 ∈ P := S1 8831418697 prime_8831418697 (by norm_num) (hnz (by norm_num)) 2932031007403 g2932031007403 (by norm_num)
  have g252283 : 252283 ∈ P := S1 252283 (by norm_num) (by norm_num) (hnz (by norm_num)) 8831418697 g8831418697 (by norm_num)
  have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 252283 g252283 (by norm_num)
  have g1069 : 1069 ∈ P := S1 1069 (by norm_num) (by norm_num) (hnz (by norm_num)) 252283 g252283 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 59 g59 1069 g1069 (by norm_num) (by norm_num)) (by norm_num)

theorem k18_d47 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 47 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g165768537521 : 165768537521 ∈ P := S2 165768537521 prime_165768537521 (by norm_num) (hnz (by norm_num))
    ((by norm_num : 165768537521 ∣ 2 ^ 47 + 1).trans hd)
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 165768537521 g165768537521 (by norm_num)

theorem k18_d49 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 49 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g4363953127297 : 4363953127297 ∈ P := S2 4363953127297 prime_4363953127297 (by norm_num) (hnz (by norm_num))
    ((by norm_num : 4363953127297 ∣ 2 ^ 49 + 1).trans hd)
  exact S6 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 4363953127297 g4363953127297 (by norm_num)

theorem k18_d53 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 53 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g28059810762433 : 28059810762433 ∈ P := S2 28059810762433 prime_28059810762433 (by norm_num) (hnz (by norm_num))
    ((by norm_num : 28059810762433 ∣ 2 ^ 53 + 1).trans hd)
  have g1275445943747 : 1275445943747 ∈ P := S1 1275445943747 prime_1275445943747 (by norm_num) (hnz (by norm_num)) 28059810762433 g28059810762433 (by norm_num)
  have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 1275445943747 g1275445943747 (by norm_num)
  have g1221691517 : 1221691517 ∈ P := S1 1221691517 prime_1221691517 (by norm_num) (hnz (by norm_num)) 1275445943747 g1275445943747 (by norm_num)
  have g22623917 : 22623917 ∈ P := S1 22623917 (by norm_num) (by norm_num) (hnz (by norm_num)) 1221691517 g1221691517 (by norm_num)
  have g139 : 139 ∈ P := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 22623917 g22623917 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 139 g139 (by norm_num) (by norm_num)) (by norm_num)

theorem k18_d169 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 169 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have g4929910764223610387 : 4929910764223610387 ∈ P := S2 4929910764223610387 prime_4929910764223610387 (by norm_num) (hnz (by norm_num))
    ((by norm_num : 4929910764223610387 ∣ 2 ^ 169 + 1).trans hd)
  have g1050705618973489 : 1050705618973489 ∈ P := S1 1050705618973489 prime_1050705618973489 (by norm_num) (hnz (by norm_num)) 4929910764223610387 g4929910764223610387 (by norm_num)
  have g59 : 59 ∈ P := S1 59 (by norm_num) (by norm_num) (hnz (by norm_num)) 1050705618973489 g1050705618973489 (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1050705618973489 g1050705618973489 59 g59 (by norm_num) (by norm_num)) (by norm_num)

theorem two_cons {j i q : ℕ} {P S : Finset ℕ}
    (h : S ⊆ P ∧ 2 ^ j ∣ ∏ p ∈ S, (p + 1)) (hq : q ∈ P) (hqS : q ∉ S)
    (h2 : 2 ^ i ∣ q + 1) :
    insert q S ⊆ P ∧ 2 ^ (j + i) ∣ ∏ p ∈ insert q S, (p + 1) := by
  refine ⟨Finset.insert_subset hq h.1, ?_⟩
  rw [Finset.prod_insert hqS, pow_add, mul_comm]
  exact mul_dvd_mul h2 h.2

theorem two_budget {m e j : ℕ} {P S : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h4 : 4 ∣ 1 + 3 ^ e) (h : S ⊆ P ∧ 2 ^ j ∣ ∏ p ∈ S, (p + 1)) (hj : m ≤ j) : False := by
  have h3 : ¬ 2 ∣ 3 ^ e := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two Nat.prime_three).mp
      (Nat.prime_two.dvd_of_dvd_pow hd)
    omega
  apply not_two_pow_dvd hP h3 E
  have h1 : 2 ^ (m + 2) ∣ 2 ^ (j + 2) := pow_dvd_pow 2 (by omega)
  have h2 : 2 ^ (j + 2) ∣ (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) := by
    rw [pow_add, mul_comm]
    exact mul_dvd_mul h4 (h.2.trans (Finset.prod_dvd_prod_of_subset _ _ (fun p => p + 1) h.1))
  rw [mul_assoc]
  exact (h1.trans h2).mul_left _

theorem small_core {m e : ℕ} {P B : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (h4 : 4 ∣ 1 + 3 ^ e) (hB : B ⊆ P ∧ 2 ^ 6 ∣ ∏ p ∈ B, (p + 1))
    (n5 : 5 ∉ B) (n11 : 11 ∉ B) (n19 : 19 ∉ B) (n43 : 43 ∉ B) (n257 : 257 ∉ B) (n683 : 683 ∉ B)
    (n2731 : 2731 ∉ B) (hsmall : m ≤ 9 ∨ m = 11 ∨ m = 13) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have tail19 : 19 ∈ P → ∀ {j : ℕ} {S : Finset ℕ}, (S ⊆ P ∧ 2 ^ j ∣ ∏ p ∈ S, (p + 1)) →
      19 ∉ S → 5 ∉ S → m ≤ j + 3 → False := by
    intro g19 j S hS a19 a5 hj
    have g5 : 5 ∈ P := S1 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 (by norm_num)
    have c1 := two_cons hS g19 a19 (by norm_num : 2 ^ 2 ∣ 19 + 1)
    have c2 := two_cons c1 g5 (by simp [a5]) (by norm_num : 2 ^ 1 ∣ 5 + 1)
    exact two_budget hP E h4 c2 (by omega)
  have tail43 : 43 ∈ P → ∀ {j : ℕ} {S : Finset ℕ}, (S ⊆ P ∧ 2 ^ j ∣ ∏ p ∈ S, (p + 1)) →
      43 ∉ S → 11 ∉ S → m ≤ j + 4 → False := by
    intro g43 j S hS a43 a11 hj
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 (by norm_num)
    have c1 := two_cons hS g43 a43 (by norm_num : 2 ^ 2 ∣ 43 + 1)
    have c2 := two_cons c1 g11 (by simp [a11]) (by norm_num : 2 ^ 2 ∣ 11 + 1)
    exact two_budget hP E h4 c2 (by omega)
  have tail683 : 683 ∈ P → ∀ {j : ℕ} {S : Finset ℕ}, (S ⊆ P ∧ 2 ^ j ∣ ∏ p ∈ S, (p + 1)) →
      683 ∉ S → 19 ∉ S → 5 ∉ S → m ≤ j + 5 → False := by
    intro g683 j S hS a683 a19 a5 hj
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 683 g683 (by norm_num)
    have c1 := two_cons hS g683 a683 (by norm_num : 2 ^ 2 ∣ 683 + 1)
    exact tail19 g19 c1 (by simp [a19]) (by simp [a5]) (by omega)
  rcases hsmall with h | rfl | rfl
  · interval_cases m
    · exact two_budget hP E h4 hB (by norm_num)
    · exact two_budget hP E h4 hB (by norm_num)
    · exact two_budget hP E h4 hB (by norm_num)
    · exact two_budget hP E h4 hB (by norm_num)
    · exact two_budget hP E h4 hB (by norm_num)
    · exact two_budget hP E h4 hB (by norm_num)
    · exact two_budget hP E h4 hB (by norm_num)
    · exact tail43 (S2 43 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)) hB n43 n11
        (by norm_num)
    · have g257 : 257 ∈ P := S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
      have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
      have c1 := two_cons hB g257 n257 (by norm_num : 2 ^ 1 ∣ 257 + 1)
      exact tail43 g43 c1 (by simp [n43]) (by simp [n11]) (by norm_num)
    · exact tail19 (S2 19 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)) hB n19 n5
        (by norm_num)
  · exact tail683 (S2 683 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)) hB n683 n19
      n5 (by norm_num)
  · have g2731 : 2731 ∈ P := S2 2731 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g683 : 683 ∈ P := S1 683 (by norm_num) (by norm_num) (hnz (by norm_num)) 2731 g2731 (by norm_num)
    have c1 := two_cons hB g2731 n2731 (by norm_num : 2 ^ 2 ∣ 2731 + 1)
    exact tail683 g683 c1 (by simp [n683]) (by simp [n19]) (by simp [n5]) (by norm_num)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem table : ∀ i j : Fin 60, 3 ≤ i.val → 3 ≤ j.val → Odd i.val → Odd j.val →
  let a:=i.val*j.val
  a=9 ∨ a%30=15 ∨ a%34=17 ∨ a%38=19 ∨ a%42=21 ∨ a%46=23 ∨ a%50=25 ∨ a%54=27 ∨ a%58=29 ∨ a%62=31 ∨ a%66=33 ∨ a%70=35 ∨ a%74=37 ∨ a%78=39 ∨ a%82=41 ∨ a%86=43 ∨ a%94=47 ∨ a%98=49 ∨ a%106=53 ∨ a%110=55 ∨ a%118=59 ∨ a%130=65 ∨ a%154=77 ∨ a%182=91 ∨ a%242=121 ∨ a%286=143 ∨ a%338=169 := by decide +kernel

theorem of_factors {a m t:ℕ} {P:Finset ℕ} (hP:∀p∈P,p.Prime∧p≠2) (h3P:3∉P)
    (E : (2^a+1)*(1+3^7)*(∏p∈P,(p+1))=2^(a+1)*3^7*(∏p∈P,p))
    (mt : m*t=a) (sm : 3≤ m) (le : m≤t) (om : Odd m) (ot : Odd t) : 60≤t := by
  by_contra! h
  have row := table ⟨m,by omega⟩ ⟨t,h⟩ sm (sm.trans le) om ot
  change m*t=9 ∨ (m*t)%30=15 ∨ (m*t)%34=17 ∨ (m*t)%38=19 ∨ (m*t)%42=21 ∨ (m*t)%46=23 ∨ (m*t)%50=25 ∨ (m*t)%54=27 ∨ (m*t)%58=29 ∨ (m*t)%62=31 ∨ (m*t)%66=33 ∨ (m*t)%70=35 ∨ (m*t)%74=37 ∨ (m*t)%78=39 ∨ (m*t)%82=41 ∨ (m*t)%86=43 ∨ (m*t)%94=47 ∨ (m*t)%98=49 ∨ (m*t)%106=53 ∨ (m*t)%110=55 ∨ (m*t)%118=59 ∨ (m*t)%130=65 ∨ (m*t)%154=77 ∨ (m*t)%182=91 ∨ (m*t)%242=121 ∨ (m*t)%286=143 ∨ (m*t)%338=169 at row
  rw [mt] at row
  rcases row with h9|q|q|q|q|q|q|q|q|q|q|q|q|q|q|q|q|q|q|q|q|q|q|q|q|q|q
  · have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
      prime_dvd_prime_pow (by norm_num)
    have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 2 ^ 0 ∣ ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by simp⟩
    have b1 := two_cons b0 g547 (by simp) (by norm_num : 2 ^ 2 ∣ 547 + 1)
    have b2 := two_cons b1 g137 (by simp) (by norm_num : 2 ^ 1 ∣ 137 + 1)
    have b3 := two_cons b2 g23 (by simp) (by norm_num : 2 ^ 3 ∣ 23 + 1)
    exact small_core hP E (by norm_num) b3 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) (Or.inl (by omega))
  · exact kill3e7w_d15 hP h3P E (two_pow_add_one_dvd_of_odd_mul (d := 15) q)
  · exact kill3e7w_d17 hP h3P E (two_pow_add_one_dvd_of_odd_mul (d := 17) q)
  · exact kill3e7w_d19 hP h3P E (two_pow_add_one_dvd_of_odd_mul (d := 19) q)
  · exact k18e7_d21 hP h3P E (two_pow_add_one_dvd_of_odd_mul (d := 21) q)
  · exact k18e7_d23 hP h3P E (two_pow_add_one_dvd_of_odd_mul (d := 23) q)
  · exact kill2_d25 hP E (two_pow_add_one_dvd_of_odd_mul (d := 25) q)
  · exact kill2_d27 hP E (two_pow_add_one_dvd_of_odd_mul (d := 27) q)
  · exact kill2_d29 hP E (two_pow_add_one_dvd_of_odd_mul (d := 29) q)
  · exact k18_d31 hP E (two_pow_add_one_dvd_of_odd_mul (d := 31) q)
  · exact kill2_d33 hP E (two_pow_add_one_dvd_of_odd_mul (d := 33) q)
  · exact kill2_d35 hP E (two_pow_add_one_dvd_of_odd_mul (d := 35) q)
  · exact kill2_d37 hP E (two_pow_add_one_dvd_of_odd_mul (d := 37) q)
  · exact kill2_d39 hP E (two_pow_add_one_dvd_of_odd_mul (d := 39) q)
  · exact k18_d41 hP E (two_pow_add_one_dvd_of_odd_mul (d := 41) q)
  · exact k18_d43 hP E (two_pow_add_one_dvd_of_odd_mul (d := 43) q)
  · exact k18_d47 hP E (two_pow_add_one_dvd_of_odd_mul (d := 47) q)
  · exact k18_d49 hP E (two_pow_add_one_dvd_of_odd_mul (d := 49) q)
  · exact k18_d53 hP E (two_pow_add_one_dvd_of_odd_mul (d := 53) q)
  · exact kill2_d55 hP E (two_pow_add_one_dvd_of_odd_mul (d := 55) q)
  · exact kill2_d59 hP E (two_pow_add_one_dvd_of_odd_mul (d := 59) q)
  · exact kill2_d65 hP E (two_pow_add_one_dvd_of_odd_mul (d := 65) q)
  · exact kill2_d77 hP E (two_pow_add_one_dvd_of_odd_mul (d := 77) q)
  · exact kill2_d91 hP E (two_pow_add_one_dvd_of_odd_mul (d := 91) q)
  · exact kill2_d121 hP E (two_pow_add_one_dvd_of_odd_mul (d := 121) q)
  · exact kill2_d143 hP E (two_pow_add_one_dvd_of_odd_mul (d := 143) q)
  · exact k18_d169 hP E (two_pow_add_one_dvd_of_odd_mul (d := 169) q)

end Core2187Finite


namespace Core2187Odd

/-- At the exact seven-power core, the odd exponent in the unitary balance is prime. -/
theorem of_balance {a : ℕ} {S : Finset ℕ} (oa : Odd a)
    (hp : ∀ p ∈ S, p.Prime ∧ p≠2 ∧ p≠3)
    (E : (2^a+1)*(1+3^7)*(∏p∈S,(p+1))=2^(a+1)*3^7*(∏p∈S,p)) : a.Prime := by
  have ha : 0<a := by obtain ⟨k,h⟩ := oa; omega
  have ps (p:ℕ) (h:p∈S) := And.intro (hp p h).1 (hp p h).2.1
  have no3 : 3∉S := fun h => (hp _ h).2.2 rfl
  by_contra hc
  let F : Finset ℕ := {23,137,547}
  let P := S \ F
  obtain ⟨_,_,pr,natbal,ho,mass⟩ := Core2187Seed.residual ha hp E
  have pP (q:ℕ) (h:q∈P) := And.intro (pr q h).1 (pr q h).2.1
  have out (q:ℕ) (h:q∈P) : q∉insert 3 F := by
    obtain ⟨_,_,h3,hF⟩ := pr q h
    exact fun v => (Finset.mem_insert.mp v).elim h3 hF
  have ledger := Core2187Seed.binary_ledger ha pP natbal
  have apos : 1<a := by omega
  let m := a.minFac
  let t := a/m
  have pm : m.Prime := Nat.minFac_prime (by omega)
  have mt : m*t=a := Nat.mul_div_cancel' (Nat.minFac_dvd a)
  have le : m≤t := Nat.minFac_le_div (by omega) hc
  obtain ⟨om,ot⟩ := Nat.odd_mul.mp (mt ▸ oa)
  have hm : 3 ≤ m := by have := pm.two_le; have := Nat.odd_iff.mp om; omega
  have ht := Core2187Finite.of_factors ps no3 E mt hm le om ot
  exact Core2187Groups.incompatible hm om ht pP out (mt ▸ ho) mass ot

/-- Original R2 test, with its natural unitary divisor-sum product. -/
theorem of_test {a : ℕ} {S : Finset ℕ} (oa : Odd a)
    (hp : ∀p∈S,p.Prime ∧ ¬p∣2^a*3^7)
    (E : (∏q∈(2^a*3^7:ℕ).primeFactors,(1+q^(2^a*3^7:ℕ).factorization q))*
      (∏p∈S,(1+p))=(2*(2^a*3^7))*(∏p∈S,p)) : a.Prime := by
  have ha : 0<a := by obtain ⟨k,h⟩ := oa; omega
  have h2 := (dvd_pow_self 2 ha.ne').mul_right (3^7)
  have h3 := (dvd_pow_self 3 (by decide : 7≠0)).mul_left (2^a)
  apply of_balance oa (S:=S)
  · exact fun q v => ⟨(hp q v).1,by rintro rfl; exact (hp _ v).2 h2,by rintro rfl; exact (hp _ v).2 h3⟩
  · rw [Core2187Seed.sigma ha] at E
    have repl : (∏p∈S,(1+p))=∏p∈S,(p+1) := Finset.prod_congr rfl fun p _ => Nat.add_comm _ _
    rw [repl] at E
    rw [E,pow_succ (2:ℕ) a]
    ac_rfl

/-- Every odd binary exponent of a unitary perfect integer with exact odd powerful
core 3⁷ is prime. -/
theorem unitary_perfect {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hc : (∏p∈n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1),p^n.factorization p)=3^7)
    (oa : Odd (n.factorization 2)) : (n.factorization 2).Prime := by
  have h := OMA.R_Erdos1052_erdos_1052_R2.decompose hn
  dsimp only at h
  rw [hc] at h
  obtain ⟨_,_,S,_,hp,E,_,_⟩ := h
  exact of_test oa hp E

end Core2187Odd

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R16

/-- The remaining fixed-core finiteness problem at odd powerful cores other than 3⁷. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p∈c.primeFactors,2≤c.factorization p) → c≠3^7 →
    {a : ℕ | let b := 2^a*c
             let u := ∏q∈b.primeFactors,(1+q^b.factorization q)
             5≤a ∧ ∃ S : Finset ℕ,4≤S.card ∧ S⊆Finset.Icc 3 u ∧
               (∀p∈S,p.Prime ∧ ¬p∣b) ∧ u*(∏p∈S,(1+p))=(2*b)*∏p∈S,p}.Finite

/-- The remaining even and prime exponents at the exact core 3⁷. -/
def H2 : Prop :=
  {a : ℕ | let b := 2^a*3^7
           let u := ∏q∈b.primeFactors,(1+q^b.factorization q)
           (Even a ∨ a.Prime) ∧ 5≤a ∧ ∃ S : Finset ℕ,4≤S.card ∧ S⊆Finset.Icc 3 u ∧
             (∀p∈S,p.Prime ∧ ¬p∣b) ∧ u*(∏p∈S,(1+p))=(2*b)*∏p∈S,p}.Finite

/-- The sieve and two-group path bounds remove every odd composite exponent at
3⁷ from the original fixed-core finiteness test. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2.H2 := by
  intro others seven c odd powerful
  by_cases atSeven : c=3^7
  · subst c
    apply seven.subset
    intro a ha
    refine ⟨?_,ha⟩
    rcases Nat.even_or_odd a with ev|oa
    · exact Or.inl ev
    · obtain ⟨_,S,_,_,hp,bal⟩ := ha
      exact Or.inr (Core2187Odd.of_test oa hp bal)
  · exact others c odd powerful atSeven

end OMA.R_Erdos1052_erdos_1052_R2_H2_R16
