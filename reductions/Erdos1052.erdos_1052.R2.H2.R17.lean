import OMAReductions.R_Erdos1052_erdos_1052_R2

/-! # The exact odd powerful core 5² · 11² · 23⁴

No unitary perfect integer has this odd powerful core. The proof removes nine
forced simple primes, uses explicit shift contradictions for binary exponents
below 47, and checks a rational interval with an infinite Mersenne tail for
all greater exponents. The interval argument follows Graham's path bound and
@ubuwaits's unseeded search in [sections 10–12 of the core notes](https://github.com/ubuwaits/open-math-agents/blob/3956165ebdbbe5920bf147a1d571025cce305579/notes/Erdos1052/Erd%C5%91s1052-core-bounds.txt#L699-L816).
Two finite prime certificates are due to @adammcarter. This exact core exceeds
the published census ceiling of 10⁸. An independent finite program also
obtained the exclusion using a sharper path bound. -/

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

namespace Core846519025Seed

theorem block_subset {a : ℕ} {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime)
    (E : (2^a+1)*(887658824)*(∏ p ∈ S, (p+1)) =
      2^(a+1)*(846519025)*(∏ p ∈ S,p)) :
    ({7,13,19,31,37,43,61,1627,139921} : Finset ℕ) ⊆ S := by
  have force (q : ℕ) (hpr : q.Prime) (h2 : q ≠ 2) (hc : ¬q ∣ (846519025 : ℕ))
      (hd : q ∣ (2^a+1)*(887658824)*(∏ p ∈ S, (p+1))) : q ∈ S := by
    rw [E] at hd
    rcases hpr.dvd_mul.mp hd with h|h
    · rcases hpr.dvd_mul.mp h with h|h
      · exact (h2 ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp (hpr.dvd_of_dvd_pow h))).elim
      · exact (hc h).elim
    · obtain ⟨r,hr,hdq⟩ := (Prime.dvd_finsetProd_iff hpr.prime _).mp h
      rwa [(Nat.prime_dvd_prime_iff_eq hpr (hp r hr)).mp hdq]
  have source (q : ℕ) (hpr : q.Prime) (h2 : q ≠ 2) (hc : ¬q ∣ (846519025 : ℕ))
      (hd : q ∣ (887658824 : ℕ)) : q ∈ S :=
    force q hpr h2 hc ((hd.mul_left _).mul_right _)
  have shift (r q : ℕ) (hr : r ∈ S) (hpr : q.Prime) (h2 : q ≠ 2)
      (hc : ¬q ∣ (846519025 : ℕ)) (hd : q ∣ r+1) : q ∈ S :=
    force q hpr h2 hc ((hd.trans (Finset.dvd_prod_of_mem (fun p => p+1) hr)).mul_left _)
  have h13 := source 13 (by norm_num1) (by decide) (by decide) (by decide)
  have h61 := source 61 (by norm_num1) (by decide) (by decide) (by decide)
  have h139921 := source 139921 (by norm_num1) (by decide) (by decide) (by decide)
  have h1627 := shift 139921 1627 h139921 (by norm_num1) (by decide) (by decide) (by decide)
  have h43 := shift 139921 43 h139921 (by norm_num1) (by decide) (by decide) (by decide)
  have h31 := shift 61 31 h61 (by norm_num1) (by decide) (by decide) (by decide)
  have h37 := shift 1627 37 h1627 (by norm_num1) (by decide) (by decide) (by decide)
  have h19 := shift 37 19 h37 (by norm_num1) (by decide) (by decide) (by decide)
  have h7 := shift 13 7 h13 (by norm_num1) (by decide) (by decide) (by decide)
  simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using (show 7∈S ∧ 13∈S ∧ 19∈S ∧ 31∈S ∧ 37∈S ∧ 43∈S ∧ 61∈S ∧ 1627∈S ∧ 139921∈S from ⟨h7,h13,h19,h31,h37,h43,h61,h1627,h139921⟩)

theorem nat_balance {a : ℕ} {S : Finset ℕ}
    (E : (2^a+1)*(887658824)*(∏ p ∈ S, (p+1)) =
      2^(a+1)*(846519025)*(∏ p ∈ S,p))
    (hf : ({7,13,19,31,37,43,61,1627,139921} : Finset ℕ) ⊆ S) :
    let P := S \ {7,13,19,31,37,43,61,1627,139921}
    (2^a+1)*2^21*(∏ q ∈ P,(q+1)) = 2^(a+1)*1399205*(∏ q ∈ P,q) := by
  let F : Finset ℕ := {7,13,19,31,37,43,61,1627,139921}
  let P := S \ F
  change F ⊆ S at hf
  rw [← Finset.prod_sdiff hf (f := fun p => p+1),
      ← Finset.prod_sdiff hf (f := fun p => p)] at E
  change (2^a+1)*(887658824)*((∏ p ∈ P, (p+1))*(∏ p ∈ F, (p+1))) =
    2^(a+1)*(846519025)*((∏ p ∈ P,p)*(∏ p ∈ F,p)) at E
  rw [show (∏ p ∈ F, (p+1)) = 1692646875897528320 by decide,
      show (∏ p ∈ F,p) = 1184205721474067383 by decide] at E
  change (2^a+1)*2^21*(∏ p ∈ P, (p+1)) = 2^(a+1)*1399205*(∏ p ∈ P,p)
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 716444461491810766715)
  calc
    _ = (2^a+1)*(887658824)*((∏ p ∈ P, (p+1))*1692646875897528320) := by ring
    _ = 2^(a+1)*(846519025)*((∏ p ∈ P,p)*1184205721474067383) := E
    _ = _ := by ring

theorem residual_odd {a : ℕ} {P : Finset ℕ} (ha : 0 < a)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*2^21*(∏ q ∈ P,(q+1)) = 2^(a+1)*1399205*(∏ q ∈ P,q)) :
    (2^a+1)*(∏ q ∈ P,ordCompl[2] (q+1)) = 1399205*(∏ q ∈ P,q) := by
  have odd_map (A : Finset ℕ) (f : ℕ → ℕ) :
      ordCompl[2] (∏ q ∈ A, f q) = ∏ q ∈ A, ordCompl[2] (f q) := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert x A hx ih => simp only [Finset.prod_insert hx, Nat.ordCompl_mul, ih]
  have hd : 2 ∣ 2^a := dvd_pow_self _ ha.ne'
  have ho : ordCompl[2] (2^a+1) = 2^a+1 :=
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr (by omega))
  have hD : ordCompl[2] (1399205 : ℕ) = 1399205 :=
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr (by decide))
  have hprod : (∏ p ∈ P,ordCompl[2] p) = ∏ p ∈ P,p := by
    apply Finset.prod_congr rfl
    intro p h
    refine (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr ?_)
    exact fun hd => (hp p h).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hp p h).1).mp hd).symm
  simpa only [Nat.ordCompl_mul, Nat.ordCompl_self_pow Nat.prime_two, ho, hD, odd_map, hprod,
    mul_one, one_mul] using congrArg (fun x : ℕ => ordCompl[2] x) E

theorem residual_mass_exact {a : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, 0 < p)
    (E : (2^a+1)*2^21*(∏ q ∈ P,(q+1)) = 2^(a+1)*1399205*(∏ q ∈ P,q)) :
    (∏ q ∈ P,((q:ℚ)+1)/(q:ℚ)) = (2*1399205/((2:ℚ)^21))*((2:ℚ)^a/((2:ℚ)^a+1)) := by
  have hcast : ((2:ℚ)^a+1)*2^21*(∏ q ∈ P,((q:ℚ)+1)) =
      (2:ℚ)^(a+1)*1399205*(∏ q ∈ P,(q:ℚ)) := by
    simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat,
      Nat.cast_one] using congrArg (Nat.cast : ℕ → ℚ) E
  have hprod : (0:ℚ) < ∏ p ∈ P,(p:ℚ) := Finset.prod_pos fun q h => by exact_mod_cast hp q h
  rw [pow_succ (2 : ℚ) a] at hcast
  rw [Finset.prod_div_distrib]
  have ha : 0 < (2:ℚ)^a+1 := by positivity
  field_simp [hprod.ne',ha.ne']
  linear_combination hcast / 2

theorem residual_mass_lt {a : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, 0 < p)
    (E : (2^a+1)*2^21*(∏ q ∈ P,(q+1)) = 2^(a+1)*1399205*(∏ q ∈ P,q)) :
    (∏ q ∈ P,((q:ℚ)+1)/(q:ℚ)) < 2 / (2097152/1399205 : ℚ) := by
  rw [residual_mass_exact hp E]
  have h : (2:ℚ)^a / ((2:ℚ)^a+1) < 1 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  calc
    _ < (2*1399205/((2:ℚ)^21))*1 := mul_lt_mul_of_pos_left h (by positivity)
    _ = _ := by norm_num

theorem mass_add_inv {P : Finset ℕ} (hp : ∀ p ∈ P, 0 < p) :
    (∏ q ∈ P,(1+1/(q:ℚ))) = ∏ q ∈ P,((q:ℚ)+1)/(q:ℚ) := by
  apply Finset.prod_congr rfl
  intro q hq
  have hpos : (0:ℚ) < q := by exact_mod_cast hp q hq
  field_simp [hpos.ne']

theorem residual_mass_add_inv_lt {a : ℕ} {P : Finset ℕ} (hp : ∀ p ∈ P, 0 < p)
    (E : (2^a+1)*2^21*(∏ q ∈ P,(q+1)) = 2^(a+1)*1399205*(∏ q ∈ P,q)) :
    (∏ q ∈ P,(1+1/(q:ℚ))) < 2 / (2097152/1399205 : ℚ) := by
  rw [mass_add_inv hp]
  exact residual_mass_lt hp E

theorem binary_ledger {a : ℕ} {P : Finset ℕ} (ha : 0<a) (hp : ∀q∈P,q.Prime ∧ q≠2)
    (E : (2^a+1)*2^21*(∏q∈P,(q+1))=2^(a+1)*1399205*(∏q∈P,q)) :
    21+(∑q∈P,(q+1).factorization 2)=a+1 := by
  have hn : ∀p∈P,p≠0 := fun p h => (hp p h).1.ne_zero
  have hz : ∑q∈P,q.factorization 2=0 := Finset.sum_eq_zero fun q h =>
    Nat.factorization_eq_zero_of_not_dvd (fun d => (hp q h).2
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hp q h).1).mp d).symm)
  have ae : 2∣2^a := dvd_pow_self 2 ha.ne'
  have e0 : (2^a+1).factorization 2=0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
  have d0 : (1399205:ℕ).factorization 2=0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  have v := congrArg (fun x:ℕ => x.factorization 2) E
  change ((2^a+1)*2^21*(∏q∈P,(q+1))).factorization 2 =
    (2^(a+1)*1399205*(∏q∈P,q)).factorization 2 at v
  have sn : ∀q∈P,q+1≠0 := fun _ _ => by omega
  rw [Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr sn),
      Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr hn),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by decide)] at v
  simpa only [Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_prod_apply sn,Nat.factorization_prod_apply hn,hz,e0,d0,zero_add,add_zero] using v

theorem sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) (hc0 : c ≠ 0) :
    (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) = (2^a+1)*(∏ p ∈ c.primeFactors, (1+p^c.factorization p)) := by
  have hb : (2:ℕ)^a ≠ 0 := pow_ne_zero _ (by decide)
  have h2c : ¬2 ∣ c := by obtain ⟨i,hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2^a*c).factorization p =
      (if 2=p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0,Nat.prime_two.factorization_pow]
    simp [Finsupp.single_apply,eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0,Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union,Finset.prod_insert h2,hfac]
  simp only [if_true,h2val,add_zero,Nat.add_comm 1 (2^a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]

private theorem odd_demands_divide {a c : ℕ} {S : Finset ℕ}
    (hbal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p))*
      (∏ q ∈ S, (1+q)) = 2*(2^a*c)*(∏ q ∈ S, q)) :
    (∏ q ∈ S, ordCompl[2] (1+q)) ∣ c*∏ q ∈ S, q := by
  have hd := Finset.prod_dvd_prod_of_dvd (s:=S) (fun q : ℕ => ordCompl[2] (1+q))
    (fun q => 1+q) (fun q _ => Nat.ordCompl_dvd (1+q) 2)
  have hm := hd.trans (dvd_mul_left (∏ q ∈ S, (1+q))
    (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)))
  rw [hbal, show 2*(2^a*c)*(∏ q ∈ S, q) = 2^(a+1)*(c*∏ q ∈ S, q) by rw [pow_succ]; ac_rfl] at hm
  have hcop : (∏ q ∈ S, ordCompl[2] (1+q)).Coprime 2 :=
    Nat.coprime_prod_left_iff.mpr fun q _ =>
      (Nat.prime_two.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1+q≠0))).symm
  exact (hcop.pow_right (a+1)).dvd_of_dvd_mul_left hm


theorem core_sum :
  (∏p∈(846519025:ℕ).primeFactors,(1+p^(846519025:ℕ).factorization p))=887658824 := by
  rw [show (846519025:ℕ)=5^2*11^2*23^4 by decide,
    Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_prime_pow (by decide) (by decide : Nat.Prime 5),
    Nat.primeFactors_prime_pow (by decide) (by decide : Nat.Prime 11),
    Nat.primeFactors_prime_pow (by decide) (by decide : Nat.Prime 23),
    Nat.factorization_mul (by decide) (by decide),Nat.factorization_mul (by decide) (by decide),
    (by decide : Nat.Prime 5).factorization_pow, (by decide : Nat.Prime 11).factorization_pow,
    (by decide : Nat.Prime 23).factorization_pow]
  norm_num [Finset.singleton_union, Finset.prod_insert, Finsupp.single_apply]


/-- The actual R2 test at this core produces a residual support with its
binary demand, capacity and exact gain. -/
theorem prepare {a : ℕ} {S : Finset ℕ} (ha : 0<a)
    (hp : ∀p∈S,p.Prime ∧ ¬p∣2^a*846519025)
    (E : (∏q∈(2^a*846519025:ℕ).primeFactors,(1+q^(2^a*846519025:ℕ).factorization q))*
      (∏p∈S,(1+p))=(2*(2^a*846519025))*(∏p∈S,p)) :
    ∃P : Finset ℕ, 20≤a ∧ (∀p∈P,p.Prime ∧ p≠2 ∧ p∉({5,7,11,13,19,23,31,37,43,61,1627,139921}:Finset ℕ)) ∧
      (2^a+1)*(∏p∈P,ordCompl[2](p+1))=1399205*(∏p∈P,p) ∧
      (∏p∈P,(1+1/(p:ℚ)))=(1399205/1048576:ℚ)*((2:ℚ)^a/((2:ℚ)^a+1)) := by
  rw [sigma_power_two_times ha (by decide : Odd 846519025) (by decide),core_sum] at E
  have repl : (∏p∈S,(1+p))=∏p∈S,(p+1) := Finset.prod_congr rfl fun p _ => Nat.add_comm _ _
  rw [repl] at E
  have full : (2^a+1)*887658824*(∏p∈S,(p+1))=2^(a+1)*846519025*(∏p∈S,p) := by
    rw [E,pow_succ (2:ℕ) a]
    ac_rfl
  let F : Finset ℕ := ({7,13,19,31,37,43,61,1627,139921}:Finset ℕ)
  let P := S \ F
  have sub : F⊆S := block_subset (fun p h => (hp p h).1) full
  have pr (p : ℕ) (h : p∈P) := (hp p (Finset.mem_sdiff.mp h).1).1
  have off (p : ℕ) (h : p∈P) := (hp p (Finset.mem_sdiff.mp h).1).2
  have oddp (p : ℕ) (h : p∈P) : p≠2 := by
    rintro rfl
    exact off _ h ((dvd_pow_self 2 ha.ne').mul_right _)
  have no (p : ℕ) (h : p∈P) : p∉({5,7,11,13,19,23,31,37,43,61,1627,139921}:Finset ℕ) := by
    have nF := (Finset.mem_sdiff.mp h).2
    change p∉({7,13,19,31,37,43,61,1627,139921}:Finset ℕ) at nF
    have forbid {r : ℕ} (hd:r∣846519025) : p≠r := by rintro rfl; exact off _ h (hd.mul_left _)
    have n5 := forbid (by decide : 5∣846519025)
    have n11 := forbid (by decide : 11∣846519025)
    have n23 := forbid (by decide : 23∣846519025)
    simp only [Finset.mem_insert,Finset.mem_singleton] at nF ⊢
    tauto
  have natbal := nat_balance full sub
  have pP (p:ℕ) (h:p∈P) := And.intro (pr p h) (oddp p h)
  have ledger := binary_ledger ha pP natbal
  refine ⟨P,by omega,fun p h => ⟨pr p h,oddp p h,no p h⟩,residual_odd ha pP natbal,?_⟩
  rw [mass_add_inv (fun p (h:p∈P) => (pr p h).pos),residual_mass_exact (fun p (h:p∈P) => (pr p h).pos) natbal]
  norm_num
end Core846519025Seed


/- Small prime and Lucas certificates use @adammcarter’s accepted exponent-seven sieve. -/
namespace Core846519025Small
theorem zmod_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : ((c : ℕ) : ZMod p) ≠ 1 := by
  intro h'
  apply h
  have h2 : ((c : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h'
  exact (ZMod.natCast_eq_natCast_iff' c 1 p).mp h2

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

theorem excluded {a : ℕ} {P : Finset ℕ} (ha : 20≤a) (hi : a<47)
    (hp : ∀p∈P,p.Prime ∧ p≠2 ∧ p∉({5,7,11,13,19,23,31,37,43,61,1627,139921}:Finset ℕ))
    (E : (2^a+1)*(∏p∈P,ordCompl[2](p+1))=1399205*(∏p∈P,p)) : False := by
  have mem {p : ℕ} (pp : p.Prime) (pd : ¬p∣1399205)
      (dd : p∣(2^a+1)*(∏q∈P,ordCompl[2](q+1))) : p∈P := by
    rw [E] at dd
    obtain ⟨r,hr,dv⟩ := (pp.prime.dvd_finsetProd_iff (fun p:ℕ => p)).mp ((pp.dvd_mul.mp dd).resolve_left pd)
    rwa [(Nat.prime_dvd_prime_iff_eq pp (hp r hr).1).mp dv]
  have seed {p : ℕ} (pp : p.Prime) (pd : ¬p∣1399205) (dv : p∣2^a+1) : p∈P :=
    mem pp pd (dvd_mul_of_dvd_left dv _)
  have shift {p q : ℕ} (pp : p.Prime) (pd : ¬p∣1399205) (oddp : ¬2∣p)
      (hq : q∈P) (dv : p∣q+1) : p∈P :=
    mem pp pd (dvd_mul_of_dvd_right ((Nat.dvd_ordCompl_of_dvd_not_dvd dv oddp).trans
      (Finset.dvd_prod_of_mem (fun r:ℕ => ordCompl[2](r+1)) hq)) _)
  have d9 : ¬9∣(2^a+1)*(∏q∈P,ordCompl[2](q+1)) := by
    rw [E]
    intro h
    have hd := (by decide : Nat.Coprime 9 1399205).dvd_of_dvd_mul_left h
    have sf : Squarefree (∏q∈P,q) := by
      refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p ph q qh ne => ?_) (fun p h => (hp p h).1.squarefree)
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp p ph).1 (hp q qh).1).mpr ne)
    exact (by decide : ¬ IsUnit (3:ℕ)) (sf 3 hd)
  have d25 : ¬25∣(2^a+1)*(∏q∈P,ordCompl[2](q+1)) := by
    rw [E]
    intro h
    have hd : 5∣279841*(∏q∈P,q) := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<5)
      (show 5*5∣5*(279841*(∏q∈P,q)) by simpa only [←Nat.mul_assoc] using h)
    have hprod := (by decide : Nat.Coprime 5 279841).dvd_of_dvd_mul_left hd
    obtain ⟨q,hq,qd⟩ := ((by decide : Nat.Prime 5).prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hprod
    have qt := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) (hp q hq).1).mp qd
    subst q
    exact (hp 5 hq).2.2 (by decide)
  have feed {a0 v k : ℕ} (hm:a=a0) (hv:v∈P) (hk:k∣(2^a0+1)*ordCompl[2](v+1)) :
      k∣(2^a+1)*(∏p∈P,ordCompl[2](p+1)) := by
    rw [hm]
    exact hk.trans (Nat.mul_dvd_mul_left _ (Finset.dvd_prod_of_mem (fun p : ℕ => ordCompl[2](p+1)) hv))
  interval_cases a
  · have h17 := seed (p:=17) (by norm_num1) (by decide) (by decide)
    exact d9 (feed rfl h17 (Nat.mul_dvd_mul (by decide : 1∣2^20+1) (Nat.dvd_ordCompl_of_dvd_not_dvd (by decide : 9∣17+1) (by decide : ¬2∣9))))
  · have h43 := seed (p:=43) (by norm_num1) (by decide) (by decide)
    exact (hp 43 h43).2.2 (by decide)
  · have h397 := seed (p:=397) (by norm_num1) (by decide) (by decide)
    have h199 := shift (p:=199) (by norm_num1) (by decide) (by decide) h397 (by decide)
    exact d25 (feed rfl h199 (Nat.mul_dvd_mul (by decide : 5∣2^22+1) (Nat.dvd_ordCompl_of_dvd_not_dvd (by decide : 5∣199+1) (by decide : ¬2∣5))))
  · have h2796203 := seed (p:=2796203) (by norm_num1) (by decide) (by decide)
    have h43 := shift (p:=43) (by norm_num1) (by decide) (by decide) h2796203 (by decide)
    exact (hp 43 h43).2.2 (by decide)
  · have h97 := seed (p:=97) (by norm_num1) (by decide) (by decide)
    have h7 := shift (p:=7) (by norm_num1) (by decide) (by decide) h97 (by decide)
    exact (hp 7 h7).2.2 (by decide)
  · have h11 := seed (p:=11) (by norm_num1) (by decide) (by decide)
    exact (hp 11 h11).2.2 (by decide)
  · have h53 := seed (p:=53) (by norm_num1) (by decide) (by decide)
    exact d9 (feed rfl h53 (Nat.mul_dvd_mul (by decide : 1∣2^26+1) (Nat.dvd_ordCompl_of_dvd_not_dvd (by decide : 9∣53+1) (by decide : ¬2∣9))))
  · have h19 := seed (p:=19) (by norm_num1) (by decide) (by decide)
    exact (hp 19 h19).2.2 (by decide)
  · have h17 := seed (p:=17) (by norm_num1) (by decide) (by decide)
    exact d9 (feed rfl h17 (Nat.mul_dvd_mul (by decide : 1∣2^28+1) (Nat.dvd_ordCompl_of_dvd_not_dvd (by decide : 9∣17+1) (by decide : ¬2∣9))))
  · have h59 := seed (p:=59) (by norm_num1) (by decide) (by decide)
    exact d9 (feed rfl h59 (Nat.mul_dvd_mul (by decide : 3∣2^29+1) (Nat.dvd_ordCompl_of_dvd_not_dvd (by decide : 3∣59+1) (by decide : ¬2∣3))))
  · have h13 := seed (p:=13) (by norm_num1) (by decide) (by decide)
    exact (hp 13 h13).2.2 (by decide)
  · have h715827883 := seed (p:=715827883) prime_715827883 (by decide) (by decide)
    have h3033169 := shift (p:=3033169) (by norm_num1) (by decide) (by decide) h715827883 (by decide)
    have h7 := shift (p:=7) (by norm_num1) (by decide) (by decide) h3033169 (by decide)
    exact (hp 7 h7).2.2 (by decide)
  · have h641 := seed (p:=641) (by norm_num1) (by decide) (by decide)
    have h107 := shift (p:=107) (by norm_num1) (by decide) (by decide) h641 (by decide)
    exact d9 (feed rfl h107 (Nat.mul_dvd_mul (by decide : 1∣2^32+1) (Nat.dvd_ordCompl_of_dvd_not_dvd (by decide : 9∣107+1) (by decide : ¬2∣9))))
  · exact d9 (dvd_mul_of_dvd_left (by decide : 9∣2^33+1) _)
  · have h953 := seed (p:=953) (by norm_num1) (by decide) (by decide)
    exact d9 (feed rfl h953 (Nat.mul_dvd_mul (by decide : 1∣2^34+1) (Nat.dvd_ordCompl_of_dvd_not_dvd (by decide : 9∣953+1) (by decide : ¬2∣9))))
  · have h11 := seed (p:=11) (by norm_num1) (by decide) (by decide)
    exact (hp 11 h11).2.2 (by decide)
  · have h17 := seed (p:=17) (by norm_num1) (by decide) (by decide)
    exact d9 (feed rfl h17 (Nat.mul_dvd_mul (by decide : 1∣2^36+1) (Nat.dvd_ordCompl_of_dvd_not_dvd (by decide : 9∣17+1) (by decide : ¬2∣9))))
  · have h1777 := seed (p:=1777) (by norm_num1) (by decide) (by decide)
    have h7 := shift (p:=7) (by norm_num1) (by decide) (by decide) h1777 (by decide)
    exact (hp 7 h7).2.2 (by decide)
  · have h229 := seed (p:=229) (by norm_num1) (by decide) (by decide)
    exact d25 (feed rfl h229 (Nat.mul_dvd_mul (by decide : 5∣2^38+1) (Nat.dvd_ordCompl_of_dvd_not_dvd (by decide : 5∣229+1) (by decide : ¬2∣5))))
  · exact d9 (dvd_mul_of_dvd_left (by decide : 9∣2^39+1) _)
  · have h257 := seed (p:=257) (by norm_num1) (by decide) (by decide)
    have h43 := shift (p:=43) (by norm_num1) (by decide) (by decide) h257 (by decide)
    exact (hp 43 h43).2.2 (by decide)
  · have h83 := seed (p:=83) (by norm_num1) (by decide) (by decide)
    have h7 := shift (p:=7) (by norm_num1) (by decide) (by decide) h83 (by decide)
    exact (hp 7 h7).2.2 (by decide)
  · have h13 := seed (p:=13) (by norm_num1) (by decide) (by decide)
    exact (hp 13 h13).2.2 (by decide)
  · have h2932031007403 := seed (p:=2932031007403) prime_2932031007403 (by decide) (by decide)
    have h83 := shift (p:=83) (by norm_num1) (by decide) (by decide) h2932031007403 (by decide)
    have h7 := shift (p:=7) (by norm_num1) (by decide) (by decide) h83 (by decide)
    exact (hp 7 h7).2.2 (by decide)
  · have h17 := seed (p:=17) (by norm_num1) (by decide) (by decide)
    exact d9 (feed rfl h17 (Nat.mul_dvd_mul (by decide : 1∣2^44+1) (Nat.dvd_ordCompl_of_dvd_not_dvd (by decide : 9∣17+1) (by decide : ¬2∣9))))
  · have h11 := seed (p:=11) (by norm_num1) (by decide) (by decide)
    exact (hp 11 h11).2.2 (by decide)
  · have h277 := seed (p:=277) (by norm_num1) (by decide) (by decide)
    have h139 := shift (p:=139) (by norm_num1) (by decide) (by decide) h277 (by decide)
    have h7 := shift (p:=7) (by norm_num1) (by decide) (by decide) h139 (by decide)
    exact (hp 7 h7).2.2 (by decide)
end Core846519025Small


namespace Core846Interval

open Core19181Capacity Core19181Reflection Core19181MersenneTail

/- Soundness of the full residual interval at the exact core 846519025. The supplied extra screen must keep every prime. -/
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
theorem rows_sound (row : ℕ → ℕ → List (ℕ × ℕ × ℕ))
    (mem_row_of_form : ∀ {N q b t : ℕ}, 0<t → 1≤b → q+1=2^b*t → N≤q → q≤64*N →
      q.Prime → q∉({5,7,11,13,19,23,31,37,43,61,1627,139921}:Finset ℕ) →
      (q,t,b)∈row N t)
    (row_spec : ∀ {N t : ℕ} {h : ℕ × ℕ × ℕ}, 0<t → h∈row N t →
      N≤h.1 ∧ h.1≤64*N ∧ h.2.1=t ∧ 1≤h.2.2 ∧ h.1+1=2^h.2.2*t) :
  let gain (R : Finset ℕ) : ℚ := ∏ p ∈ R, (1+1/(p:ℚ))
  let Eligible (q : ℕ) : Prop := q ∉ ({5,7,11,13,19,23,31,37,43,61,1627,139921} : Finset ℕ)
  let oddPart (q : ℕ) : ℕ := ordCompl[2] (q+1)
  let Capacity (R : Finset ℕ) (D : ℕ) : Prop := (∏ q ∈ R, oddPart q) ∣ D*∏ q ∈ R, q
  let initialL : List ℕ := [5,23,23,23,23]
  let target : ℚ := 1399205/2^20
  let coefficient : ℕ := 2^67
  let lin (B : ℕ) := coefficient * 2^B
  let low (D : ℕ) := (2^47-1)*D
  let high (D : ℕ) := 2^47*D
  let invariant (B D : ℕ) (R : Finset ℕ) : Prop := low D*(∏ p ∈ R,p) ≤ lin B*(∏ p ∈ R,(p+1)) ∧ lin B*(∏ p ∈ R,(p+1)) < high D*(∏ p ∈ R,p)
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let Step := Sum Bool (Sum St (Hit × St × St))
  let subProducts (L : List ℕ) : List ℕ := L.foldr (fun p xs => xs ++ xs.map (p*·)) [1]
  let bounded (N : ℕ) (L : List ℕ) : List ℕ := L.foldr (fun p xs =>
    xs ++ xs.filterMap (fun t => if 2*p*t ≤ 64*N+1 then some (p*t) else none)) [1]
  let hits (N : ℕ) (L : List ℕ) : List Hit := (bounded N L).flatMap (row N)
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
  (∃ fuel, accepted fuel (3,initialL,0) = true) →
  ∀ {R : Finset ℕ} (hp : ∀ q ∈ R,q.Prime ∧ q≠2)
      (he : ∀ q ∈ R,Eligible q) (hc : Capacity R initialL.prod)
      (hlo : target*(1-1/2^47) ≤ gain R) (hhi : gain R < target), False := by
  intro gain Eligible oddPart Capacity initialL target coefficient lin low high invariant Hit St Step subProducts bounded hits label lower pick firstHit debit den cutoff scale rounded tailPower mersenneCost totalCost below skip take step accepted roots mass lowerStep StateBalance calculation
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
    have hL : (0:ℚ)<(low D:ℚ) := by exact_mod_cast (Nat.mul_pos (by decide : 0<((2:ℕ)^47-1)) hD)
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
  have bounded_sub (N : ℕ) (L : List ℕ) : ∀{x:ℕ}, x∈bounded N L → x∈subProducts L := by
    induction L with
    | nil => exact fun h => h
    | cons p L ih =>
      intro x h
      change x ∈ bounded N L ++ _ at h
      change x ∈ subProducts L ++ _
      rcases List.mem_append.mp h with h|h
      · exact List.mem_append.mpr (Or.inl (ih h))
      · obtain ⟨t,ht,hx⟩ := List.mem_filterMap.mp h
        split at hx
        · have eq := Option.some.inj hx
          exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨t,ih ht,eq⟩))
        · simp at hx
  have bounded_keep (N : ℕ) (L : List ℕ) (hL : ∀p∈L,0<p) :
      ∀{x:ℕ}, x∈subProducts L → 2*x≤64*N+1 → x∈bounded N L := by
    induction L with
    | nil => exact fun h _ => h
    | cons p L ih =>
      intro x h hx
      change x∈subProducts L ++ _ at h
      change x∈bounded N L ++ _
      have hp := hL p (by simp)
      have htail := fun y (hy:y∈L) => hL y (List.mem_cons_of_mem _ hy)
      rcases List.mem_append.mp h with h|h
      · exact List.mem_append.mpr (Or.inl (ih htail h hx))
      · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
        have tlt : t≤p*t := Nat.le_mul_of_pos_left t hp
        have hh : 2*p*t≤64*N+1 := by simpa [Nat.mul_assoc] using hx
        exact List.mem_append.mpr (Or.inr (List.mem_filterMap.mpr
          ⟨t,ih htail ht (by omega),by simp [hh]⟩))
  have root_mem_hits {R : Finset ℕ} {L : List ℕ} {q N : ℕ}
      (hcap : Capacity R L.prod)
      (hR : ∀ r ∈ R, r.Prime ∧ r ≠ 2) (hL : ∀ p ∈ L, Nat.Prime p)
      (hq : q ∈ R) (hroot : ∀ r ∈ R, ¬r ∣ q+1) (he : Eligible q)
      (hlo : N ≤ q) (hhi : q ≤ 64*N) :
      (⟨q,oddPart q,(q+1).factorization 2⟩ : Hit) ∈ hits N L := by
    obtain ⟨hb,hd,hform⟩ := root_form hcap hR hq hroot
    obtain ⟨_,_,_,ht⟩ := divisor_sublist hL hd
    have hp : 0 < oddPart q := Nat.ordCompl_pos 2 (by omega : q+1 ≠ 0)
    change oddPart q ∈ subProducts L at ht
    change q+1=2^((q+1).factorization 2)*oddPart q at hform
    have lower : 2≤(2:ℕ)^((q+1).factorization 2) := by
      simpa using Nat.pow_le_pow_right (by decide : 0<2) hb
    have bound := Nat.mul_le_mul_right (oddPart q) lower
    apply List.mem_flatMap.mpr
    exact ⟨_,bounded_keep N L (fun y h => (hL y h).pos) ht (by omega),
      mem_row_of_form hp hb hform hlo hhi (hR q hq).1 he⟩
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
  have hits_spec {N : ℕ} {L : List ℕ} {h : Hit}
      (hpos : ∀ p ∈ L, 0 < p) (hh : h ∈ hits N L) :
      N ≤ h.1 ∧ h.1 ≤ 64*N ∧ h.2.1 ∈ subProducts L ∧ 1 ≤ h.2.2 ∧
        h.1+1 = 2^h.2.2*h.2.1 := by
    obtain ⟨t,ht,hr⟩ := List.mem_flatMap.mp hh
    replace ht := bounded_sub N L ht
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
        (hfloor q hm) hH (hR q hm).1 (helig q hm)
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
  have from_root {R : Finset ℕ} (hp : ∀ q ∈ R,q.Prime ∧ q≠2)
      (he : ∀ q ∈ R,Eligible q) (hc : Capacity R initialL.prod)
      (hlo : target*(1-1/2^47) ≤ gain R)
      (hhi : gain R < target) : False := by
    obtain ⟨fuel,verified⟩ := calculation
    apply accepted_impossible verified (R := R)
    have supplies : ∀ q ∈ initialL, q.Prime ∧ q≠2 := by
      simp [initialL] <;> norm_num
    have external : ∀ p ∈ initialL,p ∉ R := by
      intro p hP hR
      have ex := he p hR
      change p∉({5,7,11,13,19,23,31,37,43,61,1627,139921}:Finset ℕ) at ex
      simp only [initialL,List.mem_cons,List.not_mem_nil,or_false] at hP
      rcases hP with rfl|rfl|rfl|rfl|rfl <;> exact ex (by decide)
    have un : ∀ p ∈ R,p.Prime ∧ p ≠ 2 ∧ ¬p ∣ initialL.prod := by
      intro p hR
      refine ⟨(hp p hR).1,(hp p hR).2,?_⟩
      intro dvd
      exact external p (prime_mem_of_dvd_list (hp p hR).1 (fun q h => (supplies q h).1) dvd) hR
    have lower : (low initialL.prod : ℚ) ≤ (lin 0:ℚ)*gain R := by
      norm_num [low,lin,coefficient,initialL,target] at hlo ⊢ <;> linarith
    have upper : (lin 0:ℚ)*gain R < (high initialL.prod : ℚ) := by
      norm_num [high,lin,coefficient,initialL,target] at hhi ⊢ <;> linarith
    refine ⟨root_interval (fun q h => (hp q h).1.pos) lower upper,hc,hp,supplies,external,he,?_,(show 3 ≤ 3 from le_rfl),unique_consumers un hc⟩
    intro p h
    have x := (hp p h).1.two_le
    have y := (hp p h).2
    change 3 ≤ p
    omega
  exact @from_root

end Core846Interval

namespace Core846Rows

/-- A proper gcd is a compositeness witness for any lookup data. -/
theorem prime_gcd {q:ℕ} (hq:q.Prime) (w:ℕ) : q.gcd w=1 ∨ q.gcd w=q :=
  (Nat.dvd_prime hq).mp (Nat.gcd_dvd_left _ _)

theorem rules (cells : ℕ → List ℕ)
    (valid : ∀ (i z b : ℕ), i<4096 → z∈cells i → 1≤b → b≤z%64 →
      let t := 2*(4096*(z >>> (6+z%64))+i)+1
      (2^b*t-1).Prime → 2^b*t-1∉({5,7,11,13,19,23,31,37,43,61,1627,139921}:Finset ℕ) →
      (z >>> 6).testBit (b-1)=true) :
  let start (N t : ℕ) := max 1 ((N/t).log2+1)
  let row (N t : ℕ) : List (ℕ × ℕ × ℕ) :=
    if 64*N+1<2*t then [] else
    let i := t/2%4096
    let found := (cells i).find? fun z => 2*(4096*(z >>> (6+z%64))+i)+1 == t
    let mask := match found with
      | none => 127
      | some z => if start N t+6≤z%64 then (z >>> (6+(start N t-1))) %128 else 127
    if mask=0 then [] else
    (List.range 7).filterMap fun j =>
      let b := start N t+j
      let q := 2^b*t-1
      if mask.testBit j && decide (N≤q ∧ q≤64*N) then some (q,t,b) else none
  (∀{N q b t:ℕ}, 0<t → 1≤b → q+1=2^b*t → N≤q → q≤64*N → q.Prime →
      q∉({5,7,11,13,19,23,31,37,43,61,1627,139921}:Finset ℕ) → (q,t,b)∈row N t) ∧
    (∀{N t:ℕ} {h:ℕ×ℕ×ℕ}, 0<t → h∈row N t →
      N≤h.1 ∧ h.1≤64*N ∧ h.2.1=t ∧ 1≤h.2.2 ∧ h.1+1=2^h.2.2*t) := by
  intro start row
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
  have fullBit (j : ℕ) (hj : j<7) : (127:ℕ).testBit j=true := by interval_cases j <;> decide
  constructor
  · intro N q b t ht hb heq hlo hhi pr permitted
    obtain ⟨j,hj,hjb⟩ := exponent_in_row ht hb heq hlo hhi
    have jr := List.mem_range.mp hj
    have hs : 1≤ start N t := by dsimp only [start]; omega
    have qeq : 2^b*t-1=q := by omega
    have dt := Nat.mul_le_mul_right t (show 2≤2^b from by simpa using Nat.pow_le_pow_right (by decide : 0<2) hb)
    have gate : ¬64*N+1<2*t := by omega
    let i := t/2%4096
    let found := (cells i).find? fun z => 2*(4096*(z >>> (6+z%64))+i)+1 == t
    let mask := match found with
      | none => 127
      | some z => if start N t+6≤z%64 then (z >>> (6+(start N t-1))) %128 else 127
    have bit : mask.testBit j=true := by
      cases ev : found with
      | none => simpa [mask,ev] using fullBit j jr
      | some z =>
        obtain ⟨mem,eqv⟩ : z∈cells i ∧ 2*(4096*(z >>> (6+z%64))+i)+1=t :=
          ⟨List.mem_of_find?_eq_some ev, by simpa only [beq_iff_eq] using List.find?_some ev⟩
        by_cases bound : start N t+6≤z%64
        · have be : b≤z%64 := by omega
          have vz := valid i z b (Nat.mod_lt _ (by decide)) mem hb be
          dsimp only at vz
          rw [eqv,qeq] at vz
          obtain hbit := vz pr permitted
          rw [Nat.testBit_shiftRight] at hbit
          have idx : 6+(start N t-1)+j=6+(b-1) := by omega
          simp only [mask,ev,if_pos bound]
          change ((z >>> (6+(start N t-1))) % 2^7).testBit j=true
          simpa only [Nat.testBit_mod_two_pow,decide_eq_true jr,Bool.true_and,
            Nat.testBit_shiftRight,idx] using hbit
        · simpa [mask,ev,bound] using fullBit j jr
    have mn : mask≠0 := by rintro hz; simp [hz] at bit
    dsimp only [row]
    simp only [if_neg gate]
    change (q,t,b)∈(if mask=0 then [] else _)
    rw [if_neg mn]
    exact List.mem_filterMap.mpr ⟨j,hj, by simp [hjb,qeq,hlo,hhi]; exact bit⟩
  · intro N t h ht mem
    let i := t/2%4096
    let found := (cells i).find? fun z => 2*(4096*(z >>> (6+z%64))+i)+1 == t
    let mask := match found with
      | none => 127
      | some z => if start N t+6≤z%64 then (z >>> (6+(start N t-1))) %128 else 127
    by_cases gate : 64*N+1<2*t
    · simp [row,gate] at mem
    dsimp only [row] at mem
    rw [if_neg gate] at mem
    change h∈(if mask=0 then [] else _) at mem
    by_cases hm : mask=0
    · simp only [if_pos hm,List.not_mem_nil] at mem
    rw [if_neg hm] at mem
    obtain ⟨j,hj,v⟩ := List.mem_filterMap.mp mem
    change (if mask.testBit j && decide (N≤2^(start N t+j)*t-1 ∧ 2^(start N t+j)*t-1≤64*N)
      then some (2^(start N t+j)*t-1,t,start N t+j) else none)=some h at v
    split at v
    next ok =>
      have eqh := Option.some.inj v
      subst h
      have bound := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
      have st : 1≤ start N t := by simp only [start]; omega
      have z := Nat.mul_pos (Nat.two_pow_pos (start N t+j)) ht
      have be : 1 ≤ start N t+j := by omega
      exact ⟨bound.1,bound.2,rfl,be,by dsimp only; omega⟩
    next _ => simp at v

end Core846Rows

namespace Core846Interval

/-- A checked numerical tree on any certified row dictionary excludes the
normalized abundance interval at the exact core 846519025. -/
theorem certified_exclusion (cells : ℕ → List ℕ)
    (valid : ∀ (i z b : ℕ), i<4096 → z∈cells i → 1≤b → b≤z%64 →
      let t := 2*(4096*(z >>> (6+z%64))+i)+1
      (2^b*t-1).Prime → 2^b*t-1∉({5,7,11,13,19,23,31,37,43,61,1627,139921}:Finset ℕ) →
      (z >>> 6).testBit (b-1)=true) :
  let start (N t : ℕ) := max 1 ((N/t).log2+1)
  let row (N t : ℕ) : List (ℕ × ℕ × ℕ) :=
    if 64*N+1<2*t then [] else
    let i := t/2%4096
    let found := (cells i).find? fun z => 2*(4096*(z >>> (6+z%64))+i)+1 == t
    let mask := match found with
      | none => 127
      | some z => if start N t+6≤z%64 then (z >>> (6+(start N t-1))) %128 else 127
    if mask=0 then [] else
    (List.range 7).filterMap fun j =>
      let b := start N t+j
      let q := 2^b*t-1
      if mask.testBit j && decide (N≤q ∧ q≤64*N) then some (q,t,b) else none
  let coefficient : ℕ := 2^67
  let lin (B : ℕ) := coefficient * 2^B
  let low (D : ℕ) := (2^47-1)*D
  let high (D : ℕ) := 2^47*D
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let Step := Sum Bool (Sum St (Hit × St × St))
  let bounded (N : ℕ) (L : List ℕ) : List ℕ := L.foldr (fun p xs =>
    xs ++ xs.filterMap (fun t => if 2*p*t ≤ 64*N+1 then some (p*t) else none)) [1]
  let hits (N : ℕ) (L : List ℕ) : List Hit := (bounded N L).flatMap (row N)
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
  (∃ fuel, accepted fuel (3,[5,23,23,23,23],0)=true) →
  ∀ {R:Finset ℕ} (hp : ∀q∈R,q.Prime ∧ q≠2)
    (he : ∀q∈R,q∉({5,7,11,13,19,23,31,37,43,61,1627,139921}:Finset ℕ))
    (hc : (∏q∈R,ordCompl[2](q+1))∣[5,23,23,23,23].prod*(∏q∈R,q))
    (lo : (1399205/2^20:ℚ)*(1-1/2^47) ≤ ∏q∈R,(1+1/(q:ℚ)))
    (hi : (∏q∈R,(1+1/(q:ℚ))) < (1399205/2^20:ℚ)), False := by
  intro start row coefficient lin low high Hit St Step bounded hits label lower pick firstHit debit den cutoff scale rounded tailPower mersenneCost totalCost below skip take step accepted calculation R hp he hc lo hi
  have rs := Core846Rows.rules cells valid
  exact rows_sound row rs.1 rs.2 calculation hp he hc lo hi

end Core846Interval

namespace Core846Interval

/-- A checked numerical tree on any certified row dictionary excludes the
normalized abundance interval at the exact core 846519025. -/
theorem via_step (cells : ℕ → List ℕ)
    (valid : ∀ (i z b : ℕ), i<4096 → z∈cells i → 1≤b → b≤z%64 →
      let t := 2*(4096*(z >>> (6+z%64))+i)+1
      (2^b*t-1).Prime → 2^b*t-1∉({5,7,11,13,19,23,31,37,43,61,1627,139921}:Finset ℕ) →
      (z >>> 6).testBit (b-1)=true) :
  let start (N t : ℕ) := max 1 ((N/t).log2+1)
  let row (N t : ℕ) : List (ℕ × ℕ × ℕ) :=
    if 64*N+1<2*t then [] else
    let i := t/2%4096
    let found := (cells i).find? fun z => 2*(4096*(z >>> (6+z%64))+i)+1 == t
    let mask := match found with
      | none => 127
      | some z => if start N t+6≤z%64 then (z >>> (6+(start N t-1))) %128 else 127
    if mask=0 then [] else
    (List.range 7).filterMap fun j =>
      let b := start N t+j
      let q := 2^b*t-1
      if mask.testBit j && decide (N≤q ∧ q≤64*N) then some (q,t,b) else none
  let coefficient : ℕ := 2^67
  let lin (B : ℕ) := coefficient * 2^B
  let low (D : ℕ) := (2^47-1)*D
  let high (D : ℕ) := 2^47*D
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let Step := Sum Bool (Sum St (Hit × St × St))
  let bounded (N : ℕ) (L : List ℕ) : List ℕ := L.foldr (fun p xs =>
    xs ++ xs.filterMap (fun t => if 2*p*t ≤ 64*N+1 then some (p*t) else none)) [1]
  let hits (N : ℕ) (L : List ℕ) : List Hit := (bounded N L).flatMap (row N)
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
  ∀ (oracle : St → Step), step = oracle →
    (∀ (run : ℕ → St → Bool), (∀ k s, run (k+1) s =
      match oracle s with
      | .inl _ => true
      | .inr (.inl v) => run k v
      | .inr (.inr (_,v,w)) => run k v && run k w) →
      run 41 (3,[5,23,23,23,23],0)=true) →
  ∀ {R:Finset ℕ} (hp : ∀q∈R,q.Prime ∧ q≠2)
    (he : ∀q∈R,q∉({5,7,11,13,19,23,31,37,43,61,1627,139921}:Finset ℕ))
    (hc : (∏q∈R,ordCompl[2](q+1))∣[5,23,23,23,23].prod*(∏q∈R,q))
    (lo : (1399205/2^20:ℚ)*(1-1/2^47) ≤ ∏q∈R,(1+1/(q:ℚ)))
    (hi : (∏q∈R,(1+1/(q:ℚ))) < (1399205/2^20:ℚ)), False := by
  intro start row coefficient lin low high Hit St Step bounded hits label lower pick firstHit debit den cutoff scale rounded tailPower mersenneCost totalCost below skip take step accepted oracle eq produce R hp he cap lo hi
  subst oracle
  have done := produce accepted (fun _ _ => rfl)
  have accepted_at_some_fuel : ∃ k, accepted k (3,[5,23,23,23,23],0) = true := ⟨41,done⟩
  exact certified_exclusion cells valid accepted_at_some_fuel hp he cap lo hi

end Core846Interval


namespace Core846Complete

/-- The unseeded interval alone implies extinction at this exact core, including
exponent zero in the original R2 natural product test. -/
theorem test_of_interval (excluded : ∀ {P : Finset ℕ},
    (∀q∈P,q.Prime ∧ q≠2) → (∀q∈P,q∉({5,7,11,13,19,23,31,37,43,61,1627,139921}:Finset ℕ)) →
    (∏q∈P,ordCompl[2](q+1))∣[5,23,23,23,23].prod*(∏q∈P,q) →
    (1399205/2^20:ℚ)*(1-1/2^47) ≤ ∏q∈P,(1+1/(q:ℚ)) →
    (∏q∈P,(1+1/(q:ℚ))) < 1399205/2^20 → False)
    {a:ℕ} {S:Finset ℕ} (hp : ∀p∈S,p.Prime ∧ ¬p∣2^a*846519025)
    (E : (∏q∈(2^a*846519025:ℕ).primeFactors,(1+q^(2^a*846519025:ℕ).factorization q))*
      (∏p∈S,(1+p))=(2*(2^a*846519025))*(∏p∈S,p)) : False := by
  by_cases h0 : a=0
  · subst a
    simp only [pow_zero,one_mul,Core846519025Seed.core_sum] at E
    have dv := dvd_mul_of_dvd_left (by decide : 8∣887658824) (∏p∈S,(1+p))
    rw [E,Nat.mul_assoc] at dv
    have four := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2)
      (show 2*4∣2*(846519025*(∏p∈S,p)) from dv)
    have hsq := (by decide : Nat.Coprime 4 846519025).dvd_of_dvd_mul_left four
    have sq : Squarefree (∏q∈S,q) := by
      refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p h q j ne => ?_) (fun p h => (hp p h).1.squarefree)
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp p h).1 (hp q j).1).mpr ne)
    exact (by decide : ¬ IsUnit (2:ℕ)) (sq 2 hsq)
  obtain ⟨P,ha,pr,bal,mass⟩ := Core846519025Seed.prepare (Nat.pos_of_ne_zero h0) hp E
  by_cases small : a<47
  · exact Core846519025Small.excluded ha small pr bal
  have bound := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (show 47≤a by omega)
  have pos : 0<(2:ℚ)^a+1 := by positivity
  have low : 1-1/(2:ℚ)^47 ≤ (2:ℚ)^a/((2:ℚ)^a+1) := by
    apply (le_div_iff₀ pos).2
    norm_num at bound ⊢
    linarith
  have high : (2:ℚ)^a/((2:ℚ)^a+1)<1 := (div_lt_one pos).2 (by linarith)
  apply excluded (P:=P) (fun q h => ⟨(pr q h).1,(pr q h).2.1⟩) (fun q h => (pr q h).2.2)
  · exact bal ▸ dvd_mul_left _ _
  · rw [mass]
    exact mul_le_mul_of_nonneg_left low (by norm_num)
  · rw [mass]
    exact (mul_lt_mul_of_pos_left high (by norm_num : (0:ℚ)<1399205/1048576)).trans_eq (by norm_num)

/-- The R2 decomposition connects the fixed-core test directly to unitary perfection. -/
theorem unitary_of_test (excluded : ∀ {a:ℕ} {S : Finset ℕ},
    (∀p∈S,p.Prime ∧ ¬p∣2^a*846519025) →
    (∏q∈(2^a*846519025:ℕ).primeFactors,(1+q^(2^a*846519025:ℕ).factorization q))*
      (∏p∈S,(1+p))=(2*(2^a*846519025))*(∏p∈S,p) → False)
    {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hc : (∏p∈n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1),p^n.factorization p)=846519025) : False := by
  have h := OMA.R_Erdos1052_erdos_1052_R2.decompose hn
  dsimp only at h
  rw [hc] at h
  obtain ⟨_,_,S,_,hp,E,_,_⟩ := h
  exact excluded hp E
end Core846Complete

namespace Core846Checked
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem valid_cells :
  let pages : Array (Array (List ℕ)) := #[
    #[[68740714742,670998535,2147205192,1929265415,2147209223,17177739273,10737210375,123479236615,2370410820615,17590038552583],[8460833,1341916167,4294148168,2314854407,549687132173,15432196359,85898052615,1099500093706],[34368823838,137412740108],[],[5367980295,17176674311],[805027848,32204653834,51527680010,25763987463],[],[38307540],[],[],[],[133675,15432966663,24692860935,49385718407,98772002823,1099500093447],[],[171767092231],[],[],[34355273735,51527925767],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[42943660039,274842255367,581567321210887],[17469625949,790175252489],[],[4630120462,42943832071],[],[],[],[],[],[],[32204652551],[],[],[44366509127],[],[],[68706354183,274842521863],[],[],[],[],[],[13309739017],[],[84214106],[255050289159],[],[],[],[],[]],
    #[[549687136327],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[1099301913674],[6440350727],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[24695869450],[],[],[549683990535],[],[],[],[],[],[],[],[],[85882421255],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[9257822727],[]],
    #[[12881223687,3297989623817],[171775377415,274841866247],[],[],[37035780615,549684364296,13191145857031],[],[536940631],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[1055247],[],[],[],[12880442375,824447074311],[],[],[],[18517852174],[],[180838407],[],[246927451399],[],[],[],[709705072653,283935432711],[],[],[]],
    #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[33260226567],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[26378995732489],[],[],[],[],[],[],[],[],[],[],[],[12750686227],[],[],[],[],[],[2334983],[],[],[],[],[],[],[],[],[]],
    #[[180840583,686976401484,687055044616,1374117954567],[],[],[],[],[],[],[12750684180,578625543],[4366337312],[],[],[],[17596481274149],[],[],[17179869211],[1125889085554695],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[723353672],[],[],[],[1173317443591],[60289031],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[25168018]],
    #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[24903690],[],[],[],[],[],[592571269138],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[25760747527],[],[],[],[],[],[],[],[],[43312135],[],[],[],[],[],[]],
    #[[],[25760874503],[],[],[],[353287],[355335],[],[],[],[],[],[],[],[],[],[],[],[],[98441],[60284935],[],[],[58753042],[],[],[],[],[],[],[],[],[],[],[7782408],[],[],[],[],[],[352391],[],[],[],[],[],[],[],[45189129],[],[],[],[],[],[],[],[],[],[],[32201056519],[],[74719239],[],[]],
    #[[578480647,9256755207],[],[],[],[],[],[],[],[],[],[],[35496050695],[],[],[],[],[],[],[],[],[53238933511],[],[],[],[6498311],[],[],[],[],[354311],[],[],[],[],[],[],[],[],[],[],[],[],[],[1624072],[],[],[173278220],[797089799,12754913287],[],[],[],[],[352263,51980423],[],[],[1409033],[],[],[],[],[],[],[],[]],
    #[[85872050184],[83853319,5367644167],[],[],[49840139],[251555847],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[2129933],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[62898248],[],[],[],[],[4629473415],[31453191],[],[],[],[],[],[],[811015],[31451143],[74071539723],[]],
    #[[],[],[],[],[723353735],[],[],[],[],[],[],[],[],[],[1446707208],[2338823],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[13747109895],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[429638151],[],[],[],[],[],[],[328792]],
    #[[],[10733993991],[],[],[11457344775],[],[],[],[],[],[],[],[],[],[],[],[557064],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[655499],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[255047245843],[]],
    #[[51521774599],[],[],[],[],[],[415236112],[],[],[],[],[],[],[],[723355783],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[262165],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[103981063],[],[],[],[815367],[],[],[74752007,17747046407],[],[],[],[],[],[],[],[]],
    #[[],[42933404679,2748233290759],[723378183],[],[98783461385],[],[120570887],[],[],[],[],[370308157447],[],[],[],[],[],[],[],[],[],[],[],[],[],[8720],[],[],[],[],[],[],[],[70359213735944],[],[],[6447776792],[98440],[],[],[],[],[],[],[],[],[1590604],[],[],[],[],[],[90423431],[],[],[],[],[],[],[],[5496778530823],[],[299013129],[17783848981]],
    #[[],[],[],[],[],[],[],[6654854410],[],[],[],[],[],[],[],[],[],[],[],[],[],[283850117127],[],[],[],[],[27247072251918],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[482257031],[],[],[],[],[],[],[573571151],[],[],[],[]],
    #[[],[],[],[],[],[],[723353927],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[259964935],[],[],[1195581447],[146655387719],[106477864967],[],[],[],[6530545148167],[],[],[],[12993031],[],[],[],[],[],[],[],[],[],[1409096,36143113],[6653346316,18332061703],[],[],[],[],[8871956487],[],[],[],[26608271369],[],[],[4583830535,9085977317383],[],[],[]],
    #[[],[],[],[],[],[],[2818057],[],[102063473671],[],[],[],[1623111],[],[],[],[],[],[173309963],[],[],[],[],[],[],[],[],[],[1130570],[],[],[],[],[],[],[],[],[],[],[1351751],[],[],[],[],[],[],[],[199294983],[],[],[],[704519],[9127067735,5414919,481951882,3858712583,123478605833,61740106247,2370289813511],[98767536146],[],[],[],[],[],[],[],[71319568,5414919],[251396108],[35684367,71135663127,138625034,17175674896,103956487,1099508482064]],
    #[[50317319,503227015,805169287,3220695047],[],[],[],[64413966855],[53238919175],[],[],[],[],[],[13310410759],[],[],[],[],[1610145799,25765406727,103062233607],[],[],[],[],[],[],[],[790265594001],[],[],[],[212879090695],[],[],[408021894167],[],[],[2314452999],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[1719328839,6653698055],[],[],[]],
    #[[582151],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[9126838812],[],[70359613177866],[],[],[],[13308919883],[],[],[],[],[],[],[],[12345933839],[62902279],[],[],[],[],[],[],[],[1109255175],[],[129974279],[],[],[],[],[3244552],[],[],[],[],[],[],[180743,37035704337],[],[1663025224],[298844171],[62898183],[],[],[],[26613186567],[1446707207],[],[240976908,62902279,964673544]],
    #[[2291762183],[2271755005959],[],[],[1185142538257,206123245575],[],[],[],[],[],[],[],[],[],[],[3248200],[],[],[],[22187540746],[],[],[],[],[],[],[],[22187556871],[581639],[],[],[],[],[],[831782924],[],[],[],[75041294],[],[],[],[],[],[],[],[],[],[],[],[31129672],[],[],[],[],[],[],[],[],[],[],[],[],[]],
    #[[45203463],[],[],[],[16245255],[],[],[],[],[],[],[],[],[],[18686471],[],[],[],[],[],[177500471815],[],[],[],[],[],[],[4782039047],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[86650887],[],[],[],[],[],[],[1049932],[],[],[],[],[],[268439572],[],[4294967448]],
    #[[16100352007,412246598279],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[207913991],[],[],[],[],[],[9167663111,22183526408],[30123015,138576967],[],[],[],[],[],[],[],[],[],[139279],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[16637730951],[],[],[],[],[1313291],[]],
    #[[],[5866156556807],[],[],[],[],[],[],[],[],[],[],[],[657930],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
    #[[],[412174155785],[],[],[],[],[],[],[37349383],[],[],[],[554622983],[16392],[],[],[103043416071],[],[],[],[],[],[],[],[],[],[],[2291400716],[],[],[],[],[],[],[],[],[37371911],[],[],[],[],[],[],[],[],[],[],[],[],[211058522419207],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
    #[[],[123441098759],[],[],[],[],[],[],[],[],[],[],[],[],[1594083335],[1622023],[],[],[3326690567,177427058695],[241140039],[],[],[],[118791],[13306586119],[],[],[],[],[],[],[],[],[],[],[25985033],[],[],[],[],[],[],[],[],[],[],[4473927],[],[],[],[],[18168646467595],[973605012],[],[],[],[],[],[],[],[70975619083],[],[],[24692900936]],
    #[[167723017,670949447,10735292425],[],[],[],[],[],[],[],[],[],[],[723259655],[],[],[],[],[1341743367],[],[361636363],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[90120],[],[],[],[],[],[],[],[],[],[],[],[],[40967,1642763],[],[40967]],
    #[[5366997255],[],[],[],[],[],[180847943],[],[],[],[],[],[],[98439],[],[],[],[],[487751],[],[],[],[],[],[],[],[],[],[100359,2705415],[],[],[],[],[567735009287],[],[],[],[],[],[],[519979527],[],[],[],[],[],[],[],[],[],[],[],[11093124103],[],[],[6655246346],[],[],[],[],[],[],[],[]],
    #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[346677255],[],[],[],[],[],[],[],[],[],[],[],[]],
    #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[57607],[],[1446707527],[9165963272],[4434886728],[],[],[],[],[],[259843079],[],[],[],[],[46288527495],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[199233804],[],[],[],[346521607,1594073095],[],[],[35782666],[10830087,99663880],[],[],[],[],[],[],[],[]],
    #[[],[],[],[],[],[],[],[],[],[],[],[493764296711],[],[],[],[2315251719],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[1039376903],[],[],[],[],[],[],[],[],[],[],[],[],[],[71615495],[],[],[],[],[],[],[277299209],[],[554451210,567873110286],[],[],[],[],[],[],[],[],[],[9035783]],
    #[[],[],[],[],[],[],[],[],[],[],[625675],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[5636105],[466951],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[6375581831],[11093795463],[],[],[],[],[173274119,797082631],[],[49831943],[],[],[271570,63761981447],[11272458]],
    #[[],[],[],[],[],[],[],[],[],[],[22553227],[],[],[],[],[693067783,1108992007,70984261639],[1108983815,17745829895],[],[],[],[],[],[],[],[24695865352],[],[],[],[17740595275,88713003274,17742684167,70971155527,1020211232778],[18088973,90415623],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[2291662861],[],[],[],[],[839687],[],[],[],[],[],[],[278791],[],[361472007],[1114185],[8872002575,567866818577,70984139852,293365212167,9086003306503],[],[],[6440879116,4543252267018]],
    #[[],[597700871],[],[33554963],[],[354336112664],[43320329],[],[509919466759],[],[],[],[],[],[],[],[],[244813135898],[],[],[],[],[],[],[],[],[],[],[],[1415367],[],[],[],[124935],[],[],[],[],[],[26619461895],[1140850707],[249126919],[],[],[3949580],[],[],[35500527626,25764003849],[],[],[],[],[478150673,1133871366170,2314862601,35494084615],[127047],[],[],[1413127],[],[],[274873712656],[],[60325902],[1868940,281927],[2147483672,1511828488223,824365285398,12345737290]],
    #[[167740679,6173163530,2684203015,49391222793,49391501319,1420006916107,23704334606343],[335462663,3086401544,21473722375,98782916615],[2314757127],[],[],[4629422087],[],[],[],[],[],[17747935239],[],[],[],[],[24895495,24692687879,1580528078855],[],[],[],[],[],[],[],[],[],[],[],[],[],[5546886151,30863998983],[1585446931],[51962503,11574378503,53244196103],[],[35493707783],[],[],[],[],[723320842],[],[],[],[],[],[],[3857522695,61727490055],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
    #[[98771043335],[],[],[1122],[241123335],[],[4628889671],[74449421],[],[],[],[212905390087],[],[],[],[],[],[],[],[],[],[1173317615623],[],[],[],[],[],[],[],[],[1164359],[],[],[],[],[1100585631774],[3112970],[],[],[],[],[],[],[],[],[],[],[1073741844],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[20963399]],
    #[[148150587463],[197541998663,32971505406983,844229296656391],[],[],[],[],[],[],[],[],[],[],[],[],[2933072512007],[],[],[],[],[],[],[],[60277064,482342151,1929375751],[],[],[],[],[],[],[1946631],[1049103],[],[],[],[],[],[],[],[],[22605831],[],[],[13308919818],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
    #[[],[],[],[],[18079879],[],[],[],[],[],[18440],[],[],[],[],[3244039],[],[],[],[],[],[172551],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[37358087],[],[],[],[],[],[],[],[1663029255],[],[],[],[1648694435847],[17746968584],[],[172039,86615047],[987574042645,1580531189777,592572451335],[],[],[692322383],[],[],[],[],[71598603],[172295],[],[1663041549]],
    #[[6322076418055],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[1660944400],[4629463368],[],[],[],[],[],[],[],[],[],[],[407815],[],[],[1164039],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
    #[[],[],[],[],[],[],[],[],[248979527],[],[],[],[],[],[],[],[9386539548679],[73737],[],[],[],[],[],[],[],[],[],[],[482279943],[],[],[],[],[],[],[],[31134983],[3858628619],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[100704275],[],[],[1343496],[],[],[],[36352145810055],[],[32489479],[],[802824]],
    #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[74743816],[26617888775],[],[],[],[],[],[],[],[],[],[],[2217836553],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[18166453371922],[],[15558663],[],[],[]],
    #[[],[],[],[],[],[],[],[],[],[],[],[],[31132295],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[532618],[],[],[],[],[],[],[8672334],[1648730653718],[4783809034],[42992269],[],[],[283968416263],[],[1945671],[],[],[],[],[],[],[],[],[16412]],
    #[[31441031],[],[723349767],[],[],[],[],[],[60277255],[],[246880825351],[964380807],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[286727],[],[],[24687673361],[],[],[],[415776775],[],[],[6654861575],[],[],[7713390608],[25997319]],
    #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[167943],[38254150291],[],[],[],[],[],[],[],[],[],[],[],[],[9339143],[],[],[],[],[],[],[],[],[],[26371099197468],[675847]],
    #[[],[10747917],[],[],[4583827463],[],[],[],[],[],[],[],[],[],[],[],[],[],[286433287],[],[],[],[],[],[],[],[],[],[],[1719335431],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[99616777],[],[],[554623239],[],[],[],[],[],[],[],[]],
    #[[],[],[],[],[],[],[17747935309],[2236432],[],[],[],[],[],[],[],[],[],[],[],[],[1145045006],[12993543,21659655],[],[41926664],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[53226307658],[],[],[],[],[],[],[],[],[53712649],[],[830472207,1385656583],[],[],[],[],[],[],[],[9259974670]],
    #[[2893948935],[],[],[],[],[],[],[],[],[],[],[],[2291355655],[],[141983482510],[19125866503],[148171006471],[],[],[],[],[],[],[],[69833],[],[],[],[249071751],[],[],[262667],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
    #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
    #[[],[],[],[],[],[],[],[],[],[],[],[],[],[1157620871],[],[],[831701511],[],[],[],[],[],[],[],[],[],[],[],[13304856715],[5545787403],[],[],[],[],[],[],[45211911],[],[],[],[],[],[],[],[],[],[],[],[4626317327,289269767,1157095431],[],[],[],[],[],[],[],[],[],[],[],[25987079],[],[],[398589963,3187788295]],
    #[[],[],[],[],[],[],[51904651],[],[],[],[],[],[],[],[],[],[],[],[1109368841],[],[45205639,4630495751],[],[],[],[],[],[],[],[],[361464136],[],[],[408110371082],[],[],[],[],[],[],[6321370177543],[],[],[],[],[],[],[],[996278792],[],[],[],[],[58631,51970059,24913927,398540807,3086417929,2391042055,790271623179],[],[],[],[],[],[],[11300871],[1574925],[3166478],[3250439],[663708,59768847,21407728660,5368448012,171795547150,1610276871,10737386505,206112145416]],
    #[[4629659786,8874053639,88750301191,17589988225031],[3219914764,6441377799],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[283968696327],[],[],[],[],[192938513],[],[],[],[45203463],[],[],[],[],[],[12752257037],[6529760411655],[3220285447],[],[],[],[],[],[],[],[],[],[],[],[],[2893021191],[10478599],[],[],[76503466503],[],[],[],[],[12616537111],[],[35496001802],[],[],[],[],[],[]],
    #[[],[],[],[],[],[53220040711],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[5242893],[],[],[],[81927],[],[],[],[],[2023431],[18071560],[],[],[],[966727],[],[],[],[],[],[],[],[],[32489479],[],[],[],[],[],[],[93381127],[7856135],[],[],[]],
    #[[],[],[],[],[],[],[],[],[],[],[],[],[],[31433353],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[25169934],[],[],[],[30867982351],[],[],[],[],[],[],[]],
    #[[88718843911],[],[2024455],[],[],[],[],[],[],[],[],[],[4435427335],[],[],[],[],[17749188679],[],[],[],[],[],[],[277196807],[],[277176583,17742901511],[6652493835],[],[],[],[],[16323214599239],[],[],[88713027591],[],[],[4434428176,1109377032,146656601415],[],[],[25505325063],[],[],[],[],[],[],[],[],[],[],[1664024583],[],[],[],[],[],[],[],[],[12339675281],[],[]],
    #[[4436747271,70996419591],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[12992519],[],[],[],[],[],[],[],[],[],[],[7713325137,395133943817],[120501319,192800007],[],[],[],[],[],[],[],[],[],[],[],[],[],[51001272327],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[25736249427,108988289847305]],
    #[[],[],[120455691],[],[],[],[],[73341075532],[],[572850249],[],[],[207964167],[],[],[],[],[35494102023],[],[],[859660551],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[4435177799,18168749228045],[],[],[],[],[],[167764103],[],[],[],[],[],[],[],[],[],[],[22589447],[],[],[],[41918473],[],[],[],[],[15712264],[22591623],[]],
    #[[],[],[],[],[],[],[],[45154314],[],[],[],[],[],[],[],[4059143],[],[],[],[],[],[],[],[],[],[],[],[],[5543493642],[],[],[],[2271483454471],[],[],[],[51972103],[],[],[],[],[],[283832745997],[],[],[],[],[],[],[5546885128],[],[],[],[],[],[],[],[],[],[],[692847628],[],[],[]],
    #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[4505608,693207049],[],[],[],[],[11091314701],[],[],[],[],[],[],[],[],[],[567925538834],[],[4059399,2218328074],[],[],[],[15940642823],[],[],[138650887,17750097930,8875122759],[],[],[],[],[],[],[],[51527812108,412224258314],[],[],[],[],[],[],[],[1386463239,35500310535],[],[],[],[],[],[],[69194],[65546,36044811,103972873,18522030152]],
    #[[482238727],[],[125776199],[],[],[],[],[],[],[],[],[],[],[],[],[567905619982],[771754516,4740529299463],[],[],[51004383239],[],[],[],[],[],[],[],[],[],[],[],[61739237386],[],[],[],[],[],[],[],[],[5646471],[90378507],[],[],[],[],[],[],[],[],[],[17750151175],[573104135],[],[],[],[],[],[],[],[],[],[7849032],[1632322425863]],
    #[[],[],[],[],[1005584399],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[1007623],[],[35342],[],[],[],[],[],[],[],[],[],[71614471],[],[],[],[],[26849351,277188936],[],[],[],[],[3326230535],[],[],[],[],[],[],[],[],[],[],[],[],[],[976903,31881609224]],
    #[[],[],[],[4023369735],[48168970,24694489103,1580514410515,1927864327],[],[],[],[],[],[],[],[],[429826055],[241156105],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[2370001453575],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[41885706],[],[3923975]],
    #[[72327175],[],[],[],[],[],[],[],[],[],[],[],[],[1386719239],[],[],[],[],[],[],[586701351443],[],[],[],[],[],[],[],[],[],[],[],[2822215,4515079,102021971976],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[2244872,1109197898],[4436526156,22186229771,2218631239,8874602503],[],[],[138596679,1386143751,2217849863,18772045833223],[1195515912],[],[],[4433380369,693239819,1109278731,17749770253],[],[],[],[],[],[],[],[685047283737,140720309535004,25764016135]],
    #[[],[],[],[816220815368],[],[],[],[],[],[],[],[2614279],[],[],[3762183],[25502187527],[],[],[],[],[],[],[],[43286537,60284935],[],[],[],[],[],[],[],[2004942929,201318407],[],[],[3915848],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[1156948487],[],[504391],[],[],[],[],[70962446348],[],[],[],[],[],[],[]],
    #[[],[],[],[],[],[],[],[15430844496],[],[],[],[],[214913287,1108984071],[],[],[51271177238],[],[],[],[30081035,120583431],[],[],[214910983],[],[2615303],[],[],[],[],[],[],[41811979],[],[],[],[],[],[],[6654861319],[],[],[],[],[],[22187507852],[],[493762965511],[4397980450835],[26619510791],[],[],[],[722946055],[],[8912907],[],[4436512775],[69300231,1108983879,4435984391],[],[549688706069,554680328,824448614408],[],[],[68451041302],[3082,3281355276316]],
    #[[],[574619664],[],[],[143269895],[],[1008135,2329287],[],[],[],[],[],[30138375],[],[],[],[12754771975],[1997538386],[],[],[],[],[],[],[1128199,3857186831,1929322506,25505490951],[],[],[],[402628617,2772172807,1632321671182,3406067491847],[],[],[],[],[],[],[],[],[],[],[],[],[90398727],[],[],[],[41681420,20963335,83877895],[],[1598095378,144687112],[],[],[],[],[1008647],[],[248327,343329996822],[],[],[74713095],[],[250631],[86642951,398581767],[],[],[273808621657,1157365771,4437312524,12882797575]],
    #[[],[],[],[],[],[],[8913419,29884428,30130248,60284999],[71630855],[],[],[],[],[],[],[500743,201293897,251453575],[1960583],[],[12340690961,30844911630],[],[],[499719],[],[],[771079],[],[],[],[42882564180],[],[6039928853,561159,790005547030,36171783,481960455,6376366087,70988169223],[69273544294434],[2298482707],[7970071047],[1308624147],[],[],[60825743],[],[],[],[245831],[239175],[],[476424],[],[],[],[8388608086,17147363603,140668768878622,1109135628,83817479,8871460872,42949083146,5497481658638],[],[],[],[116743,188935,141943111693],[756048461853,960504336,1541439632,24679284754,12996615,18079751,21662343,1928855565,240976007,1594746887,2314870791,3188181127,25505300487,26621100039,790273851403,1580353454090,510105978887,2040423932423,50577148239879],[622601],[],[],[19406991,120327,1960519,41878026],[],[44308632603],[82184,21210661142,3141703,5364776976,62861895,1108926471],[402130958],[83887187,17467536,41418765,20940810],[17179934748,164106,237575,391175,545729347610,25116747,41893896,48185352,31430919,8871231756,24691474442,51528065031],[5217,81872879899,515681305629,4346506904670,8912907,1556488,983815946267,2667643154,9252667409,20938824,3082813519,72335368,60290055,35496656912,12881760270,4435477836,4542129242131,145409343225880,4629726217,1099507433488,6653341703,2198750625807,8875130887,51531153417,22178512903,51528056904,274875777033,1419425284363,87959696048399,790177509383,2199006437383,140719503164424,145410412634119]]]
  let cells (i : ℕ) : List ℕ := (pages.getD (i/64) #[]).getD (i%64) []
  ∀ i z b : ℕ, i<4096 → z∈cells i → 1≤b → b≤z%64 →
        let t := 2*(4096*(z >>> (6+z%64))+i)+1
        (2^b*t-1).Prime → 2^b*t-1∉({5,7,11,13,19,23,31,37,43,61,1627,139921}:Finset ℕ) → (z >>> 6).testBit (b-1)=true := by
  intro pages cells
  let witnesses : Array (List (ℕ×ℕ)) := #[
    [(1623983,71),(1884067,257),(831668191,257),(24691539967,103)],
    [(3247967,907),(562949953421311,127)],
    [(196607,421),(983027,233),(6716183,97),(23147335423,39883)],
    [(37360093,1447),(1543306591,2341),(98766159871,101),(4693269776731,479)],
    [(141942587263,311)],
    [(8124289,83),(11304407,71),(20967607,103),(148143186943,2069),(3161071765471,433)],
    [(16775167,1531),(286489471,79),(498150559,173),(73341293023,1129),(102021987247,21397)],
    [(2621407,127),(72301303,251),(723352207,107),(1663324567,227),(171796594687,5741)],
    [(88734126583,67)],
    [(3767629,1453),(2292445663,173),(4080847880191,97)],
    [(338479,271),(565153,353),(37037932543,587),(98784053503,79),(197544095743,467),(15802359087103,757),(581396688522751,13597)],
    [(3932111,479),(7716082687,467)],
    [(1625023,281),(2198603827711,4591)],
    [(3014623,641),(12994447,419),(964689091,3907),(68719345663,20897)],
    [(983039,241),(207908131,3463),(482344039,139),(1386727039,389),(34359670783,33773),(710002458631,5189)],
    [(35819647,239),(13306691071,1741),(6595589046271,197)],
    [(86670439,2287),(4294436863,21407)],
    [(2166013,149),(402513931,157),(415833727,463),(482250751,293),(578812847,173),(17746977733,179)],
    [(17748111361,83),(283935437311,271)],
    [(2621419,311),(26001223,313),(18519916543,677),(212955729631,250727),(408080607007,241)],
    [(706513,179),(422117044836037,149)],
    [(120571057,7841),(199344127,727)],
    [(5652223,587),(10831801,191),(61728088063,5749)],
    [(1572863,71),(7864223,2267),(45217631,1069),(17749212097,613)],
    [(385872931,233),(3220701151,79),(103062437887,797),(137421651967,28627)],
    [(74076127231,577)],
    [(58879,97),(50323453,197),(299014643,73),(3858759679,139),(8051163157,163)],
    [(1446709567,1949),(1992602239,4801),(408087948991,83),(4397509640191,503)],
    [(706007,229),(4398012882943,2297)],
    [(346681207,821),(578813887,6983),(12880445791,127),(177500473783,71)],
    [(4521431,1223),(6440222911,79)],
    [(17750278141,80989),(137438953471,223),(9007199254740991,6361)],
    [(1015439,983),(12347899903,769),(24695611393,7949),(42949074943,300787),(70975634263,151),(35180077105153,13691)],
    [(122879,103),(503201407,367),(1929144319,229),(13304237767,79),(25285480734523,89)],
    [(138608101,263),(3161095928383,62299),(13059533291743,5477)],
    [(11572109683,2617),(35496255103,89)],
    [(21658711,863),(50321407,2213),(2217983281,151),(11091763063,311),(408084936703,34469)],
    [],
    [(120586237,8111),(2893587967,349),(106477834261,163)],
    [(15070519,139),(143244643,139),(249075187,241),(578696191,157),(274842190087,347),(16323391520767,10711),(4502989679305087,877)],
    [(47071,103),(15434850271,91867)],
    [(67096573,397),(2838850699231,130489)],
    [(10579,71),(12456061,97),(21658717,2879),(24907711,101),(120585727,3467),(61739399167,167)],
    [(406103,227),(16102449151,30071)],
    [(20971501,211),(503105557,6143),(4541615892991,359),(9007112684441863,139)],
    [(18078967,3823),(38256736831,157),(18962318508031,4861)],
    [(2271500828671,10687),(25288574124031,151817)],
    [(3145213,761),(6291407,1873),(180849919,383),(298880767,10853),(335543359,139),(1342012927,3463),(2893419127,113)],
    [(1006407679,41387),(103043549953,6703),(567700229461,467)],
    [],
    [(5412727,587),(30870053887,487)],
    [(245743,397),(8588869633,1447),(85887664273,149),(8794415310847,661)],
    [(482344591,67),(1342176127,3079),(290663417151487,21186367)],
    [(491437,113),(173267911,1499),(598029287,397)],
    [(507629,467),(207964711,139),(1386157567,227),(2315255743,4391),(17750157631,197),(44375193151,18089)],
    [(3858756367,2917)],
    [(35496052351,281),(567870866161,127)],
    [(144671011,683),(3188363131,97),(74045591551,79),(206124873727,167)],
    [(51010993807,26161),(98717130751,113),(493761652777,1153),(567936825727,157)],
    [(6498047,137),(289338883,3469),(4740821630977,8627),(26382291714577,9161)],
    [(3931903,881),(34656253,491),(1610609551,197),(137421914143,7817)],
    [(9042863,719),(23148150943,827)],
    [(3931391,523),(4521463,1231),(20971519,1879),(3438668543,32203),(10737287101,163),(257655873571,1489),(274875736063,79)],
    [(4062719,1543),(24112831,67),(120580351,197),(597761503,2239),(53226764287,77549)],
    [(4670011,1249),(2682257407,7333),(3221225471,431)],
    [(31450183,211),(1006407439,107),(1342008319,211),(1446710119,947),(2012815327,911),(283850520703,139)],
    [],
    [(3929083,89),(60246007,229),(12880691521,37273),(177500614657,149)],
    [(49823887,73),(103999487,373),(2218782583,127),(70983859327,1009)],
    [(568009424383,3931)],
    [(207987343,2591),(964689919,67),(30864392197,761),(49385381953,97)],
    [(1130357,67),(3929087,1459),(21660031,641),(797179633,4337),(797372383,1451),(3086613247,3461),(17750243743,71),(18335323261,3511),(49383078463,109819)],
    [(1625083,797),(1884139,1171),(1594187263,157),(17747044351,131)],
    [(74753663,677),(36337499333503,2801)],
    [(72335551,89),(6173967871,61129),(53226352327,431),(204080119807,137)],
    [(491459,79),(22604767,71),(72351743,811),(51529056223,223),(355000947583,5779),(6322143531007,911)],
    [(1625087,599),(335503039,11969),(7717513471,1061),(70962748327,2711),(824343813151,2580647)],
    [(21667747,419),(88750386271,439),(146682586111,127),(22710805594111,3571)],
    [(45209719,2069),(8871901447,26161),(106433902207,7687),(1648994812417,4481)],
    [],
    [(4062479,1667),(4518911,1777),(15070303,197),(3297388880833,149)],
    [(100640767,67),(206124867583,223211),(343530143743,167),(567774543871,153521)],
    [(18083887,3541),(43335679,349),(3858712447,617),(37038062143,43973),(824448642943,9433),(1030548884191,199)],
    [(964682479,907)],
    [(507659,67),(964678111,643),(12755007487,83),(24695866903,401)],
    [(41937859,109),(7717511167,113)],
    [(2165311,79),(167751439,271)],
    [(134193151,1381),(671055871,181),(797376511,20399),(5786838247,997)],
    [(5413279,97),(578747383,353),(1005846431,163),(13310554111,463),(37043044351,229),(281439006359551,5779)],
    [(578551807,71)],
    [(1157586943,8707),(246958473217,79),(17589988235263,151)],
    [(6029311,103),(60292291,239),(138665983,139),(123383793151,607),(395133870223,89)],
    [(2772286591,7703),(3221218303,227)],
    [(203123,229),(5238781,1873),(831875683,109),(343328817151,89)],
    [(706073,277),(2683830277,101)],
    [(69320191,2081),(549751611391,18583)],
    [(67687,113),(15071347,1667),(73327762063,193),(255052992511,5119)],
    [(1882879,107),(1136009911807,6673)],
    [(1594375927,11173),(10735321087,57773),(17177673727,73),(274827567103,677),(15800415017887,50087),(1125756025438207,430159421)],
    [(8387551,137)],
    [(2271093708343,10163)],
    [(13000703,293),(554467321,557),(12644347537663,103091)],
    [(52002767,97)],
    [(4521247,821),(83884903,89),(3326266807,151),(425911459327,205759),(5497481068543,2991229)],
    [(470671,433),(8874063871,677),(11567230607,8677)],
    [(4671851,691),(83885419,109),(1594376191,373),(2772316159,373)],
    [(2824279,241),(7536631,163),(45212317,113),(771227551,21841),(1992580987,751),(6877336811,233),(493920714751,4159)],
    [(6441009151,191),(12881920021,67),(36337570807807,325231)],
    [(138648781,107)],
    [(1703645348191,312233)],
    [(48234127,6451),(120584767,71),(1993047703,127),(493535172607,223)],
    [(982879,509),(167740927,2141),(1341997057,71),(6812134997617,1433),(17590038560767,587)],
    [(69312241,743),(206112161791,5347)],
    [(90369023,4157),(208003063,83),(9258944767,2521)],
    [(1412843,157),(25160671,2531)],
    [(1195521967,313),(2218503271,2731),(1975657822783,349)],
    [(1135873651711,167)],
    [(98291,227),(338329,193),(4062259,79),(62865401,3229)],
    [(20955127,127),(1927872511,241),(2314877503,521),(2315255807,709),(1373315268607,271)],
    [(45209503,887),(554692471,73),(1386724831,223),(2773445431,127)],
    [(125808559,1303),(37044088831,97),(206112157687,67),(17590021781503,6947)],
    [(96456847,1013),(1342158463,163),(17592001495423,97)],
    [(32761,181),(163831,173),(2147090431,7247),(21473624071,281),(102027603841,727)],
    [(25760891647,1223),(26613358591,16369),(49385811967,607)],
    [(2825839,89),(964571239,151),(17748026143,80429),(709704273463,337)],
    [(7862783,907),(69312511,103),(241128319,3907),(3985203007,131),(25760875201,97)],
    [(277280767,163),(12348007423,353),(123478590463,83),(283987393567,3491),(1099301913847,211)],
    [(16777087,71),(2748745515007,443)],
    [(10737287167,379),(21474541567,313),(354852548383,18047),(25285680431071,983),(140737488355327,2351)],
    [(98303,197),(482338243,151),(6442450943,101),(8589868927,761),(21474574207,347),(790267941367,67)],
    [(26864597,107),(36168511,1031),(60285391,151),(503203303,193),(5545882543,89),(11088805087,2579),(17744003071,109),(1020211970047,73),(281436854956567,10370467)],
    [(3248611,1433),(201281503,971)],
    [(103958431,5779),(144703211,11897)],
    [(1413119,593),(549655150591,18719),(31600915219903,9103)],
    [(18519031807,26161),(9086504597503,71)],
    [(1719334247,241)],
    [],
    [(5364512767,367),(141985021951,10091),(12644224631047,349),(18172006620913,863)],
    [],
    [(4519741,787),(21666781,727),(30146239,109)],
    [],
    [(149507321,127),(106452704647,3821),(425758183537,359)],
    [(33550207,761)],
    [(805125631,1493),(17743933951,337)],
    [(361677529,431),(137421127807,619)],
    [(6174015487,3673),(395064639103,233),(549684363793,1109)],
    [(335437831,107)],
    [(2029933,811),(5241919,109),(144703483,107),(1006407007,659),(22187596567,73)],
    [(790267741183,357611)],
    [(21667819,1213),(1157390911,29059)],
    [(143236273,293),(144637951,7817),(361476047,14033),(670965727,409)],
    [],
    [(88303,227),(144703231,89),(831564001,67),(1543309567,2017),(284002477951,149),(217976579740663,317)],
    [(389251,419),(9039871,521),(51019648891,103),(123440860063,1091)],
    [(141247,137),(9256828927,991)],
    [(346545637,3779)],
    [(1610350591,839),(2147213311,71),(2218786783,6427),(4582714417,47419),(16093538303,85829)],
    [(26001361,179),(578797567,19973),(1073545183,1483),(3858705583,103),(3264644856061,145091)],
    [(2260987,109),(415930243,1949),(4437538717,191),(13305067231,67),(37038063247,3041),(146655524863,337),(1185145401343,293)],
    [(996300751,43391),(85866810373,82219)],
    [(3189489151,227),(35491667521,3391),(6595589042047,3313),(70355322486271,9157)],
    [(353279,149),(2096767,233),(9037823,757),(10485247,127),(493854900961,30203)],
    [(1882687,191),(2260991,1061),(5416951,79),(51999743,1709),(241171789,263),(964571791,389),(3161056157761,747463)],
    [(797093887,443)],
    [(7717425151,241),(15434826751,1499),(101155069755391,2053),(2326566602276863,751)],
    [(289347727,8039),(578793463,15541),(70992103213,113),(204126949153,57131),(31610925744127,6163)],
    [(805304783,113),(6377504767,73),(71000635357,9901),(790271721103,51197)],
    [(2826139,1051),(16775071,1447),(51994351,113),(144699391,971),(1099371118591,1423)],
    [(3114751,269),(125808607,137),(361676011,2153),(68706369631,139),(68710563871,373),(127526496247,67),(171790303231,127),(1632441661471,313)],
    [(35806951,2447),(120586111,107)],
    [(3084910207,7247),(141951336223,263),(824449171423,23339),(3951335571487,7841)],
    [(42319,101),(72318943,131),(99630847,2383),(98783485951,593),(197565833221,73),(246957596671,359),(851621637247,331),(3265281916927,1489)],
    [(2893422079,641)],
    [(4629475327,151),(70971817183,8807),(987830386687,157),(3406486548991,313),(13061127667711,277),(15802386612223,107)],
    [(144631807,199),(805175263,5059),(37035779047,73),(52767966101503,225263)],
    [(9042463,107),(1580544856063,89),(52757991460423,199)],
    [(6499963,1439),(1342177279,17989),(12751166971,71),(687186374527,223)],
    [],
    [(2336051,97),(5242207,787),(103964131,211),(167641021,4271),(572978851,2137),(1145754751,761),(5545882591,113),(13309741567,419),(204043974403,149),(296286232447,105269),(37550742044671,18679)],
    [(18166463571967,7321)],
    [(398684023,7309),(5783615303,1427),(18522046463,569),(61739400847,509),(274877120383,1511),(72692036779903,8009)],
    [(4519783,383),(797187967,103)],
    [(18078847,1021),(208003903,409),(3160701011023,1283)],
    [(406243,109),(6227293,107),(4023384527,97),(61739295223,42379),(75849274032127,64877)],
    [(6497401,2549)],
    [(706421,73),(8871477247,1607),(44356844767,313),(49391733823,107)],
    [(33853,97),(655279,241),(96468991,83),(192936511,347),(693235327,269),(2218655743,149),(2218786813,2351),(103056080383,8929),(567874124023,191),(6322141923583,1671437)],
    [(138641407,179),(2292445327,521),(567666387583,101),(568008341503,173),(18171867987967,181)],
    [(5783615311,73)],
    [(6497663,1429),(50331583,1289)],
    [(8051247103,10771),(13304139493,853),(23147353087,149)],
    [(1195523071,1109),(1342173439,107),(212907065311,2657),(1702942029223,239)],
    [(559681,359),(25988803,73),(30868570111,4861)],
    [(1157494783,251),(25505037937,64157),(2748745498111,25453)],
    [(277248967,83),(1109392351,239),(824448647167,71)],
    [],
    [(21667609,1459),(37546158213763,17987)],
    [(4671943,881)],
    [(207917053,181),(25764030463,599),(34355412991,131)],
    [(86654431,73),(125730767,1163),(1543313983,373)],
    [(60292657,101),(824348008543,223)],
    [(1946719,167),(415856527,1051),(23148765313,487),(53238966271,143263),(549684510853,1451)],
    [(49818367,4933),(771227647,109),(3858712567,349),(1163283301138423,6031213)],
    [(26001407,71),(180738023,109),(5546899051,6079),(1135403973247,71)],
    [(8119091,373),(251601919,71),(670834711,139),(34353184807,89519),(70971817471,571),(102063669247,367),(343597121407,541)],
    [],
    [(1624703,283),(4628910217,73),(8046769151,97),(8874013087,97)],
    [(1594744831,179),(5368705021,173)],
    [(192914431,467),(670564351,101),(805306367,15683),(1446708463,2099)],
    [(8873050111,173)],
    [],
    [(402652391,2551),(5368704511,251),(1162653668605951,89)],
    [(1129727,617),(35492132743,547),(70988215621,379),(9084323258167,67),(703677576771583,89)],
    [(2708479,821),(96468247,1789),(2314878883,15887),(3858004543,293),(6376374271,449),(13754673623,97),(51528040183,107)],
    [(253873,127),(9260761087,433),(25762447873,20399),(61739289343,97)],
    [(1572541,89),(103984471,491)],
    [(693050317,1783),(2313915907,1171),(63763248127,282487)],
    [],
    [(671088127,2131),(7711490047,157),(9261023231,503)],
    [(831858847,3853),(37027024387,137),(177500772607,2393),(212943284863,127241),(586730430193,7187),(2346921377791,6229)],
    [(134216671,229),(502923263,619),(1196058431,4253)],
    [(277297567,89),(4629472291,12647)],
    [(7535719,89),(10829431,89),(31452139,4481),(693235363,131),(2218769887,8737),(5546899327,6257),(35485908727,83),(51528039421,36857),(1135470025093,127)],
    [(241142809,293),(15435025471,523),(2199006478303,26627)],
    [(564853,107),(536870911,233),(1073733631,8941),(2684321791,89),(6321420107767,14321)],
    [],
    [(1015633,157),(31450087,101),(120571519,139),(503234239,149),(49383079903,443),(1135810837423,2174479)],
    [(2684333359,67),(141984209407,8737)],
    [(62904319,73),(10735419391,45587),(171775361311,6469),(824492991523,2392463)],
    [(12882804223,229),(21470633983,79),(592572464767,281),(824442881407,167)],
    [(36175807,73),(385827391,103),(98783010817,73),(212881075711,89)],
    [(536803327,5197),(578684047,1667),(12753452527,13441),(824499494911,292661)],
    [(125800447,251),(1342160887,4483),(1648897260511,1669),(3297794523103,523),(17588830621567,3602747)],
    [(385875967,263),(1929356287,97),(8871984613,347)],
    [(655327,67),(31452151,1907),(17177640967,67),(85894496287,97)],
    [(2271747302911,37853),(26383916998687,733)],
    [],
    [(2826209,1009),(15063007,67),(6173968291,93419)],
    [(26000671,1013),(251461631,283),(2684317693,42697),(197543247871,2099)],
    [(15725041,107),(53238931357,69491),(5496812085343,193451)],
    [(41937757,1483),(51979261,853),(1580345950207,3907)],
    [],
    [(15727871,97),(18688511,67),(824448630253,169913),(17592152489983,67)],
    [(167708677,487),(17742954367,4327),(25515917311,263)],
    [(138616021,7069),(201326591,1223),(289348063,467)],
    [(771656623,233),(61727965183,43853)],
    [(277250047,1237),(964513279,419)],
    [(2392117183,11369),(12882010111,109),(63762591523,523),(283902943231,20897)],
    [(671080447,283),(22178284273,101),(8796093022207,431)],
    [(4294443007,127807),(21471952927,227)],
    [(335540221,67)],
    [(83886079,181),(167770879,3767),(4398012891133,4421),(26117158848511,787)],
    [(385805311,2473)],
    [(12057151,769),(50323423,4099),(50331647,6563),(173293297,113),(46294706047,172219),(816070247023,1127323)],
    [(2199023255551,13367),(4398012956671,311)],
    [(482321407,179),(4294967293,9241),(105529424740351,73)],
    []]
  let proper (q d : ℕ) : Bool := decide (1<d ∧ d<q ∧ q%d=0)
  let small : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]
  let witness (q:ℕ) := (((witnesses.getD (q%257) []).find? (fun x=>x.1==q)).map Prod.snd).getD 1
  let screen (q:ℕ) := (q>139921 || decide (q∉({5,7,11,13,19,23,31,37,43,61,1627,139921}:Finset ℕ))) && !(small.any (proper q)) && !(proper q (witness q))
  let audit (i z : ℕ) : Bool :=
      let hi := z%64
      let t := 2*(4096*(z >>> (6+hi))+i)+1
      (List.range hi).all fun j => (z >>> 6).testBit j || !(screen (2^(j+1)*t-1))
  let block (k : ℕ) (b : Array (List ℕ)) : Bool :=
      (List.range 64).all fun j => (b.getD j []).all (audit (k*64+j))
  have proper_prime {q : ℕ} (hq:q.Prime) (d : ℕ) : proper q d=false := by
    change decide (1<d ∧ d<q ∧ q%d=0)=false
    simp only [decide_eq_false_iff_not]
    rintro ⟨h1,h2,hmod⟩
    rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero hmod) with h|h <;> omega
  have valid_of_blocks (good : ∀ k, k<64 → block k (pages.getD k #[])=true) :
      ∀ i z b : ℕ, i<4096 → z∈cells i → 1≤b → b≤z%64 →
        let t := 2*(4096*(z >>> (6+z%64))+i)+1
        (2^b*t-1).Prime → 2^b*t-1∉({5,7,11,13,19,23,31,37,43,61,1627,139921}:Finset ℕ) → (z >>> 6).testBit (b-1)=true := by
    intro i z b hi hz hb htop t hp he
    have hs : screen (2^b*t-1) = true := by
      have hall : small.any (proper (2^b*t-1)) = false :=
        List.any_eq_false.mpr (fun v _ h => Bool.false_ne_true ((proper_prime hp v).symm.trans h))
      simp only [screen,decide_eq_true he,Bool.or_true,hall,proper_prime hp,Bool.not_false,Bool.and_self]
    have hblock := good (i/64) (by omega)
    obtain ha := List.all_eq_true.mp hblock (i%64) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    have hidx : i/64*64+i%64=i := by omega
    rw [hidx] at ha
    have hh := List.all_eq_true.mp ha z hz
    obtain hx := List.all_eq_true.mp hh (b-1) (List.mem_range.mpr (by omega))
    have be : b-1+1=b := by omega
    change ((z >>> 6).testBit (b-1) || !(screen (2^(b-1+1)*t-1))) = true at hx
    simpa only [be,hs,Bool.not_true,Bool.or_false] using hx
  have page0 (i : Fin 8) : block (0+i.val) (pages.getD (0+i.val) #[])=true := by revert i; decide +kernel
  have page8 (i : Fin 8) : block (8+i.val) (pages.getD (8+i.val) #[])=true := by revert i; decide +kernel
  have page16 (i : Fin 8) : block (16+i.val) (pages.getD (16+i.val) #[])=true := by revert i; decide +kernel
  have page24 (i : Fin 8) : block (24+i.val) (pages.getD (24+i.val) #[])=true := by revert i; decide +kernel
  have page32 (i : Fin 8) : block (32+i.val) (pages.getD (32+i.val) #[])=true := by revert i; decide +kernel
  have page40 (i : Fin 8) : block (40+i.val) (pages.getD (40+i.val) #[])=true := by revert i; decide +kernel
  have page48 (i : Fin 8) : block (48+i.val) (pages.getD (48+i.val) #[])=true := by revert i; decide +kernel
  have page56 (i : Fin 8) : block (56+i.val) (pages.getD (56+i.val) #[])=true := by revert i; decide +kernel
  exact valid_of_blocks (by
    intro k hk
    by_cases h : k<8
    · have m : k=0+(k-0) := by omega
      exact m ▸ page0 ⟨k-0,by omega⟩
    by_cases h : k<16
    · have m : k=8+(k-8) := by omega
      exact m ▸ page8 ⟨k-8,by omega⟩
    by_cases h : k<24
    · have m : k=16+(k-16) := by omega
      exact m ▸ page16 ⟨k-16,by omega⟩
    by_cases h : k<32
    · have m : k=24+(k-24) := by omega
      exact m ▸ page24 ⟨k-24,by omega⟩
    by_cases h : k<40
    · have m : k=32+(k-32) := by omega
      exact m ▸ page32 ⟨k-32,by omega⟩
    by_cases h : k<48
    · have m : k=40+(k-40) := by omega
      exact m ▸ page40 ⟨k-40,by omega⟩
    by_cases h : k<56
    · have m : k=48+(k-48) := by omega
      exact m ▸ page48 ⟨k-48,by omega⟩
    by_cases h : k<64
    · have m : k=56+(k-56) := by omega
      exact m ▸ page56 ⟨k-56,by omega⟩
    omega)
private theorem transfer_run (oracle : (ℕ × List ℕ × ℕ) → (Sum Bool (Sum (ℕ × List ℕ × ℕ) ((ℕ × ℕ × ℕ) × (ℕ × List ℕ × ℕ) × (ℕ × List ℕ × ℕ))))) (run : ℕ → (ℕ × List ℕ × ℕ) → Bool)
    (next : (∀ k s, run (k+1) s = match oracle s with
      | .inl _ => true | .inr (.inl v) => run k v
      | .inr (.inr (_,v,w)) => run k v && run k w)) :
    let acc := fun (k : ℕ) => Nat.rec (motive := fun _ => (ℕ × List ℕ × ℕ) → Bool)
      (fun _ => false) (fun _ recFn s => match oracle s with
        | .inl _ => true
        | .inr (.inl v) => recFn v
        | .inr (.inr (_,v,w)) => recFn v && recFn w) k
    ∀ k s, acc k s=true → run k s=true := by
  intro acc k
  induction k with
  | zero => intro s h; contradiction
  | succ k ih =>
    intro s h
    change (match oracle s with
      | .inl _ => true | .inr (.inl v) => acc k v
      | .inr (.inr (_,v,w)) => acc k v && acc k w)=true at h
    rw [next]
    cases eq : oracle s with
    | inl _ => rfl
    | inr u =>
      cases u with
      | inl v => rw [eq] at h; exact ih v h
      | inr u =>
        obtain ⟨r,v,w⟩ := u
        rw [eq] at h
        obtain ⟨j,l⟩ := Bool.and_eq_true_iff.mp h
        exact Bool.and_eq_true_iff.mpr ⟨ih v j,ih w l⟩

section SectionAcceptedTree
variable {oracle : (ℕ × List ℕ × ℕ) → (Sum Bool (Sum (ℕ × List ℕ × ℕ) ((ℕ × ℕ × ℕ) × (ℕ × List ℕ × ℕ) × (ℕ × List ℕ × ℕ))))} {acc : ℕ → (ℕ × List ℕ × ℕ) → Bool}
variable (evaluation : acc = fun (k : ℕ) => Nat.rec (motive := fun _ => (ℕ × List ℕ × ℕ) → Bool)
      (fun _ => false) (fun _ recFn s => match oracle s with
        | .inl _ => true
        | .inr (.inl v) => recFn v
        | .inr (.inr (_,v,w)) => recFn v && recFn w) k)
private theorem recoverFork {d : (Sum Bool (Sum (ℕ × List ℕ × ℕ) ((ℕ × ℕ × ℕ) × (ℕ × List ℕ × ℕ) × (ℕ × List ℕ × ℕ))))} {x : (ℕ × ℕ × ℕ) × (ℕ × List ℕ × ℕ) × (ℕ × List ℕ × ℕ)}
    (h : (match d with | .inr (.inr t) => decide (t=x) | _ => false) = true) :
    d = .inr (.inr x) := by
  cases d with
  | inl z => cases h
  | inr z =>
    cases z with
    | inl v => cases h
    | inr t =>
      have ht : t = x := of_decide_eq_true h
      rw [ht]
include evaluation in
private theorem accept_join {k : ℕ} {s v w : (ℕ × List ℕ × ℕ)} {h : (ℕ × ℕ × ℕ)}
    (hl : acc k v = true) (hr : acc k w = true)
    (stepEq : oracle s = .inr (.inr (h,v,w))) : acc (k+1) s = true := by
  have recEq : acc (k+1) s = (match oracle s with
      | .inl _ => true
      | .inr (.inl v') => acc k v'
      | .inr (.inr (_,v',w')) => acc k v' && acc k w') := by
    rw [evaluation]
  simp only [recEq,stepEq,hl,hr,Bool.and_self]
variable (same : oracle = (
  let pages : Array (Array (List ℕ)) := #[
    #[[68740714742,670998535,2147205192,1929265415,2147209223,17177739273,10737210375,123479236615,2370410820615,17590038552583],[8460833,1341916167,4294148168,2314854407,549687132173,15432196359,85898052615,1099500093706],[34368823838,137412740108],[],[5367980295,17176674311],[805027848,32204653834,51527680010,25763987463],[],[38307540],[],[],[],[133675,15432966663,24692860935,49385718407,98772002823,1099500093447],[],[171767092231],[],[],[34355273735,51527925767],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[42943660039,274842255367,581567321210887],[17469625949,790175252489],[],[4630120462,42943832071],[],[],[],[],[],[],[32204652551],[],[],[44366509127],[],[],[68706354183,274842521863],[],[],[],[],[],[13309739017],[],[84214106],[255050289159],[],[],[],[],[]],
    #[[549687136327],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[1099301913674],[6440350727],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[24695869450],[],[],[549683990535],[],[],[],[],[],[],[],[],[85882421255],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[9257822727],[]],
    #[[12881223687,3297989623817],[171775377415,274841866247],[],[],[37035780615,549684364296,13191145857031],[],[536940631],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[1055247],[],[],[],[12880442375,824447074311],[],[],[],[18517852174],[],[180838407],[],[246927451399],[],[],[],[709705072653,283935432711],[],[],[]],
    #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[33260226567],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[26378995732489],[],[],[],[],[],[],[],[],[],[],[],[12750686227],[],[],[],[],[],[2334983],[],[],[],[],[],[],[],[],[]],
    #[[180840583,686976401484,687055044616,1374117954567],[],[],[],[],[],[],[12750684180,578625543],[4366337312],[],[],[],[17596481274149],[],[],[17179869211],[1125889085554695],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[723353672],[],[],[],[1173317443591],[60289031],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[25168018]],
    #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[24903690],[],[],[],[],[],[592571269138],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[25760747527],[],[],[],[],[],[],[],[],[43312135],[],[],[],[],[],[]],
    #[[],[25760874503],[],[],[],[353287],[355335],[],[],[],[],[],[],[],[],[],[],[],[],[98441],[60284935],[],[],[58753042],[],[],[],[],[],[],[],[],[],[],[7782408],[],[],[],[],[],[352391],[],[],[],[],[],[],[],[45189129],[],[],[],[],[],[],[],[],[],[],[32201056519],[],[74719239],[],[]],
    #[[578480647,9256755207],[],[],[],[],[],[],[],[],[],[],[35496050695],[],[],[],[],[],[],[],[],[53238933511],[],[],[],[6498311],[],[],[],[],[354311],[],[],[],[],[],[],[],[],[],[],[],[],[],[1624072],[],[],[173278220],[797089799,12754913287],[],[],[],[],[352263,51980423],[],[],[1409033],[],[],[],[],[],[],[],[]],
    #[[85872050184],[83853319,5367644167],[],[],[49840139],[251555847],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[2129933],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[62898248],[],[],[],[],[4629473415],[31453191],[],[],[],[],[],[],[811015],[31451143],[74071539723],[]],
    #[[],[],[],[],[723353735],[],[],[],[],[],[],[],[],[],[1446707208],[2338823],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[13747109895],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[429638151],[],[],[],[],[],[],[328792]],
    #[[],[10733993991],[],[],[11457344775],[],[],[],[],[],[],[],[],[],[],[],[557064],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[655499],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[255047245843],[]],
    #[[51521774599],[],[],[],[],[],[415236112],[],[],[],[],[],[],[],[723355783],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[262165],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[103981063],[],[],[],[815367],[],[],[74752007,17747046407],[],[],[],[],[],[],[],[]],
    #[[],[42933404679,2748233290759],[723378183],[],[98783461385],[],[120570887],[],[],[],[],[370308157447],[],[],[],[],[],[],[],[],[],[],[],[],[],[8720],[],[],[],[],[],[],[],[70359213735944],[],[],[6447776792],[98440],[],[],[],[],[],[],[],[],[1590604],[],[],[],[],[],[90423431],[],[],[],[],[],[],[],[5496778530823],[],[299013129],[17783848981]],
    #[[],[],[],[],[],[],[],[6654854410],[],[],[],[],[],[],[],[],[],[],[],[],[],[283850117127],[],[],[],[],[27247072251918],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[482257031],[],[],[],[],[],[],[573571151],[],[],[],[]],
    #[[],[],[],[],[],[],[723353927],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[259964935],[],[],[1195581447],[146655387719],[106477864967],[],[],[],[6530545148167],[],[],[],[12993031],[],[],[],[],[],[],[],[],[],[1409096,36143113],[6653346316,18332061703],[],[],[],[],[8871956487],[],[],[],[26608271369],[],[],[4583830535,9085977317383],[],[],[]],
    #[[],[],[],[],[],[],[2818057],[],[102063473671],[],[],[],[1623111],[],[],[],[],[],[173309963],[],[],[],[],[],[],[],[],[],[1130570],[],[],[],[],[],[],[],[],[],[],[1351751],[],[],[],[],[],[],[],[199294983],[],[],[],[704519],[9127067735,5414919,481951882,3858712583,123478605833,61740106247,2370289813511],[98767536146],[],[],[],[],[],[],[],[71319568,5414919],[251396108],[35684367,71135663127,138625034,17175674896,103956487,1099508482064]],
    #[[50317319,503227015,805169287,3220695047],[],[],[],[64413966855],[53238919175],[],[],[],[],[],[13310410759],[],[],[],[],[1610145799,25765406727,103062233607],[],[],[],[],[],[],[],[790265594001],[],[],[],[212879090695],[],[],[408021894167],[],[],[2314452999],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[1719328839,6653698055],[],[],[]],
    #[[582151],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[9126838812],[],[70359613177866],[],[],[],[13308919883],[],[],[],[],[],[],[],[12345933839],[62902279],[],[],[],[],[],[],[],[1109255175],[],[129974279],[],[],[],[],[3244552],[],[],[],[],[],[],[180743,37035704337],[],[1663025224],[298844171],[62898183],[],[],[],[26613186567],[1446707207],[],[240976908,62902279,964673544]],
    #[[2291762183],[2271755005959],[],[],[1185142538257,206123245575],[],[],[],[],[],[],[],[],[],[],[3248200],[],[],[],[22187540746],[],[],[],[],[],[],[],[22187556871],[581639],[],[],[],[],[],[831782924],[],[],[],[75041294],[],[],[],[],[],[],[],[],[],[],[],[31129672],[],[],[],[],[],[],[],[],[],[],[],[],[]],
    #[[45203463],[],[],[],[16245255],[],[],[],[],[],[],[],[],[],[18686471],[],[],[],[],[],[177500471815],[],[],[],[],[],[],[4782039047],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[86650887],[],[],[],[],[],[],[1049932],[],[],[],[],[],[268439572],[],[4294967448]],
    #[[16100352007,412246598279],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[207913991],[],[],[],[],[],[9167663111,22183526408],[30123015,138576967],[],[],[],[],[],[],[],[],[],[139279],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[16637730951],[],[],[],[],[1313291],[]],
    #[[],[5866156556807],[],[],[],[],[],[],[],[],[],[],[],[657930],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
    #[[],[412174155785],[],[],[],[],[],[],[37349383],[],[],[],[554622983],[16392],[],[],[103043416071],[],[],[],[],[],[],[],[],[],[],[2291400716],[],[],[],[],[],[],[],[],[37371911],[],[],[],[],[],[],[],[],[],[],[],[],[211058522419207],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
    #[[],[123441098759],[],[],[],[],[],[],[],[],[],[],[],[],[1594083335],[1622023],[],[],[3326690567,177427058695],[241140039],[],[],[],[118791],[13306586119],[],[],[],[],[],[],[],[],[],[],[25985033],[],[],[],[],[],[],[],[],[],[],[4473927],[],[],[],[],[18168646467595],[973605012],[],[],[],[],[],[],[],[70975619083],[],[],[24692900936]],
    #[[167723017,670949447,10735292425],[],[],[],[],[],[],[],[],[],[],[723259655],[],[],[],[],[1341743367],[],[361636363],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[90120],[],[],[],[],[],[],[],[],[],[],[],[],[40967,1642763],[],[40967]],
    #[[5366997255],[],[],[],[],[],[180847943],[],[],[],[],[],[],[98439],[],[],[],[],[487751],[],[],[],[],[],[],[],[],[],[100359,2705415],[],[],[],[],[567735009287],[],[],[],[],[],[],[519979527],[],[],[],[],[],[],[],[],[],[],[],[11093124103],[],[],[6655246346],[],[],[],[],[],[],[],[]],
    #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[346677255],[],[],[],[],[],[],[],[],[],[],[],[]],
    #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[57607],[],[1446707527],[9165963272],[4434886728],[],[],[],[],[],[259843079],[],[],[],[],[46288527495],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[199233804],[],[],[],[346521607,1594073095],[],[],[35782666],[10830087,99663880],[],[],[],[],[],[],[],[]],
    #[[],[],[],[],[],[],[],[],[],[],[],[493764296711],[],[],[],[2315251719],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[1039376903],[],[],[],[],[],[],[],[],[],[],[],[],[],[71615495],[],[],[],[],[],[],[277299209],[],[554451210,567873110286],[],[],[],[],[],[],[],[],[],[9035783]],
    #[[],[],[],[],[],[],[],[],[],[],[625675],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[5636105],[466951],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[6375581831],[11093795463],[],[],[],[],[173274119,797082631],[],[49831943],[],[],[271570,63761981447],[11272458]],
    #[[],[],[],[],[],[],[],[],[],[],[22553227],[],[],[],[],[693067783,1108992007,70984261639],[1108983815,17745829895],[],[],[],[],[],[],[],[24695865352],[],[],[],[17740595275,88713003274,17742684167,70971155527,1020211232778],[18088973,90415623],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[2291662861],[],[],[],[],[839687],[],[],[],[],[],[],[278791],[],[361472007],[1114185],[8872002575,567866818577,70984139852,293365212167,9086003306503],[],[],[6440879116,4543252267018]],
    #[[],[597700871],[],[33554963],[],[354336112664],[43320329],[],[509919466759],[],[],[],[],[],[],[],[],[244813135898],[],[],[],[],[],[],[],[],[],[],[],[1415367],[],[],[],[124935],[],[],[],[],[],[26619461895],[1140850707],[249126919],[],[],[3949580],[],[],[35500527626,25764003849],[],[],[],[],[478150673,1133871366170,2314862601,35494084615],[127047],[],[],[1413127],[],[],[274873712656],[],[60325902],[1868940,281927],[2147483672,1511828488223,824365285398,12345737290]],
    #[[167740679,6173163530,2684203015,49391222793,49391501319,1420006916107,23704334606343],[335462663,3086401544,21473722375,98782916615],[2314757127],[],[],[4629422087],[],[],[],[],[],[17747935239],[],[],[],[],[24895495,24692687879,1580528078855],[],[],[],[],[],[],[],[],[],[],[],[],[],[5546886151,30863998983],[1585446931],[51962503,11574378503,53244196103],[],[35493707783],[],[],[],[],[723320842],[],[],[],[],[],[],[3857522695,61727490055],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
    #[[98771043335],[],[],[1122],[241123335],[],[4628889671],[74449421],[],[],[],[212905390087],[],[],[],[],[],[],[],[],[],[1173317615623],[],[],[],[],[],[],[],[],[1164359],[],[],[],[],[1100585631774],[3112970],[],[],[],[],[],[],[],[],[],[],[1073741844],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[20963399]],
    #[[148150587463],[197541998663,32971505406983,844229296656391],[],[],[],[],[],[],[],[],[],[],[],[],[2933072512007],[],[],[],[],[],[],[],[60277064,482342151,1929375751],[],[],[],[],[],[],[1946631],[1049103],[],[],[],[],[],[],[],[],[22605831],[],[],[13308919818],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
    #[[],[],[],[],[18079879],[],[],[],[],[],[18440],[],[],[],[],[3244039],[],[],[],[],[],[172551],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[37358087],[],[],[],[],[],[],[],[1663029255],[],[],[],[1648694435847],[17746968584],[],[172039,86615047],[987574042645,1580531189777,592572451335],[],[],[692322383],[],[],[],[],[71598603],[172295],[],[1663041549]],
    #[[6322076418055],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[1660944400],[4629463368],[],[],[],[],[],[],[],[],[],[],[407815],[],[],[1164039],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
    #[[],[],[],[],[],[],[],[],[248979527],[],[],[],[],[],[],[],[9386539548679],[73737],[],[],[],[],[],[],[],[],[],[],[482279943],[],[],[],[],[],[],[],[31134983],[3858628619],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[100704275],[],[],[1343496],[],[],[],[36352145810055],[],[32489479],[],[802824]],
    #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[74743816],[26617888775],[],[],[],[],[],[],[],[],[],[],[2217836553],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[18166453371922],[],[15558663],[],[],[]],
    #[[],[],[],[],[],[],[],[],[],[],[],[],[31132295],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[532618],[],[],[],[],[],[],[8672334],[1648730653718],[4783809034],[42992269],[],[],[283968416263],[],[1945671],[],[],[],[],[],[],[],[],[16412]],
    #[[31441031],[],[723349767],[],[],[],[],[],[60277255],[],[246880825351],[964380807],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[286727],[],[],[24687673361],[],[],[],[415776775],[],[],[6654861575],[],[],[7713390608],[25997319]],
    #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[167943],[38254150291],[],[],[],[],[],[],[],[],[],[],[],[],[9339143],[],[],[],[],[],[],[],[],[],[26371099197468],[675847]],
    #[[],[10747917],[],[],[4583827463],[],[],[],[],[],[],[],[],[],[],[],[],[],[286433287],[],[],[],[],[],[],[],[],[],[],[1719335431],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[99616777],[],[],[554623239],[],[],[],[],[],[],[],[]],
    #[[],[],[],[],[],[],[17747935309],[2236432],[],[],[],[],[],[],[],[],[],[],[],[],[1145045006],[12993543,21659655],[],[41926664],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[53226307658],[],[],[],[],[],[],[],[],[53712649],[],[830472207,1385656583],[],[],[],[],[],[],[],[9259974670]],
    #[[2893948935],[],[],[],[],[],[],[],[],[],[],[],[2291355655],[],[141983482510],[19125866503],[148171006471],[],[],[],[],[],[],[],[69833],[],[],[],[249071751],[],[],[262667],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
    #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
    #[[],[],[],[],[],[],[],[],[],[],[],[],[],[1157620871],[],[],[831701511],[],[],[],[],[],[],[],[],[],[],[],[13304856715],[5545787403],[],[],[],[],[],[],[45211911],[],[],[],[],[],[],[],[],[],[],[],[4626317327,289269767,1157095431],[],[],[],[],[],[],[],[],[],[],[],[25987079],[],[],[398589963,3187788295]],
    #[[],[],[],[],[],[],[51904651],[],[],[],[],[],[],[],[],[],[],[],[1109368841],[],[45205639,4630495751],[],[],[],[],[],[],[],[],[361464136],[],[],[408110371082],[],[],[],[],[],[],[6321370177543],[],[],[],[],[],[],[],[996278792],[],[],[],[],[58631,51970059,24913927,398540807,3086417929,2391042055,790271623179],[],[],[],[],[],[],[11300871],[1574925],[3166478],[3250439],[663708,59768847,21407728660,5368448012,171795547150,1610276871,10737386505,206112145416]],
    #[[4629659786,8874053639,88750301191,17589988225031],[3219914764,6441377799],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[283968696327],[],[],[],[],[192938513],[],[],[],[45203463],[],[],[],[],[],[12752257037],[6529760411655],[3220285447],[],[],[],[],[],[],[],[],[],[],[],[],[2893021191],[10478599],[],[],[76503466503],[],[],[],[],[12616537111],[],[35496001802],[],[],[],[],[],[]],
    #[[],[],[],[],[],[53220040711],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[5242893],[],[],[],[81927],[],[],[],[],[2023431],[18071560],[],[],[],[966727],[],[],[],[],[],[],[],[],[32489479],[],[],[],[],[],[],[93381127],[7856135],[],[],[]],
    #[[],[],[],[],[],[],[],[],[],[],[],[],[],[31433353],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[25169934],[],[],[],[30867982351],[],[],[],[],[],[],[]],
    #[[88718843911],[],[2024455],[],[],[],[],[],[],[],[],[],[4435427335],[],[],[],[],[17749188679],[],[],[],[],[],[],[277196807],[],[277176583,17742901511],[6652493835],[],[],[],[],[16323214599239],[],[],[88713027591],[],[],[4434428176,1109377032,146656601415],[],[],[25505325063],[],[],[],[],[],[],[],[],[],[],[1664024583],[],[],[],[],[],[],[],[],[12339675281],[],[]],
    #[[4436747271,70996419591],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[12992519],[],[],[],[],[],[],[],[],[],[],[7713325137,395133943817],[120501319,192800007],[],[],[],[],[],[],[],[],[],[],[],[],[],[51001272327],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[25736249427,108988289847305]],
    #[[],[],[120455691],[],[],[],[],[73341075532],[],[572850249],[],[],[207964167],[],[],[],[],[35494102023],[],[],[859660551],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[4435177799,18168749228045],[],[],[],[],[],[167764103],[],[],[],[],[],[],[],[],[],[],[22589447],[],[],[],[41918473],[],[],[],[],[15712264],[22591623],[]],
    #[[],[],[],[],[],[],[],[45154314],[],[],[],[],[],[],[],[4059143],[],[],[],[],[],[],[],[],[],[],[],[],[5543493642],[],[],[],[2271483454471],[],[],[],[51972103],[],[],[],[],[],[283832745997],[],[],[],[],[],[],[5546885128],[],[],[],[],[],[],[],[],[],[],[692847628],[],[],[]],
    #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[4505608,693207049],[],[],[],[],[11091314701],[],[],[],[],[],[],[],[],[],[567925538834],[],[4059399,2218328074],[],[],[],[15940642823],[],[],[138650887,17750097930,8875122759],[],[],[],[],[],[],[],[51527812108,412224258314],[],[],[],[],[],[],[],[1386463239,35500310535],[],[],[],[],[],[],[69194],[65546,36044811,103972873,18522030152]],
    #[[482238727],[],[125776199],[],[],[],[],[],[],[],[],[],[],[],[],[567905619982],[771754516,4740529299463],[],[],[51004383239],[],[],[],[],[],[],[],[],[],[],[],[61739237386],[],[],[],[],[],[],[],[],[5646471],[90378507],[],[],[],[],[],[],[],[],[],[17750151175],[573104135],[],[],[],[],[],[],[],[],[],[7849032],[1632322425863]],
    #[[],[],[],[],[1005584399],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[1007623],[],[35342],[],[],[],[],[],[],[],[],[],[71614471],[],[],[],[],[26849351,277188936],[],[],[],[],[3326230535],[],[],[],[],[],[],[],[],[],[],[],[],[],[976903,31881609224]],
    #[[],[],[],[4023369735],[48168970,24694489103,1580514410515,1927864327],[],[],[],[],[],[],[],[],[429826055],[241156105],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[2370001453575],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[41885706],[],[3923975]],
    #[[72327175],[],[],[],[],[],[],[],[],[],[],[],[],[1386719239],[],[],[],[],[],[],[586701351443],[],[],[],[],[],[],[],[],[],[],[],[2822215,4515079,102021971976],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[2244872,1109197898],[4436526156,22186229771,2218631239,8874602503],[],[],[138596679,1386143751,2217849863,18772045833223],[1195515912],[],[],[4433380369,693239819,1109278731,17749770253],[],[],[],[],[],[],[],[685047283737,140720309535004,25764016135]],
    #[[],[],[],[816220815368],[],[],[],[],[],[],[],[2614279],[],[],[3762183],[25502187527],[],[],[],[],[],[],[],[43286537,60284935],[],[],[],[],[],[],[],[2004942929,201318407],[],[],[3915848],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[1156948487],[],[504391],[],[],[],[],[70962446348],[],[],[],[],[],[],[]],
    #[[],[],[],[],[],[],[],[15430844496],[],[],[],[],[214913287,1108984071],[],[],[51271177238],[],[],[],[30081035,120583431],[],[],[214910983],[],[2615303],[],[],[],[],[],[],[41811979],[],[],[],[],[],[],[6654861319],[],[],[],[],[],[22187507852],[],[493762965511],[4397980450835],[26619510791],[],[],[],[722946055],[],[8912907],[],[4436512775],[69300231,1108983879,4435984391],[],[549688706069,554680328,824448614408],[],[],[68451041302],[3082,3281355276316]],
    #[[],[574619664],[],[],[143269895],[],[1008135,2329287],[],[],[],[],[],[30138375],[],[],[],[12754771975],[1997538386],[],[],[],[],[],[],[1128199,3857186831,1929322506,25505490951],[],[],[],[402628617,2772172807,1632321671182,3406067491847],[],[],[],[],[],[],[],[],[],[],[],[],[90398727],[],[],[],[41681420,20963335,83877895],[],[1598095378,144687112],[],[],[],[],[1008647],[],[248327,343329996822],[],[],[74713095],[],[250631],[86642951,398581767],[],[],[273808621657,1157365771,4437312524,12882797575]],
    #[[],[],[],[],[],[],[8913419,29884428,30130248,60284999],[71630855],[],[],[],[],[],[],[500743,201293897,251453575],[1960583],[],[12340690961,30844911630],[],[],[499719],[],[],[771079],[],[],[],[42882564180],[],[6039928853,561159,790005547030,36171783,481960455,6376366087,70988169223],[69273544294434],[2298482707],[7970071047],[1308624147],[],[],[60825743],[],[],[],[245831],[239175],[],[476424],[],[],[],[8388608086,17147363603,140668768878622,1109135628,83817479,8871460872,42949083146,5497481658638],[],[],[],[116743,188935,141943111693],[756048461853,960504336,1541439632,24679284754,12996615,18079751,21662343,1928855565,240976007,1594746887,2314870791,3188181127,25505300487,26621100039,790273851403,1580353454090,510105978887,2040423932423,50577148239879],[622601],[],[],[19406991,120327,1960519,41878026],[],[44308632603],[82184,21210661142,3141703,5364776976,62861895,1108926471],[402130958],[83887187,17467536,41418765,20940810],[17179934748,164106,237575,391175,545729347610,25116747,41893896,48185352,31430919,8871231756,24691474442,51528065031],[5217,81872879899,515681305629,4346506904670,8912907,1556488,983815946267,2667643154,9252667409,20938824,3082813519,72335368,60290055,35496656912,12881760270,4435477836,4542129242131,145409343225880,4629726217,1099507433488,6653341703,2198750625807,8875130887,51531153417,22178512903,51528056904,274875777033,1419425284363,87959696048399,790177509383,2199006437383,140719503164424,145410412634119]]]
  let cells (i : ℕ) : List ℕ := (pages.getD (i/64) #[]).getD (i%64) []
  let start (N t : ℕ) := max 1 ((N/t).log2+1)
  let row (N t : ℕ) : List (ℕ × ℕ × ℕ) :=
    if 64*N+1<2*t then [] else
    let i := t/2%4096
    let found := (cells i).find? fun z => 2*(4096*(z >>> (6+z%64))+i)+1 == t
    let mask := match found with
      | none => 127
      | some z => if start N t+6≤z%64 then (z >>> (6+(start N t-1))) %128 else 127
    if mask=0 then [] else
    (List.range 7).filterMap fun j =>
      let b := start N t+j
      let q := 2^b*t-1
      if mask.testBit j && decide (N≤q ∧ q≤64*N) then some (q,t,b) else none
  let coefficient : ℕ := 2^67
  let lin (B : ℕ) := coefficient * 2^B
  let low (D : ℕ) := (2^47-1)*D
  let high (D : ℕ) := 2^47*D
  let Hit := ℕ × ℕ × ℕ
  let St := ℕ × List ℕ × ℕ
  let Step := Sum Bool (Sum St (Hit × St × St))
  let bounded (N : ℕ) (L : List ℕ) : List ℕ := L.foldr (fun p xs =>
    xs ++ xs.filterMap (fun t => if 2*p*t ≤ 64*N+1 then some (p*t) else none)) [1]
  let hits (N : ℕ) (L : List ℕ) : List Hit := (bounded N L).flatMap (row N)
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
  step))
include same evaluation
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node1 : acc 40 (4,[5,23,23,23,23],0)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node6 : acc 36 (4232,[5,23,23,23,23,3],2)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node83 : acc 32 (8192,[5,23,23,3,4231],5)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node100 : acc 32 (8192,[5,23,23,3,4231,8191],18)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node254 : acc 32 (8192,[5,23,23,4231,6143],16)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node276 : acc 31 (8462,[5,23,23,4231,6143,8191],29)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node308 : acc 28 (16928,[5,23,23,6143,8191,8461],30)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node333 : acc 26 (24572,[5,6143,8191,8461,16927],35)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node335 : acc 25 (49142,[5,8191,8461,16927,24571],37)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node339 : acc 24 (81920,[5,8191,8461,16927,49141],38)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node349 : acc 23 (131072,[8191,8461,16927,49141,81919],52)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node355 : acc 22 (262112,[8191,8461,16927,49141,81919,131071],69)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node367 : acc 21 (524222,[8461,16927,49141,81919,131071,262111],74)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node422 : acc 21 (524222,[8461,16927,49141,81919,131071,524221],75)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node555 : acc 27 (20480,[6143,8191,8461,16927,20479],47)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node565 : acc 26 (24572,[5,23,23,6143,8191,16921],31)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node573 : acc 25 (49142,[5,23,23,8191,16921,24571],33)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node640 : acc 23 (94208,[5,23,23,8191,16921,49141],34)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node726 : acc 22 (131072,[5,23,8191,16921,49141,94207],46)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node784 : acc 21 (135368,[5,23,8191,16921,49141,94207,131071],63)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node869 : acc 19 (524288,[5,23,8191,49141,94207,131071,135367],66)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node903 : acc 16 (1048448,[5,23,8191,49141,94207,131071,135367,524287],85)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node990 : acc 14 (1310720,[5,23,49141,94207,131071,135367,524287,1048447],92)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node1123 : acc 14 (1310720,[23,49141,94207,131071,135367,524287,1048447,1310719],110)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node1172 : acc 15 (1048574,[5,23,49141,94207,131071,135367,1048447,1048573],93)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node1183 : acc 17 (982820,[23,8191,94207,131071,135367,524287,982819],87)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node1238 : acc 18 (942080,[8191,49141,94207,131071,135367,524287,942079],98)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node1259 : acc 20 (262112,[5,23,49141,94207,131071,135367,262111],71)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node1276 : acc 22 (131072,[23,23,8191,16921,49141,81919],48)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node1395 : acc 20 (262112,[23,23,8191,16921,49141,81919,131071],65)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node1421 : acc 19 (524222,[23,23,16921,49141,81919,131071,262111],70)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node1527 : acc 18 (524288,[23,23,16921,49141,81919,131071,524221],71)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node1539 : acc 17 (655352,[23,23,16921,49141,81919,131071,524221,524287],90)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node1585 : acc 16 (4194272,[23,23,16921,49141,131071,524221,524287,655351],93)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node1680 : acc 16 (4194272,[23,23,16921,49141,524221,524287,655351,4194271],98)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node1833 : acc 19 (655352,[23,23,8191,49141,81919,131071,135367],68)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node1984 : acc 19 (655352,[23,23,8191,49141,131071,135367,655351],71)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node2081 : acc 20 (524288,[23,23,8191,49141,81919,131071,135367,524287],87)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node2154 : acc 23 (94208,[23,8191,16921,49141,81919,94207],60)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node2209 : acc 27 (20480,[23,23,6143,8191,16921,20479],43)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node2235 : acc 27 (81920,[5,6143,8191,16921,16927],36)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node2261 : acc 26 (131072,[6143,8191,16921,16927,81919],50)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node2278 : acc 26 (131072,[6143,8191,16921,16927,81919,131071],67)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node2435 : acc 26 (24572,[5,23,23,6143,8461,16381],31)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node2441 : acc 25 (49142,[5,23,23,8461,16381,24571],33)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node2459 : acc 24 (81920,[5,23,23,8461,16381,49141],34)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node2526 : acc 24 (81920,[23,23,8461,16381,49141,81919],48)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node2653 : acc 27 (20480,[23,23,6143,8461,16381,20479],43)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node2658 : acc 28 (16928,[5,6143,8461,16381,16927],36)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node2677 : acc 27 (94208,[5,23,23,6143,16381,16921],32)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node2711 : acc 26 (131072,[5,23,6143,16381,16921,94207],44)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node2731 : acc 25 (135368,[5,23,6143,16381,16921,94207,131071],61)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node2753 : acc 22 (524288,[5,23,6143,16381,94207,131071,135367],64)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node2759 : acc 21 (942080,[5,23,6143,16381,94207,131071,135367,524287],83)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node2868 : acc 21 (942080,[6143,16381,94207,131071,135367,524287,942079],96)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node2939 : acc 23 (327620,[23,6143,94207,131071,135367,327619],66)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node2960 : acc 24 (282578,[5,16381,94207,131071,135367,282577],65)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node2984 : acc 27 (94208,[23,23,6143,16381,16921,81919],46)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node3137 : acc 27 (94208,[23,6143,16381,16921,81919,94207],58)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node3152 : acc 34 (5520,[23,4231,5519],9)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node3189 : acc 33 (8192,[23,23,3,4231,5119],15)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node3223 : acc 32 (8462,[23,23,3,4231,5119,8191],28)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node3257 : acc 29 (16922,[23,23,3,5119,8191,8461],29)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node3277 : acc 26 (35328,[23,23,3,5119,8191,16921],30)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node3303 : acc 25 (94208,[23,5119,8191,16921,35327],39)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node3372 : acc 25 (94208,[5119,8191,16921,35327,94207],51)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node3471 : acc 27 (30714,[23,23,8191,16921,30713],31)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node3578 : acc 28 (25392,[5119,8191,16921,25391],34)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node3627 : acc 30 (16382,[23,23,3,5119,8461,16381],30)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node3698 : acc 31 (8832,[23,5119,8191,8461,8831],36)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node3809 : acc 32 (8462,[23,23,4231,5119,6143],26)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node3813 : acc 31 (16922,[23,23,5119,6143,8461],27)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node3898 : acc 29 (131072,[23,23,5119,6143,16921],28)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node3909 : acc 29 (131072,[23,23,5119,6143,16921,131071],45)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node4058 : acc 30 (94208,[23,5119,6143,16921,94207],40)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node4074 : acc 30 (24572,[23,23,4231,5119,6143,8191],39)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node4079 : acc 28 (94208,[23,23,4231,5119,8191,24571],41)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node4101 : acc 27 (131072,[23,4231,5119,8191,24571,94207],53)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node4116 : acc 27 (131072,[23,4231,5119,8191,24571,94207,131071],70)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node4264 : acc 26 (135392,[23,23,4231,5119,8191,49141],42)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node4329 : acc 26 (135392,[23,23,5119,8191,49141,135391],47)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node4437 : acc 24 (524288,[23,23,4231,5119,8191,49141,131071],59)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node4476 : acc 22 (1048574,[23,23,4231,5119,8191,49141,131071,524287],78)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node4562 : acc 19 (1572512,[23,23,4231,5119,8191,49141,131071,1048573],79)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node4631 : acc 19 (1572512,[23,23,4231,5119,8191,131071,1048573,1572511],84)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node4752 : acc 20 (1557008,[23,5119,8191,49141,131071,1048573,1557007],83)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node4781 : acc 21 (1083392,[4231,5119,8191,49141,131071,1048573,1083391],90)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node4787 : acc 18 (2096894,[23,23,4231,5119,49141,131071,524287,1048447],85)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node4873 : acc 17 (2620928,[23,23,4231,5119,49141,131071,524287,2096893],86)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node5014 : acc 17 (2620928,[23,23,4231,49141,131071,524287,2096893,2620927],95)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node5041 : acc 19 (1572512,[23,23,4231,5119,131071,524287,1048447,1572511],90)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node5122 : acc 20 (1557008,[23,5119,49141,131071,524287,1048447,1557007],89)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node5161 : acc 21 (1083392,[4231,5119,49141,131071,524287,1048447,1083391],96)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node5168 : acc 22 (1048574,[23,23,4231,5119,49141,131071,1048447,1048573],86)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node5173 : acc 25 (470948,[23,4231,8191,49141,131071,470947],61)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node5234 : acc 26 (262112,[23,23,4231,5119,49141,131071,262111],64)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node5239 : acc 28 (94208,[23,4231,5119,8191,49141,94207],54)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node5260 : acc 31 (16928,[4231,5119,6143,8191,16927],44)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node5327 : acc 30 (131072,[23,23,4231,5119,6143,16381],40)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node5375 : acc 27 (524288,[23,23,4231,5119,6143,16381,131071],57)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node5381 : acc 26 (1048574,[23,23,4231,5119,6143,16381,131071,524287],76)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node5458 : acc 26 (1048574,[23,23,4231,5119,6143,16381,131071,1048573],77)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node5613 : acc 28 (470948,[23,4231,6143,16381,131071,470947],59)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node5622 : acc 29 (282578,[23,4231,5119,16381,131071,282577],58)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node5637 : acc 31 (94208,[23,4231,5119,6143,16381,94207],52)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node5652 : acc 35 (5120,[5,23,23,23,2207],7)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node5744 : acc 34 (8192,[23,23,23,2207,5119],17)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node5763 : acc 32 (131072,[23,23,23,2207,5119,8191],30)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node5777 : acc 31 (194672,[23,23,23,2207,5119,8191,131071],47)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node5922 : acc 31 (194672,[2207,5119,8191,131071,194671],51)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node5967 : acc 33 (94208,[23,23,2207,5119,8191,94207],42)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node6106 : acc 36 (4232,[5,23,2207,4231],10)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node6215 : acc 36 (16928,[5,23,23,23,3,1471],8)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node6300 : acc 34 (22080,[5,23,3,1471,16927],13)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node6455 : acc 34 (22080,[1471,16927,22079],19)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node6460 : acc 35 (20480,[23,3,1471,16927,20479],25)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node6469 : acc 37 (15360,[23,23,23,1471,15359],18)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node6476 : acc 37 (194672,[23,23,23,23,3,1279],10)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node6533 : acc 37 (194672,[23,3,1279,194671],14)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node6646 : acc 38 (141312,[23,23,23,1279,141311],21)=true := by
  rewrite [evaluation,same]
  decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node82 : acc 33 (6144,[5,23,23,3,4231],5)=true := by
  have eq : oracle (6144,[5,23,23,3,4231],5)=.inr (.inr ((8191,1,13),(8192,[5,23,23,3,4231],5),(8192,[5,23,23,3,4231,8191],18))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node83 evaluation same) (node100 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node366 : acc 22 (262112,[8461,16927,49141,81919,131071,262111],74)=true := by
  have eq : oracle (262112,[8461,16927,49141,81919,131071,262111],74)=.inr (.inr ((524221,262111,1),(524222,[8461,16927,49141,81919,131071,262111],74),(524222,[8461,16927,49141,81919,131071,524221],75))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node367 evaluation same) (node422 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node354 : acc 23 (131072,[8191,8461,16927,49141,81919,131071],69)=true := by
  have eq : oracle (131072,[8191,8461,16927,49141,81919,131071],69)=.inr (.inr ((262111,8191,5),(262112,[8191,8461,16927,49141,81919,131071],69),(262112,[8461,16927,49141,81919,131071,262111],74))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node355 evaluation same) (node366 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node348 : acc 24 (81920,[8191,8461,16927,49141,81919],52)=true := by
  have eq : oracle (81920,[8191,8461,16927,49141,81919],52)=.inr (.inr ((131071,1,17),(131072,[8191,8461,16927,49141,81919],52),(131072,[8191,8461,16927,49141,81919,131071],69))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node349 evaluation same) (node354 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node338 : acc 25 (49142,[5,8191,8461,16927,49141],38)=true := by
  have eq : oracle (49142,[5,8191,8461,16927,49141],38)=.inr (.inr ((81919,5,14),(81920,[5,8191,8461,16927,49141],38),(81920,[8191,8461,16927,49141,81919],52))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node339 evaluation same) (node348 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node334 : acc 26 (24572,[5,8191,8461,16927,24571],37)=true := by
  have eq : oracle (24572,[5,8191,8461,16927,24571],37)=.inr (.inr ((49141,24571,1),(49142,[5,8191,8461,16927,24571],37),(49142,[5,8191,8461,16927,49141],38))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node335 evaluation same) (node338 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node332 : acc 27 (20480,[5,6143,8191,8461,16927],35)=true := by
  have eq : oracle (20480,[5,6143,8191,8461,16927],35)=.inr (.inr ((24571,6143,2),(24572,[5,6143,8191,8461,16927],35),(24572,[5,8191,8461,16927,24571],37))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node333 evaluation same) (node334 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node331 : acc 28 (16928,[5,6143,8191,8461,16927],35)=true := by
  have eq : oracle (16928,[5,6143,8191,8461,16927],35)=.inr (.inr ((20479,5,12),(20480,[5,6143,8191,8461,16927],35),(20480,[6143,8191,8461,16927,20479],47))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node332 evaluation same) (node555 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node307 : acc 29 (16922,[5,23,23,6143,8191,8461],30)=true := by
  have eq : oracle (16922,[5,23,23,6143,8191,8461],30)=.inr (.inr ((16927,529,5),(16928,[5,23,23,6143,8191,8461],30),(16928,[5,6143,8191,8461,16927],35))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node308 evaluation same) (node331 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node989 : acc 15 (1048574,[5,23,49141,94207,131071,135367,524287,1048447],92)=true := by
  have eq : oracle (1048574,[5,23,49141,94207,131071,135367,524287,1048447],92)=.inr (.inr ((1310719,5,18),(1310720,[5,23,49141,94207,131071,135367,524287,1048447],92),(1310720,[23,49141,94207,131071,135367,524287,1048447,1310719],110))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node990 evaluation same) (node1123 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node988 : acc 16 (1048448,[5,23,49141,94207,131071,135367,524287,1048447],92)=true := by
  have eq : oracle (1048448,[5,23,49141,94207,131071,135367,524287,1048447],92)=.inr (.inr ((1048573,524287,1),(1048574,[5,23,49141,94207,131071,135367,524287,1048447],92),(1048574,[5,23,49141,94207,131071,135367,1048447,1048573],93))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node989 evaluation same) (node1172 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node902 : acc 17 (982820,[5,23,8191,49141,94207,131071,135367,524287],85)=true := by
  have eq : oracle (982820,[5,23,8191,49141,94207,131071,135367,524287],85)=.inr (.inr ((1048447,8191,7),(1048448,[5,23,8191,49141,94207,131071,135367,524287],85),(1048448,[5,23,49141,94207,131071,135367,524287,1048447],92))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node903 evaluation same) (node988 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node901 : acc 18 (942080,[5,23,8191,49141,94207,131071,135367,524287],85)=true := by
  have eq : oracle (942080,[5,23,8191,49141,94207,131071,135367,524287],85)=.inr (.inr ((982819,245705,2),(982820,[5,23,8191,49141,94207,131071,135367,524287],85),(982820,[23,8191,94207,131071,135367,524287,982819],87))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node902 evaluation same) (node1183 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node900 : acc 19 (524288,[5,23,8191,49141,94207,131071,135367,524287],85)=true := by
  have eq : oracle (524288,[5,23,8191,49141,94207,131071,135367,524287],85)=.inr (.inr ((942079,115,13),(942080,[5,23,8191,49141,94207,131071,135367,524287],85),(942080,[8191,49141,94207,131071,135367,524287,942079],98))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node901 evaluation same) (node1238 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node868 : acc 20 (262112,[5,23,8191,49141,94207,131071,135367],66)=true := by
  have eq : oracle (262112,[5,23,8191,49141,94207,131071,135367],66)=.inr (.inr ((524287,1,19),(524288,[5,23,8191,49141,94207,131071,135367],66),(524288,[5,23,8191,49141,94207,131071,135367,524287],85))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node869 evaluation same) (node900 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node867 : acc 21 (135368,[5,23,8191,49141,94207,131071,135367],66)=true := by
  have eq : oracle (135368,[5,23,8191,49141,94207,131071,135367],66)=.inr (.inr ((262111,8191,5),(262112,[5,23,8191,49141,94207,131071,135367],66),(262112,[5,23,49141,94207,131071,135367,262111],71))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node868 evaluation same) (node1259 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node783 : acc 22 (131072,[5,23,8191,16921,49141,94207,131071],63)=true := by
  have eq : oracle (131072,[5,23,8191,16921,49141,94207,131071],63)=.inr (.inr ((135367,16921,3),(135368,[5,23,8191,16921,49141,94207,131071],63),(135368,[5,23,8191,49141,94207,131071,135367],66))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node784 evaluation same) (node867 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node725 : acc 23 (94208,[5,23,8191,16921,49141,94207],46)=true := by
  have eq : oracle (94208,[5,23,8191,16921,49141,94207],46)=.inr (.inr ((131071,1,17),(131072,[5,23,8191,16921,49141,94207],46),(131072,[5,23,8191,16921,49141,94207,131071],63))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node726 evaluation same) (node783 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node639 : acc 24 (81920,[5,23,23,8191,16921,49141],34)=true := by
  have eq : oracle (81920,[5,23,23,8191,16921,49141],34)=.inr (.inr ((94207,23,12),(94208,[5,23,23,8191,16921,49141],34),(94208,[5,23,8191,16921,49141,94207],46))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node640 evaluation same) (node725 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node1584 : acc 17 (655352,[23,23,16921,49141,131071,524221,524287,655351],93)=true := by
  have eq : oracle (655352,[23,23,16921,49141,131071,524221,524287,655351],93)=.inr (.inr ((4194271,131071,5),(4194272,[23,23,16921,49141,131071,524221,524287,655351],93),(4194272,[23,23,16921,49141,524221,524287,655351,4194271],98))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node1585 evaluation same) (node1680 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node1538 : acc 18 (524288,[23,23,16921,49141,81919,131071,524221,524287],90)=true := by
  have eq : oracle (524288,[23,23,16921,49141,81919,131071,524221,524287],90)=.inr (.inr ((655351,81919,3),(655352,[23,23,16921,49141,81919,131071,524221,524287],90),(655352,[23,23,16921,49141,131071,524221,524287,655351],93))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node1539 evaluation same) (node1584 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node1526 : acc 19 (524222,[23,23,16921,49141,81919,131071,524221],71)=true := by
  have eq : oracle (524222,[23,23,16921,49141,81919,131071,524221],71)=.inr (.inr ((524287,1,19),(524288,[23,23,16921,49141,81919,131071,524221],71),(524288,[23,23,16921,49141,81919,131071,524221,524287],90))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node1527 evaluation same) (node1538 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node1420 : acc 20 (262112,[23,23,16921,49141,81919,131071,262111],70)=true := by
  have eq : oracle (262112,[23,23,16921,49141,81919,131071,262111],70)=.inr (.inr ((524221,262111,1),(524222,[23,23,16921,49141,81919,131071,262111],70),(524222,[23,23,16921,49141,81919,131071,524221],71))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node1421 evaluation same) (node1526 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node1394 : acc 21 (135368,[23,23,8191,16921,49141,81919,131071],65)=true := by
  have eq : oracle (135368,[23,23,8191,16921,49141,81919,131071],65)=.inr (.inr ((262111,8191,5),(262112,[23,23,8191,16921,49141,81919,131071],65),(262112,[23,23,16921,49141,81919,131071,262111],70))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node1395 evaluation same) (node1420 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node1832 : acc 20 (524288,[23,23,8191,49141,81919,131071,135367],68)=true := by
  have eq : oracle (524288,[23,23,8191,49141,81919,131071,135367],68)=.inr (.inr ((655351,81919,3),(655352,[23,23,8191,49141,81919,131071,135367],68),(655352,[23,23,8191,49141,131071,135367,655351],71))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node1833 evaluation same) (node1984 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node1831 : acc 21 (135368,[23,23,8191,49141,81919,131071,135367],68)=true := by
  have eq : oracle (135368,[23,23,8191,49141,81919,131071,135367],68)=.inr (.inr ((524287,1,19),(524288,[23,23,8191,49141,81919,131071,135367],68),(524288,[23,23,8191,49141,81919,131071,135367,524287],87))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node1832 evaluation same) (node2081 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node1393 : acc 22 (131072,[23,23,8191,16921,49141,81919,131071],65)=true := by
  have eq : oracle (131072,[23,23,8191,16921,49141,81919,131071],65)=.inr (.inr ((135367,16921,3),(135368,[23,23,8191,16921,49141,81919,131071],65),(135368,[23,23,8191,49141,81919,131071,135367],68))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node1394 evaluation same) (node1831 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node1275 : acc 23 (94208,[23,23,8191,16921,49141,81919],48)=true := by
  have eq : oracle (94208,[23,23,8191,16921,49141,81919],48)=.inr (.inr ((131071,1,17),(131072,[23,23,8191,16921,49141,81919],48),(131072,[23,23,8191,16921,49141,81919,131071],65))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node1276 evaluation same) (node1393 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node1274 : acc 24 (81920,[23,23,8191,16921,49141,81919],48)=true := by
  have eq : oracle (81920,[23,23,8191,16921,49141,81919],48)=.inr (.inr ((94207,23,12),(94208,[23,23,8191,16921,49141,81919],48),(94208,[23,8191,16921,49141,81919,94207],60))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node1275 evaluation same) (node2154 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node638 : acc 25 (49142,[5,23,23,8191,16921,49141],34)=true := by
  have eq : oracle (49142,[5,23,23,8191,16921,49141],34)=.inr (.inr ((81919,5,14),(81920,[5,23,23,8191,16921,49141],34),(81920,[23,23,8191,16921,49141,81919],48))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node639 evaluation same) (node1274 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node572 : acc 26 (24572,[5,23,23,8191,16921,24571],33)=true := by
  have eq : oracle (24572,[5,23,23,8191,16921,24571],33)=.inr (.inr ((49141,24571,1),(49142,[5,23,23,8191,16921,24571],33),(49142,[5,23,23,8191,16921,49141],34))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node573 evaluation same) (node638 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node564 : acc 27 (20480,[5,23,23,6143,8191,16921],31)=true := by
  have eq : oracle (20480,[5,23,23,6143,8191,16921],31)=.inr (.inr ((24571,6143,2),(24572,[5,23,23,6143,8191,16921],31),(24572,[5,23,23,8191,16921,24571],33))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node565 evaluation same) (node572 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node563 : acc 28 (16928,[5,23,23,6143,8191,16921],31)=true := by
  have eq : oracle (16928,[5,23,23,6143,8191,16921],31)=.inr (.inr ((20479,5,12),(20480,[5,23,23,6143,8191,16921],31),(20480,[23,23,6143,8191,16921,20479],43))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node564 evaluation same) (node2209 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node2260 : acc 27 (81920,[6143,8191,16921,16927,81919],50)=true := by
  have eq : oracle (81920,[6143,8191,16921,16927,81919],50)=.inr (.inr ((131071,1,17),(131072,[6143,8191,16921,16927,81919],50),(131072,[6143,8191,16921,16927,81919,131071],67))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node2261 evaluation same) (node2278 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node2234 : acc 28 (16928,[5,6143,8191,16921,16927],36)=true := by
  have eq : oracle (16928,[5,6143,8191,16921,16927],36)=.inr (.inr ((81919,5,14),(81920,[5,6143,8191,16921,16927],36),(81920,[6143,8191,16921,16927,81919],50))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node2235 evaluation same) (node2260 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node562 : acc 29 (16922,[5,23,23,6143,8191,16921],31)=true := by
  have eq : oracle (16922,[5,23,23,6143,8191,16921],31)=.inr (.inr ((16927,529,5),(16928,[5,23,23,6143,8191,16921],31),(16928,[5,6143,8191,16921,16927],36))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node563 evaluation same) (node2234 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node306 : acc 30 (16382,[5,23,23,6143,8191,8461],30)=true := by
  have eq : oracle (16382,[5,23,23,6143,8191,8461],30)=.inr (.inr ((16921,8461,1),(16922,[5,23,23,6143,8191,8461],30),(16922,[5,23,23,6143,8191,16921],31))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node307 evaluation same) (node562 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node2458 : acc 25 (49142,[5,23,23,8461,16381,49141],34)=true := by
  have eq : oracle (49142,[5,23,23,8461,16381,49141],34)=.inr (.inr ((81919,5,14),(81920,[5,23,23,8461,16381,49141],34),(81920,[23,23,8461,16381,49141,81919],48))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node2459 evaluation same) (node2526 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node2440 : acc 26 (24572,[5,23,23,8461,16381,24571],33)=true := by
  have eq : oracle (24572,[5,23,23,8461,16381,24571],33)=.inr (.inr ((49141,24571,1),(49142,[5,23,23,8461,16381,24571],33),(49142,[5,23,23,8461,16381,49141],34))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node2441 evaluation same) (node2458 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node2434 : acc 27 (20480,[5,23,23,6143,8461,16381],31)=true := by
  have eq : oracle (20480,[5,23,23,6143,8461,16381],31)=.inr (.inr ((24571,6143,2),(24572,[5,23,23,6143,8461,16381],31),(24572,[5,23,23,8461,16381,24571],33))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node2435 evaluation same) (node2440 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node2433 : acc 28 (16928,[5,23,23,6143,8461,16381],31)=true := by
  have eq : oracle (16928,[5,23,23,6143,8461,16381],31)=.inr (.inr ((20479,5,12),(20480,[5,23,23,6143,8461,16381],31),(20480,[23,23,6143,8461,16381,20479],43))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node2434 evaluation same) (node2653 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node2432 : acc 29 (16922,[5,23,23,6143,8461,16381],31)=true := by
  have eq : oracle (16922,[5,23,23,6143,8461,16381],31)=.inr (.inr ((16927,529,5),(16928,[5,23,23,6143,8461,16381],31),(16928,[5,6143,8461,16381,16927],36))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node2433 evaluation same) (node2658 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node2758 : acc 22 (524288,[5,23,6143,16381,94207,131071,135367,524287],83)=true := by
  have eq : oracle (524288,[5,23,6143,16381,94207,131071,135367,524287],83)=.inr (.inr ((942079,115,13),(942080,[5,23,6143,16381,94207,131071,135367,524287],83),(942080,[6143,16381,94207,131071,135367,524287,942079],96))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node2759 evaluation same) (node2868 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node2752 : acc 23 (327620,[5,23,6143,16381,94207,131071,135367],64)=true := by
  have eq : oracle (327620,[5,23,6143,16381,94207,131071,135367],64)=.inr (.inr ((524287,1,19),(524288,[5,23,6143,16381,94207,131071,135367],64),(524288,[5,23,6143,16381,94207,131071,135367,524287],83))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node2753 evaluation same) (node2758 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node2751 : acc 24 (282578,[5,23,6143,16381,94207,131071,135367],64)=true := by
  have eq : oracle (282578,[5,23,6143,16381,94207,131071,135367],64)=.inr (.inr ((327619,81905,2),(327620,[5,23,6143,16381,94207,131071,135367],64),(327620,[23,6143,94207,131071,135367,327619],66))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node2752 evaluation same) (node2939 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node2750 : acc 25 (135368,[5,23,6143,16381,94207,131071,135367],64)=true := by
  have eq : oracle (135368,[5,23,6143,16381,94207,131071,135367],64)=.inr (.inr ((282577,141289,1),(282578,[5,23,6143,16381,94207,131071,135367],64),(282578,[5,16381,94207,131071,135367,282577],65))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node2751 evaluation same) (node2960 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node2730 : acc 26 (131072,[5,23,6143,16381,16921,94207,131071],61)=true := by
  have eq : oracle (131072,[5,23,6143,16381,16921,94207,131071],61)=.inr (.inr ((135367,16921,3),(135368,[5,23,6143,16381,16921,94207,131071],61),(135368,[5,23,6143,16381,94207,131071,135367],64))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node2731 evaluation same) (node2750 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node2710 : acc 27 (94208,[5,23,6143,16381,16921,94207],44)=true := by
  have eq : oracle (94208,[5,23,6143,16381,16921,94207],44)=.inr (.inr ((131071,1,17),(131072,[5,23,6143,16381,16921,94207],44),(131072,[5,23,6143,16381,16921,94207,131071],61))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node2711 evaluation same) (node2730 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node2676 : acc 28 (81920,[5,23,23,6143,16381,16921],32)=true := by
  have eq : oracle (81920,[5,23,23,6143,16381,16921],32)=.inr (.inr ((94207,23,12),(94208,[5,23,23,6143,16381,16921],32),(94208,[5,23,6143,16381,16921,94207],44))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node2677 evaluation same) (node2710 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node2983 : acc 28 (81920,[23,23,6143,16381,16921,81919],46)=true := by
  have eq : oracle (81920,[23,23,6143,16381,16921,81919],46)=.inr (.inr ((94207,23,12),(94208,[23,23,6143,16381,16921,81919],46),(94208,[23,6143,16381,16921,81919,94207],58))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node2984 evaluation same) (node3137 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node2675 : acc 29 (16922,[5,23,23,6143,16381,16921],32)=true := by
  have eq : oracle (16922,[5,23,23,6143,16381,16921],32)=.inr (.inr ((81919,5,14),(81920,[5,23,23,6143,16381,16921],32),(81920,[23,23,6143,16381,16921,81919],46))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node2676 evaluation same) (node2983 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node2431 : acc 30 (16382,[5,23,23,6143,8461,16381],31)=true := by
  have eq : oracle (16382,[5,23,23,6143,8461,16381],31)=.inr (.inr ((16921,8461,1),(16922,[5,23,23,6143,8461,16381],31),(16922,[5,23,23,6143,16381,16921],32))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node2432 evaluation same) (node2675 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node305 : acc 31 (8462,[5,23,23,6143,8191,8461],30)=true := by
  have eq : oracle (8462,[5,23,23,6143,8191,8461],30)=.inr (.inr ((16381,8191,1),(16382,[5,23,23,6143,8191,8461],30),(16382,[5,23,23,6143,8461,16381],31))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node306 evaluation same) (node2431 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node275 : acc 32 (8192,[5,23,23,4231,6143,8191],29)=true := by
  have eq : oracle (8192,[5,23,23,4231,6143,8191],29)=.inr (.inr ((8461,4231,1),(8462,[5,23,23,4231,6143,8191],29),(8462,[5,23,23,6143,8191,8461],30))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node276 evaluation same) (node305 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node253 : acc 33 (6144,[5,23,23,4231,6143],16)=true := by
  have eq : oracle (6144,[5,23,23,4231,6143],16)=.inr (.inr ((8191,1,13),(8192,[5,23,23,4231,6143],16),(8192,[5,23,23,4231,6143,8191],29))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node254 evaluation same) (node275 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node81 : acc 34 (5520,[5,23,23,3,4231],5)=true := by
  have eq : oracle (5520,[5,23,23,3,4231],5)=.inr (.inr ((6143,3,11),(6144,[5,23,23,3,4231],5),(6144,[5,23,23,4231,6143],16))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node82 evaluation same) (node253 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node80 : acc 35 (5120,[5,23,23,3,4231],5)=true := by
  have eq : oracle (5120,[5,23,23,3,4231],5)=.inr (.inr ((5519,345,4),(5520,[5,23,23,3,4231],5),(5520,[23,4231,5519],9))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node81 evaluation same) (node3152 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node3302 : acc 26 (35328,[23,5119,8191,16921,35327],39)=true := by
  have eq : oracle (35328,[23,5119,8191,16921,35327],39)=.inr (.inr ((94207,23,12),(94208,[23,5119,8191,16921,35327],39),(94208,[5119,8191,16921,35327,94207],51))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node3303 evaluation same) (node3372 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node3276 : acc 27 (30714,[23,23,3,5119,8191,16921],30)=true := by
  have eq : oracle (30714,[23,23,3,5119,8191,16921],30)=.inr (.inr ((35327,69,9),(35328,[23,23,3,5119,8191,16921],30),(35328,[23,5119,8191,16921,35327],39))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node3277 evaluation same) (node3302 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node3275 : acc 28 (25392,[23,23,3,5119,8191,16921],30)=true := by
  have eq : oracle (25392,[23,23,3,5119,8191,16921],30)=.inr (.inr ((30713,15357,1),(30714,[23,23,3,5119,8191,16921],30),(30714,[23,23,8191,16921,30713],31))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node3276 evaluation same) (node3471 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node3274 : acc 29 (16922,[23,23,3,5119,8191,16921],30)=true := by
  have eq : oracle (16922,[23,23,3,5119,8191,16921],30)=.inr (.inr ((25391,1587,4),(25392,[23,23,3,5119,8191,16921],30),(25392,[5119,8191,16921,25391],34))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node3275 evaluation same) (node3578 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node3256 : acc 30 (16382,[23,23,3,5119,8191,8461],29)=true := by
  have eq : oracle (16382,[23,23,3,5119,8191,8461],29)=.inr (.inr ((16921,8461,1),(16922,[23,23,3,5119,8191,8461],29),(16922,[23,23,3,5119,8191,16921],30))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node3257 evaluation same) (node3274 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node3255 : acc 31 (8832,[23,23,3,5119,8191,8461],29)=true := by
  have eq : oracle (8832,[23,23,3,5119,8191,8461],29)=.inr (.inr ((16381,8191,1),(16382,[23,23,3,5119,8191,8461],29),(16382,[23,23,3,5119,8461,16381],30))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node3256 evaluation same) (node3627 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node3254 : acc 32 (8462,[23,23,3,5119,8191,8461],29)=true := by
  have eq : oracle (8462,[23,23,3,5119,8191,8461],29)=.inr (.inr ((8831,69,7),(8832,[23,23,3,5119,8191,8461],29),(8832,[23,5119,8191,8461,8831],36))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node3255 evaluation same) (node3698 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node3222 : acc 33 (8192,[23,23,3,4231,5119,8191],28)=true := by
  have eq : oracle (8192,[23,23,3,4231,5119,8191],28)=.inr (.inr ((8461,4231,1),(8462,[23,23,3,4231,5119,8191],28),(8462,[23,23,3,5119,8191,8461],29))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node3223 evaluation same) (node3254 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node3188 : acc 34 (6144,[23,23,3,4231,5119],15)=true := by
  have eq : oracle (6144,[23,23,3,4231,5119],15)=.inr (.inr ((8191,1,13),(8192,[23,23,3,4231,5119],15),(8192,[23,23,3,4231,5119,8191],28))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node3189 evaluation same) (node3222 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node3897 : acc 30 (94208,[23,23,5119,6143,16921],28)=true := by
  have eq : oracle (94208,[23,23,5119,6143,16921],28)=.inr (.inr ((131071,1,17),(131072,[23,23,5119,6143,16921],28),(131072,[23,23,5119,6143,16921,131071],45))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node3898 evaluation same) (node3909 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node3896 : acc 31 (16922,[23,23,5119,6143,16921],28)=true := by
  have eq : oracle (16922,[23,23,5119,6143,16921],28)=.inr (.inr ((94207,23,12),(94208,[23,23,5119,6143,16921],28),(94208,[23,5119,6143,16921,94207],40))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node3897 evaluation same) (node4058 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node3812 : acc 32 (8462,[23,23,5119,6143,8461],27)=true := by
  have eq : oracle (8462,[23,23,5119,6143,8461],27)=.inr (.inr ((16921,8461,1),(16922,[23,23,5119,6143,8461],27),(16922,[23,23,5119,6143,16921],28))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node3813 evaluation same) (node3896 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node3808 : acc 33 (8192,[23,23,4231,5119,6143],26)=true := by
  have eq : oracle (8192,[23,23,4231,5119,6143],26)=.inr (.inr ((8461,4231,1),(8462,[23,23,4231,5119,6143],26),(8462,[23,23,5119,6143,8461],27))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node3809 evaluation same) (node3812 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node4100 : acc 28 (94208,[23,4231,5119,8191,24571,94207],53)=true := by
  have eq : oracle (94208,[23,4231,5119,8191,24571,94207],53)=.inr (.inr ((131071,1,17),(131072,[23,4231,5119,8191,24571,94207],53),(131072,[23,4231,5119,8191,24571,94207,131071],70))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node4101 evaluation same) (node4116 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node4078 : acc 29 (49142,[23,23,4231,5119,8191,24571],41)=true := by
  have eq : oracle (49142,[23,23,4231,5119,8191,24571],41)=.inr (.inr ((94207,23,12),(94208,[23,23,4231,5119,8191,24571],41),(94208,[23,4231,5119,8191,24571,94207],53))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node4079 evaluation same) (node4100 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node4263 : acc 27 (131072,[23,23,4231,5119,8191,49141],42)=true := by
  have eq : oracle (131072,[23,23,4231,5119,8191,49141],42)=.inr (.inr ((135391,4231,5),(135392,[23,23,4231,5119,8191,49141],42),(135392,[23,23,5119,8191,49141,135391],47))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node4264 evaluation same) (node4329 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node4561 : acc 20 (1557008,[23,23,4231,5119,8191,49141,131071,1048573],79)=true := by
  have eq : oracle (1557008,[23,23,4231,5119,8191,49141,131071,1048573],79)=.inr (.inr ((1572511,49141,5),(1572512,[23,23,4231,5119,8191,49141,131071,1048573],79),(1572512,[23,23,4231,5119,8191,131071,1048573,1572511],84))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node4562 evaluation same) (node4631 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node4560 : acc 21 (1083392,[23,23,4231,5119,8191,49141,131071,1048573],79)=true := by
  have eq : oracle (1083392,[23,23,4231,5119,8191,49141,131071,1048573],79)=.inr (.inr ((1557007,97313,4),(1557008,[23,23,4231,5119,8191,49141,131071,1048573],79),(1557008,[23,5119,8191,49141,131071,1048573,1557007],83))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node4561 evaluation same) (node4752 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node4559 : acc 22 (1048574,[23,23,4231,5119,8191,49141,131071,1048573],79)=true := by
  have eq : oracle (1048574,[23,23,4231,5119,8191,49141,131071,1048573],79)=.inr (.inr ((1083391,529,11),(1083392,[23,23,4231,5119,8191,49141,131071,1048573],79),(1083392,[4231,5119,8191,49141,131071,1048573,1083391],90))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node4560 evaluation same) (node4781 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node4475 : acc 23 (1048448,[23,23,4231,5119,8191,49141,131071,524287],78)=true := by
  have eq : oracle (1048448,[23,23,4231,5119,8191,49141,131071,524287],78)=.inr (.inr ((1048573,524287,1),(1048574,[23,23,4231,5119,8191,49141,131071,524287],78),(1048574,[23,23,4231,5119,8191,49141,131071,1048573],79))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node4476 evaluation same) (node4559 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node4872 : acc 18 (2096894,[23,23,4231,5119,49141,131071,524287,2096893],86)=true := by
  have eq : oracle (2096894,[23,23,4231,5119,49141,131071,524287,2096893],86)=.inr (.inr ((2620927,5119,9),(2620928,[23,23,4231,5119,49141,131071,524287,2096893],86),(2620928,[23,23,4231,49141,131071,524287,2096893,2620927],95))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node4873 evaluation same) (node5014 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node4786 : acc 19 (1572512,[23,23,4231,5119,49141,131071,524287,1048447],85)=true := by
  have eq : oracle (1572512,[23,23,4231,5119,49141,131071,524287,1048447],85)=.inr (.inr ((2096893,1048447,1),(2096894,[23,23,4231,5119,49141,131071,524287,1048447],85),(2096894,[23,23,4231,5119,49141,131071,524287,2096893],86))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node4787 evaluation same) (node4872 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node4785 : acc 20 (1557008,[23,23,4231,5119,49141,131071,524287,1048447],85)=true := by
  have eq : oracle (1557008,[23,23,4231,5119,49141,131071,524287,1048447],85)=.inr (.inr ((1572511,49141,5),(1572512,[23,23,4231,5119,49141,131071,524287,1048447],85),(1572512,[23,23,4231,5119,131071,524287,1048447,1572511],90))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node4786 evaluation same) (node5041 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node4784 : acc 21 (1083392,[23,23,4231,5119,49141,131071,524287,1048447],85)=true := by
  have eq : oracle (1083392,[23,23,4231,5119,49141,131071,524287,1048447],85)=.inr (.inr ((1557007,97313,4),(1557008,[23,23,4231,5119,49141,131071,524287,1048447],85),(1557008,[23,5119,49141,131071,524287,1048447,1557007],89))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node4785 evaluation same) (node5122 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node4783 : acc 22 (1048574,[23,23,4231,5119,49141,131071,524287,1048447],85)=true := by
  have eq : oracle (1048574,[23,23,4231,5119,49141,131071,524287,1048447],85)=.inr (.inr ((1083391,529,11),(1083392,[23,23,4231,5119,49141,131071,524287,1048447],85),(1083392,[4231,5119,49141,131071,524287,1048447,1083391],96))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node4784 evaluation same) (node5161 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node4782 : acc 23 (1048448,[23,23,4231,5119,49141,131071,524287,1048447],85)=true := by
  have eq : oracle (1048448,[23,23,4231,5119,49141,131071,524287,1048447],85)=.inr (.inr ((1048573,524287,1),(1048574,[23,23,4231,5119,49141,131071,524287,1048447],85),(1048574,[23,23,4231,5119,49141,131071,1048447,1048573],86))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node4783 evaluation same) (node5168 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node4474 : acc 24 (524288,[23,23,4231,5119,8191,49141,131071,524287],78)=true := by
  have eq : oracle (524288,[23,23,4231,5119,8191,49141,131071,524287],78)=.inr (.inr ((1048447,8191,7),(1048448,[23,23,4231,5119,8191,49141,131071,524287],78),(1048448,[23,23,4231,5119,49141,131071,524287,1048447],85))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node4475 evaluation same) (node4782 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node4436 : acc 25 (470948,[23,23,4231,5119,8191,49141,131071],59)=true := by
  have eq : oracle (470948,[23,23,4231,5119,8191,49141,131071],59)=.inr (.inr ((524287,1,19),(524288,[23,23,4231,5119,8191,49141,131071],59),(524288,[23,23,4231,5119,8191,49141,131071,524287],78))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node4437 evaluation same) (node4474 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node4435 : acc 26 (262112,[23,23,4231,5119,8191,49141,131071],59)=true := by
  have eq : oracle (262112,[23,23,4231,5119,8191,49141,131071],59)=.inr (.inr ((470947,117737,2),(470948,[23,23,4231,5119,8191,49141,131071],59),(470948,[23,4231,8191,49141,131071,470947],61))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node4436 evaluation same) (node5173 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node4434 : acc 27 (131072,[23,23,4231,5119,8191,49141,131071],59)=true := by
  have eq : oracle (131072,[23,23,4231,5119,8191,49141,131071],59)=.inr (.inr ((262111,8191,5),(262112,[23,23,4231,5119,8191,49141,131071],59),(262112,[23,23,4231,5119,49141,131071,262111],64))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node4435 evaluation same) (node5234 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node4262 : acc 28 (94208,[23,23,4231,5119,8191,49141],42)=true := by
  have eq : oracle (94208,[23,23,4231,5119,8191,49141],42)=.inr (.inr ((131071,1,17),(131072,[23,23,4231,5119,8191,49141],42),(131072,[23,23,4231,5119,8191,49141,131071],59))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node4263 evaluation same) (node4434 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node4261 : acc 29 (49142,[23,23,4231,5119,8191,49141],42)=true := by
  have eq : oracle (49142,[23,23,4231,5119,8191,49141],42)=.inr (.inr ((94207,23,12),(94208,[23,23,4231,5119,8191,49141],42),(94208,[23,4231,5119,8191,49141,94207],54))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node4262 evaluation same) (node5239 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node4077 : acc 30 (24572,[23,23,4231,5119,8191,24571],41)=true := by
  have eq : oracle (24572,[23,23,4231,5119,8191,24571],41)=.inr (.inr ((49141,24571,1),(49142,[23,23,4231,5119,8191,24571],41),(49142,[23,23,4231,5119,8191,49141],42))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node4078 evaluation same) (node4261 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node4073 : acc 31 (16928,[23,23,4231,5119,6143,8191],39)=true := by
  have eq : oracle (16928,[23,23,4231,5119,6143,8191],39)=.inr (.inr ((24571,6143,2),(24572,[23,23,4231,5119,6143,8191],39),(24572,[23,23,4231,5119,8191,24571],41))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node4074 evaluation same) (node4077 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node4072 : acc 32 (16382,[23,23,4231,5119,6143,8191],39)=true := by
  have eq : oracle (16382,[23,23,4231,5119,6143,8191],39)=.inr (.inr ((16927,529,5),(16928,[23,23,4231,5119,6143,8191],39),(16928,[4231,5119,6143,8191,16927],44))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node4073 evaluation same) (node5260 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node5380 : acc 27 (524288,[23,23,4231,5119,6143,16381,131071,524287],76)=true := by
  have eq : oracle (524288,[23,23,4231,5119,6143,16381,131071,524287],76)=.inr (.inr ((1048573,524287,1),(1048574,[23,23,4231,5119,6143,16381,131071,524287],76),(1048574,[23,23,4231,5119,6143,16381,131071,1048573],77))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node5381 evaluation same) (node5458 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node5374 : acc 28 (470948,[23,23,4231,5119,6143,16381,131071],57)=true := by
  have eq : oracle (470948,[23,23,4231,5119,6143,16381,131071],57)=.inr (.inr ((524287,1,19),(524288,[23,23,4231,5119,6143,16381,131071],57),(524288,[23,23,4231,5119,6143,16381,131071,524287],76))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node5375 evaluation same) (node5380 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node5373 : acc 29 (282578,[23,23,4231,5119,6143,16381,131071],57)=true := by
  have eq : oracle (282578,[23,23,4231,5119,6143,16381,131071],57)=.inr (.inr ((470947,117737,2),(470948,[23,23,4231,5119,6143,16381,131071],57),(470948,[23,4231,6143,16381,131071,470947],59))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node5374 evaluation same) (node5613 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node5372 : acc 30 (131072,[23,23,4231,5119,6143,16381,131071],57)=true := by
  have eq : oracle (131072,[23,23,4231,5119,6143,16381,131071],57)=.inr (.inr ((282577,141289,1),(282578,[23,23,4231,5119,6143,16381,131071],57),(282578,[23,4231,5119,16381,131071,282577],58))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node5373 evaluation same) (node5622 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node5326 : acc 31 (94208,[23,23,4231,5119,6143,16381],40)=true := by
  have eq : oracle (94208,[23,23,4231,5119,6143,16381],40)=.inr (.inr ((131071,1,17),(131072,[23,23,4231,5119,6143,16381],40),(131072,[23,23,4231,5119,6143,16381,131071],57))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node5327 evaluation same) (node5372 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node5325 : acc 32 (16382,[23,23,4231,5119,6143,16381],40)=true := by
  have eq : oracle (16382,[23,23,4231,5119,6143,16381],40)=.inr (.inr ((94207,23,12),(94208,[23,23,4231,5119,6143,16381],40),(94208,[23,4231,5119,6143,16381,94207],52))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node5326 evaluation same) (node5637 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node4071 : acc 33 (8192,[23,23,4231,5119,6143,8191],39)=true := by
  have eq : oracle (8192,[23,23,4231,5119,6143,8191],39)=.inr (.inr ((16381,8191,1),(16382,[23,23,4231,5119,6143,8191],39),(16382,[23,23,4231,5119,6143,16381],40))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node4072 evaluation same) (node5325 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node3807 : acc 34 (6144,[23,23,4231,5119,6143],26)=true := by
  have eq : oracle (6144,[23,23,4231,5119,6143],26)=.inr (.inr ((8191,1,13),(8192,[23,23,4231,5119,6143],26),(8192,[23,23,4231,5119,6143,8191],39))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node3808 evaluation same) (node4071 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node3187 : acc 35 (5120,[23,23,3,4231,5119],15)=true := by
  have eq : oracle (5120,[23,23,3,4231,5119],15)=.inr (.inr ((6143,3,11),(6144,[23,23,3,4231,5119],15),(6144,[23,23,4231,5119,6143],26))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node3188 evaluation same) (node3807 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node79 : acc 36 (4232,[5,23,23,3,4231],5)=true := by
  have eq : oracle (4232,[5,23,23,3,4231],5)=.inr (.inr ((5119,5,10),(5120,[5,23,23,3,4231],5),(5120,[23,23,3,4231,5119],15))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node80 evaluation same) (node3187 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node5 : acc 37 (2208,[5,23,23,23,23,3],2)=true := by
  have eq : oracle (2208,[5,23,23,23,23,3],2)=.inr (.inr ((4231,529,3),(4232,[5,23,23,23,23,3],2),(4232,[5,23,23,3,4231],5))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node6 evaluation same) (node79 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node5776 : acc 32 (131072,[23,23,23,2207,5119,8191,131071],47)=true := by
  have eq : oracle (131072,[23,23,23,2207,5119,8191,131071],47)=.inr (.inr ((194671,12167,4),(194672,[23,23,23,2207,5119,8191,131071],47),(194672,[2207,5119,8191,131071,194671],51))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node5777 evaluation same) (node5922 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node5762 : acc 33 (94208,[23,23,23,2207,5119,8191],30)=true := by
  have eq : oracle (94208,[23,23,23,2207,5119,8191],30)=.inr (.inr ((131071,1,17),(131072,[23,23,23,2207,5119,8191],30),(131072,[23,23,23,2207,5119,8191,131071],47))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node5763 evaluation same) (node5776 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node5761 : acc 34 (8192,[23,23,23,2207,5119,8191],30)=true := by
  have eq : oracle (8192,[23,23,23,2207,5119,8191],30)=.inr (.inr ((94207,23,12),(94208,[23,23,23,2207,5119,8191],30),(94208,[23,23,2207,5119,8191,94207],42))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node5762 evaluation same) (node5967 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node5743 : acc 35 (5120,[23,23,23,2207,5119],17)=true := by
  have eq : oracle (5120,[23,23,23,2207,5119],17)=.inr (.inr ((8191,1,13),(8192,[23,23,23,2207,5119],17),(8192,[23,23,23,2207,5119,8191],30))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node5744 evaluation same) (node5761 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node5651 : acc 36 (4232,[5,23,23,23,2207],7)=true := by
  have eq : oracle (4232,[5,23,23,23,2207],7)=.inr (.inr ((5119,5,10),(5120,[5,23,23,23,2207],7),(5120,[23,23,23,2207,5119],17))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node5652 evaluation same) (node5743 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node5650 : acc 37 (2208,[5,23,23,23,2207],7)=true := by
  have eq : oracle (2208,[5,23,23,23,2207],7)=.inr (.inr ((4231,529,3),(4232,[5,23,23,23,2207],7),(4232,[5,23,2207,4231],10))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node5651 evaluation same) (node6106 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node4 : acc 38 (1472,[5,23,23,23,23,3],2)=true := by
  have eq : oracle (1472,[5,23,23,23,23,3],2)=.inr (.inr ((2207,69,5),(2208,[5,23,23,23,23,3],2),(2208,[5,23,23,23,2207],7))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node5 evaluation same) (node5650 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node6299 : acc 35 (20480,[5,23,3,1471,16927],13)=true := by
  have eq : oracle (20480,[5,23,3,1471,16927],13)=.inr (.inr ((22079,345,6),(22080,[5,23,3,1471,16927],13),(22080,[1471,16927,22079],19))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node6300 evaluation same) (node6455 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node6298 : acc 36 (16928,[5,23,3,1471,16927],13)=true := by
  have eq : oracle (16928,[5,23,3,1471,16927],13)=.inr (.inr ((20479,5,12),(20480,[5,23,3,1471,16927],13),(20480,[23,3,1471,16927,20479],25))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node6299 evaluation same) (node6460 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node6214 : acc 37 (15360,[5,23,23,23,3,1471],8)=true := by
  have eq : oracle (15360,[5,23,23,23,3,1471],8)=.inr (.inr ((16927,529,5),(16928,[5,23,23,23,3,1471],8),(16928,[5,23,3,1471,16927],13))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node6215 evaluation same) (node6298 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node6213 : acc 38 (1472,[5,23,23,23,3,1471],8)=true := by
  have eq : oracle (1472,[5,23,23,23,3,1471],8)=.inr (.inr ((15359,15,10),(15360,[5,23,23,23,3,1471],8),(15360,[23,23,23,1471,15359],18))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node6214 evaluation same) (node6469 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node3 : acc 39 (1280,[5,23,23,23,23,3],2)=true := by
  have eq : oracle (1280,[5,23,23,23,23,3],2)=.inr (.inr ((1471,23,6),(1472,[5,23,23,23,23,3],2),(1472,[5,23,23,23,3,1471],8))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node4 evaluation same) (node6213 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node6475 : acc 38 (141312,[23,23,23,23,3,1279],10)=true := by
  have eq : oracle (141312,[23,23,23,23,3,1279],10)=.inr (.inr ((194671,12167,4),(194672,[23,23,23,23,3,1279],10),(194672,[23,3,1279,194671],14))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node6476 evaluation same) (node6533 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node6474 : acc 39 (1280,[23,23,23,23,3,1279],10)=true := by
  have eq : oracle (1280,[23,23,23,23,3,1279],10)=.inr (.inr ((141311,69,11),(141312,[23,23,23,23,3,1279],10),(141312,[23,23,23,1279,141311],21))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node6475 evaluation same) (node6646 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node2 : acc 40 (4,[5,23,23,23,23,3],2)=true := by
  have eq : oracle (4,[5,23,23,23,23,3],2)=.inr (.inr ((1279,5,8),(1280,[5,23,23,23,23,3],2),(1280,[23,23,23,23,3,1279],10))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node3 evaluation same) (node6474 evaluation same) eq
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private theorem node0 : acc 41 (3,[5,23,23,23,23],0)=true := by
  have eq : oracle (3,[5,23,23,23,23],0)=.inr (.inr ((3,1,2),(4,[5,23,23,23,23],0),(4,[5,23,23,23,23,3],2))) := by
    apply recoverFork
    rewrite [same]
    decide +kernel
  exact accept_join evaluation (node1 evaluation same) (node2 evaluation same) eq
omit evaluation in
private theorem checked (run : ℕ → (ℕ × List ℕ × ℕ) → Bool)
    (next : (∀ k s, run (k+1) s = match oracle s with
      | .inl _ => true | .inr (.inl v) => run k v
      | .inr (.inr (_,v,w)) => run k v && run k w)) : run 41 (3,[5,23,23,23,23],0) = true := by
  apply transfer_run oracle run next
  exact node0 (oracle := oracle) (acc := _) rfl same
end SectionAcceptedTree
set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
theorem interval {R : Finset ℕ} (hp : ∀q∈R,q.Prime ∧ q≠2)
    (he : ∀q∈R,q∉({5,7,11,13,19,23,31,37,43,61,1627,139921}:Finset ℕ))
    (hc : (∏q∈R,ordCompl[2](q+1))∣[5,23,23,23,23].prod*(∏q∈R,q))
    (lo : (1399205/2^20:ℚ)*(1-1/2^47) ≤ ∏q∈R,(1+1/(q:ℚ)))
    (hi : (∏q∈R,(1+1/(q:ℚ))) < (1399205/2^20:ℚ)) : False := by
  let pages : Array (Array (List ℕ)) := #[
    #[[68740714742,670998535,2147205192,1929265415,2147209223,17177739273,10737210375,123479236615,2370410820615,17590038552583],[8460833,1341916167,4294148168,2314854407,549687132173,15432196359,85898052615,1099500093706],[34368823838,137412740108],[],[5367980295,17176674311],[805027848,32204653834,51527680010,25763987463],[],[38307540],[],[],[],[133675,15432966663,24692860935,49385718407,98772002823,1099500093447],[],[171767092231],[],[],[34355273735,51527925767],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[42943660039,274842255367,581567321210887],[17469625949,790175252489],[],[4630120462,42943832071],[],[],[],[],[],[],[32204652551],[],[],[44366509127],[],[],[68706354183,274842521863],[],[],[],[],[],[13309739017],[],[84214106],[255050289159],[],[],[],[],[]],
    #[[549687136327],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[1099301913674],[6440350727],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[24695869450],[],[],[549683990535],[],[],[],[],[],[],[],[],[85882421255],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[9257822727],[]],
    #[[12881223687,3297989623817],[171775377415,274841866247],[],[],[37035780615,549684364296,13191145857031],[],[536940631],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[1055247],[],[],[],[12880442375,824447074311],[],[],[],[18517852174],[],[180838407],[],[246927451399],[],[],[],[709705072653,283935432711],[],[],[]],
    #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[33260226567],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[26378995732489],[],[],[],[],[],[],[],[],[],[],[],[12750686227],[],[],[],[],[],[2334983],[],[],[],[],[],[],[],[],[]],
    #[[180840583,686976401484,687055044616,1374117954567],[],[],[],[],[],[],[12750684180,578625543],[4366337312],[],[],[],[17596481274149],[],[],[17179869211],[1125889085554695],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[723353672],[],[],[],[1173317443591],[60289031],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[25168018]],
    #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[24903690],[],[],[],[],[],[592571269138],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[25760747527],[],[],[],[],[],[],[],[],[43312135],[],[],[],[],[],[]],
    #[[],[25760874503],[],[],[],[353287],[355335],[],[],[],[],[],[],[],[],[],[],[],[],[98441],[60284935],[],[],[58753042],[],[],[],[],[],[],[],[],[],[],[7782408],[],[],[],[],[],[352391],[],[],[],[],[],[],[],[45189129],[],[],[],[],[],[],[],[],[],[],[32201056519],[],[74719239],[],[]],
    #[[578480647,9256755207],[],[],[],[],[],[],[],[],[],[],[35496050695],[],[],[],[],[],[],[],[],[53238933511],[],[],[],[6498311],[],[],[],[],[354311],[],[],[],[],[],[],[],[],[],[],[],[],[],[1624072],[],[],[173278220],[797089799,12754913287],[],[],[],[],[352263,51980423],[],[],[1409033],[],[],[],[],[],[],[],[]],
    #[[85872050184],[83853319,5367644167],[],[],[49840139],[251555847],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[2129933],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[62898248],[],[],[],[],[4629473415],[31453191],[],[],[],[],[],[],[811015],[31451143],[74071539723],[]],
    #[[],[],[],[],[723353735],[],[],[],[],[],[],[],[],[],[1446707208],[2338823],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[13747109895],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[429638151],[],[],[],[],[],[],[328792]],
    #[[],[10733993991],[],[],[11457344775],[],[],[],[],[],[],[],[],[],[],[],[557064],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[655499],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[255047245843],[]],
    #[[51521774599],[],[],[],[],[],[415236112],[],[],[],[],[],[],[],[723355783],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[262165],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[103981063],[],[],[],[815367],[],[],[74752007,17747046407],[],[],[],[],[],[],[],[]],
    #[[],[42933404679,2748233290759],[723378183],[],[98783461385],[],[120570887],[],[],[],[],[370308157447],[],[],[],[],[],[],[],[],[],[],[],[],[],[8720],[],[],[],[],[],[],[],[70359213735944],[],[],[6447776792],[98440],[],[],[],[],[],[],[],[],[1590604],[],[],[],[],[],[90423431],[],[],[],[],[],[],[],[5496778530823],[],[299013129],[17783848981]],
    #[[],[],[],[],[],[],[],[6654854410],[],[],[],[],[],[],[],[],[],[],[],[],[],[283850117127],[],[],[],[],[27247072251918],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[482257031],[],[],[],[],[],[],[573571151],[],[],[],[]],
    #[[],[],[],[],[],[],[723353927],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[259964935],[],[],[1195581447],[146655387719],[106477864967],[],[],[],[6530545148167],[],[],[],[12993031],[],[],[],[],[],[],[],[],[],[1409096,36143113],[6653346316,18332061703],[],[],[],[],[8871956487],[],[],[],[26608271369],[],[],[4583830535,9085977317383],[],[],[]],
    #[[],[],[],[],[],[],[2818057],[],[102063473671],[],[],[],[1623111],[],[],[],[],[],[173309963],[],[],[],[],[],[],[],[],[],[1130570],[],[],[],[],[],[],[],[],[],[],[1351751],[],[],[],[],[],[],[],[199294983],[],[],[],[704519],[9127067735,5414919,481951882,3858712583,123478605833,61740106247,2370289813511],[98767536146],[],[],[],[],[],[],[],[71319568,5414919],[251396108],[35684367,71135663127,138625034,17175674896,103956487,1099508482064]],
    #[[50317319,503227015,805169287,3220695047],[],[],[],[64413966855],[53238919175],[],[],[],[],[],[13310410759],[],[],[],[],[1610145799,25765406727,103062233607],[],[],[],[],[],[],[],[790265594001],[],[],[],[212879090695],[],[],[408021894167],[],[],[2314452999],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[1719328839,6653698055],[],[],[]],
    #[[582151],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[9126838812],[],[70359613177866],[],[],[],[13308919883],[],[],[],[],[],[],[],[12345933839],[62902279],[],[],[],[],[],[],[],[1109255175],[],[129974279],[],[],[],[],[3244552],[],[],[],[],[],[],[180743,37035704337],[],[1663025224],[298844171],[62898183],[],[],[],[26613186567],[1446707207],[],[240976908,62902279,964673544]],
    #[[2291762183],[2271755005959],[],[],[1185142538257,206123245575],[],[],[],[],[],[],[],[],[],[],[3248200],[],[],[],[22187540746],[],[],[],[],[],[],[],[22187556871],[581639],[],[],[],[],[],[831782924],[],[],[],[75041294],[],[],[],[],[],[],[],[],[],[],[],[31129672],[],[],[],[],[],[],[],[],[],[],[],[],[]],
    #[[45203463],[],[],[],[16245255],[],[],[],[],[],[],[],[],[],[18686471],[],[],[],[],[],[177500471815],[],[],[],[],[],[],[4782039047],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[86650887],[],[],[],[],[],[],[1049932],[],[],[],[],[],[268439572],[],[4294967448]],
    #[[16100352007,412246598279],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[207913991],[],[],[],[],[],[9167663111,22183526408],[30123015,138576967],[],[],[],[],[],[],[],[],[],[139279],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[16637730951],[],[],[],[],[1313291],[]],
    #[[],[5866156556807],[],[],[],[],[],[],[],[],[],[],[],[657930],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
    #[[],[412174155785],[],[],[],[],[],[],[37349383],[],[],[],[554622983],[16392],[],[],[103043416071],[],[],[],[],[],[],[],[],[],[],[2291400716],[],[],[],[],[],[],[],[],[37371911],[],[],[],[],[],[],[],[],[],[],[],[],[211058522419207],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
    #[[],[123441098759],[],[],[],[],[],[],[],[],[],[],[],[],[1594083335],[1622023],[],[],[3326690567,177427058695],[241140039],[],[],[],[118791],[13306586119],[],[],[],[],[],[],[],[],[],[],[25985033],[],[],[],[],[],[],[],[],[],[],[4473927],[],[],[],[],[18168646467595],[973605012],[],[],[],[],[],[],[],[70975619083],[],[],[24692900936]],
    #[[167723017,670949447,10735292425],[],[],[],[],[],[],[],[],[],[],[723259655],[],[],[],[],[1341743367],[],[361636363],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[90120],[],[],[],[],[],[],[],[],[],[],[],[],[40967,1642763],[],[40967]],
    #[[5366997255],[],[],[],[],[],[180847943],[],[],[],[],[],[],[98439],[],[],[],[],[487751],[],[],[],[],[],[],[],[],[],[100359,2705415],[],[],[],[],[567735009287],[],[],[],[],[],[],[519979527],[],[],[],[],[],[],[],[],[],[],[],[11093124103],[],[],[6655246346],[],[],[],[],[],[],[],[]],
    #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[346677255],[],[],[],[],[],[],[],[],[],[],[],[]],
    #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[57607],[],[1446707527],[9165963272],[4434886728],[],[],[],[],[],[259843079],[],[],[],[],[46288527495],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[199233804],[],[],[],[346521607,1594073095],[],[],[35782666],[10830087,99663880],[],[],[],[],[],[],[],[]],
    #[[],[],[],[],[],[],[],[],[],[],[],[493764296711],[],[],[],[2315251719],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[1039376903],[],[],[],[],[],[],[],[],[],[],[],[],[],[71615495],[],[],[],[],[],[],[277299209],[],[554451210,567873110286],[],[],[],[],[],[],[],[],[],[9035783]],
    #[[],[],[],[],[],[],[],[],[],[],[625675],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[5636105],[466951],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[6375581831],[11093795463],[],[],[],[],[173274119,797082631],[],[49831943],[],[],[271570,63761981447],[11272458]],
    #[[],[],[],[],[],[],[],[],[],[],[22553227],[],[],[],[],[693067783,1108992007,70984261639],[1108983815,17745829895],[],[],[],[],[],[],[],[24695865352],[],[],[],[17740595275,88713003274,17742684167,70971155527,1020211232778],[18088973,90415623],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[2291662861],[],[],[],[],[839687],[],[],[],[],[],[],[278791],[],[361472007],[1114185],[8872002575,567866818577,70984139852,293365212167,9086003306503],[],[],[6440879116,4543252267018]],
    #[[],[597700871],[],[33554963],[],[354336112664],[43320329],[],[509919466759],[],[],[],[],[],[],[],[],[244813135898],[],[],[],[],[],[],[],[],[],[],[],[1415367],[],[],[],[124935],[],[],[],[],[],[26619461895],[1140850707],[249126919],[],[],[3949580],[],[],[35500527626,25764003849],[],[],[],[],[478150673,1133871366170,2314862601,35494084615],[127047],[],[],[1413127],[],[],[274873712656],[],[60325902],[1868940,281927],[2147483672,1511828488223,824365285398,12345737290]],
    #[[167740679,6173163530,2684203015,49391222793,49391501319,1420006916107,23704334606343],[335462663,3086401544,21473722375,98782916615],[2314757127],[],[],[4629422087],[],[],[],[],[],[17747935239],[],[],[],[],[24895495,24692687879,1580528078855],[],[],[],[],[],[],[],[],[],[],[],[],[],[5546886151,30863998983],[1585446931],[51962503,11574378503,53244196103],[],[35493707783],[],[],[],[],[723320842],[],[],[],[],[],[],[3857522695,61727490055],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
    #[[98771043335],[],[],[1122],[241123335],[],[4628889671],[74449421],[],[],[],[212905390087],[],[],[],[],[],[],[],[],[],[1173317615623],[],[],[],[],[],[],[],[],[1164359],[],[],[],[],[1100585631774],[3112970],[],[],[],[],[],[],[],[],[],[],[1073741844],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[20963399]],
    #[[148150587463],[197541998663,32971505406983,844229296656391],[],[],[],[],[],[],[],[],[],[],[],[],[2933072512007],[],[],[],[],[],[],[],[60277064,482342151,1929375751],[],[],[],[],[],[],[1946631],[1049103],[],[],[],[],[],[],[],[],[22605831],[],[],[13308919818],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
    #[[],[],[],[],[18079879],[],[],[],[],[],[18440],[],[],[],[],[3244039],[],[],[],[],[],[172551],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[37358087],[],[],[],[],[],[],[],[1663029255],[],[],[],[1648694435847],[17746968584],[],[172039,86615047],[987574042645,1580531189777,592572451335],[],[],[692322383],[],[],[],[],[71598603],[172295],[],[1663041549]],
    #[[6322076418055],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[1660944400],[4629463368],[],[],[],[],[],[],[],[],[],[],[407815],[],[],[1164039],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
    #[[],[],[],[],[],[],[],[],[248979527],[],[],[],[],[],[],[],[9386539548679],[73737],[],[],[],[],[],[],[],[],[],[],[482279943],[],[],[],[],[],[],[],[31134983],[3858628619],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[100704275],[],[],[1343496],[],[],[],[36352145810055],[],[32489479],[],[802824]],
    #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[74743816],[26617888775],[],[],[],[],[],[],[],[],[],[],[2217836553],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[18166453371922],[],[15558663],[],[],[]],
    #[[],[],[],[],[],[],[],[],[],[],[],[],[31132295],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[532618],[],[],[],[],[],[],[8672334],[1648730653718],[4783809034],[42992269],[],[],[283968416263],[],[1945671],[],[],[],[],[],[],[],[],[16412]],
    #[[31441031],[],[723349767],[],[],[],[],[],[60277255],[],[246880825351],[964380807],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[286727],[],[],[24687673361],[],[],[],[415776775],[],[],[6654861575],[],[],[7713390608],[25997319]],
    #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[167943],[38254150291],[],[],[],[],[],[],[],[],[],[],[],[],[9339143],[],[],[],[],[],[],[],[],[],[26371099197468],[675847]],
    #[[],[10747917],[],[],[4583827463],[],[],[],[],[],[],[],[],[],[],[],[],[],[286433287],[],[],[],[],[],[],[],[],[],[],[1719335431],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[99616777],[],[],[554623239],[],[],[],[],[],[],[],[]],
    #[[],[],[],[],[],[],[17747935309],[2236432],[],[],[],[],[],[],[],[],[],[],[],[],[1145045006],[12993543,21659655],[],[41926664],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[53226307658],[],[],[],[],[],[],[],[],[53712649],[],[830472207,1385656583],[],[],[],[],[],[],[],[9259974670]],
    #[[2893948935],[],[],[],[],[],[],[],[],[],[],[],[2291355655],[],[141983482510],[19125866503],[148171006471],[],[],[],[],[],[],[],[69833],[],[],[],[249071751],[],[],[262667],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
    #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]],
    #[[],[],[],[],[],[],[],[],[],[],[],[],[],[1157620871],[],[],[831701511],[],[],[],[],[],[],[],[],[],[],[],[13304856715],[5545787403],[],[],[],[],[],[],[45211911],[],[],[],[],[],[],[],[],[],[],[],[4626317327,289269767,1157095431],[],[],[],[],[],[],[],[],[],[],[],[25987079],[],[],[398589963,3187788295]],
    #[[],[],[],[],[],[],[51904651],[],[],[],[],[],[],[],[],[],[],[],[1109368841],[],[45205639,4630495751],[],[],[],[],[],[],[],[],[361464136],[],[],[408110371082],[],[],[],[],[],[],[6321370177543],[],[],[],[],[],[],[],[996278792],[],[],[],[],[58631,51970059,24913927,398540807,3086417929,2391042055,790271623179],[],[],[],[],[],[],[11300871],[1574925],[3166478],[3250439],[663708,59768847,21407728660,5368448012,171795547150,1610276871,10737386505,206112145416]],
    #[[4629659786,8874053639,88750301191,17589988225031],[3219914764,6441377799],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[283968696327],[],[],[],[],[192938513],[],[],[],[45203463],[],[],[],[],[],[12752257037],[6529760411655],[3220285447],[],[],[],[],[],[],[],[],[],[],[],[],[2893021191],[10478599],[],[],[76503466503],[],[],[],[],[12616537111],[],[35496001802],[],[],[],[],[],[]],
    #[[],[],[],[],[],[53220040711],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[5242893],[],[],[],[81927],[],[],[],[],[2023431],[18071560],[],[],[],[966727],[],[],[],[],[],[],[],[],[32489479],[],[],[],[],[],[],[93381127],[7856135],[],[],[]],
    #[[],[],[],[],[],[],[],[],[],[],[],[],[],[31433353],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[25169934],[],[],[],[30867982351],[],[],[],[],[],[],[]],
    #[[88718843911],[],[2024455],[],[],[],[],[],[],[],[],[],[4435427335],[],[],[],[],[17749188679],[],[],[],[],[],[],[277196807],[],[277176583,17742901511],[6652493835],[],[],[],[],[16323214599239],[],[],[88713027591],[],[],[4434428176,1109377032,146656601415],[],[],[25505325063],[],[],[],[],[],[],[],[],[],[],[1664024583],[],[],[],[],[],[],[],[],[12339675281],[],[]],
    #[[4436747271,70996419591],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[12992519],[],[],[],[],[],[],[],[],[],[],[7713325137,395133943817],[120501319,192800007],[],[],[],[],[],[],[],[],[],[],[],[],[],[51001272327],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[25736249427,108988289847305]],
    #[[],[],[120455691],[],[],[],[],[73341075532],[],[572850249],[],[],[207964167],[],[],[],[],[35494102023],[],[],[859660551],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[4435177799,18168749228045],[],[],[],[],[],[167764103],[],[],[],[],[],[],[],[],[],[],[22589447],[],[],[],[41918473],[],[],[],[],[15712264],[22591623],[]],
    #[[],[],[],[],[],[],[],[45154314],[],[],[],[],[],[],[],[4059143],[],[],[],[],[],[],[],[],[],[],[],[],[5543493642],[],[],[],[2271483454471],[],[],[],[51972103],[],[],[],[],[],[283832745997],[],[],[],[],[],[],[5546885128],[],[],[],[],[],[],[],[],[],[],[692847628],[],[],[]],
    #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[4505608,693207049],[],[],[],[],[11091314701],[],[],[],[],[],[],[],[],[],[567925538834],[],[4059399,2218328074],[],[],[],[15940642823],[],[],[138650887,17750097930,8875122759],[],[],[],[],[],[],[],[51527812108,412224258314],[],[],[],[],[],[],[],[1386463239,35500310535],[],[],[],[],[],[],[69194],[65546,36044811,103972873,18522030152]],
    #[[482238727],[],[125776199],[],[],[],[],[],[],[],[],[],[],[],[],[567905619982],[771754516,4740529299463],[],[],[51004383239],[],[],[],[],[],[],[],[],[],[],[],[61739237386],[],[],[],[],[],[],[],[],[5646471],[90378507],[],[],[],[],[],[],[],[],[],[17750151175],[573104135],[],[],[],[],[],[],[],[],[],[7849032],[1632322425863]],
    #[[],[],[],[],[1005584399],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[1007623],[],[35342],[],[],[],[],[],[],[],[],[],[71614471],[],[],[],[],[26849351,277188936],[],[],[],[],[3326230535],[],[],[],[],[],[],[],[],[],[],[],[],[],[976903,31881609224]],
    #[[],[],[],[4023369735],[48168970,24694489103,1580514410515,1927864327],[],[],[],[],[],[],[],[],[429826055],[241156105],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[2370001453575],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[41885706],[],[3923975]],
    #[[72327175],[],[],[],[],[],[],[],[],[],[],[],[],[1386719239],[],[],[],[],[],[],[586701351443],[],[],[],[],[],[],[],[],[],[],[],[2822215,4515079,102021971976],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[2244872,1109197898],[4436526156,22186229771,2218631239,8874602503],[],[],[138596679,1386143751,2217849863,18772045833223],[1195515912],[],[],[4433380369,693239819,1109278731,17749770253],[],[],[],[],[],[],[],[685047283737,140720309535004,25764016135]],
    #[[],[],[],[816220815368],[],[],[],[],[],[],[],[2614279],[],[],[3762183],[25502187527],[],[],[],[],[],[],[],[43286537,60284935],[],[],[],[],[],[],[],[2004942929,201318407],[],[],[3915848],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[1156948487],[],[504391],[],[],[],[],[70962446348],[],[],[],[],[],[],[]],
    #[[],[],[],[],[],[],[],[15430844496],[],[],[],[],[214913287,1108984071],[],[],[51271177238],[],[],[],[30081035,120583431],[],[],[214910983],[],[2615303],[],[],[],[],[],[],[41811979],[],[],[],[],[],[],[6654861319],[],[],[],[],[],[22187507852],[],[493762965511],[4397980450835],[26619510791],[],[],[],[722946055],[],[8912907],[],[4436512775],[69300231,1108983879,4435984391],[],[549688706069,554680328,824448614408],[],[],[68451041302],[3082,3281355276316]],
    #[[],[574619664],[],[],[143269895],[],[1008135,2329287],[],[],[],[],[],[30138375],[],[],[],[12754771975],[1997538386],[],[],[],[],[],[],[1128199,3857186831,1929322506,25505490951],[],[],[],[402628617,2772172807,1632321671182,3406067491847],[],[],[],[],[],[],[],[],[],[],[],[],[90398727],[],[],[],[41681420,20963335,83877895],[],[1598095378,144687112],[],[],[],[],[1008647],[],[248327,343329996822],[],[],[74713095],[],[250631],[86642951,398581767],[],[],[273808621657,1157365771,4437312524,12882797575]],
    #[[],[],[],[],[],[],[8913419,29884428,30130248,60284999],[71630855],[],[],[],[],[],[],[500743,201293897,251453575],[1960583],[],[12340690961,30844911630],[],[],[499719],[],[],[771079],[],[],[],[42882564180],[],[6039928853,561159,790005547030,36171783,481960455,6376366087,70988169223],[69273544294434],[2298482707],[7970071047],[1308624147],[],[],[60825743],[],[],[],[245831],[239175],[],[476424],[],[],[],[8388608086,17147363603,140668768878622,1109135628,83817479,8871460872,42949083146,5497481658638],[],[],[],[116743,188935,141943111693],[756048461853,960504336,1541439632,24679284754,12996615,18079751,21662343,1928855565,240976007,1594746887,2314870791,3188181127,25505300487,26621100039,790273851403,1580353454090,510105978887,2040423932423,50577148239879],[622601],[],[],[19406991,120327,1960519,41878026],[],[44308632603],[82184,21210661142,3141703,5364776976,62861895,1108926471],[402130958],[83887187,17467536,41418765,20940810],[17179934748,164106,237575,391175,545729347610,25116747,41893896,48185352,31430919,8871231756,24691474442,51528065031],[5217,81872879899,515681305629,4346506904670,8912907,1556488,983815946267,2667643154,9252667409,20938824,3082813519,72335368,60290055,35496656912,12881760270,4435477836,4542129242131,145409343225880,4629726217,1099507433488,6653341703,2198750625807,8875130887,51531153417,22178512903,51528056904,274875777033,1419425284363,87959696048399,790177509383,2199006437383,140719503164424,145410412634119]]]
  let cells (i : ℕ) : List ℕ := (pages.getD (i/64) #[]).getD (i%64) []
  let oracle := (
    let start (N t : ℕ) := max 1 ((N/t).log2+1)
    let row (N t : ℕ) : List (ℕ × ℕ × ℕ) :=
      if 64*N+1<2*t then [] else
      let i := t/2%4096
      let found := (cells i).find? fun z => 2*(4096*(z >>> (6+z%64))+i)+1 == t
      let mask := match found with
        | none => 127
        | some z => if start N t+6≤z%64 then (z >>> (6+(start N t-1))) %128 else 127
      if mask=0 then [] else
      (List.range 7).filterMap fun j =>
        let b := start N t+j
        let q := 2^b*t-1
        if mask.testBit j && decide (N≤q ∧ q≤64*N) then some (q,t,b) else none
    let coefficient : ℕ := 2^67
    let lin (B : ℕ) := coefficient * 2^B
    let low (D : ℕ) := (2^47-1)*D
    let high (D : ℕ) := 2^47*D
    let Hit := ℕ × ℕ × ℕ
    let St := ℕ × List ℕ × ℕ
    let Step := Sum Bool (Sum St (Hit × St × St))
    let bounded (N : ℕ) (L : List ℕ) : List ℕ := L.foldr (fun p xs =>
      xs ++ xs.filterMap (fun t => if 2*p*t ≤ 64*N+1 then some (p*t) else none)) [1]
    let hits (N : ℕ) (L : List ℕ) : List Hit := (bounded N L).flatMap (row N)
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
    step)
  apply Core846Interval.via_step cells valid_cells oracle rfl _ hp he hc lo hi
  intro run next
  apply checked (oracle := oracle) (same := rfl) run
  intro k s
  rw [next]
  cases e : oracle s with
  | inl b => rfl
  | inr v =>
    cases v with
    | inl u => rfl
    | inr p => obtain ⟨r,u,v⟩ := p; rfl

end Core846Checked


namespace Core846Complete

theorem test {a:ℕ} {S:Finset ℕ} (hp : ∀p∈S,p.Prime ∧ ¬p∣2^a*846519025)
    (E : (∏q∈(2^a*846519025:ℕ).primeFactors,(1+q^(2^a*846519025:ℕ).factorization q))*
      (∏p∈S,(1+p))=(2*(2^a*846519025))*(∏p∈S,p)) : False :=
  test_of_interval @Core846Checked.interval hp E

/-- The exact odd powerful core 5²·11²·23⁴ cannot occur in a unitary perfect integer. -/
theorem unitary_perfect {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏p∈n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1),p^n.factorization p)≠846519025 :=
  fun hc => unitary_of_test @test hn hc

end Core846Complete


namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R17

/-- Fixed-core finiteness outside the odd powerful cores supported on exactly 5, 11 and 23. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    (¬ ∃ k h j : ℕ, 2 ≤ k ∧ 2 ≤ h ∧ 2 ≤ j ∧ c = 5^k * 11^h * 23^j) →
      {a : ℕ | let b := 2^a*c
               let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
               5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
                   (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧ u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p}.Finite

/-- Fixed-core finiteness on the same three-prime support with the excluded core removed. -/
def H2 : Prop :=
  ∀ k h j : ℕ, 2 ≤ k → 2 ≤ h → 2 ≤ j → 5^k * 11^h * 23^j ≠ 846519025 →
    let c := 5^k * 11^h * 23^j
    {a : ℕ | let b := 2^a*c
             let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
             5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
                 (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧ u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S, p}.Finite

/-- Nine forced simple primes, a finite sieve and an unseeded interval exclude the
entire exact core 5²·11²·23⁴ from the fixed-core finiteness problem. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2.H2 := by
  intro outside inside c hc hp
  by_cases atCore : c = 846519025
  · subst c
    apply (Set.finite_empty : (∅ : Set ℕ).Finite).subset
    rintro a ⟨_,S,_,_,prime,bal⟩
    exact (Core846Complete.test prime bal).elim
  by_cases hf : ∃ k h j : ℕ, 2 ≤ k ∧ 2 ≤ h ∧ 2 ≤ j ∧ c = 5^k * 11^h * 23^j
  · obtain ⟨k,h,j,hk,hh,hj,rfl⟩ := hf
    exact inside k h j hk hh hj atCore
  · exact outside c hc hp hf

end OMA.R_Erdos1052_erdos_1052_R2_H2_R17
