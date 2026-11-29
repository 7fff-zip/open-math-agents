import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8

/-! After the eight forced primes are cancelled, the binary valuation bounds
the number of remaining primes by a−20. The balance then gives a deterministic
descent. Its largest prime outside 2, 3 and 139 must be the largest remaining
support prime, so a successful step replaces that prime p by p+1. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R2

/-- For odd exponents the seed already pays one factor of three. Only finitely
many of the resulting orbits reach the terminal value with odd part 3³·139². -/
def H1 : Prop :=
  let peel (s : ℕ × ℕ) : ℕ × ℕ :=
    let p := (s.1.primeFactors \ {2,3,139}).sup id
    if p = 0 then s else if p < s.2 ∧ p ∉ ({5,19,23,137,151,547,4831,9661} : Finset ℕ)
    then (s.1 / p * (p+1), p) else (0,0)
  {a : ℕ | Odd a ∧ a % 6 ≠ 3 ∧
    let seed := 2^20 * ((2^a+1)/3)
    ((peel^[a-20]) (seed,seed+1)).1 = 2^a * 521667}.Finite

/-- For exponents divisible by four, the odd part of the seed is one more than a fourth power.
The full odd part 3⁴·139² must be present at the end of the orbit. -/
def H2 : Prop :=
  let peel (s : ℕ × ℕ) : ℕ × ℕ :=
    let p := (s.1.primeFactors \ {2,3,139}).sup id
    if p = 0 then s else if p < s.2 ∧ p ∉ ({5,19,23,137,151,547,4831,9661} : Finset ℕ)
    then (s.1 / p * (p+1), p) else (0,0)
  {a : ℕ | 4 ∣ a ∧
    let seed := 2^20 * (2^a+1)
    ((peel^[a-20]) (seed,seed+1)).1 = 2^a * 1565001}.Finite

/-- Multiplying by (p+1)/p processes the largest outstanding support prime.
Every prime of the current integer outside the terminal support must occur in
the remaining set. Its maximum cannot cancel against a shifted prime. -/
lemma reaches_terminal :
  let peel (s : ℕ × ℕ) : ℕ × ℕ :=
    let p := (s.1.primeFactors \ {2,3,139}).sup id
    if p = 0 then s else if p < s.2 ∧ p ∉ ({5,19,23,137,151,547,4831,9661} : Finset ℕ)
    then (s.1 / p * (p+1), p) else (0,0)
  ∀ (P : Finset ℕ) (n v bound : ℕ), 0 < n →
    (∀ p ∈ P, p.Prime ∧ p ∉ ({2,3,139} : Finset ℕ) ∧
      p ∉ ({5,19,23,137,151,547,4831,9661} : Finset ℕ) ∧ p < bound) →
    (∀ q : ℕ, q.Prime → q ∣ v → q ∈ ({2,3,139} : Finset ℕ)) →
    n * (∏ q ∈ P, (q+1)) = v * ∏ q ∈ P, q →
    ∀ fuel : ℕ, P.card ≤ fuel → ((peel^[fuel]) (n,bound)).1 = v := by
  intro peel P
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    intro n v bound hn hp hv E
    rcases P.eq_empty_or_nonempty with rfl | hne
    · have he : n = v := by simpa using E
      subst v
      intro fuel _
      have empty : n.primeFactors \ {2,3,139} = ∅ :=
        Finset.sdiff_eq_empty_iff_subset.mpr fun q h => hv q (Nat.prime_of_mem_primeFactors h)
          (Nat.dvd_of_mem_primeFactors h)
      have fixed : peel (n,bound) = (n,bound) := by simp [peel, empty]
      rw [Function.iterate_fixed fixed]
    let p := P.max' hne
    have hm : p ∈ P := Finset.max'_mem _ _
    obtain ⟨pp, hout, hgood, hb⟩ := hp p hm
    have hpr (q : ℕ) (h : q ∈ P) : q.Prime ∧ q ≠ 2 :=
      ⟨(hp q h).1, fun he => (hp q h).2.1 (by simp [he])⟩
    have hd : p ∣ n := OMA.R_Erdos1052_erdos_1052_R2.max_dvd_denominator hne hpr
      (by simpa only [Nat.add_comm 1] using E)
    let factors := n.primeFactors \ {2,3,139}
    have chosen : factors.sup id = p := by
      apply le_antisymm
      · apply Finset.sup_le
        intro q hq
        obtain ⟨hqn, hqo⟩ := Finset.mem_sdiff.mp hq
        have qp := Nat.prime_of_mem_primeFactors hqn
        have qdvd := (Nat.dvd_of_mem_primeFactors hqn).mul_right (∏ q ∈ P, (q+1))
        rw [E] at qdvd
        have qprod := (qp.dvd_mul.mp qdvd).resolve_left (fun h => hqo (hv q qp h))
        obtain ⟨r,hr,hrd⟩ := (qp.prime.dvd_finsetProd_iff (fun r : ℕ => r)).mp qprod
        have eqr := (Nat.prime_dvd_prime_iff_eq qp (hp r hr).1).mp hrd
        exact eqr ▸ Finset.le_max' P r hr
      · exact Finset.le_sup (f := id) (Finset.mem_sdiff.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨pp, hd, hn.ne'⟩, hout⟩)
    have step : peel (n,bound) = (n / p * (p+1), p) := by
      change (if factors.sup id = 0 then _ else if factors.sup id < bound ∧ _ then _ else _) = _
      rw [chosen, if_neg pp.ne_zero, if_pos ⟨hb,hgood⟩]
    obtain ⟨w, hw⟩ := hd
    have divn : n / p = w := by simp [hw, pp.ne_zero]
    have hwpos : 0 < w := Nat.pos_of_ne_zero (fun h => hn.ne' (by simp [hw,h]))
    have bal : (n / p * (p+1)) * (∏ q ∈ P.erase p, (q+1)) = v * ∏ q ∈ P.erase p, q := by
      rw [← Finset.mul_prod_erase P (fun q => q+1) hm,
        ← Finset.mul_prod_erase P (fun q : ℕ => q) hm, hw] at E
      rw [divn]
      apply Nat.eq_of_mul_eq_mul_left pp.pos
      calc
        _ = p*w*((p+1)*∏ q ∈ P.erase p, (q+1)) := by ac_rfl
        _ = v*(p*∏ q ∈ P.erase p, q) := E
        _ = _ := by ac_rfl
    have next := ih (P.erase p) (Finset.erase_ssubset hm) (n / p * (p+1)) v p
      (by rw [divn]; positivity) (fun q h => by
        obtain ⟨hne', hmem⟩ := Finset.mem_erase.mp h
        exact ⟨(hp q hmem).1, (hp q hmem).2.1, (hp q hmem).2.2.1,
          lt_of_le_of_ne (Finset.le_max' _ _ hmem) hne'⟩) hv bal
    intro fuel hf
    have hc := Finset.card_erase_add_one hm
    cases fuel with
    | zero => omega
    | succ k =>
      rw [Function.iterate_succ_apply, step]
      exact next k (by omega)

lemma terminal_primes {a d q : ℕ} (hq : q.Prime)
    (hd : d ∣ 3^4*139^2) (h : q ∣ 2^a*d) : q ∈ ({2,3,139} : Finset ℕ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hq.dvd_mul.mp h with h | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
  rcases hq.dvd_mul.mp (h.trans hd) with h | h
  · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow h)))
  · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow h)))

-- The modulo-five obstruction is the FinalParity argument from reduction R10.
lemma four_dvd_of_even {a : ℕ} {P : Finset ℕ} (ha : Even a)
    (hp : ∀q∈P,q.Prime) (h5 : 5∉P)
    (E : (2^a+1)*(∏ q∈P,ordCompl[2](q+1))=1565001*(∏ q∈P,q)) : 4∣a := by
  by_contra h4
  obtain ⟨j,eq⟩ : ∃ j,a=4*j+2 := ⟨a/4,by have := Nat.even_iff.mp ha; omega⟩
  have u := ((show (2:ℕ)^4 ≡ 1 [MOD 5] by decide).pow j).mul_right (2^2)
  have rem : 2^a%5=4 := by
    rw [eq,pow_add,pow_mul]
    exact (show _=2^2%5 from by simpa only [Nat.ModEq,one_pow,one_mul] using u)
  have dvd : 5∣2^a+1 := by omega
  have on_rhs := dvd_mul_of_dvd_left dvd (∏q∈P,ordCompl[2](q+1))
  rw [E] at on_rhs
  have hh := (by decide : Nat.Coprime 5 1565001).dvd_of_dvd_mul_left on_rhs
  obtain ⟨r,hr,div⟩ := ((by decide : Nat.Prime 5).prime.dvd_finsetProd_iff (fun p:ℕ => p)).mp hh
  exact h5 (((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) (hp r hr)).mp div) ▸ hr)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R8.H2 := by
  intro odd_finite four_finite
  apply (odd_finite.union four_finite).subset
  rintro a ⟨h6,ha,S,_,_,hp,E⟩
  obtain ⟨ps, outside, balance⟩ := Core42255027.balance_of_test (by omega : 0 < a) hp E
  let F : Finset ℕ := {5,19,23,137,151,547,4831,9661}
  let P := S \ F
  obtain ⟨_,_,rest,en,eo,_⟩ := Core3139Seed.residual (by omega : 0 < a)
    (fun p h => by
      have out := outside p h
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at out
      exact ⟨(ps p h).1, (ps p h).2, out⟩) balance
  change (2^a+1)*2^21*(∏ q ∈ P,(q+1)) = 2^(a+1)*1565001*(∏ q ∈ P,q) at en
  have reduced : 2^20*(2^a+1)*(∏ q ∈ P,(q+1)) = 2^a*1565001*(∏ q ∈ P,q) := by
    rw [pow_succ (2:ℕ) a] at en
    linarith only [en]
  have props (q : ℕ) (h : q ∈ P) : q.Prime ∧ q ∉ ({2,3,139} : Finset ℕ) ∧ q ∉ F := by
    obtain ⟨pr,h2,h3,h139,hF⟩ := rest q h
    refine ⟨pr, ?_, hF⟩
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using And.intro h2 ⟨h3,h139⟩
  have card_bound : P.card ≤ a-20 := by
    have shifts : 2^P.card ∣ ∏ q ∈ P, (q+1) := by
      simpa using Finset.prod_dvd_prod_of_dvd (s := P) (f := fun _ => 2) (g := fun q => q+1)
        (fun q h => by
          have odd := (ps q (Finset.mem_sdiff.mp h).1).1.odd_of_ne_two
            (ps q (Finset.mem_sdiff.mp h).1).2
          obtain ⟨j,hj⟩ := odd
          omega)
    have cop : Nat.Coprime 2 (1565001*∏ q ∈ P,q) := by
      apply Nat.prime_two.coprime_iff_not_dvd.mpr
      intro h
      rcases Nat.prime_two.dvd_mul.mp h with h | h
      · exact (by decide : ¬ 2 ∣ (1565001 : ℕ)) h
      obtain ⟨q,hq,hd⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp h
      have pr := ps q (Finset.mem_sdiff.mp hq).1
      exact pr.2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pr.1).mp hd).symm
    have dvd : 2^(20+P.card) ∣ 2^a*(1565001*∏ q ∈ P,q) := by
      rw [← mul_assoc, ← reduced, pow_add, mul_assoc]
      exact Nat.mul_dvd_mul_left _ (shifts.trans (dvd_mul_left _ _))
    have dle := Nat.le_of_dvd (Nat.two_pow_pos a) ((cop.pow_left _).dvd_of_dvd_mul_right dvd)
    have := (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp dle
    omega
  have run {n d : ℕ} (hn : 0 < n) (hd : d ∣ 3^4*139^2)
      (eqn : n*(∏ q ∈ P,(q+1)) = 2^a*d*(∏ q ∈ P,q)) := by
    have bound := OMA.R_Erdos1052_erdos_1052_R2.support_bound hn
      (fun q (h : q ∈ P) => ⟨(ps q (Finset.mem_sdiff.mp h).1).1,
        (ps q (Finset.mem_sdiff.mp h).1).2⟩)
      (by simpa only [Nat.add_comm 1] using eqn)
    exact reaches_terminal P n (2^a*d) (n+1) hn (fun q h =>
      ⟨(props q h).1, (props q h).2.1, (props q h).2.2,
        Nat.lt_succ_of_le (Finset.mem_Icc.mp (bound h)).2⟩)
      (fun q pr dq => terminal_primes pr hd dq) eqn (a-20) card_bound
  rcases Nat.even_or_odd a with ev | od
  · right
    exact ⟨four_dvd_of_even ev (fun q h => (props q h).1)
      (fun h => (props 5 h).2.2 (by decide)) eo,
      run (by positivity) (by decide) reduced⟩
  · left
    have three : 3 ∣ 2^a+1 := by simpa using od.nat_add_dvd_pow_add_pow 2 1
    obtain ⟨w,hw⟩ := three
    have wp : 0 < w := by
      have : 0 < 2^a+1 := by positivity
      omega
    have eqn : 2^20*w*(∏ q ∈ P,(q+1)) = 2^a*521667*(∏ q ∈ P,q) := by
      rw [hw] at reduced
      linarith only [reduced]
    refine ⟨od,h6,?_⟩
    simp only [hw, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
    exact run (by positivity) (by decide) eqn

end OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R2
