import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1_H2_R2

/-!
A binary-rooted path in a simple-prime forest with at most one terminal exhausts the forest after
extension to the terminal. Grading each edge by its full power of two and by the repeated prime when
it supplies that prime gives an exact bound after the global two-adic balance is cancelled. This
proves the required frequency bound for two repeated primes, or when the repeated prime being
counted is the largest. The other cases are split by whether the forest has more than one terminal.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1_H2_R2_H1_R1

namespace RepeatedSupplierGrowth

open scoped BigOperators

private theorem edge_growth {p q m : ℕ} (positive : 1 ≤ p) (threshold : 2 ≤ m)
    (factor : m * p ∣ q + 1) : m * (p - 1) ≤ q - 1 := by
  have h := Nat.le_of_dvd (Nat.succ_pos q) factor
  have split : m * (p - 1) + m = m * p := by
    calc
      _ = m * (p - 1) + m * 1 := by rw [Nat.mul_one]
      _ = _ := by rw [← Nat.mul_add, show p - 1 + 1 = p by omega]
  omega

theorem graded_growth (r : ℕ) (rp : r.Prime) (r2 : r ≠ 2) (f : ℕ → ℕ) (k : ℕ)
    (nodes : ∀ i ≤ k, (f i).Prime ∧ f i ≠ 2 ∧ f i ≠ r)
    (links : ∀ i < k, f i ∣ f (i + 1) + 1) :
    2 ^ (∑ i ∈ Finset.range k, (f (i + 1) + 1).factorization 2) *
      r ^ ((Finset.range k).filter (fun i => r ∣ f (i + 1) + 1)).card * (f 0 - 1) ≤ f k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    let h := ∑ i ∈ Finset.range k, (f (i + 1) + 1).factorization 2
    let c := ((Finset.range k).filter (fun i => r ∣ f (i + 1) + 1)).card
    let grade := (f (k + 1) + 1).factorization 2
    have previous : 2 ^ h * r ^ c * (f 0 - 1) ≤ f k - 1 :=
      ih (fun i hi => nodes i (hi.trans (Nat.le_succ _)))
        (fun i hi => links i (hi.trans (Nat.lt_succ_self _)))
    have hp := nodes k (Nat.le_succ _)
    have hq := nodes (k + 1) (Nat.le_refl _)
    have even : 2 ∣ f (k + 1) + 1 := by
      obtain ⟨j, hj⟩ := hq.1.odd_of_ne_two hq.2.1
      exact ⟨j + 1, by omega⟩
    have grade_pos : 1 ≤ grade :=
      (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero _)).mp even
    have twoLe : 2 ≤ 2 ^ grade := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) grade_pos
    have cop2 := ((Nat.coprime_primes Nat.prime_two hp.1).2 hp.2.1.symm).pow_left grade
    have twoFactor := cop2.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd (f (k + 1) + 1) 2)
      (links k (Nat.lt_succ_self _))
    by_cases supplies : r ∣ f (k + 1) + 1
    · have coprime := (((Nat.coprime_primes Nat.prime_two rp).2 r2.symm).pow_left grade).mul_left
        ((Nat.coprime_primes hp.1 rp).2 hp.2.2)
      have both := coprime.mul_dvd_of_dvd_of_dvd twoFactor supplies
      have factor : (2 ^ grade * r) * f k ∣ f (k + 1) + 1 := by
        simpa only [mul_assoc, mul_left_comm, mul_comm] using both
      have grow := edge_growth (Nat.succ_le_of_lt hp.1.pos)
        (twoLe.trans (Nat.le_mul_of_pos_right (2 ^ grade) rp.pos)) factor
      have count : ((Finset.range (k + 1)).filter (fun i => r ∣ f (i + 1) + 1)).card = c + 1 := by
        rw [Finset.range_add_one, Finset.filter_insert]
        simp [supplies, c]
      rw [count, Finset.sum_range_succ, pow_add, pow_succ]
      calc
        _ = (2 ^ grade * r) * (2 ^ h * r ^ c * (f 0 - 1)) := by ac_rfl
        _ ≤ (2 ^ grade * r) * (f k - 1) := Nat.mul_le_mul_left _ previous
        _ ≤ _ := grow
    · have grow := edge_growth (Nat.succ_le_of_lt hp.1.pos) twoLe twoFactor
      have count : ((Finset.range (k + 1)).filter (fun i => r ∣ f (i + 1) + 1)).card = c := by
        rw [Finset.range_add_one, Finset.filter_insert]
        simp [supplies, c]
      rw [count, Finset.sum_range_succ, pow_add]
      calc
        _ = 2 ^ grade * (2 ^ h * r ^ c * (f 0 - 1)) := by ac_rfl
        _ ≤ 2 ^ grade * (f k - 1) := Nat.mul_le_mul_left _ previous
        _ ≤ _ := grow

theorem graded_seed_limit (r : ℕ) (rp : r.Prime) (r2 : r ≠ 2) (f : ℕ → ℕ) (k a : ℕ)
    (nodes : ∀ i ≤ k, (f i).Prime ∧ f i ≠ 2 ∧ f i ≠ r)
    (links : ∀ i < k, f i ∣ f (i + 1) + 1)
    (seed : f k ∣ 2 ^ a + 1) :
    2 ^ (∑ i ∈ Finset.range k, (f (i+1)+1).factorization 2) *
      r ^ ((Finset.range k).filter (fun i => r ∣ f (i+1)+1)).card * (f 0-1) ≤ 2 ^ a := by
  apply (graded_growth r rp r2 f k nodes links).trans
  exact Nat.sub_le_of_le_add (Nat.le_of_dvd (Nat.succ_pos (2 ^ a)) seed)

end RepeatedSupplierGrowth

open Finset
open scoped BigOperators

namespace BinaryPathWidthOne

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le two_dvd_of_isUnitaryPerfect)

/-- With at most one bottom vertex, extending a maximal path downward exhausts the forest. -/
theorem exhaust {P : Finset ℕ} {f : ℕ → ℕ} {k : ℕ}
    (rise : ∀ c ∈ P, ∀ p ∈ P, c ∣ p + 1 → c < p)
    (unique : ∀ c ∈ P, ∀ p ∈ P, ∀ q ∈ P, c ∣ p + 1 → c ∣ q + 1 → p = q)
    [DecidablePred (fun p => ∀ c ∈ P, ¬c ∣ p + 1)] (width : (P.filter (fun p => ∀ c ∈ P, ¬c ∣ p + 1)).card ≤ 1)
    (path : ((∀ i ≤ k, f i ∈ P) ∧ ∀ i < k, f i ∣ f (i + 1) + 1)) (top : ∀ p ∈ P, ¬f k ∣ p + 1) :
    ∃ (g : ℕ → ℕ) (j : ℕ), ((∀ i ≤ (j + k), g i ∈ P) ∧ ∀ i < (j + k), g i ∣ g (i + 1) + 1) ∧ (∀ i ≤ k, g (j+i) = f i) ∧
      P = (range (j+k+1)).image g := by
  classical
  let up (c : ℕ) := if h : ∃ p ∈ P, c ∣ p+1 then h.choose else 0
  have hup {c p : ℕ} (hc : c ∈ P) (hp : p ∈ P) (hd : c ∣ p+1) : up c = p := by
    have hex : ∃ v ∈ P, c ∣ v+1 := ⟨p,hp,hd⟩
    dsimp only [up]
    rw [dif_pos hex]
    exact unique c hc _ hex.choose_spec.1 p hp hex.choose_spec.2 hd
  have reach (p : ℕ) (hp : p ∈ P) :
      ∃ l ∈ P.filter (fun p => ∀ c ∈ P, ¬c ∣ p + 1), ∃ j, up^[j] l = p ∧ ((∀ i ≤ j, (fun i => up^[i] l) i ∈ P) ∧ ∀ i < j, (fun i => up^[i] l) i ∣ (fun i => up^[i] l) (i + 1) + 1) := by
    induction p using Nat.strong_induction_on with
    | _ p ih =>
      by_cases h : ∀ c ∈ P, ¬c ∣ p + 1
      · exact ⟨p, mem_filter.mpr ⟨hp,h⟩, 0, rfl,
          fun i hi => by simpa [show i = 0 by omega] using hp, fun i hi => by omega⟩
      ·
        push Not at h
        obtain ⟨c,hc,dvd⟩ := h
        obtain ⟨l,hl,j,hj,hmem,hlink⟩ := ih c (rise c hc p hp dvd) hc
        have next : up^[j+1] l = p := by rw [Function.iterate_succ_apply',hj,hup hc hp dvd]
        refine ⟨l,hl,j+1,next,?_,?_⟩
        · intro i hi
          by_cases hij : i ≤ j
          · exact hmem i hij
          · simpa [show i = j+1 by omega,next] using hp
        · intro i hi
          by_cases hij : i < j
          · exact hlink i hij
          · simpa [show i = j by omega,hj,next] using dvd
  obtain ⟨l,hl,j,hj,hfirst⟩ := reach (f 0) (path.1 0 (Nat.zero_le _))
  let g : ℕ → ℕ := fun i => up^[i] l
  have align : ∀ i ≤ k, g (j+i) = f i := by
    intro i
    induction i with
    | zero => intro _; simpa [g] using hj
    | succ i ih =>
      intro hi
      have eq := ih (by omega)
      have e := hup (path.1 i (by omega)) (path.1 (i+1) hi) (path.2 i (by omega))
      change up^[j+(i+1)] l = f (i+1)
      rw [← Nat.add_assoc,Function.iterate_succ_apply',show up^[j+i] l = f i from eq,e]
  have gpath : ((∀ i ≤ (j+k), g i ∈ P) ∧ ∀ i < (j+k), g i ∣ g (i + 1) + 1) := by
    constructor
    · intro i hi
      by_cases e : i ≤ j
      · exact hfirst.1 i e
      · have eq : j+(i-j) = i := by omega
        have h := align (i-j) (by omega)
        exact eq ▸ (h.symm ▸ path.1 (i-j) (by omega))
    · intro i hi
      by_cases e : i < j
      · exact hfirst.2 i e
      · have eq : j+(i-j) = i := by omega
        have eq' : j+(i-j+1) = i+1 := by omega
        have h : g i = f (i-j) := (congrArg g eq.symm).trans (align (i-j) (by omega))
        have h' : g (i+1) = f (i-j+1) := (congrArg g eq'.symm).trans (align (i-j+1) (by omega))
        rw [h,h']
        exact path.2 _ (by omega)
  refine ⟨g,j,gpath,align,?_⟩
  ext p
  constructor
  · intro hp
    obtain ⟨l',hl',i,hi,hp'⟩ := reach p hp
    have eql : l'=l := card_le_one.mp width l' hl' l hl
    subst l'
    have hbound : i ≤ j+k := by
      by_contra! big
      have hd := hp'.2 (j+k) big
      change g (j+k) ∣ g (j+k+1) + 1 at hd
      exact top _ (hp'.1 _ (by omega)) (align k le_rfl ▸ hd)
    exact mem_image.mpr ⟨i,mem_range.mpr (by omega),hi⟩
  · intro hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact gpath.1 i (by have := mem_range.mp hi; omega)

/-- Odd exponents leave the 2-adic valuation of the successor unchanged.
Adapted from the neighboring 1052 reduction R1.H2.R1.H2.R1.H1.R1.H3.R2.H3.R1.H2.R1. -/
private theorem oddQuotient {p e : ℕ} (hp : Odd p) (he : Odd e) :
    ∃ d : ℕ, Odd d ∧ p^e+1 = (p+1)*d := by
  obtain ⟨k,hk⟩ := he
  subst e
  induction k with
  | zero => exact ⟨1, by decide, by simp⟩
  | succ k ih =>
    obtain ⟨d,hd,heq⟩ := ih
    obtain ⟨u,hu⟩ := hp
    refine ⟨d + p^(2*k+1) * (2*u), ?_, ?_⟩
    · obtain ⟨w,hw⟩ := hd
      exact ⟨w+p^(2*k+1)*u, by rw [hw]; ring⟩
    · have hs : p^(2*(k+1)+1) = p^(2*k+1)*p^2 := by rw [← pow_add]; congr 1
      have hsquare : p^2 = 1+(p+1)*(2*u) := by rw [hu]; ring
      rw [hs,hsquare]
      calc
        _ = (p^(2*k+1)+1)+(p+1)*(p^(2*k+1)*(2*u)) := by ring
        _ = _ := by rw [heq]; ring

theorem oddSeedCharge_le {p e : ℕ} (hp : Odd p) : (1+p^e).factorization 2 ≤ (p+1).factorization 2 := by
  by_cases he : Odd e
  · obtain ⟨d,hd,heq⟩ := oddQuotient hp he
    have hn2 : ¬2 ∣ d := by obtain ⟨t,ht⟩ := hd; omega
    rw [Nat.add_comm,heq,Nat.factorization_mul (by omega) (by obtain ⟨t,ht⟩ := hd; omega),
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hn2,add_zero]
  · obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp he
    have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by obtain ⟨t,ht⟩ := hp; omega
    have square : p^2 % 4 = 1 := by
      rw [pow_two,Nat.mul_mod]; rcases hp4 with h | h <;> rw [h]
    have pow4 : p^e % 4 = 1 := by
      rw [show e = 2*k by omega,pow_mul]
      simpa [Nat.ModEq] using (Nat.ModEq.pow k (show p^2 ≡ 1 [MOD 4] from square))
    have nonFour : ¬(2^2) ∣ 1+p^e := by omega
    have upper := mt (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1+p^e ≠ 0)).mpr nonFour
    have even : 2 ∣ p+1 := by obtain ⟨t,ht⟩ := hp; omega
    have lower := (Nat.prime_two.dvd_iff_one_le_factorization (by omega : p+1 ≠ 0)).mp even
    omega

/-- Exact 2-adic balance over the odd prime-power components. -/
theorem ledger {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∑ p ∈ n.primeFactors.erase 2, (1+p^n.factorization p).factorization 2 = n.factorization 2 + 1 := by
  let charge := fun p : ℕ => (1+p^n.factorization p).factorization 2
  have epos := Nat.prime_two.factorization_pos_of_dvd hn.2.ne' (two_dvd_of_isUnitaryPerfect hn)
  have htwo : charge 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    have even : 2 ∣ 2^n.factorization 2 := dvd_pow_self 2 (by omega)
    omega
  have h := congrArg (fun m : ℕ => m.factorization 2) (prod_eq_two_mul hn)
  change (∏ p ∈ n.primeFactors, (1+p^n.factorization p)).factorization 2 = (2*n).factorization 2 at h
  rw [Nat.factorization_prod_apply (fun p _ => by positivity),
    Nat.factorization_mul (by decide : 2 ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two, Nat.add_comm 1] at h
  change ∑ p ∈ n.primeFactors, charge p = _ at h
  rw [← h]
  apply sum_subset (erase_subset _ _)
  intro p hp hnot
  have eq : p=2 := by by_contra ne; exact hnot (mem_erase.mpr ⟨ne,hp⟩)
  simpa [eq] using htwo

private theorem simpleData {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {S : Finset ℕ} (spec : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    {p : ℕ} (hp : p ∈ ((n.primeFactors.erase 2).filter (fun p => p ∉ S))) :
    p ∈ n.primeFactors ∧ p.Prime ∧ p ≠ 2 ∧ p ∉ S ∧ n.factorization p = 1 := by
  obtain ⟨he,hS⟩ := mem_filter.mp hp
  obtain ⟨hp2,hmem⟩ := mem_erase.mp he
  have hprime := Nat.prime_of_mem_primeFactors hmem
  have hlo := hprime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hmem)
  have hhi : ¬2 ≤ n.factorization p := fun h => hS ((spec _).mpr
    ⟨hprime,hp2,(hprime.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
  exact ⟨hmem,hprime,hp2,hS,by omega⟩

private theorem uniqueParent {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {S : Finset ℕ}
    (spec : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) :
    ∀ c ∈ ((n.primeFactors.erase 2).filter (fun p => p ∉ S)), ∀ p ∈ ((n.primeFactors.erase 2).filter (fun p => p ∉ S)), ∀ q ∈ ((n.primeFactors.erase 2).filter (fun p => p ∉ S)),
      c ∣ p+1 → c ∣ q+1 → p=q := by
  intro c hc p hp q hq dp dq
  by_contra hne
  obtain ⟨_,hcprime,hc2,hcS,_⟩ := simpleData hn spec hc
  obtain ⟨hpn,_,_,_,hpe⟩ := simpleData hn spec hp
  obtain ⟨hqn,_,_,_,hqe⟩ := simpleData hn spec hq
  let F := fun t : ℕ => 1 + t^n.factorization t
  have dp' : c ∣ F p := by simpa [F,hpe,Nat.add_comm] using dp
  have dq' : c ∣ F q := by simpa [F,hqe,Nat.add_comm] using dq
  have hqer : q ∈ n.primeFactors.erase p := mem_erase.mpr ⟨Ne.symm hne,hqn⟩
  have hd := Nat.mul_dvd_mul dp' (dq'.trans (dvd_prod_of_mem F hqer))
  rw [mul_prod_erase _ _ hpn] at hd
  change c*c ∣ ∏ t ∈ n.primeFactors, (1+t^n.factorization t) at hd
  rw [prod_eq_two_mul hn, ← pow_two] at hd
  have cop : Nat.Coprime c 2 := (Nat.coprime_primes hcprime Nat.prime_two).mpr hc2
  exact hcS ((spec _).mpr ⟨hcprime,hc2,(cop.pow_left 2).dvd_of_dvd_mul_left hd⟩)

private theorem powFactorization_le (t : ℕ) (ht : 0 < t) : 2^t.factorization 2 ≤ t :=
  Nat.le_of_dvd ht ((Nat.prime_two.pow_dvd_iff_le_factorization ht.ne').mpr le_rfl)

private theorem cancelLedger {p r c a h e C : ℕ} (hp : 3 ≤ p)
    (abalance : a+1 = h+(p+1).factorization 2+e) (comp : 2^e ≤ C)
    (growth : 2^h*r^c*(p-1) ≤ 2^a) : r^c ≤ C := by
  have hs : p+1 ≤ 2*(p-1) := by omega
  have hmul : 2^h * (r^c*(2*(p-1))) ≤ 2^h * (C*(2*(p-1))) := by
    calc
      _ = 2*(2^h*r^c*(p-1)) := by ring
      _ ≤ 2*2^a := Nat.mul_le_mul_left 2 growth
      _ = 2^h*(2^(p+1).factorization 2*2^e) := by rw [← pow_succ',abalance,pow_add,pow_add]; ring
      _ ≤ 2^h*((p+1)*C) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (powFactorization_le _ (by omega)) comp)
      _ ≤ _ := Nat.mul_le_mul_left _ (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right C hs)
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_left hmul (by positivity)) (by omega)

/-- Binary-rooted paths in a one-terminal simple forest spend only the repeated bases' 2-budget. -/
theorem oneTerminal_supply_bound
    (graded : ∀ r : ℕ, r.Prime → r ≠ 2 → ∀ (f : ℕ → ℕ) (k a : ℕ),
      (∀ i ≤ k, (f i).Prime ∧ f i ≠ 2 ∧ f i ≠ r) →
      (∀ i < k, f i ∣ f (i+1)+1) → f k ∣ 2^a+1 →
      2^(∑ i ∈ range k, (f (i+1)+1).factorization 2) *
        r^((range k).filter (fun i => r ∣ f (i+1)+1)).card * (f 0-1) ≤ 2^a)
    {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {S : Finset ℕ}
    (spec : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    [DecidablePred (fun p => ∀ c ∈ ((n.primeFactors.erase 2).filter (fun p => p ∉ S)), ¬c ∣ p + 1)]
    (width : (((n.primeFactors.erase 2).filter (fun p => p ∉ S)).filter (fun p => ∀ c ∈ ((n.primeFactors.erase 2).filter (fun p => p ∉ S)), ¬c ∣ p + 1)).card ≤ 1)
    {f : ℕ → ℕ} {k r : ℕ} (path : ((∀ i ≤ k, f i ∈ ((n.primeFactors.erase 2).filter (fun p => p ∉ S))) ∧ ∀ i < k, f i ∣ f (i + 1) + 1)) (hr : r ∈ S)
    (top : ∀ p ∈ ((n.primeFactors.erase 2).filter (fun p => p ∉ S)), ¬f k ∣ p+1) (seed : f k ∣ 2^n.factorization 2+1) :
    r^((range k).filter (fun i => r ∣ f (i+1)+1)).card ≤ ∏ s ∈ S, (s+1) := by
  classical
  let P := ((n.primeFactors.erase 2).filter (fun p => p ∉ S))
  have data (p : ℕ) (hp : p ∈ P) := simpleData hn spec hp
  have rise (c : ℕ) (hc : c ∈ P) (p : ℕ) (hp : p ∈ P) (hd : c ∣ p+1) : c < p := by
    have step := two_mul_le (data c hc).2.1 (data c hc).2.2.1 (data p hp).2.1 (data p hp).2.2.1 hd
    have h2 := (data c hc).2.1.two_le
    omega
  obtain ⟨g,j,gpath,align,cover⟩ := exhaust rise (uniqueParent hn spec) width path top
  let m := j+k
  have mono : StrictMonoOn g (Set.Iic m) := by
    apply strictMonoOn_Iic_of_lt_succ
    intro i hi
    change g i < g (i+1)
    exact rise _ (gpath.1 i (by omega)) _ (gpath.1 (i+1) (by omega)) (gpath.2 i hi)
  have hinj : Set.InjOn g (range (m+1) : Set ℕ) := by
    intro i hi j hj eq
    exact mono.injOn (show i ≤ m by have := mem_range.mp hi; omega)
      (show j ≤ m by have := mem_range.mp hj; omega) eq
  let h := ∑ i ∈ range m, (g (i+1)+1).factorization 2
  let v := fun s : ℕ => (1+s^n.factorization s).factorization 2
  let e := ∑ s ∈ S, v s
  have dis : Disjoint P S := disjoint_left.mpr (fun p hp => (data p hp).2.2.2.1)
  have parts : P ∪ S = n.primeFactors.erase 2 := by
    ext p
    constructor
    · intro hp
      rcases mem_union.mp hp with hp | hp
      · exact (mem_filter.mp hp).1
      · have hs := (spec p).mp hp
        have hd := (dvd_pow_self p (by decide : (2:ℕ) ≠ 0)).trans hs.2.2
        exact mem_erase.mpr ⟨hs.2.1,Nat.mem_primeFactors.mpr ⟨hs.1,hd,hn.2.ne'⟩⟩
    · intro hp
      by_cases hs : p ∈ S
      · exact mem_union_right _ hs
      · exact mem_union_left _ (mem_filter.mpr ⟨hp,hs⟩)
  have simple_sum : ∑ p ∈ P, v p = h+(g 0+1).factorization 2 := by
    calc
      _ = ∑ p ∈ P, (p+1).factorization 2 := sum_congr rfl (fun p hp => by
        simp [v,(data p hp).2.2.2.2,Nat.add_comm])
      _ = _ := by
        rw [cover,sum_image (fun _ hi _ hj eq => hinj hi hj eq),sum_range_succ']
  have balance : n.factorization 2+1 = h+(g 0+1).factorization 2+e := by
    have hv := (ledger hn).symm
    change n.factorization 2+1 = ∑ p ∈ n.primeFactors.erase 2, v p at hv
    rwa [← parts,sum_union dis,simple_sum] at hv
  have core : 2^e ≤ ∏ s ∈ S, (s+1) := by
    rw [← prod_pow_eq_pow_sum]
    apply prod_le_prod'
    intro s hs
    have ss := (spec s).mp hs
    exact (Nat.pow_le_pow_right (by decide) (oddSeedCharge_le (ss.1.odd_of_ne_two ss.2.1))).trans
      (powFactorization_le _ (by omega))
  have hgrow := graded r ((spec r).mp hr).1 ((spec r).mp hr).2.1 g m (n.factorization 2)
      (fun i hi => ⟨(data _ (gpath.1 _ hi)).2.1,(data _ (gpath.1 _ hi)).2.2.1,
        fun eq => (data _ (gpath.1 _ hi)).2.2.2.1 (eq ▸ hr)⟩) gpath.2
      (by simpa only [m,align k le_rfl] using seed)
  have hgp : 3 ≤ g 0 := (data _ (gpath.1 0 (Nat.zero_le _))).2.1.odd_iff.mp
    ((data _ (gpath.1 0 (Nat.zero_le _))).2.1.odd_of_ne_two (data _ (gpath.1 0 (Nat.zero_le _))).2.2.1)
  have all := cancelLedger hgp balance core hgrow
  apply le_trans _ all
  apply Nat.pow_le_pow_right ((spec r).mp hr).1.pos
  apply card_le_card_of_injOn (fun i => j+i)
  · intro i hi
    obtain ⟨il,hd⟩ := mem_filter.mp hi
    have ilt := mem_range.mp il
    refine mem_filter.mpr ⟨mem_range.mpr (by dsimp [m]; omega),?_⟩
    simpa only [Nat.add_assoc,align (i+1) (by omega)] using hd
  · intro i _ l _ eq
    change j+i = j+l at eq
    omega

theorem twoRepeatedCount {S : Finset ℕ} {q r c : ℕ} (h3 : 3 ∈ S) (hq : q ∈ S)
    (hq3 : q ≠ 3) (size : S.card ≤ 2) (rp : r.Prime) (bound : r^c ≤ ∏ s ∈ S, (s+1)) :
    c ≤ 4*(q+1) := by
  have sub : ({3,q} : Finset ℕ) ⊆ S := by simp [h3,hq,insert_subset_iff]
  have hcard : S.card ≤ ({3,q} : Finset ℕ).card := by simpa [Ne.symm hq3] using size
  have eq : ({3,q} : Finset ℕ) = S := eq_of_subset_of_card_le sub hcard
  rw [← eq,prod_insert (by simpa using Ne.symm hq3),prod_singleton] at bound
  exact ((c.lt_two_pow_self.le.trans (Nat.pow_le_pow_left rp.two_le c)).trans bound)

theorem largestRepeatedCount {S : Finset ℕ} {r c : ℕ} (rp : r.Prime)
    (largest : ∀ s ∈ S, s ≤ r) (bound : r^c ≤ ∏ s ∈ S, (s+1)) : c ≤ 2*S.card := by
  apply (Nat.pow_le_pow_iff_right rp.one_lt).mp
  calc
    r^c ≤ ∏ s ∈ S, (s+1) := bound
    _ ≤ ∏ _s ∈ S, r^2 := by
      apply prod_le_prod'
      intro s hs
      have h := largest s hs
      nlinarith [rp.two_le]
    _ = r^(2*S.card) := by rw [prod_const,← pow_mul]

theorem oneTerminal_twoRepeated {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {S : Finset ℕ}
    (spec : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    [DecidablePred (fun p => ∀ c ∈ ((n.primeFactors.erase 2).filter (fun p => p ∉ S)), ¬c ∣ p + 1)]
    (width : (((n.primeFactors.erase 2).filter (fun p => p ∉ S)).filter (fun p => ∀ c ∈ ((n.primeFactors.erase 2).filter (fun p => p ∉ S)), ¬c ∣ p + 1)).card ≤ 1)
    {f : ℕ → ℕ} {k r q : ℕ} (path : ((∀ i ≤ k, f i ∈ ((n.primeFactors.erase 2).filter (fun p => p ∉ S))) ∧ ∀ i < k, f i ∣ f (i + 1) + 1)) (hr : r ∈ S)
    (top : ∀ p ∈ ((n.primeFactors.erase 2).filter (fun p => p ∉ S)), ¬f k ∣ p+1) (seed : f k ∣ 2^n.factorization 2+1)
    (h3 : 3 ∈ S) (hq : q ∈ S) (hq3 : q ≠ 3) (size : S.card ≤ 2) :
    ((range k).filter (fun i => r ∣ f (i+1)+1)).card ≤ 4*(q+1) :=
  twoRepeatedCount h3 hq hq3 size ((spec r).mp hr).1
    (oneTerminal_supply_bound RepeatedSupplierGrowth.graded_seed_limit hn spec width path hr top seed)


end BinaryPathWidthOne

/-- The uniform bound for forests with more than one terminal. -/
def H1 : Prop :=
  ∀ q B W : ℕ, 1 < W → ∃ D : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ∈ S → q ∈ S → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2 * d) = d) → S.card ≤ B →
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
    (P.filter (fun p => ∀ c ∈ P, ¬ c ∣ p + 1)).card ≤ W →
    ∀ (f : ℕ → ℕ) (k : ℕ), (∀ i ≤ k, f i ∈ P) →(∀ i < k, f i ∣ f (i+1)+1) →
    (∀ y ∈ P, ¬f k ∣ y+1) →
    (f k ∣ 2 ^ n.factorization 2 + 1 ∧ (¬(f k)^2 ∣ 2 ^ n.factorization 2 + 1) ∧
      ∀ c ∈ n.primeFactors, f k ∣ c ^ n.factorization c + 1 → c = 2) →
    ∀ r ∈ S, B+W < n.factorization r →
      ((Finset.range k).filter (fun i => r ∣ f (i+1)+1)).card ≤ D

/-- A nonmaximal repeated prime with more than two repeated bases and at most one terminal. -/
def H2 : Prop :=
  ∀ q B W : ℕ, 2 < B → W ≤ 1 → ∃ D : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ∈ S → q ∈ S → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2 * d) = d) → S.card ≤ B → 2 < S.card →
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
    (P.filter (fun p => ∀ c ∈ P, ¬ c ∣ p + 1)).card ≤ W →
    ∀ (f : ℕ → ℕ) (k : ℕ), (∀ i ≤ k, f i ∈ P) →(∀ i < k, f i ∣ f (i+1)+1) →
    (∀ y ∈ P, ¬f k ∣ y+1) →
    (f k ∣ 2 ^ n.factorization 2 + 1 ∧ (¬(f k)^2 ∣ 2 ^ n.factorization 2 + 1) ∧
      ∀ c ∈ n.primeFactors, f k ∣ c ^ n.factorization c + 1 → c = 2) →
    ∀ r ∈ S, B+W < n.factorization r → (∃ s ∈ S, r < s) →
      ((Finset.range k).filter (fun i => r ∣ f (i+1)+1)).card ≤ D

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1_H2_R2.H1 := by
  intro wide narrow q B W
  by_cases many : 1 < W
  · exact wide q B W many
  have one : W ≤ 1 := by omega
  by_cases two : B ≤ 2
  · refine ⟨4 * (q + 1), ?_⟩
    intro n hn S spec h3 hq distinct _ size
    dsimp only
    intro width f k mem links top source r hr _
    exact BinaryPathWidthOne.oneTerminal_twoRepeated hn spec (width.trans one)
      ⟨mem, links⟩ hr top source.1 h3 hq distinct (size.trans two)
  obtain ⟨D, remaining⟩ := narrow q B W (by omega) one
  refine ⟨max D (max (2 * B) (4 * (q + 1))), ?_⟩
  intro n hn S spec h3 hq distinct residue size
  dsimp only
  intro width f k mem links top source r hr charge
  by_cases smallSupport : S.card ≤ 2
  · have count := BinaryPathWidthOne.oneTerminal_twoRepeated hn spec (width.trans one)
      ⟨mem, links⟩ hr top source.1 h3 hq distinct smallSupport
    exact count.trans ((le_max_right _ _).trans (le_max_right _ _))
  by_cases largest : ∀ s ∈ S, s ≤ r
  · have bound := BinaryPathWidthOne.oneTerminal_supply_bound
      RepeatedSupplierGrowth.graded_seed_limit hn spec (width.trans one) ⟨mem, links⟩ hr top source.1
    have count := BinaryPathWidthOne.largestRepeatedCount ((spec r).mp hr).1 largest bound
    exact count.trans ((Nat.mul_le_mul_left 2 size).trans ((le_max_left _ _).trans (le_max_right _ _)))
  · have other : ∃ s ∈ S, r < s := by push Not at largest; exact largest
    exact (remaining n hn S spec h3 hq distinct residue size (by omega) width f k mem links top source r hr charge other).trans
      (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1_H2_R2_H1_R1
