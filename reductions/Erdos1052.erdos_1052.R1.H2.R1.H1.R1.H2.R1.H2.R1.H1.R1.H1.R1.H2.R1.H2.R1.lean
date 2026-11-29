import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! In the sole-repeated-five branch, every prime index q dividing a/6 yields
four distinct ordinary primes in the binary seed, all congruent to 1 modulo
12q. Their exact orders separate the roots for different indices. Each root
has a smaller ordinary child, and unique supply separates all the children
from each other and from the binary seed. This gives eight ordinary primes
per distinct index, in addition to the five primes with fixed sources.

Euler's criterion and explicit successor chains exclude 3449 < q ≤ 4200.
For prime 12q+1, the half-successor 6q+1 also avoids ordinary prime squares
and all five primes whose source is already fixed.

The balance and supplier lemmas are from the ancestor reductions. The
modulo-three parity argument follows the team's sole-five sieve, and the
modulo-eight obstruction uses its Aurifeuillean factorization. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5 setup)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

-- The seed contains exactly one factor of 5 (q is prime and q > 5).
private theorem valuation_five {q : ℕ} (hq : q.Prime) (lo : 5 < q) :
    5 ∣ 2^(6*q)+1 ∧ ¬25 ∣ 2^(6*q)+1 := by
  have oddq := hq.eq_two_or_odd.resolve_left (by omega)
  have n5 : ¬5 ∣ q := fun d => (by omega : 5 ≠ q)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hq).mp d)
  have e : (2:ℕ)^(6*q) = (2^20)^((6*q)/20) * 2^((6*q)%20) := by
    rw [←pow_mul, ←pow_add, Nat.div_add_mod]
  have rem : (2^(6*q)+1)%25 = (2^((6*q)%20)+1)%25 := by
    rw [e, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]; norm_num
  have poss : (6*q)%20 = 2 ∨ (6*q)%20 = 6 ∨ (6*q)%20 = 14 ∨ (6*q)%20 = 18 := by omega
  rcases poss with h|h|h|h <;> rw [h] at rem <;> norm_num at rem <;> omega

-- A divisor exceeding 65 cannot be supported on 5 and 13 to the first power.
private theorem fresh_prime {d : ℕ} (hd : 65 < d) (h5 : ¬25 ∣ d) (h13 : ¬169 ∣ d) :
    ∃ r, r.Prime ∧ r ∣ d ∧ r ≠ 5 ∧ r ≠ 13 := by
  by_contra! habs
  have hd65 : d ∣ 65 := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd 65 d).2
    intro r k hr hpow
    by_cases hk : k = 0
    · simp [hk]
    have hrd := (dvd_pow_self r hk).trans hpow
    have cases : r = 5 ∨ r = 13 := or_iff_not_imp_left.mpr (habs r hr hrd)
    have hs : k < 2 := by
      by_contra! h
      have d2 := (pow_dvd_pow r h).trans hpow
      rcases cases with rfl | rfl
      · exact h5 d2
      · exact h13 d2
    have : k = 1 := by omega
    rcases cases with rfl | rfl <;> simp [this]
  exact (by omega : ¬d ≤ 65) (Nat.le_of_dvd (by decide) hd65)

-- With q prime, -64 has order q modulo each fresh prime r.
private theorem seed_order {q r : ℕ} (hq : q.Prime) (lo : 5 < q) (hr : r.Prime)
    (d : r ∣ 2^(6*q)+1) (h5 : r ≠ 5) (h13 : r ≠ 13) :
    orderOf (-64 : ZMod r) = q ∧ 4*q ∣ r-1 := by
  let : Fact r.Prime := ⟨hr⟩
  have ho := hq.eq_two_or_odd.resolve_left (by omega)
  have nz : (2 : ZMod r) ≠ 0 := by
    intro hz
    have h := (ZMod.natCast_eq_zero_iff (2^(6*q)+1) r).2 d
    push_cast at h
    rw [hz, zero_pow (by positivity : 6*q ≠ 0)] at h
    simp at h
  have hneg : (2 : ZMod r)^(6*q) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    exact_mod_cast (ZMod.natCast_eq_zero_iff (2^(6*q)+1) r).2 d
  have hpow : (-64 : ZMod r)^q = 1 := by
    have oddq : Odd q := Nat.odd_iff.mpr ho
    rw [oddq.neg_pow, show (64:ZMod r) = 2^6 by norm_num, ←pow_mul, hneg, neg_neg]
  have hne : (-64 : ZMod r) ≠ 1 := by
    intro h
    have hz : ((65:ℕ) : ZMod r) = 0 := by push_cast; linear_combination -h
    have dd := (ZMod.natCast_eq_zero_iff 65 r).mp hz
    rcases hr.dvd_mul.mp (show r ∣ 5*13 from dd) with e|e
    · exact h5 ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp e)
    · exact h13 ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp e)
  have ord : orderOf (-64 : ZMod r) = q := by
    rcases (Nat.dvd_prime hq).mp (orderOf_dvd_of_pow_eq_one hpow) with h|h
    · exact (hne (orderOf_eq_one_iff.mp h)).elim
    · exact h
  have hqdiv : q ∣ r-1 := by
    rw [←ord]
    apply ZMod.orderOf_dvd_card_sub_one
    intro hz
    rw [hz, zero_pow hq.ne_zero] at hpow
    exact zero_ne_one hpow
  have hs : ((2:ZMod r)^(3*q))^2 = -1 := by
    rw [←pow_mul, show 3*q*2=6*q by omega]; exact hneg
  have hm := ZMod.mod_four_ne_three_of_sq_eq_neg_one hs
  have r2 : r ≠ 2 := by
    intro h; apply nz; exact_mod_cast (ZMod.natCast_eq_zero_iff 2 r).2 (by simp [h])
  have := hr.eq_two_or_odd.resolve_left r2
  refine ⟨ord, ?_⟩
  exact (Nat.Coprime.pow_left 2 (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2 ∣ q))).mul_dvd_of_dvd_of_dvd (by omega) hqdiv

-- The four polynomial factors come from splitting both 4^q+1 and its
-- complementary factor in 64^q+1. Writing 2^((q-1)/2) as s+1 avoids subtraction.
private theorem four_factors {q : ℕ} (hq : q.Prime) (lo : 3449 < q) :
    ∃ F : Fin 4 → ℕ, (∀ i, 65 < F i) ∧ (∏ i, F i) = 2^(6*q)+1 ∧
      (q%8=5 → F 1 % 15 = 11) ∧ (q%8=7 → F 0 % 15 = 8) := by
  have ho := hq.eq_two_or_odd.resolve_left (by omega)
  let k := q/2
  have hqk : q = k*2+1 := by dsimp [k]; omega
  let s := 2^k-1
  have hv : 2^k = s+1 := by
    have : 0 < (2:ℕ)^k := by positivity
    dsimp [s]; omega
  have big : 65 < s := by
    have hk : 7 ≤ k := by omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    norm_num at this; omega
  have hp : 2^q = 2*(s+1)^2 := by
    calc
      2^q = 2^(k*2+1) := congrArg (fun e : ℕ => 2^e) hqk
      _ = 2*(s+1)^2 := by rw [pow_succ, pow_mul, hv]; ring
  let F : Fin 4 → ℕ := ![2*s^2+2*s+1, 2*s^2+6*s+5,
    4*s^4+12*s^3+14*s^2+6*s+1, 4*s^4+20*s^3+38*s^2+34*s+13]
  have reduce : (2^k)%15 = (2^(k%4))%15 := by
    have e : (2:ℕ)^k = (2^4)^(k/4)*2^(k%4) := by rw [←pow_mul, ←pow_add, Nat.div_add_mod]
    rw [e, Nat.mul_mod, Nat.pow_mod]; norm_num
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [F] <;> omega
  · rw [mul_comm 6 q, pow_mul, hp]
    simp [F, Fin.prod_univ_succ]; ring
  · intro h
    rw [show k%4=2 by omega] at reduce
    norm_num at reduce
    have hs : s%15=3 := by omega
    change (2*s^2+6*s+5)%15=11
    rw [show s=15*(s/15)+3 by omega]
    ring_nf
    omega
  · intro h
    rw [show k%4=3 by omega] at reduce
    norm_num at reduce
    have hs : s%15=7 := by omega
    change (2*s^2+2*s+1)%15=8
    rw [show s=15*(s/15)+7 by omega]
    ring_nf
    omega

-- In the balance, 3 occurs at most once. The factor of 5 uses up the
-- odd parity of the number of seed factors that are 2 modulo 3.
private theorem seed_mod_three {N : ℕ} (mod3 : N % 3 = 2) (oddN : ¬2 ∣ N)
    (five : 5 ∣ N) (no25 : ¬25 ∣ N)
    (square : ∀ p, p.Prime → p ≠ 2 → p ≠ 5 → ¬p*p ∣ N)
    (unique : ∀ p, p.Prime → p ≠ 2 → p ≠ 5 → p ∣ N → 3 ∣ p+1 →
      ∀ r, r.Prime → r ≠ 2 → r ≠ 5 → r ∣ N → 3 ∣ r+1 → p=r)
    {r : ℕ} (pr : r.Prime) (rd : r ∣ N) (r5 : r ≠ 5) : r % 3 = 1 := by
  have r2 : r ≠ 2 := by rintro rfl; exact oddN rd
  have nr3 : ¬3 ∣ r := fun h => (by omega : ¬3 ∣ N) (h.trans rd)
  by_contra ne
  have hr : r%3=2 := by omega
  have cop : Nat.Coprime 5 r := (Nat.coprime_primes Nat.prime_five pr).mpr (Ne.symm r5)
  obtain ⟨u, hu⟩ := cop.mul_dvd_of_dvd_of_dvd five rd
  have hu3 : u%3=2 := by
    have h := mod3
    rw [hu, Nat.mul_mod, Nat.mul_mod 5 r, hr] at h
    norm_num at h; omega
  obtain ⟨s, ps, sd, hs⟩ := exists_prime_mod3 u hu3
  have sn : s ∣ N := sd.trans (hu ▸ dvd_mul_left u (5*r))
  have s2 : s ≠ 2 := by rintro rfl; exact oddN sn
  have s5 : s ≠ 5 := by
    rintro rfl; obtain ⟨v, hv⟩ := sd; apply no25; exact ⟨r*v, by rw [hu,hv]; ring⟩
  have eq := unique r pr r2 r5 rd (by omega) s ps s2 s5 sn (by omega)
  subst s
  exact square r pr r2 r5 ((mul_dvd_mul (dvd_refl r) sd).trans ⟨5, by rw [hu]; ring⟩)

private theorem prime_half_power {r : ℕ} (hr : r.Prime) (h8 : r % 8 = 5) :
    r ∣ 2^(r/2)+1 := by
  let : Fact r.Prime := ⟨hr⟩
  have r2 : r ≠ 2 := by omega
  have nz : (2 : ZMod r) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 r).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega
  have nonsq : ¬ IsSquare (2 : ZMod r) := fun h =>
    (by omega : ¬(r%8=1 ∨ r%8=7)) ((ZMod.exists_sq_eq_two_iff r2).mp h)
  have hn := (ZMod.pow_div_two_eq_neg_one_or_one r nz).resolve_left
    (fun h => nonsq ((ZMod.euler_criterion r nz).mpr h))
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [hn, neg_add_cancel]

private theorem thirteen_dvd_index {q : ℕ} (oddq : Odd q) : 13 ∣ 2^(6*q)+1 := by
  have h := oddq.nat_add_dvd_pow_add_pow (2^6) 1
  simp only [one_pow, ←pow_mul] at h
  exact (show 13 ∣ 2^6+1 by decide).trans h

/-- Necessary conditions on any prime cofactor in the sole-repeated-five branch. -/
theorem prime_cofactor_constraints {q n : ℕ} (hq : q.Prime) (lo : 3449 < q)
    (hn : Erdos1052.IsUnitaryPerfect n)
    (core : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5) (he : n.factorization 5 = 4)
    (seed : 2^(6*q)+1 ∣ 2^(padicValNat 2 n)+1) :
    (q%8=1 ∨ q%8=3) ∧ (¬ (4*q+1).Prime) ∧
    ((12*q+1).Prime → ¬7 ∣ 6*q+1 ∧ ¬13 ∣ 6*q+1) ∧
    ∃ roots : Fin 4 → ℕ, Function.Injective roots ∧
      ∀ i, (roots i).Prime ∧ roots i ∣ 2^(6*q)+1 ∧ roots i ∣ n ∧ 12*q ∣ roots i-1 := by
  let N := 2^(6*q)+1
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({5} : Finset ℕ))
  obtain ⟨ordinary, _, balance⟩ := setup hn core
  rw [he] at balance
  obtain ⟨_, root, only, disjoint, square, _, _, _⟩ := facts ordinary (hK5 4) balance
  have mem {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5) (hd : p ∣ N) : p ∈ P :=
    root p hp h2 (by simpa using h5) (hd.trans seed)
  have sqfree (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5) : ¬p*p ∣ N :=
    fun d => square p hp h2 (by simpa using h5) (d.trans seed)
  have oddN : ¬2 ∣ N := by
    have h : 2 ∣ 2^(6*q) := dvd_pow_self _ (by omega)
    dsimp [N]; omega
  have mod3 : N % 3 = 2 := by
    change (2^(6*q)+1)%3=2
    rw [pow_mul, Nat.add_mod, Nat.pow_mod]; norm_num
  obtain ⟨five, no25⟩ := valuation_five hq (by omega)
  have residue {r : ℕ} (hr : r.Prime) (rd : r ∣ N) (r5 : r ≠ 5) : r%3=1 :=
    seed_mod_three mod3 oddN five no25 sqfree (by
      intro p hp p2 p5 pd p3 s hs s2 s5 sd s3
      exact only 3 Nat.prime_three (by decide) (by decide) p (mem hp p2 p5 pd)
        s (mem hs s2 s5 sd) p3 s3) hr rd r5
  have allRoots {r : ℕ} (hr : r.Prime) (rd : r ∣ N) (r5 : r ≠ 5) (r13 : r ≠ 13) :
      r ∣ n ∧ 12*q ∣ r-1 := by
    have r2 : r ≠ 2 := by rintro rfl; exact oddN rd
    have h3 := residue hr rd r5
    have dc := seed_order hq (by omega) hr rd r5 r13
    have hco : Nat.Coprime 3 (4*q) := Nat.Coprime.mul_right (by decide)
      ((Nat.coprime_primes Nat.prime_three hq).mpr (by omega))
    have d12 := hco.mul_dvd_of_dvd_of_dvd (show 3 ∣ r-1 by omega) dc.2
    refine ⟨Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp (mem hr r2 r5 rd)).1).2, ?_⟩
    simpa only [← Nat.mul_assoc] using d12
  have oddq := hq.eq_two_or_odd.resolve_left (by omega)
  have no4 : ¬(4*q+1).Prime := by
    intro pr
    have d := prime_half_power pr (by omega)
    rw [show (4*q+1)/2=2*q by omega] at d
    have sub : 2^(2*q)+1 ∣ N := by
      change _ ∣ 2^(6*q)+1
      rw [show 6*q=2*q*3 by omega, pow_mul 2 (2*q) 3]
      simpa only [one_pow] using (show Odd 3 by decide).nat_add_dvd_pow_add_pow (2^(2*q)) 1
    have large := (allRoots pr (d.trans sub) (by omega) (by omega)).2
    have := Nat.le_of_dvd (show 0 < 4*q+1-1 by omega) large
    omega
  have d13 : 13 ∣ N := thirteen_dvd_index (Nat.odd_iff.mpr oddq)
  have cond : (12*q+1).Prime → ¬7 ∣ 6*q+1 ∧ ¬13 ∣ 6*q+1 := by
    intro pr
    have d := prime_half_power pr (by omega)
    rw [show (12*q+1)/2=6*q by omega] at d
    have pm := mem pr (by omega) (by omega) d
    have m13 := mem (by decide : Nat.Prime 13) (by decide) (by decide) d13
    constructor
    · intro bad
      have t := only 7 (by decide) (by decide) (by decide) (12*q+1) pm 13 m13
        (show 7 ∣ 12*q+1+1 by omega) (by decide)
      omega
    · intro bad
      exact disjoint 13 (by decide) (by decide) (by decide) (d13.trans seed) (12*q+1) pm (by omega)
  obtain ⟨F, large, product, mod5, mod7⟩ := four_factors hq lo
  have factor (i : Fin 4) : F i ∣ N := by rw [show N=∏ j, F j from product.symm]; exact Finset.dvd_prod_of_mem F (Finset.mem_univ i)
  have forbidden (i : Fin 4) (h : F i % 3 = 2) (h5 : ¬5 ∣ F i) : False := by
    obtain ⟨r, hr, dr, c⟩ := exists_prime_mod3 (F i) h
    have := residue hr (dr.trans (factor i)) (by rintro rfl; exact h5 dr)
    omega
  have allowed : q%8=1 ∨ q%8=3 := by
    by_contra h
    rcases (show q%8=5 ∨ q%8=7 by omega) with t|t
    · have := mod5 t; exact forbidden 1 (by omega) (by omega)
    · have := mod7 t; exact forbidden 0 (by omega) (by omega)
  refine ⟨allowed, no4, cond, ?_⟩
  have pick (i : Fin 4) := fresh_prime (large i) (fun h => no25 (h.trans (factor i)))
    (fun h => sqfree 13 (by decide) (by decide) (by decide) (h.trans (factor i)))
  choose g prime divides ne5 ne13 using pick
  refine ⟨g, ?_, fun i => ⟨prime i, (divides i).trans (factor i), allRoots (prime i) ((divides i).trans (factor i)) (ne5 i) (ne13 i)⟩⟩
  intro i j same
  by_contra hne
  have pair : F i * F j ∣ N := by
    rw [show N=∏ l, F l from product.symm, ← Finset.prod_pair hne]
    exact Finset.prod_dvd_prod_of_subset _ _ F (Finset.subset_univ _)
  have ne2 : g i ≠ 2 := fun h => oddN (h ▸ (divides i).trans (factor i))
  exact sqfree (g i) (prime i) ne2 (ne5 i)
    ((mul_dvd_mul (divides i) (same ▸ divides j)).trans pair)

set_option maxRecDepth 8192 in
private theorem finite_cover {q : ℕ} (lo : 3449 < q) (hi : q ≤ 4200) (hq : q.Prime)
    (allowed : q%8=1 ∨ q%8=3) (no4 : ¬(4*q+1).Prime)
    (cond : (12*q+1).Prime → ¬7 ∣ 6*q+1 ∧ ¬13 ∣ 6*q+1) :
    q ∈ ([3467, 3491, 3539, 3547, 3593, 3617, 3643, 3659, 3673, 3691, 3697, 3761, 3779, 3803, 3833, 3851, 3881, 3889, 3923, 3929, 3931, 3947, 4001, 4003, 4019, 4027, 4049, 4051, 4073, 4091, 4099, 4129, 4139, 4153, 4177] : List ℕ) := by
  let candidates := (List.range' 3450 751).filter fun t =>
    ((t%8 == 1) || (t%8 == 3)) && (List.range' 2 63).all fun k => t%k != 0
  have membership : q ∈ candidates := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range'_1.mpr ⟨by omega, by omega⟩, ?_⟩
    apply Bool.and_eq_true_iff.mpr
    refine ⟨by simpa using allowed, List.all_eq_true.mpr ?_⟩
    intro k hk
    have bounds := List.mem_range'_1.mp hk
    have nd : ¬k ∣ q := by
      intro d
      rcases (Nat.dvd_prime hq).mp d with h|h <;> omega
    simpa using (show q%k ≠ 0 by omega)
  have table : candidates = [3457, 3467, 3491, 3499, 3529, 3539, 3547, 3571, 3593, 3617, 3643, 3659, 3673, 3691, 3697, 3739, 3761, 3769, 3779, 3793, 3803, 3833, 3851, 3881, 3889, 3907, 3923, 3929, 3931, 3947, 4001, 4003, 4019, 4027, 4049, 4051, 4057, 4073, 4091, 4099, 4129, 4139, 4153, 4177] := by decide +kernel
  rw [table] at membership
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at membership
  rcases membership with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (no4 (by norm_num)).elim
  · decide
  · decide
  · exact (no4 (by norm_num)).elim
  · exact ((cond (by norm_num)).1 (by decide)).elim
  · decide
  · decide
  · exact ((cond (by norm_num)).1 (by decide)).elim
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact (no4 (by norm_num)).elim
  · decide
  · exact (no4 (by norm_num)).elim
  · decide
  · exact (no4 (by norm_num)).elim
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact (no4 (by norm_num)).elim
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact (no4 (by norm_num)).elim
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

-- Lucas certificate for the seed prime used at q = 4129.
private theorem prime_475972655113 : Nat.Prime 475972655113 := by
  refine lucas_primality _ (13 : ZMod 475972655113) (by norm_num; reduce_mod_char) ?_
  intro q hq hd
  rw [show 475972655113-1 = ([2,2,2,3,3,3,503,1061,4129] : List ℕ).prod by decide] at hd
  obtain ⟨p,hp,dp⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp
  have pp : p.Prime := by rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have eq := (Nat.prime_dvd_prime_iff_eq hq pp).mp dp
  subst q
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num <;> reduce_mod_char <;> decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
/-- All prime indices in the interval immediately following the parent sieve are impossible. -/
theorem bounded_prime_exclusion {q n : ℕ} (hq : q.Prime) (lo : 3449 < q) (hi : q ≤ 4200)
    (hn : Erdos1052.IsUnitaryPerfect n)
    (core : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5) (he : n.factorization 5 = 4)
    (seed : 2^(6*q)+1 ∣ 2^(padicValNat 2 n)+1)
    (known : ∀ p ∈ ({7,13,79,157,313} : Finset ℕ), p ∣ n) : False := by
  obtain ⟨allowed, no4, cond, _⟩ := prime_cofactor_constraints hq lo hn core he seed
  have membership := finite_cover lo hi hq allowed no4 cond
  obtain ⟨ordinary, _, balance⟩ := setup hn core
  rw [he] at balance
  obtain ⟨child, root, unique, disjoint, _, square, _, _⟩ := facts ordinary (hK5 4) balance
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({5} : Finset ℕ))
  have away {p : ℕ} (h : p ≠ 5) : p ∉ ({5} : Finset ℕ) := by simpa using h
  have blocks : (2:ℕ)^(6*q) = (2^128)^((6*q)/128)*2^((6*q)%128) := by
    rw [←pow_mul, ←pow_add, Nat.div_add_mod]
  have start (p : ℕ) (hp : p.Prime) (large : 5 < p)
      (d : p ∣ (2^128)^((6*q)/128)*2^((6*q)%128)+1) : p ∈ P :=
    root p hp (by omega) (away (by omega)) ((show p ∣ 2^(6*q)+1 from blocks ▸ d).trans seed)
  have step (r : ℕ) (hr : r.Prime) (large : 5 < r) {p : ℕ} (pm : p ∈ P) (d : r ∣ p+1) : r ∈ P :=
    child r hr (by omega) (away (by omega)) p pm d
  have member {r : ℕ} (hr : r.Prime) (large : 5 < r) (d : r ∣ n) : r ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by omega, Nat.mem_primeFactors.mpr ⟨hr,d,hn.2.ne'⟩⟩, away (by omega)⟩
  have collision (r : ℕ) (hr : r.Prime) (large : 5 < r) {p u : ℕ} (pm : p ∈ P) (um : u ∈ P)
      (hne : p ≠ u) (d : r ∣ p+1) (e : r ∣ u+1) : False :=
    hne (unique r hr (by omega) (away (by omega)) p pm u um d e)
  have noSquare (r : ℕ) (hr : r.Prime) (r2 : r ≠ 2) (r5 : r ≠ 5) {p : ℕ} (pm : p ∈ P) (d : r*r ∣ p+1) : False :=
    square r hr r2 (away r5) p pm d
  have oddq : Odd q := Nat.odd_iff.mpr (hq.eq_two_or_odd.resolve_left (by omega))
  have d13 := (thirteen_dvd_index oddq).trans seed
  have m13 : 13 ∈ P := member (by norm_num) (by decide) (known 13 (by decide))
  have m157 : 157 ∈ P := member (by norm_num) (by decide) (known 157 (by decide))
  have m313 : 313 ∈ P := member (by norm_num) (by decide) (known 313 (by decide))
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at membership
  rcases membership with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- q = 3467
    have h0 := start 27737 (by norm_num) (by decide) (by decide)
    exact noSquare 3 (by norm_num) (by decide) (by decide) h0 (by decide)
  · -- q = 3491
    have h0 := start 69821 (by norm_num) (by decide) (by decide)
    exact noSquare 3 (by norm_num) (by decide) (by decide) h0 (by decide)
  · -- q = 3539
    have h0 := start 2491457 (by norm_num) (by decide) (by decide)
    have h1 := step 241 (by norm_num) (by decide) h0 (by decide)
    exact noSquare 11 (by norm_num) (by decide) (by decide) h1 (by decide)
  · -- q = 3547
    have h0 := start 18955169 (by norm_num) (by decide) (by decide)
    exact disjoint 13 (by decide) (by decide) (away (by decide)) d13 _ h0 (by decide)
  · -- q = 3593
    have h0 := start 71861 (by norm_num) (by decide) (by decide)
    exact collision 7 (by norm_num) (by decide) h0 m13 (by decide) (by decide) (by decide)
  · -- q = 3617
    have h0 := start 2336176897 (by norm_num) (by decide) (by decide)
    have h1 := step 106189859 (by norm_num) (by decide) h0 (by decide)
    exact noSquare 7 (by norm_num) (by decide) (by decide) h1 (by decide)
  · -- q = 3643
    have h0 := start 4153021 (by norm_num) (by decide) (by decide)
    have h1 := step 857 (by norm_num) (by decide) h0 (by decide)
    exact disjoint 13 (by decide) (by decide) (away (by decide)) d13 _ h1 (by decide)
  · -- q = 3659
    have h0 := start 18265729 (by norm_num) (by decide) (by decide)
    exact collision 7 (by norm_num) (by decide) h0 m13 (by decide) (by decide) (by decide)
  · -- q = 3673
    have h0 := start 187469921 (by norm_num) (by decide) (by decide)
    have h1 := step 179 (by norm_num) (by decide) h0 (by decide)
    exact noSquare 3 (by norm_num) (by decide) (by decide) h1 (by decide)
  · -- q = 3691
    have h0 := start 103349 (by norm_num) (by decide) (by decide)
    exact disjoint 13 (by decide) (by decide) (away (by decide)) d13 _ h0 (by decide)
  · -- q = 3697
    have h0 := start 621097 (by norm_num) (by decide) (by decide)
    exact collision 79 (by norm_num) (by decide) h0 m157 (by decide) (by decide) (by decide)
  · -- q = 3761
    have h0 := start 91211773 (by norm_num) (by decide) (by decide)
    have h1 := step 45605887 (by norm_num) (by decide) h0 (by decide)
    have h2 := step 44537 (by norm_num) (by decide) h1 (by decide)
    exact disjoint 13 (by decide) (by decide) (away (by decide)) d13 _ h2 (by decide)
  · -- q = 3779
    have h0 := start 166502741 (by norm_num) (by decide) (by decide)
    exact collision 7 (by norm_num) (by decide) h0 m13 (by decide) (by decide) (by decide)
  · -- q = 3803
    have h0 := start 93918889 (by norm_num) (by decide) (by decide)
    exact disjoint 13 (by decide) (by decide) (away (by decide)) d13 _ h0 (by decide)
  · -- q = 3833
    have h0 := start 20360897 (by norm_num) (by decide) (by decide)
    exact noSquare 3 (by norm_num) (by decide) (by decide) h0 (by decide)
  · -- q = 3851
    have h0 := start 30809 (by norm_num) (by decide) (by decide)
    exact disjoint 13 (by decide) (by decide) (away (by decide)) d13 _ h0 (by decide)
  · -- q = 3881
    have h0 := start 124193 (by norm_num) (by decide) (by decide)
    exact collision 7 (by norm_num) (by decide) h0 m13 (by decide) (by decide) (by decide)
  · -- q = 3889
    have h0 := start 93337 (by norm_num) (by decide) (by decide)
    exact collision 7 (by norm_num) (by decide) h0 m13 (by decide) (by decide) (by decide)
  · -- q = 3923
    have h0 := start 4315301 (by norm_num) (by decide) (by decide)
    exact collision 157 (by norm_num) (by decide) h0 m313 (by decide) (by decide) (by decide)
  · -- q = 3929
    have h0 := start 47149 (by norm_num) (by decide) (by decide)
    have h1 := step 41 (by norm_num) (by decide) h0 (by decide)
    exact collision 7 (by norm_num) (by decide) h1 m13 (by decide) (by decide) (by decide)
  · -- q = 3931
    have h0 := start 298757 (by norm_num) (by decide) (by decide)
    have h1 := step 17 (by norm_num) (by decide) h0 (by decide)
    exact noSquare 3 (by norm_num) (by decide) (by decide) h1 (by decide)
  · -- q = 3947
    have h0 := start 170368309 (by norm_num) (by decide) (by decide)
    exact collision 7 (by norm_num) (by decide) h0 m13 (by decide) (by decide) (by decide)

  · -- q = 4001
    have h0 := start 4113029 (by norm_num) (by decide) (by decide)
    have h1 := step 71 (by norm_num) (by decide) h0 (by decide)
    exact noSquare 3 (by norm_num) (by decide) (by decide) h1 (by decide)
  · -- q = 4003
    have h0 := start 624469 (by norm_num) (by decide) (by decide)
    exact collision 7 (by norm_num) (by decide) h0 m13 (by decide) (by decide) (by decide)
  · -- q = 4019
    have h0 := start 96457 (by norm_num) (by decide) (by decide)
    have h1 := step 17 (by norm_num) (by decide) h0 (by decide)
    exact noSquare 3 (by norm_num) (by decide) (by decide) h1 (by decide)
  · -- q = 4027
    have h0 := start 11130629 (by norm_num) (by decide) (by decide)
    exact collision 7 (by norm_num) (by decide) h0 m13 (by decide) (by decide) (by decide)
  · -- q = 4049
    have h0 := start 4081393 (by norm_num) (by decide) (by decide)
    have h1 := step 17 (by norm_num) (by decide) h0 (by decide)
    exact noSquare 3 (by norm_num) (by decide) (by decide) h1 (by decide)
  · -- q = 4051
    have h0 := start 388897 (by norm_num) (by decide) (by decide)
    have h1 := step 337 (by norm_num) (by decide) h0 (by decide)
    exact disjoint 13 (by decide) (by decide) (away (by decide)) d13 _ h1 (by decide)
  · -- q = 4073
    have h0 := start 305817133 (by norm_num) (by decide) (by decide)
    exact collision 7 (by norm_num) (by decide) h0 m13 (by decide) (by decide) (by decide)
  · -- q = 4091
    have h0 := start 32842549 (by norm_num) (by decide) (by decide)
    exact disjoint 13 (by decide) (by decide) (away (by decide)) d13 _ h0 (by decide)
  · -- q = 4099
    have h0 := start 98377 (by norm_num) (by decide) (by decide)
    exact collision 7 (by norm_num) (by decide) h0 m13 (by decide) (by decide) (by decide)

  · -- q = 4129
    have h0 := start 475972655113 prime_475972655113 (by decide) (by decide)
    have h1 := step 211 (by norm_num) (by decide) h0 (by decide)
    have h2 := step 53 (by norm_num) (by decide) h1 (by decide)
    exact noSquare 3 (by decide) (by decide) (by decide) h2 (by decide)
  · -- q = 4139
    have h0 := start 1589377 (by norm_num) (by decide) (by decide)
    exact collision 7 (by decide) (by decide) h0 m13 (by decide) (by decide) (by decide)
  · -- q = 4153. Two distinct successors would both supply the ordinary prime 3.
    have h0 := start 50932393 (by norm_num) (by decide) (by decide)
    have h1 := step 25466197 (by norm_num) (by decide) h0 (by decide)
    have h23 := step 23 (by norm_num) (by decide) h1 (by decide)
    have h47 := step 47 (by norm_num) (by decide) h1 (by decide)
    exact (by decide : 23 ≠ 47) (unique 3 (by decide) (by decide) (by decide) 23 h23 47 h47 (by decide) (by decide))
  · -- q = 4177
    have h0 := start 150373 (by norm_num) (by decide) (by decide)
    exact collision 7 (by decide) (by decide) h0 m13 (by decide) (by decide) (by decide)

private theorem successor_restrictions {n r m : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (core : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5) (he : n.factorization 5 = 4)
    (known : ∀ p ∈ ({7,13,79,157,313} : Finset ℕ), p ∣ n)
    (d13 : 13 ∣ 2^padicValNat 2 n+1) (pr : r.Prime) (big : 313 < r)
    (dr : r ∣ 2^padicValNat 2 n+1) (dm : m ∣ r+1) : ((∀ p ∈ ({7,13,79,157,313} : Finset ℕ), ¬p ∣ m) ∧
      ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → ¬p^2 ∣ m) := by
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({5} : Finset ℕ))
  obtain ⟨ordinary, _, balance⟩ := setup hn core
  rw [he] at balance
  obtain ⟨_,root,only,disjoint,_,square,_,kernel⟩ := facts ordinary (hK5 4) balance
  have mem := root _ pr (by omega) (by simpa using (show r ≠ 5 by omega)) dr
  have member (p : ℕ) (hp : p.Prime) (big : 5 < p) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by omega,Nat.mem_primeFactors.mpr ⟨hp,hd,hn.2.ne'⟩⟩,
      by simpa using (show p ≠ 5 by omega)⟩
  have clash {s t : ℕ} (hs : s.Prime) (s2 : s ≠ 2) (s5 : s ≠ 5) (ht : t ∈ P)
      (diff : r ≠ t) (st : s ∣ t+1) : ¬s ∣ m := fun bad =>
    diff (only s hs s2 (by simpa using s5) _ mem t ht (bad.trans dm) st)
  constructor
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact clash (by decide) (by decide) (by decide)
        (member 13 (by decide) (by decide) (known 13 (by decide))) (by omega) (by decide)
    · exact fun bad => disjoint 13 (by decide) (by decide) (by decide) d13 _ mem (bad.trans dm)
    · exact clash (by norm_num) (by decide) (by decide)
        (member 157 (by norm_num) (by decide) (known 157 (by decide))) (by omega) (by decide)
    · exact clash (by norm_num) (by decide) (by decide)
        (member 313 (by norm_num) (by decide) (known 313 (by decide))) (by omega) (by decide)
    · exact fun bad => kernel 313 (by norm_num) (by decide) (by decide) (by decide) _ mem (bad.trans dm)
  · intro p hp p2 p5 bad
    exact square p hp p2 (by simpa using p5) _ mem (by simpa only [pow_two] using bad.trans dm)


private theorem euler_successor {q n : ℕ} (hq : q.Prime) (lo : 3449 < q)
    (hn : Erdos1052.IsUnitaryPerfect n)
    (core : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5) (he : n.factorization 5 = 4)
    (seed : 2^(6*q)+1 ∣ 2^padicValNat 2 n+1)
    (known : ∀ p ∈ ({7,13,79,157,313} : Finset ℕ), p ∣ n)
    (pr : (12*q+1).Prime) : ((∀ p ∈ ({7,13,79,157,313} : Finset ℕ), ¬p ∣ (6*q+1)) ∧
      ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → ¬p^2 ∣ (6*q+1)) := by
  have oddq := hq.eq_two_or_odd.resolve_left (by omega)
  have d := prime_half_power pr (by omega)
  rw [show (12*q+1)/2=6*q by omega] at d
  exact successor_restrictions hn core he known ((thirteen_dvd_index (Nat.odd_iff.mpr oddq)).trans seed)
    pr (by omega) (d.trans seed) ⟨2, by ring⟩

private theorem four_branches {q n : ℕ} (hq : q.Prime) (lo : 3449 < q)
    (hn : Erdos1052.IsUnitaryPerfect n)
    (core : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5) (he : n.factorization 5 = 4)
    (seed : 2^(6*q)+1 ∣ 2^padicValNat 2 n+1)
    (known : ∀ p ∈ ({7,13,79,157,313} : Finset ℕ), p ∣ n)
    (roots : ∃ r : Fin 4 → ℕ, Function.Injective r ∧
      ∀ i, (r i).Prime ∧ r i ∣ 2^(6*q)+1 ∧ r i ∣ n ∧ 12*q ∣ r i-1) :
    (∃ r s : Fin 4 → ℕ, Function.Injective r ∧ Function.Injective s ∧
    ∀ i, (r i).Prime ∧ (r i) ∣ 2^(6*q)+1 ∧ (r i) ∣ 2^padicValNat 2 n+1 ∧
      (r i) ∣ n ∧ 12*q ∣ (r i)-1 ∧ orderOf (-64 : ZMod (r i)) = q ∧
      (s i).Prime ∧ (s i) ≠ 2 ∧ (s i) ≠ 5 ∧ (s i) ∣ ((r i)+1)/2 ∧
      (s i) < (r i) ∧ (s i) ∣ n ∧ (¬(s i) ∣ 2^padicValNat 2 n+1) ∧
      (∀ p ∈ ({7,13,79,157,313} : Finset ℕ), ¬p ∣ ((r i)+1)/2)) := by
  obtain ⟨r, inj, spec⟩ := roots
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({5} : Finset ℕ))
  obtain ⟨ordinary, _, balance⟩ := setup hn core
  rw [he] at balance
  obtain ⟨_, _, unique, disjoint, _⟩ := facts ordinary (hK5 4) balance
  have nz := hn.2.ne'
  have size (i : Fin 4) : 1250 < r i := by
    have h := Nat.le_of_dvd (show 0 < r i-1 by have := (spec i).1.two_le; omega) (spec i).2.2.2
    omega
  have mem (i : Fin 4) : r i ∈ P := by
    have := size i
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by omega,
      Nat.mem_primeFactors.mpr ⟨(spec i).1,(spec i).2.2.1,nz⟩⟩, by simpa using (show r i ≠ 5 by omega)⟩
  have half (i : Fin 4) : 2*((r i+1)/2) = r i+1 ∧ ¬2 ∣ (r i+1)/2 := by
    have d4 : 4 ∣ r i-1 := (show 4 ∣ 12*q from ⟨3*q, by ring⟩).trans (spec i).2.2.2
    have := size i
    omega
  have fits (i : Fin 4) : (r i+1)/2 ∣ n := by
    have hpr := (spec i).1
    have hrd := (spec i).2.2.1
    have hpos := hpr.factorization_pos_of_dvd nz hrd
    have := size i
    have hsmall : ¬2 ≤ n.factorization (r i) := by
      intro d
      exact (show r i ≠ 5 by omega) ((core _).mp
        ⟨hpr, by omega, (hpr.pow_dvd_iff_le_factorization nz).mpr d⟩)
    have e : n.factorization (r i) = 1 := by omega
    have hprod := Finset.dvd_prod_of_mem (fun p => 1+p^n.factorization p)
      (Nat.mem_primeFactors.mpr ⟨hpr,hrd,nz⟩)
    rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn, e, pow_one, Nat.add_comm 1,
      ← (half i).1] at hprod
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hprod
  have pick (i : Fin 4) : ∃ s : ℕ, s.Prime ∧ s ≠ 2 ∧ s ≠ 5 ∧ s ∣ (r i+1)/2 := by
    by_contra! onlyFive
    have small : (r i+1)/2 ∣ 5^4 := by
      apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2
      intro s k hs hsk
      by_cases h : k=0
      · simp [h]
      have d := (dvd_pow_self s h).trans hsk
      have h2 : s ≠ 2 := fun e => (half i).2 (e ▸ d)
      have h5 : s = 5 := by by_contra ne; exact onlyFive s hs h2 ne d
      subst s
      apply pow_dvd_pow
      have hle := (hs.pow_dvd_iff_le_factorization nz).mp (hsk.trans (fits i))
      omega
    have := Nat.le_of_dvd (by decide : 0 < 5^4) small
    have := size i
    omega
  choose s prime ne2 ne5 divides using pick
  have succD (i : Fin 4) : s i ∣ r i+1 := (half i).1 ▸ (divides i).trans (dvd_mul_left _ 2)
  have away (i : Fin 4) : s i ∉ ({5} : Finset ℕ) := by simpa using ne5 i
  refine ⟨r,s,inj,?_,?_⟩
  · intro i j h
    exact inj (unique _ (prime i) (ne2 i) (away i) _ (mem i) _ (mem j) (succD i) (h ▸ succD j))
  · intro i
    obtain ⟨pr, dr, dn, modq⟩ := spec i
    have z := size i
    have le := Nat.le_of_dvd (show 0 < (r i+1)/2 by omega) (divides i)
    exact ⟨pr,dr,dr.trans seed,dn,modq,(seed_order hq (by omega) pr dr (by omega) (by omega)).1,
      prime i,ne2 i,ne5 i,divides i,by omega,(divides i).trans (fits i),
      fun e => disjoint _ (prime i) (ne2 i) (away i) e _ (mem i) (succD i),
      (successor_restrictions hn core he known
        ((thirteen_dvd_index (Nat.odd_iff.mpr (hq.eq_two_or_odd.resolve_left (by omega)))).trans seed)
        pr (by omega) (dr.trans seed) (by exact ⟨2, by have h := (half i).1; omega⟩)).1⟩

/-- The prime-index sieve holds throughout the odd cofactor, including for
indices dividing a composite cofactor. -/
theorem prime_index_constraints {n t q : ℕ} (hq : q.Prime) (lo : 3449 < q)
    (hn : Erdos1052.IsUnitaryPerfect n)
    (core : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5) (he : n.factorization 5 = 4)
    (ha : padicValNat 2 n = 6*t) (oddt : Odd t) (d : q ∣ t)
    (known : ∀ p ∈ ({7,13,79,157,313} : Finset ℕ), p ∣ n) :
    4200 < q ∧ (q%8=1 ∨ q%8=3) ∧ ¬(4*q+1).Prime ∧
    ((12*q+1).Prime → ((∀ p ∈ ({7,13,79,157,313} : Finset ℕ), ¬p ∣ (6*q+1)) ∧
      ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → ¬p^2 ∣ (6*q+1))) ∧ (∃ r s : Fin 4 → ℕ, Function.Injective r ∧ Function.Injective s ∧
    ∀ i, (r i).Prime ∧ (r i) ∣ 2^(6*q)+1 ∧ (r i) ∣ 2^padicValNat 2 n+1 ∧
      (r i) ∣ n ∧ 12*q ∣ (r i)-1 ∧ orderOf (-64 : ZMod (r i)) = q ∧
      (s i).Prime ∧ (s i) ≠ 2 ∧ (s i) ≠ 5 ∧ (s i) ∣ ((r i)+1)/2 ∧
      (s i) < (r i) ∧ (s i) ∣ n ∧ (¬(s i) ∣ 2^padicValNat 2 n+1) ∧
      (∀ p ∈ ({7,13,79,157,313} : Finset ℕ), ¬p ∣ ((r i)+1)/2)) := by
  obtain ⟨k, hk⟩ := d
  have oddk : Odd k := (Nat.odd_mul.mp (hk ▸ oddt : Odd (q*k))).2
  have seed : 2^(6*q)+1 ∣ 2^padicValNat 2 n+1 := by
    rw [ha,hk,←Nat.mul_assoc,pow_mul 2 (6*q) k]
    simpa only [one_pow] using oddk.nat_add_dvd_pow_add_pow (2^(6*q)) 1
  have cutoff : 4200 < q := by
    by_contra! near
    exact bounded_prime_exclusion hq lo near hn core he seed known
  obtain ⟨mod8, no4, _, roots⟩ := prime_cofactor_constraints hq lo hn core he seed
  exact ⟨cutoff,mod8,no4,euler_successor hq lo hn core he seed known,
    four_branches hq lo hn core he seed known roots⟩

/-- Each distinct prime factor of the cofactor contributes eight distinct
ordinary primes beyond the five with fixed sources. -/
theorem eight_per_index {n t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (core : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5) (he : n.factorization 5 = 4)
    (known : ∀ p ∈ ({7,13,79,157,313} : Finset ℕ), p ∣ n)
    (ha : padicValNat 2 n = 6*t) (oddt : Odd t)
    (allLarge : ∀ q ∈ t.primeFactors, 3449 < q) :
    8*t.primeFactors.card+5 ≤ ((n.primeFactors.erase 2).erase 5).card := by
  classical
  let I := ↥t.primeFactors × Fin 4
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({5} : Finset ℕ))
  obtain ⟨ordP,_,bal⟩ := setup hn core
  rw [he] at bal
  obtain ⟨_,_,unique,_⟩ := facts ordP (hK5 4) bal
  have branches (q : ↥t.primeFactors) :=
    prime_index_constraints (Nat.prime_of_mem_primeFactors q.2) (allLarge q q.2)
      hn core he ha oddt (Nat.dvd_of_mem_primeFactors q.2) known
  choose r s injR _ edges using fun q : ↥t.primeFactors => (branches q).2.2.2.2
  let R (x : I) := r x.1 x.2
  let S (x : I) := s x.1 x.2
  have edge (x : I) : (R x).Prime ∧ (R x) ∣ 2^(6*x.1.val)+1 ∧ (R x) ∣ 2^padicValNat 2 n+1 ∧
      (R x) ∣ n ∧ 12*x.1.val ∣ (R x)-1 ∧ orderOf (-64 : ZMod (R x)) = x.1.val ∧
      (S x).Prime ∧ (S x) ≠ 2 ∧ (S x) ≠ 5 ∧ (S x) ∣ ((R x)+1)/2 ∧
      (S x) < (R x) ∧ (S x) ∣ n ∧ (¬(S x) ∣ 2^padicValNat 2 n+1) ∧
      (∀ p ∈ ({7,13,79,157,313} : Finset ℕ), ¬p ∣ ((R x)+1)/2) := edges x.1 x.2
  choose rootPrime _ binarySeed rootDvd progression order childPrime childNeTwo childNeFive
    half _ childDvd childOutside restricted using edge
  have size (x : I) : 313 < R x := by
    have pr := (rootPrime x).two_le
    have := Nat.le_of_dvd (show 0 < R x-1 by omega) (progression x)
    have := (branches x.1).1
    omega
  have ir : Function.Injective R := by
    rintro ⟨q,i⟩ ⟨p,j⟩ eq
    have qo := order (q,i)
    have po := order (p,j)
    have same : q = p := Subtype.ext (qo.symm.trans ((congrArg (fun d : ℕ => orderOf (-64 : ZMod d)) eq).trans po))
    subst p
    exact Prod.ext rfl (injR q eq)
  have rm (x : I) : R x ∈ P := by
    have := size x
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by omega,
      Nat.mem_primeFactors.mpr ⟨(rootPrime x),(rootDvd x),hn.2.ne'⟩⟩,
      by simpa using (show R x ≠ 5 by omega)⟩
  have succD (x : I) : S x ∣ R x+1 := by
    have := size x
    have := (rootPrime x).eq_two_or_odd.resolve_left (by omega)
    exact (show 2*((R x+1)/2)=R x+1 by omega) ▸ (half x).trans (dvd_mul_left _ 2)
  have is' : Function.Injective S := by
    intro x y eq
    exact ir (unique _ (childPrime x) (childNeTwo x) (by simpa using (childNeFive x))
      _ (rm x) _ (rm y) (succD x) (eq ▸ succD y))
  have sep (x y : I) : R x ≠ S y := fun eq => (childOutside y) (eq ▸ (binarySeed x))
  let A := (n.primeFactors.erase 2).erase 5
  let B : Finset ℕ := {7,13,79,157,313}
  have into {p : ℕ} (hp : p.Prime) (p2 : p ≠ 2) (p5 : p ≠ 5) (d : p ∣ n) : p ∈ A :=
    Finset.mem_erase.mpr ⟨p5,Finset.mem_erase.mpr ⟨p2,Nat.mem_primeFactors.mpr ⟨hp,d,hn.2.ne'⟩⟩⟩
  have outside (x : I) : R x ∉ B := by
    have := size x
    simp only [B,Finset.mem_insert,Finset.mem_singleton]
    omega
  let f : I ⊕ I → ↥(A \ B) := Sum.elim
    (fun x => ⟨R x,Finset.mem_sdiff.mpr ⟨into (rootPrime x) (by have := size x; omega)
      (by have := size x; omega) (rootDvd x), outside x⟩⟩)
    (fun x => ⟨S x,Finset.mem_sdiff.mpr ⟨into (childPrime x) (childNeTwo x)
      (childNeFive x) (childDvd x),fun h => (restricted x) _ h (half x)⟩⟩)
  have fi : Function.Injective f := by
    intro x y eq
    have h := congrArg Subtype.val eq
    rcases x with x|x <;> rcases y with y|y
    · exact congrArg Sum.inl (ir h)
    · exact (sep x y h).elim
    · exact (sep y x h.symm).elim
    · exact congrArg Sum.inr (is' h)
  have card := Fintype.card_le_of_injective f fi
  have incl : B ⊆ A := by
    intro p hp
    have prop : p.Prime ∧ p ≠ 2 ∧ p ≠ 5 := by
      simp only [B,Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl <;> norm_num
    exact into prop.1 prop.2.1 prop.2.2 (known p hp)
  have fixed := Finset.card_sdiff_add_card_eq_card incl
  have cardB : B.card = 5 := by decide
  simp only [I,Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] at card
  change 8*t.primeFactors.card+5 ≤ A.card
  omega


/-- Remaining prime cofactors carry four disjoint edges and at least thirteen ordinary primes. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    (∀ p ∈ ({7,13,79,157,313} : Finset ℕ), p ∣ n) →
    q.Prime → 4200 < q → padicValNat 2 n = 6*q →
    (q%8=1 ∨ q%8=3) → ¬(4*q+1).Prime →
    ((12*q+1).Prime → ((∀ p ∈ ({7,13,79,157,313} : Finset ℕ), ¬p ∣ (6*q+1)) ∧
      ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → ¬p^2 ∣ (6*q+1))) →
    (∃ r s : Fin 4 → ℕ, Function.Injective r ∧ Function.Injective s ∧
    ∀ i, (r i).Prime ∧ (r i) ∣ 2^(6*q)+1 ∧ (r i) ∣ 2^padicValNat 2 n+1 ∧
      (r i) ∣ n ∧ 12*q ∣ (r i)-1 ∧ orderOf (-64 : ZMod (r i)) = q ∧
      (s i).Prime ∧ (s i) ≠ 2 ∧ (s i) ≠ 5 ∧ (s i) ∣ ((r i)+1)/2 ∧
      (s i) < (r i) ∧ (s i) ∣ n ∧ (¬(s i) ∣ 2^padicValNat 2 n+1) ∧
      (∀ p ∈ ({7,13,79,157,313} : Finset ℕ), ¬p ∣ ((r i)+1)/2)) → 13 ≤ ((n.primeFactors.erase 2).erase 5).card →
    padicValNat 2 n ≤ A

/-- In the composite case the sieve applies to every prime index simultaneously. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    padicValNat 2 n % 12 = 6 → padicValNat 2 n % 36 ≠ 18 → 3606 ≤ padicValNat 2 n →
    (∀ p ∈ ({7,13,79,157,313} : Finset ℕ), p ∣ n) →
    (∀ q : ℕ, q.Prime → q ∣ padicValNat 2 n → q=2 ∨ q=3 ∨ 601 ≤ q) →
    ¬15 ∣ padicValNat 2 n → ¬25 ∣ padicValNat 2 n → ¬27 ∣ padicValNat 2 n →
    (∀ q, q.Prime → 7 ≤ q → q ≤ 3449 → ¬q ∣ padicValNat 2 n) →
    (∃ u v : ℕ, u.Prime ∧ 4200 < u ∧ u ≤ v ∧ padicValNat 2 n = 6*(u*v)) →
    (∀ q, q.Prime → q ∣ padicValNat 2 n / 6 →
      4200 < q ∧ (q%8=1 ∨ q%8=3) ∧ ¬(4*q+1).Prime ∧
      ((12*q+1).Prime → ((∀ p ∈ ({7,13,79,157,313} : Finset ℕ), ¬p ∣ (6*q+1)) ∧
      ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → ¬p^2 ∣ (6*q+1)))) →
    8*(padicValNat 2 n / 6).primeFactors.card+5 ≤ ((n.primeFactors.erase 2).erase 5).card →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  rintro ⟨A, primeCase⟩ ⟨B, compositeCase⟩
  refine ⟨max A B, ?_⟩
  intro n hn core he h12 h36 lower known small h15 h25 h27 sieve
  let a := padicValNat 2 n
  let t := a/6
  have ha : padicValNat 2 n = 6*t := by dsimp [t,a]; omega
  have ht : 1 < t := by omega
  have large {r : ℕ} (hr : r.Prime) (d : r ∣ t) : 3449 < r := by
    have da : r ∣ padicValNat 2 n := ha ▸ d.trans (dvd_mul_left t 6)
    rcases small r hr da with rfl|rfl|far
    · omega
    · omega
    · by_contra! near
      exact sieve r hr (by omega) near da
  have oddt : Odd t := Nat.odd_iff.mpr (by omega)
  have restrict (q : ℕ) (hq : q.Prime) (d : q ∣ t) :=
    prime_index_constraints hq (large hq d) hn core he ha oddt d known
  have count := eight_per_index hn core he known ha oddt
    (fun q hq => large (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq))
  by_cases prime : t.Prime
  · obtain ⟨cutoff, mod8, no4, cond, branches⟩ := restrict t prime (dvd_refl t)
    exact (primeCase n t hn core he known prime cutoff ha mod8 no4 cond branches
      (by simpa [prime.primeFactors] using count)).trans (le_max_left A B)
  · let u := t.minFac
    have pu : u.Prime := Nat.minFac_prime (by omega)
    have du : u ∣ t := Nat.minFac_dvd _
    obtain ⟨v, hv⟩ := du
    have v2 : 2 ≤ v := by
      by_contra! h
      rcases (show v=0 ∨ v=1 by omega) with h|h
      · simp [h] at hv; omega
      · have := hv; rw [h, mul_one] at this; exact prime (this ▸ pu)
    have uv : u ≤ v := Nat.minFac_le_of_dvd v2 (hv ▸ dvd_mul_left v u)
    exact (compositeCase n hn core he h12 h36 lower known small h15 h25 h27 sieve
      ⟨u,v,pu,(restrict u pu (Nat.minFac_dvd t)).1,uv,ha.trans (congrArg (6*·) hv)⟩ (fun q hq d => by
        obtain ⟨cutoff,mod8,no4,cond,_⟩ := restrict q hq d
        exact ⟨cutoff,mod8,no4,cond⟩) count).trans (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
