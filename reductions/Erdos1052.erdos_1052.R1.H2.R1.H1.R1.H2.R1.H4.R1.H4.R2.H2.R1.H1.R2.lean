import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R2.H2.R1.H1.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R2.H2.R1.H1
-- Credit: @yuka30240

/-!
# Prime factors of the binary exponent and primes supplying eleven

For a divisor W of the binary seed, follow the odd prime factors of W and of
their successors, stopping at eleven. If no successor supplies eleven,
cancelling the resulting set of simple primes leaves a pure power of two.

Applied to 4^r + 1, a pure power would give a squarefree-odd-part balance
excluded by Graham's bound. Applied to the quotient of two successive
shifted powers, a pure power forces the abundance of its prime factors and
their descendants into a narrow interval. The Mersenne primes at the ends
of these paths cannot give the required lower bound when the smaller
binary exponent b is two modulo six and exceeds two.

For a prime power r^(2k+1) dividing half the binary exponent, the k
quotients at lower indices r^2, r^4, ..., r^(2k) have disjoint descendants.
Each therefore requires a distinct ordinary prime t with 11 dividing t+1.
The two open estimates concern the least starting prime at index r and
the number of such suppliers in a single prime-power tower.

The proof uses the unitary product balance and path estimate in the
merged ancestor reductions, including the squarefree case of Graham's
bound formalized by @adammcarter.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1_H1_R2

open scoped BigOperators Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one prime_dvd_prime_pow two_pow_of_no_odd_prime
   path_bound B_step one_add_le_B exists_child two_mul_le tail_bound)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem positive_product {T : Finset ℕ} (hp : ∀ q ∈ T, q.Prime) :
    0 < T.prod id := Finset.prod_pos fun q h => (hp q h).pos

private theorem successor_product_ge (T : Finset ℕ) : T.prod id ≤ T.prod Nat.succ :=
  Finset.prod_le_prod' fun p _ => Nat.le_succ p

/-- The global balance makes the abundance of every subset strictly less than two. -/
private theorem abundance_lt_two {a e : ℕ} {P T : Finset ℕ}
    (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (sub : T ⊆ P)
    (E : (2 ^ a + 1) * (1 + 11 ^ e) * P.prod Nat.succ =
      2 ^ (a + 1) * 11 ^ e * P.prod id) :
    T.prod Nat.succ < 2 * T.prod id := by
  have pp := positive_product (fun p hp => (pr p hp).1)
  have all : P.prod Nat.succ < 2 * P.prod id := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2 ^ a * 11 ^ e)
    calc
      (2 ^ a * 11 ^ e) * P.prod Nat.succ <
          ((2 ^ a + 1) * (1 + 11 ^ e)) * P.prod Nat.succ := by
        have h : 2 ^ a * 11 ^ e < (2 ^ a + 1) * (1 + 11 ^ e) := by
          nlinarith only [show 0 < 2 ^ a from Nat.two_pow_pos a, show 0 < 11 ^ e by positivity]
        exact Nat.mul_lt_mul_of_pos_right h (pp.trans_le (successor_product_ge P))
      _ = _ := by rw [E, pow_succ]; ring
  have s := Finset.prod_sdiff (f := Nat.succ) sub
  have t := Finset.prod_sdiff (f := (id : ℕ → ℕ)) sub
  rw [← s, ← t] at all
  apply Nat.lt_of_mul_lt_mul_left (a := (P \ T).prod id)
  calc
    (P \ T).prod id * T.prod Nat.succ ≤ (P \ T).prod Nat.succ * T.prod Nat.succ :=
      Nat.mul_le_mul_right _ (successor_product_ge _)
    _ < _ := by simpa only [Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm] using all

/-- The ordinary prime descendants of a seed factor lie in the global simple support. -/
private theorem reachable_mem {P : Finset ℕ} {W q : ℕ}
    (root : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ W → q ∈ P)
    (child : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → ∀ p ∈ P, q ∣ p + 1 → q ∈ P)
    (pos : 0 < W)
    (path : Relation.TransGen (fun p q : ℕ => q.Prime ∧ q ≠ 2 ∧ q ≠ 11 ∧ q ∣ p + 1)
      (W - 1) q) : q ∈ P := by
  induction path with
  | single h =>
    obtain ⟨hp,h2,h11,hd⟩ := h
    exact root _ hp h2 h11 (by simpa [Nat.sub_add_cancel pos] using hd)
  | tail _ h ih => exact child _ h.1 h.2.1 h.2.2.1 _ ih h.2.2.2

/-- Cutting out a seed and its descendants gives an exact dyadic balance if
none of these factors supplies eleven. -/
private theorem dry_balance {a e W : ℕ} {P : Finset ℕ}
    (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (no11 : 11 ∉ P)
    (E : (2 ^ a + 1) * (1 + 11 ^ e) * P.prod Nat.succ =
      2 ^ (a + 1) * 11 ^ e * P.prod id)
    (wdiv : W ∣ 2 ^ a + 1) (w11 : ¬ 11 ∣ W)
    (dry : ∀ p : ℕ, Relation.TransGen
      (fun u v : ℕ => v.Prime ∧ v ≠ 2 ∧ v ≠ 11 ∧ v ∣ u + 1) (W-1) p → ¬11 ∣ p+1) :
    ∃ (T : Finset ℕ) (k : ℕ), T ⊆ P ∧
      W * T.prod Nat.succ = 2 ^ k * T.prod id := by
  classical
  obtain ⟨child,root,_,_,_,_,_,_⟩ := facts pr (prime_dvd_prime_pow (by decide : Nat.Prime 11)) E
  have pos : 0 < W := Nat.pos_of_dvd_of_pos wdiv (by positivity)
  let edge (u v : ℕ) := v.Prime ∧ v ≠ 2 ∧ v ≠ 11 ∧ v ∣ u+1
  let T := P.filter (Relation.TransGen edge (W-1))
  have sub : T ⊆ P := Finset.filter_subset _ _
  have mem (p : ℕ) : p ∈ T ↔ Relation.TransGen edge (W-1) p := by
    refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨?_,h⟩⟩
    exact reachable_mem (fun q hp q2 q11 hd => root q hp q2 (by simpa using q11) (hd.trans wdiv))
      (fun q hp q2 q11 => child q hp q2 (by simpa using q11)) pos h
  let L := W * T.prod Nat.succ
  have supports (p : ℕ) (hp : p ∈ P) : p ∈ T ↔ p ∣ L := by
    have p11 : p ≠ 11 := fun eq => no11 (eq ▸ hp)
    constructor
    · intro h
      cases (mem p).mp h with
      | single hit =>
        exact dvd_mul_of_dvd_left (by simpa [Nat.sub_add_cancel pos] using hit.2.2.2 : p ∣ W) _
      | @tail r _ path hit =>
        exact dvd_mul_of_dvd_right (hit.2.2.2.trans (Finset.dvd_prod_of_mem Nat.succ ((mem r).mpr path))) _
    · intro hd
      apply (mem p).mpr
      rcases (pr p hp).1.dvd_mul.mp hd with hit | hit
      · exact .single ⟨(pr p hp).1, (pr p hp).2, p11, by simpa [Nat.sub_add_cancel pos] using hit⟩
      · obtain ⟨r,hr,hit⟩ := (Prime.dvd_finsetProd_iff (pr p hp).1.prime _).mp hit
        exact ((mem r).mp hr).tail ⟨(pr p hp).1, (pr p hp).2, p11, hit⟩
  have tp := positive_product (fun p hp => (pr p (sub hp)).1)
  have lp : 0 < L := Nat.mul_pos pos (tp.trans_le (successor_product_ge T))
  have prodDvd : T.prod id ∣ L := Finset.prod_primes_dvd L
    (fun p hp => (pr p (sub hp)).1.prime) (fun p hp => (supports p (sub hp)).mp hp)
  obtain ⟨v,hv⟩ := prodDvd
  have cop : Nat.Coprime L ((P \ T).prod id) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p h
    obtain ⟨hp,ht⟩ := Finset.mem_sdiff.mp h
    exact ((pr p hp).1.coprime_iff_not_dvd.mpr fun hit => ht ((supports p hp).mpr hit)).symm
  have body : L ∣ 2 ^ (a+1) * 11 ^ e * P.prod id := by
    rw [← E]
    exact mul_dvd_mul (wdiv.trans (dvd_mul_right _ _))
      (Finset.prod_dvd_prod_of_subset _ _ _ sub)
  have vd : v ∣ 2 ^ (a+1) * 11 ^ e := by
    rw [hv, ← Finset.prod_sdiff (f := (id : ℕ → ℕ)) sub] at body
    have shifted : T.prod id * v ∣ T.prod id * ((2 ^ (a+1) * 11 ^ e) * (P \ T).prod id) := by
      simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using body
    have vc : Nat.Coprime v ((P \ T).prod id) := cop.coprime_dvd_left (hv ▸ dvd_mul_left _ _)
    exact vc.dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_left tp shifted)
  have l11 : ¬ 11 ∣ L := by
    intro hd
    rcases (show Nat.Prime 11 by decide).dvd_mul.mp hd with h | h
    · exact w11 h
    · obtain ⟨p,hp,h⟩ := (Prime.dvd_finsetProd_iff (by decide : Nat.Prime 11).prime _).mp h
      exact dry p ((mem p).mp hp) h
  obtain ⟨k,hk⟩ := two_pow_of_no_odd_prime (M := v) (fun q pq q2 hq => by
    rcases pq.dvd_mul.mp (hq.trans vd) with h | h
    · exact q2 ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp (pq.dvd_of_dvd_pow h))
    · have eq := (Nat.prime_dvd_prime_iff_eq pq (by decide : Nat.Prime 11)).mp (pq.dvd_of_dvd_pow h)
      subst q
      exact l11 (hq.trans (hv ▸ dvd_mul_left _ _)))
  exact ⟨T,k,sub,by simpa only [L, hk, Nat.mul_comm] using hv⟩

/-- There is at most one power of two in the half-open interval [w,2w). -/
private theorem dyadic_unique {w k j : ℕ} (hk : w ≤ 2 ^ k) (hk' : 2 ^ k < 2*w)
    (hj : w ≤ 2 ^ j) (hj' : 2 ^ j < 2*w) : k = j := by
  rcases lt_trichotomy k j with lt | eq | gt
  · have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+1 ≤ j from lt)
    rw [pow_succ] at h
    omega
  · exact eq
  · have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show j+1 ≤ k from gt)
    rw [pow_succ] at h
    omega

private theorem cut_interval {a e W k : ℕ} {P T : Finset ℕ}
    (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (sub : T ⊆ P) (hw : 0 < W)
    (E : (2 ^ a + 1) * (1 + 11 ^ e) * P.prod Nat.succ =
      2 ^ (a + 1) * 11 ^ e * P.prod id)
    (cut : W * T.prod Nat.succ = 2 ^ k * T.prod id) : W ≤ 2 ^ k ∧ 2 ^ k < 2 * W := by
  have tp := positive_product (fun p hp => (pr p (sub hp)).1)
  constructor
  · exact Nat.le_of_mul_le_mul_right
      ((Nat.mul_le_mul_left W (successor_product_ge T)).trans_eq cut) tp
  · apply Nat.lt_of_mul_lt_mul_right (a := T.prod id)
    rw [← cut, Nat.mul_assoc, Nat.mul_left_comm 2]
    exact Nat.mul_lt_mul_of_pos_left (abundance_lt_two pr sub E) hw

private theorem binary_coprime_eleven {d : ℕ} : ¬11 ∣ 2 ^ (2*d) + 1 := by
  rw [mul_comm 2 d, pow_mul]
  intro hit
  have h := (ZMod.natCast_eq_zero_iff ((2 ^ d) ^ 2 + 1) 11).mpr hit
  push_cast at h
  exact (by decide : ∀ x : ZMod 11, x^2+1 ≠ 0) _ h

/-- A full binary seed at a prime index must send some ordinary prime along
a path to an eleven supplier. Otherwise it gives a squarefree balance. -/
theorem prime_seed_hits_eleven {a e r : ℕ} {P : Finset ℕ}
    (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (no11 : 11 ∉ P) (no13 : 13 ∉ P)
    (E : (2 ^ a + 1) * (1 + 11 ^ e) * P.prod Nat.succ =
      2 ^ (a + 1) * 11 ^ e * P.prod id)
    (hr : 5 ≤ r) (odd : Odd r) (seed : 2 ^ (2*r)+1 ∣ 2 ^ a+1) :
    ∃ t, Relation.TransGen
      (fun u v : ℕ => v.Prime ∧ v ≠ 2 ∧ v ≠ 11 ∧ v ∣ u+1) (2^(2*r)) t ∧ 11 ∣ t+1 := by
  by_contra! none
  obtain ⟨T,k,sub,cut⟩ := dry_balance pr no11 E seed binary_coprime_eleven (by simpa using none)
  have ⟨lo,hi⟩ := cut_interval pr sub (by positivity) E cut
  have pos := Nat.two_pow_pos (2*r)
  have hk : k = 2*r+1 := dyadic_unique lo hi (by rw [pow_succ]; omega) (by rw [pow_succ]; omega)
  rw [hk] at cut
  apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1.case3_ii (N := ∅) (K := 1) (K' := 1)
    (fun p hp => pr p (sub hp)) (by simp) (fun c hc hd => False.elim (hc.ne_one (Nat.eq_one_of_dvd_one hd)))
    (by norm_num) (by simpa using cut) (by omega) (by obtain ⟨u,hu⟩ := odd; omega)
    (fun h => no13 (sub h))

private theorem rational_product {T : Finset ℕ} (pr : ∀ p ∈ T, p.Prime) :
    ∏ p ∈ T, (1 + 1 / (p : ℚ)) = ((T.prod Nat.succ : ℕ) : ℚ) / ((T.prod id : ℕ) : ℚ) := by
  push_cast
  rw [← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun p hp => by
    have h : (p : ℚ) ≠ 0 := by exact_mod_cast (pr p hp).ne_zero
    change 1 + 1 / (p : ℚ) = ((p : ℚ) + 1) / (p : ℚ)
    field_simp

/-- A dyadic cut gives paths ending at Mersenne primes. Their weights
telescope even when the starting seed has several prime divisors. -/
private theorem mersenne_ends {W k : ℕ} {T : Finset ℕ}
    (pr : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (uniq : ∀ q ∈ T, ∀ p ∈ T, ∀ r ∈ T, q ∣ p+1 → q ∣ r+1 → p = r)
    (cut : W * T.prod Nat.succ = 2 ^ k * T.prod id) :
    ∃ L ⊆ T, (∀ q ∈ L, ∃ j : ℕ, q + 1 = 2 ^ j) ∧
      ∏ p ∈ T, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) := by
  have force (q : ℕ) (hq : q.Prime) (q2 : q ≠ 2) (hd : q ∣ T.prod Nat.succ) : q ∈ T := by
    have h := hd.mul_left W
    rw [cut] at h
    rcases hq.dvd_mul.mp h with h | h
    · exact False.elim (q2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h)))
    · obtain ⟨p,hp,dvd⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp h
      simpa [(Nat.prime_dvd_prime_iff_eq hq (pr p hp).1).mp dvd] using hp
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  have inside (p) (hp : p ∈ T) (hn : g p ≠ 1) : g p ∈ T :=
    force _ ((hg p).2.2.1 hn).1 ((hg p).2.2.1 hn).2.1
      ((hg p).1.trans (Finset.dvd_prod_of_mem Nat.succ hp))
  have spec (p) (hp : g p ∈ T) := pr (g p) hp
  refine ⟨T.filter (fun q => g q ∉ T), Finset.filter_subset _ _, ?_, ?_⟩
  · intro q hq
    obtain ⟨hT,hgq⟩ := Finset.mem_filter.mp hq
    have eq : g q = 1 := by_contra fun h => hgq (inside q hT h)
    exact two_pow_of_no_odd_prime (fun p hp p2 hd => Finset.notMem_empty p ((hg q).2.1 eq p hp p2 hd))
  · apply path_bound g (fun q => ((q : ℚ)+1)/((q : ℚ)-1)) T.card T rfl
      (fun p hp => (pr p hp).1.pos)
    · intro p hp h
      have bound := two_mul_le (spec p h).1 (spec p h).2 (pr p hp).1 (pr p hp).2 (hg p).1
      have := (spec p h).1.two_le
      omega
    · intro p hp r hr h eq
      exact uniq _ h p hp r hr (hg p).1 (eq ▸ (hg r).1)
    · exact fun p hp => one_add_le_B (pr p hp).1.two_le
    · intro p hp h
      exact B_step (spec p h).1.two_le
        (two_mul_le (spec p h).1 (spec p h).2 (pr p hp).1 (pr p hp).2 (hg p).1)

/-- Neither of the two exponents immediately above b can give a Mersenne prime. -/
private theorem mersenne_cutoff {b q j : ℕ} (large : 4 ≤ b) (res : b % 6 = 2)
    (pr : q.Prime) (gt : 2^b < q) (eq : q+1 = 2^j) : 8 * 2^b - 1 ≤ q := by
  have qb : 16 ≤ 2^b := Nat.pow_le_pow_right (by decide : 0 < 2) large
  have bj : b < j := by
    by_contra! le
    have := Nat.pow_le_pow_right (by decide : 0 < 2) le
    omega
  have three : j ≠ b+1 := by
    rintro rfl
    have hd := Nat.pow_sub_one_dvd_pow_sub_one 2 (show 3 ∣ b+1 by omega)
    change 7 ∣ 2^(b+1)-1 at hd
    have hp := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) pr).mp
      (by simpa [← eq] using hd)
    omega
  have two : j ≠ b+2 := by
    rintro rfl
    have hd := Nat.pow_sub_one_dvd_pow_sub_one 2 (show 2 ∣ b+2 by omega)
    change 3 ∣ 2^(b+2)-1 at hd
    have hp := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp (by simpa [← eq] using hd)
    omega
  have hj := Nat.pow_le_pow_right (by decide : 0 < 2) (show b+3 ≤ j by omega)
  rw [pow_add] at hj
  omega

private theorem double_spacing {p q i j : ℕ} (small : p < q)
    (ep : p+1 = 2^i) (eq : q+1 = 2^j) : 2*p+1 ≤ q := by
  have ij : i < j := by
    by_contra! le
    have := Nat.pow_le_pow_right (by decide : 0 < 2) le
    omega
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show i+1 ≤ j from ij)
  rw [pow_succ] at h
  omega

private theorem contribution_one {T : Finset ℕ} {q : ℕ} (mem : q ∈ T) :
    (q+1)*T.prod id ≤ q*T.prod Nat.succ := by
  rw [← Finset.mul_prod_erase T id mem, ← Finset.mul_prod_erase T Nat.succ mem]
  simpa only [id, Nat.succ_eq_add_one, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
    Nat.mul_le_mul_left (q*(q+1)) (successor_product_ge (T.erase q))

/-- A quotient of nested binary seeds cannot be balanced using only powers
of two if the smaller exponent is two modulo six and exceeds two. -/
theorem dyadic_layer_impossible {b c W : ℕ} {T : Finset ℕ} (hb : 4 ≤ b) (res : b%6=2)
    (step : b+2 ≤ c) (eqW : (2^b+1)*W = 2^c+1)
    (pr : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (uniq : ∀ q ∈ T, ∀ p ∈ T, ∀ r ∈ T, q ∣ p+1 → q ∣ r+1 → p = r)
    (cut : W*T.prod Nat.succ = 2^(c-b)*T.prod id) : False := by
  let X := 2^b
  let D := 2^(c-b)
  have xbig : 16 ≤ X := Nat.pow_le_pow_right (by decide : 0 < 2) hb
  have dbig : 4 ≤ D := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ c-b by omega)
  have bin : 2^c = X*D := by dsimp [X,D]; rw [← pow_add]; congr 1; omega
  change (X+1)*W = 2^c+1 at eqW
  rw [bin] at eqW
  change W*T.prod Nat.succ = D*T.prod id at cut
  have wp : 0 < W := Nat.pos_of_ne_zero fun z => by simp [z] at eqW
  have tp := positive_product fun p hp => (pr p hp).1
  have floors (q : ℕ) (ht : q ∈ T) : X < q := by
    have small : (q+1)*W ≤ q*D := by
      apply Nat.le_of_mul_le_mul_right _ tp
      calc
        (q+1)*W*T.prod id = W*((q+1)*T.prod id) := by ring
        _ ≤ W*(q*T.prod Nat.succ) := Nat.mul_le_mul_left W (contribution_one ht)
        _ = q*(D*T.prod id) := by rw [← cut]; ring
        _ = _ := by ring
    have le : (q+1)*(X*D+1) ≤ q*D*(X+1) := by
      rw [← eqW]
      nlinarith only [Nat.mul_le_mul_right (X+1) small]
    by_contra! h
    nlinarith only [le, Nat.mul_le_mul_right D h]
  obtain ⟨L,sub,form,le⟩ := mersenne_ends pr uniq cut
  have tail := tail_bound L.card L (8*X-1) rfl (by omega)
    (fun q hq => by obtain ⟨j,hj⟩ := form q hq
                    exact mersenne_cutoff hb res (pr q (sub hq)).1 (floors q (sub hq)) hj)
    (fun q hq p hp small => by obtain ⟨i,ei⟩ := form q hq
                               obtain ⟨j,ej⟩ := form p hp
                               exact double_spacing small ei ej)
  have ratio := le.trans tail
  rw [rational_product (fun p hp => (pr p hp).1)] at ratio
  have tpos : (0:ℚ) < (T.prod id : ℕ) := by exact_mod_cast tp
  have castcut : (W:ℚ) * (T.prod Nat.succ : ℕ) = (D:ℚ) * (T.prod id : ℕ) := by exact_mod_cast cut
  have castW : ((X:ℚ)+1)*W = (X:ℚ)*D+1 := by exact_mod_cast eqW
  have xq : (16:ℚ) ≤ X := by exact_mod_cast xbig
  have dq : (4:ℚ) ≤ D := by exact_mod_cast dbig
  have wq : (0:ℚ) < W := by exact_mod_cast wp
  have denom : ((8*X-1 : ℕ) : ℚ) = 8*(X:ℚ)-1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [denom, div_le_div_iff₀ tpos (by linarith)] at ratio
  have cancelled : (D:ℚ)*(8*X-4) ≤ (8*X)*W := by
    apply le_of_mul_le_mul_right (a := ((T.prod id : ℕ):ℚ)) _ tpos
    nlinarith only [mul_le_mul_of_nonneg_left ratio wq.le,
      congrArg (fun x : ℚ => x*(8*X-4)) castcut]
  have h := mul_le_mul_of_nonneg_right cancelled (show 0 ≤ (X:ℚ)+1 by linarith)
  nlinarith only [h, congrArg (fun x : ℚ => (8*X)*x) castW,
    mul_nonneg (sub_nonneg.mpr dq) (show (0:ℚ) ≤ X-1 by linarith), xq]

/-- The descendants of a quotient between the indicated binary exponents
contain an ordinary prime whose successor is a multiple of eleven. -/
theorem layer_hits_eleven {a e b c W : ℕ} {P : Finset ℕ} (hb : 4 ≤ b) (res : b%6=2)
    (step : b+2 ≤ c) (eqW : (2^b+1)*W = 2^c+1)
    (seed : W ∣ 2^a+1) (w11 : ¬11 ∣ W)
    (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (no11 : 11 ∉ P)
    (E : (2 ^ a + 1) * (1 + 11 ^ e) * P.prod Nat.succ =
      2 ^ (a + 1) * 11 ^ e * P.prod id) :
    ∃ t, Relation.TransGen
      (fun u v : ℕ => v.Prime ∧ v ≠ 2 ∧ v ≠ 11 ∧ v ∣ u+1) (W-1) t ∧ 11 ∣ t+1 := by
  by_contra! none
  obtain ⟨T,k,sub,cut⟩ := dry_balance pr no11 E seed w11 none
  have wp : 0 < W := Nat.pos_of_dvd_of_pos seed (by positivity)
  obtain ⟨lo,hi⟩ := cut_interval pr sub wp E cut
  have xge : 16 ≤ 2^b := Nat.pow_le_pow_right (by decide : 0 < 2) hb
  have dge : 4 ≤ 2^(c-b) := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ c-b by omega)
  rw [show c = b+(c-b) by omega, pow_add] at eqW
  have wd : W ≤ 2^(c-b) := by
    by_contra! bad
    nlinarith only [eqW, Nat.mul_le_mul_left (2^b) bad.le, bad, dge]
  have dw : 2^(c-b) < 2*W := by
    by_contra! bad
    nlinarith only [eqW, Nat.mul_le_mul_left (2^b) bad,
      Nat.mul_le_mul_right W (show 2 ≤ 2^b by omega), wp]
  have eqk := dyadic_unique lo hi wd dw
  rw [eqk] at cut
  obtain ⟨_,_,uniq,_⟩ := facts pr (prime_dvd_prime_pow (by decide : Nat.Prime 11)) E
  apply dyadic_layer_impossible hb res step _ (fun p hp => pr p (sub hp)) _ cut
  · simpa only [← pow_add, Nat.add_sub_of_le (by omega : b ≤ c)] using eqW
  · intro q hq p hp r hr
    exact uniq q (pr q (sub hq)).1 (pr q (sub hq)).2
      (by simpa using (show q ≠ 11 from fun eq => no11 (eq ▸ sub hq))) p (sub hp) r (sub hr)

private theorem lift_path {W V t : ℕ} (pos : 0 < W) (pos' : 0 < V) (dv : W ∣ V)
    (path : Relation.TransGen
      (fun u v : ℕ => v.Prime ∧ v ≠ 2 ∧ v ≠ 11 ∧ v ∣ u+1) (W-1) t) :
    Relation.TransGen (fun u v : ℕ => v.Prime ∧ v ≠ 2 ∧ v ≠ 11 ∧ v ∣ u+1) (V-1) t := by
  induction path with
  | single hit =>
    refine .single ⟨hit.1,hit.2.1,hit.2.2.1,?_⟩
    simpa [Nat.sub_add_cancel pos'] using
      ((by simpa [Nat.sub_add_cancel pos] using hit.2.2.2 : _ ∣ W).trans dv)
  | tail _ hit ih => exact ih.tail hit

/-- Distinct factors of a squarefree binary seed cannot reach the same
ordinary prime. Each such prime has exactly one incoming occurrence. -/
private theorem separate_layers {a e W V t : ℕ} {P : Finset ℕ}
    (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 11 ^ e) * P.prod Nat.succ =
      2 ^ (a + 1) * 11 ^ e * P.prod id)
    (together : W*V ∣ 2^a+1)
    (pW : Relation.TransGen
      (fun u v : ℕ => v.Prime ∧ v ≠ 2 ∧ v ≠ 11 ∧ v ∣ u+1) (W-1) t) :
    ¬ Relation.TransGen (fun u v : ℕ => v.Prime ∧ v ≠ 2 ∧ v ≠ 11 ∧ v ∣ u+1) (V-1) t := by
  obtain ⟨child,root,uniq,unused,sq,_⟩ := facts pr (prime_dvd_prime_pow (by decide : Nat.Prime 11)) E
  have wdiv := (dvd_mul_right W V).trans together
  have vdiv := (dvd_mul_left V W).trans together
  have wp := Nat.pos_of_dvd_of_pos wdiv (by positivity)
  have vp := Nat.pos_of_dvd_of_pos vdiv (by positivity)
  let edge (u v : ℕ) := v.Prime ∧ v ≠ 2 ∧ v ≠ 11 ∧ v ∣ u+1
  have member {x p : ℕ} (hit : x ∣ 2^a+1) (path : Relation.TransGen edge (x-1) p) : p ∈ P :=
    reachable_mem (fun q qp q2 q11 h => root q qp q2 (by simpa using q11) (h.trans hit))
      (fun q qp q2 q11 => child q qp q2 (by simpa using q11))
      (Nat.pos_of_dvd_of_pos hit (by positivity)) path
  induction pW with
  | @single q h =>
    have dw : q ∣ W := by simpa [Nat.sub_add_cancel wp] using h.2.2.2
    intro pv
    cases pv with
    | single h' =>
      have dv : q ∣ V := by simpa [Nat.sub_add_cancel vp] using h'.2.2.2
      exact sq q h.1 h.2.1 (by simpa using h.2.2.1) ((mul_dvd_mul dw dv).trans together)
    | @tail p _ path h' =>
      exact unused q h.1 h.2.1 (by simpa using h.2.2.1) (dw.trans wdiv) p (member vdiv path) h'.2.2.2
  | @tail p q path h ih =>
    intro pv
    cases pv with
    | single h' =>
      have dv : q ∣ V := by simpa [Nat.sub_add_cancel vp] using h'.2.2.2
      exact unused q h.1 h.2.1 (by simpa using h.2.2.1) (dv.trans vdiv) p (member wdiv path) h.2.2.2
    | @tail s _ path' h' =>
      have eq := uniq q h.1 h.2.1 (by simpa using h.2.2.1) p (member wdiv path) s
        (member vdiv path') h.2.2.2 h'.2.2.2
      exact ih (eq ▸ path')

private theorem binary_divisor {u m : ℕ} (dv : u ∣ m) (odd : Odd m) :
    2^(2*u)+1 ∣ 2^(2*m)+1 := by
  obtain ⟨v,rfl⟩ := dv
  have vo := Nat.odd_iff.mpr (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1.odd_of_dvd_odd
    (dvd_mul_left _ _) (Nat.odd_iff.mp odd))
  rw [← Nat.mul_assoc, pow_mul 2 (2*u) v]
  simpa only [one_pow] using vo.nat_add_dvd_pow_add_pow (2^(2*u)) 1

/-- Every other prime-power layer supplies a distinct prime congruent to
minus one modulo eleven. The first layer counted has lower index r squared. -/
theorem count_layer_suppliers {m e r k : ℕ} {P : Finset ℕ}
    (hr : r.Prime) (large : 5 ≤ r) (odd : Odd m) (dv : r^(2*k+1) ∣ m)
    (pr : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (no11 : 11 ∉ P)
    (E : (2 ^ (2*m) + 1) * (1 + 11 ^ e) * P.prod Nat.succ =
      2 ^ (2*m + 1) * 11 ^ e * P.prod id) :
    k ≤ (P.filter (fun t => 11 ∣ t+1 ∧ Relation.TransGen
      (fun u v : ℕ => v.Prime ∧ v ≠ 2 ∧ v ≠ 11 ∧ v ∣ u+1) (2^(2*r^(2*k+1))) t)).card := by
  classical
  let lo (i : ℕ) := r^(2*(i+1))
  let hi (i : ℕ) := r^(2*(i+1)+1)
  let W (i : ℕ) := (2^(2*hi i)+1) / (2^(2*lo i)+1)
  let edge (u v : ℕ) := v.Prime ∧ v ≠ 2 ∧ v ≠ 11 ∧ v ∣ u+1
  let targets := P.filter (fun t => 11 ∣ t+1 ∧ Relation.TransGen edge (2^(2*r^(2*k+1))) t)
  have ro := hr.odd_of_ne_two (by omega)
  have hiOdd (i) : Odd (hi i) := ro.pow
  have loOdd (i) : Odd (lo i) := ro.pow
  have first (i) : 2^(2*lo i)+1 ∣ 2^(2*hi i)+1 :=
    binary_divisor (pow_dvd_pow r (by omega : 2*(i+1) ≤ 2*(i+1)+1)) (hiOdd i)
  have wEq (i) : (2^(2*lo i)+1)*W i = 2^(2*hi i)+1 := Nat.mul_div_cancel' (first i)
  have wDiv (i) : W i ∣ 2^(2*hi i)+1 := (wEq i) ▸ dvd_mul_left _ _
  have tower {i} (ik : i < k) : 2^(2*hi i)+1 ∣ 2^(2*r^(2*k+1))+1 :=
    binary_divisor (pow_dvd_pow r (by omega : 2*(i+1)+1 ≤ 2*k+1)) ro.pow
  have top {i} (ik : i < k) : 2^(2*hi i)+1 ∣ 2^(2*m)+1 :=
    binary_divisor ((pow_dvd_pow r (by omega : 2*(i+1)+1 ≤ 2*k+1)).trans dv) odd
  have wpos (i) := Nat.pos_of_dvd_of_pos (wDiv i) (by positivity)
  have pair {i j} (ij : i < j) (jk : j < k) : W i * W j ∣ 2^(2*m)+1 := by
    have prev : 2^(2*hi i)+1 ∣ 2^(2*lo j)+1 :=
      binary_divisor (pow_dvd_pow r (by omega : 2*(i+1)+1 ≤ 2*(j+1))) (loOdd j)
    have h := mul_dvd_mul ((wDiv i).trans prev) (dvd_refl (W j))
    rw [wEq] at h
    exact h.trans (top jk)
  have residue (i) : (2*lo i)%6 = 2 := by
    have r3 : r%3 = 1 ∨ r%3 = 2 := by
      have nd : ¬3 ∣ r := fun hit => by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp hit; omega
      omega
    have sq : (r^2)%3=1 := by
      rw [Nat.pow_mod]; rcases r3 with h|h <;> rw [h]
    have red : lo i % 3 = 1 := by
      dsimp [lo]; rw [pow_mul, Nat.pow_mod, sq]; simp
    omega
  have find (i) (ik : i < k) :
      ∃ t, Relation.TransGen edge (W i-1) t ∧ 11 ∣ t+1 := by
    have big : r ≤ lo i := Nat.le_self_pow (by omega : 2*(i+1) ≠ 0) r
    have inc : 2*lo i+2 ≤ 2*hi i := by
      change 2*lo i+2 ≤ 2*r^(2*(i+1)+1)
      rw [pow_succ]; change 2*lo i+2 ≤ 2*(lo i*r)
      nlinarith only [large, big, Nat.mul_le_mul_left (lo i) large]
    exact layer_hits_eleven (by omega) (residue i) inc (wEq i) ((wDiv i).trans (top ik))
      (fun h => binary_coprime_eleven (h.trans (wDiv i))) pr no11 E
  let f (i : Fin k) := (find i i.isLt).choose
  have fs (i : Fin k) := (find i i.isLt).choose_spec
  obtain ⟨child,root,_,_,_,_,_,_⟩ := facts pr (prime_dvd_prime_pow (by decide : Nat.Prime 11)) E
  have mem (i : Fin k) : f i ∈ targets := by
    have full : Relation.TransGen edge (2^(2*r^(2*k+1))) (f i) := by
      simpa using lift_path (wpos i) (by positivity) ((wDiv i).trans (tower i.isLt)) (fs i).1
    apply Finset.mem_filter.mpr
    refine ⟨?_,(fs i).2,full⟩
    exact reachable_mem (W := 2^(2*r^(2*k+1))+1)
      (fun q qp q2 q11 h => root q qp q2 (by simpa using q11) (h.trans (binary_divisor dv odd)))
      (fun q qp q2 q11 => child q qp q2 (by simpa using q11)) (by positivity) (by simpa using full)
  have ne (i j : Fin k) (ij : i < j) : f i ≠ f j := by
    intro eq
    apply separate_layers pr E (pair ij j.isLt) (t := f i) (fs i).1
    rw [eq]
    exact (fs j).1
  have inj : Function.Injective f := by
    intro i j eq
    rcases lt_trichotomy i j with lt|same|gt
    · exact False.elim (ne i j lt eq)
    · exact same
    · exact False.elim (ne j i gt eq.symm)
  have card := Fintype.card_le_of_injective (fun i : Fin k => (⟨f i,mem i⟩ : targets))
    (fun i j eq => inj (congrArg Subtype.val eq))
  simpa [targets,edge] using card

private theorem from_five {t : ℕ} (path : Relation.ReflTransGen
    (fun u v : ℕ => v.Prime ∧ v ≠ 2 ∧ v ≠ 11 ∧ v ∣ u+1) 5 t) : t = 3 ∨ t = 5 := by
  induction path with
  | refl => exact Or.inr rfl
  | @tail p t _ hit ih =>
    rcases ih with rfl | rfl
    · have hd : t ∣ 2^2 := hit.2.2.2
      exact False.elim (hit.2.1 ((Nat.prime_dvd_prime_iff_eq hit.1 Nat.prime_two).mp (hit.1.dvd_of_dvd_pow hd)))
    · have hd : t ∣ 2*3 := hit.2.2.2
      rcases hit.1.dvd_mul.mp hd with ht|ht
      · exact False.elim (hit.2.1 ((Nat.prime_dvd_prime_iff_eq hit.1 Nat.prime_two).mp ht))
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hit.1 Nat.prime_three).mp ht)

/-- A nonexceptional starting prime bounds the prime index by the order of minus four. -/
theorem index_below_root {r q : ℕ} (hr : r.Prime) (odd : Odd r) (hq : q.Prime)
    (q2 : q ≠ 2) (q5 : q ≠ 5) (hit : q ∣ 2^(2*r)+1) : r < q := by
  let : Fact q.Prime := ⟨hq⟩
  let : Fact r.Prime := ⟨hr⟩
  rw [pow_mul] at hit
  have v : (4 : ZMod q)^r + 1 = 0 := by
    have h := (ZMod.natCast_eq_zero_iff ((4:ℕ)^r+1) q).mpr hit
    push_cast at h
    exact h
  have n5 : (5 : ZMod q) ≠ 0 := by
    intro h
    exact q5 ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp
      ((ZMod.natCast_eq_zero_iff 5 q).mp (by simpa using h)))
  have n2 : (2 : ZMod q) ≠ 0 := by
    intro h
    exact q2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)))
  have x : (-4 : ZMod q) ≠ 0 := by
    rw [show (-4 : ZMod q) = -(2*2) by norm_num]
    exact neg_ne_zero.mpr (mul_ne_zero n2 n2)
  have ord : orderOf (-4 : ZMod q) = r := by
    apply orderOf_eq_prime
    · rw [odd.neg_pow]; linear_combination -v
    · intro h; apply n5; linear_combination -h
  have d := ZMod.orderOf_dvd_card_sub_one x
  rw [ord] at d
  have qbig := hq.two_le
  have le := Nat.le_of_dvd (show 0 < q-1 by omega) d
  omega

/-- For prime indices r occurring in half the binary exponent, bound the
least prime of 4^r+1 whose descendants supply eleven. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    n.factorization 11 % 8 = 0 → padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n →
    (∀ p : ℕ, p.Prime → Odd p → p ∣ padicValNat 2 n → 131 ≤ p) →
    ∀ r : ℕ, r.Prime → r ∣ padicValNat 2 n / 2 →
      let Q := (2^(2*r)+1).primeFactors.filter (fun q => q ≠ 5 ∧ ∃ t,
        Relation.ReflTransGen (fun u v : ℕ => v.Prime ∧ v ≠ 2 ∧ v ≠ 11 ∧ v ∣ u+1) q t ∧
        11 ∣ t+1)
      ∀ h : Q.Nonempty, Q.min' h ≤ B

/-- For bounded primes r, bound the number of distinct suppliers of eleven
reached from one seed at an admissible odd height in the tower of r. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    n.factorization 11 % 8 = 0 → padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n →
    (∀ p : ℕ, p.Prime → Odd p → p ∣ padicValNat 2 n → 131 ≤ p) →
    ∀ r k : ℕ, r.Prime → 131 ≤ r → r ≤ B → r^(2*k+1) ∣ padicValNat 2 n / 2 →
      (n.primeFactors.filter (fun t => 11 ∣ t+1 ∧ Relation.TransGen
        (fun u v : ℕ => v.Prime ∧ v ≠ 2 ∧ v ≠ 11 ∧ v ∣ u+1) (2^(2*r^(2*k+1))) t)).card ≤ C

/-- A bound on starting primes bounds the prime indices, and a bound on
suppliers bounds their multiplicities in half the binary exponent. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1.H1 := by
  classical
  rintro ⟨B,hfirst⟩ hsecond
  obtain ⟨C,htower⟩ := hsecond B
  let height := 2*(C+1)
  refine ⟨2*((B+1)^height)^(B+1), ?_⟩
  intro n hn hs he ha h20 h28 h3 h5 h7 h13 indices
  let m := padicValNat 2 n / 2
  have equiv : padicValNat 2 n = 2*m := by dsimp [m]; omega
  have odd : Odd m := Nat.odd_iff.mpr (by omega)
  have nz : m ≠ 0 := by have := Nat.odd_iff.mp odd; omega
  obtain ⟨hn11,simple⟩ := simple_of_unique_repeated hn.2.ne' hs
  obtain ⟨pr,E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 11), hn11, hn.2.ne'⟩)
    (by decide) simple
  let P := (n.primeFactors.erase 2).filter (fun q => q ∉ ({11} : Finset ℕ))
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at pr
  rw [Nat.factorization_def n Nat.prime_two, equiv] at E
  change (2 ^ (2*m) + 1) * (1 + 11 ^ n.factorization 11) * P.prod Nat.succ =
    2 ^ (2*m + 1) * 11 ^ n.factorization 11 * P.prod id at E
  have sub : P ⊆ n.primeFactors := fun q hq => Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1
  have no11 : 11 ∉ P := by simp [P]
  have no13 : 13 ∉ P := fun h => h13 (Nat.dvd_of_mem_primeFactors (sub h))
  let edge (u v : ℕ) := v.Prime ∧ v ≠ 2 ∧ v ≠ 11 ∧ v ∣ u+1
  have size (r : ℕ) (hr : r ∈ m.primeFactors) : r ≤ B ∧ m.factorization r ≤ height := by
    have spec := Nat.mem_primeFactors.mp hr
    have ro := Nat.odd_iff.mpr (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1.odd_of_dvd_odd
      spec.2.1 (Nat.odd_iff.mp odd))
    have large := indices r spec.1 ro (equiv ▸ spec.2.1.trans (dvd_mul_left _ _))
    let Q := (2^(2*r)+1).primeFactors.filter (fun q => q ≠ 5 ∧ ∃ t,
      Relation.ReflTransGen edge q t ∧ 11 ∣ t+1)
    obtain ⟨t,path,hit⟩ := prime_seed_hits_eleven pr no11 no13 E (by omega) ro (binary_divisor spec.2.1 odd)
    obtain ⟨q,root,rest⟩ := Relation.TransGen.head'_iff.mp path
    have q5 : q ≠ 5 := by
      rintro rfl
      rcases from_five rest with eq | eq <;> rw [eq] at hit <;> norm_num at hit
    have qmem : q ∈ Q := Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨root.1,root.2.2.2,by positivity⟩,q5,t,rest,hit⟩
    have nonempty : Q.Nonempty := ⟨q,qmem⟩
    have qbound := hfirst n hn hs he ha h20 h28 h3 h5 h7 h13 indices r spec.1 spec.2.1 nonempty
    have least := Finset.mem_filter.mp (Q.min'_mem nonempty)
    have data := Nat.mem_primeFactors.mp least.1
    have qodd : Q.min' nonempty ≠ 2 := by
      rintro eq
      have hd : 2 ∣ 2^(2*r)+1 := eq ▸ data.2.1
      have dp := dvd_pow_self 2 (show 2*r ≠ 0 by have := spec.1.pos; omega)
      omega
    have lower := index_below_root spec.1 ro data.1 qodd least.2.1 data.2.1
    have rb : r ≤ B := lower.le.trans qbound
    refine ⟨rb, ?_⟩
    by_contra! high
    have dv : r^(2*(C+1)+1) ∣ m := (spec.1.pow_dvd_iff_le_factorization nz).mpr high
    have counted := count_layer_suppliers spec.1 (by omega) odd dv pr no11 E
    have upper := htower n hn hs he ha h20 h28 h3 h5 h7 h13 indices r (C+1) spec.1 large rb dv
    exact Nat.not_succ_le_self C (counted.trans
      ((Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans upper))
  have small : m.primeFactors ⊆ Finset.range (B+1) := by
    intro p hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (size p hp).1)
  have num : m.primeFactors.card ≤ B+1 := by simpa using Finset.card_le_card small
  have bound : m ≤ ((B+1)^height)^(B+1) := calc
    m = ∏ p ∈ m.primeFactors, p ^ m.factorization p := Nat.prod_primeFactors_pow_factorization nz
    _ ≤ ∏ _p ∈ m.primeFactors, (B+1)^height := Finset.prod_le_prod' fun p hp =>
      (Nat.pow_le_pow_left (by have := (size p hp).1; omega : p ≤ B+1) _).trans
        (Nat.pow_le_pow_right (by omega : 0 < B+1) (size p hp).2)
    _ = ((B+1)^height)^m.primeFactors.card := by simp
    _ ≤ _ := Nat.pow_le_pow_right (by positivity) num
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1_H1_R2
