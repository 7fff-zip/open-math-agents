import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2_H2_R2
import Mathlib

/-! Counting supplier residues that lift a Fermat congruence. -/

namespace OMASupplierLift

/-- Equality modulo the source prime lifts to equality modulo its full requested power. -/
theorem lift_unique {r K x y : ℕ} (hr : r.Prime) (r2 : r ≠ 2)
    (hx0 : 0 < x) (hy0 : 0 < y) (hrx : ¬ r ∣ x) (hry : ¬ r ∣ y)
    (hx : r^K ∣ x^(r-1)-1) (hy : r^K ∣ y^(r-1)-1) (h : x ≡ y [MOD r]) :
    x ≡ y [MOD r^K] := by
  have ordered {a b : ℕ} (lt : a < b) (a0 : 0 < a) (br : ¬ r ∣ b)
      (ha : r^K ∣ a^(r-1)-1) (hb : r^K ∣ b^(r-1)-1) (ab : a ≡ b [MOD r]) :
      a ≡ b [MOD r^K] := by
    let _ : Fact r.Prime := ⟨hr⟩
    have d0 : r-1 ≠ 0 := by have := hr.two_le; omega
    have powers : a^(r-1) < b^(r-1) := Nat.pow_lt_pow_left lt d0
    have ma : 1 ≡ a^(r-1) [MOD r^K] := (Nat.modEq_iff_dvd' (show 1 ≤ a^(r-1) from pow_pos a0 _)).mpr ha
    have mb : 1 ≡ b^(r-1) [MOD r^K] := (Nat.modEq_iff_dvd' (show 1 ≤ b^(r-1) from pow_pos (a0.trans lt) _)).mpr hb
    have dp := (Nat.modEq_iff_dvd' powers.le).mp (ma.symm.trans mb)
    have q := padicValNat.pow_sub_pow (hr.odd_of_ne_two r2) lt ((Nat.modEq_iff_dvd' lt.le).mp ab) br d0
    have not_dvd : ¬ r ∣ r-1 := Nat.not_dvd_of_pos_of_lt (by omega : 0<r-1) (by omega)
    rw [padicValNat.eq_zero_of_not_dvd not_dvd, add_zero] at q
    have e := (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt powers)).mp dp
    exact (Nat.modEq_iff_dvd' lt.le).mpr ((padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt lt)).mpr (q ▸ e))
  rcases lt_trichotomy x y with lt | rfl | gt
  · exact ordered lt hx0 hry hx hy h
  · rfl
  · exact (ordered gt hy0 hrx hy hx h.symm).symm

private theorem half_power {r x e : ℕ} (hr : r.Prime) (h4 : r%4=3) (hxr : ¬ r ∣ x)
    (d : r ∣ x^e+1) : (x : ZMod r)^((r-1)/2) = -1 := by
  let _ : Fact r.Prime := ⟨hr⟩
  let _ : Fact (2<r) := ⟨by omega⟩
  let m := (r-1)/2
  have mb : 0 < m := by omega
  have twice : m*2 = r-1 := by omega
  have mo : Odd m := Nat.odd_iff.mpr (by omega)
  have full : (x : ZMod r)^(r-1) = 1 := ZMod.pow_card_sub_one_eq_one
    (fun h => hxr ((ZMod.natCast_eq_zero_iff _ r).mp h))
  have sq : ((x : ZMod r)^m)^2 = 1 := by rw [← pow_mul, twice, full]
  have neg : (x : ZMod r)^e = -1 := eq_neg_of_add_eq_zero_left
    (by simpa using (ZMod.natCast_eq_zero_iff _ r).mpr d)
  rcases sq_eq_one_iff.mp sq with h | h
  · have residue : (((x : ZMod r)^e)^m) = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, h, one_pow]
    rw [neg, mo.neg_one_pow] at residue
    exact (ZMod.neg_one_ne_one residue).elim
  · exact h

/-- At most half the nonzero residues contain a lifted supplier for a 3-mod-4 source. -/
theorem supplier_card {r K : ℕ} (hr : r.Prime) (h4 : r%4=3) (R : Finset ℕ)
    (hR : ∀ x ∈ R, 0 < x ∧ x < r^K ∧ ¬ r ∣ x ∧ r^K ∣ x^(r-1)-1 ∧ ∃ e, r ∣ x^e+1) :
    R.card ≤ (r-1)/2 := by
  classical
  let _ : Fact r.Prime := ⟨hr⟩
  let m := (r-1)/2
  let F : Polynomial (ZMod r) := Polynomial.X^m+1
  have degree : F.natDegree = m := by
    have m0 : 0 < m := by omega
    change (Polynomial.X^m + 1 : Polynomial (ZMod r)).natDegree = m
    have lt : (1 : Polynomial (ZMod r)).natDegree < (Polynomial.X^m : Polynomial (ZMod r)).natDegree := by
      rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]
      exact m0
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt lt, Polynomial.natDegree_X_pow]
  have nonzero : F ≠ 0 := by intro h; simp [h] at degree; omega
  have fit : ∀ x ∈ R, (x : ZMod r) ∈ F.roots.toFinset := by
    intro x hx
    obtain ⟨_,_,hxr,_,e,d⟩ := hR x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots nonzero, Polynomial.IsRoot.def]
    simp [F, m, half_power hr h4 hxr d]
  have inj : Set.InjOn (fun x : ℕ => (x : ZMod r)) (R : Set ℕ) := by
    intro x hx y hy equal
    obtain ⟨x0,xlt,xr,px,_⟩ := hR x hx
    obtain ⟨y0,ylt,yr,py,_⟩ := hR y hy
    have cong := lift_unique hr (by omega) x0 y0 xr yr px py ((ZMod.natCast_eq_natCast_iff _ _ _).mp equal)
    change x % r^K = y % r^K at cong
    exact (Nat.mod_eq_of_lt xlt).symm.trans (cong.trans (Nat.mod_eq_of_lt ylt))
  exact (Finset.card_le_card_of_injOn (fun x : ℕ => (x : ZMod r)) fit inj).trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' F).trans degree.le))

/-- Arbitrary-depth canonical lift of the residue of a Fermat-congruence solution. -/
theorem canonical_lift {r t x : ℕ} (hr : r.Prime) (r2 : r ≠ 2) (x0 : 0 < x) (xr : ¬ r ∣ x) :
    r ^ (t+1) ∣ x ^ (r-1) - 1 ↔ x ≡ (x % r) ^ (r^t) [MOD r^(t+1)] := by
  let _ : Fact r.Prime := ⟨hr⟩
  let b := x % r
  let y := b ^ (r^t)
  have xb : x ≡ b [MOD r] := by simp [Nat.ModEq, b]
  have br : ¬r ∣ b := fun d => xr ((xb.dvd_iff dvd_rfl).mpr d)
  have b0 : 0 < b := by by_contra! h; exact br ((by omega : b=0) ▸ dvd_zero r)
  have y0 : 0 < y := pow_pos b0 _
  have yr : ¬ r ∣ y := fun h => br (hr.dvd_of_dvd_pow h)
  have yf : y ≡ b [MOD r] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    change ((b ^ (r^t) : ℕ) : ZMod r) = (b : ZMod r)
    push_cast
    rw [ZMod.pow_card_pow]
  have level : r ^ (t+1) ∣ y ^ (r-1) - 1 := by
    by_cases b1 : b = 1
    · simp [y, b1]
    let u := b^(r-1)
    have u1 : 1 < u := one_lt_pow₀ (by omega : 1 < b) (by have := hr.two_le; omega)
    have tot := Nat.ModEq.pow_totient (hr.coprime_iff_not_dvd.mpr br).symm
    rw [Nat.totient_prime hr] at tot
    have ur : r ∣ u - 1 := tot.symm.dvd'
    have un : ¬r ∣ u := fun h => br (hr.dvd_of_dvd_pow h)
    have val := padicValNat.pow_sub_pow (hr.odd_of_ne_two r2) u1 ur un (pow_ne_zero t hr.ne_zero)
    rw [one_pow] at val
    have first : 1 ≤ padicValNat r (u-1) := by
      apply (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt u1)).mp
      simpa only [pow_one] using ur
    have at_t : padicValNat r (r^t) = t := by
      rw [← Nat.factorization_def _ hr, hr.factorization_pow, Finsupp.single_eq_same]
    rw [at_t] at val
    have eq : y^(r-1) = u^(r^t) := by dsimp [y,u]; rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    rw [eq]
    exact (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt (one_lt_pow₀ u1 (pow_ne_zero t hr.ne_zero)))).mpr (by omega)
  constructor
  · intro h
    exact lift_unique hr r2 x0 y0 xr yr h level (xb.trans yf.symm)
  · intro h
    have h1 : 1 ≡ y^(r-1) [MOD r^(t+1)] := (Nat.modEq_iff_dvd' (show 1 ≤ y^(r-1) from pow_pos y0 _)).mpr level
    exact (Nat.modEq_iff_dvd' (show 1 ≤ x^(r-1) from pow_pos x0 _)).mp (h1.trans (h.pow _).symm)

/-- All compatible supplier classes can be enumerated at a fixed modulus. -/
theorem bounded_supplier_classes {r t : ℕ} (hr : r.Prime) (h4 : r % 4 = 3) :
    let M := r^(t+1)
    ((Finset.range M).filter (fun x => ¬ r ∣ x ∧ M ∣ x^(r-1)-1 ∧ ∃ e < r-1, r ∣ x^e+1)).card
      ≤ (r-1)/2 := by
  dsimp only
  apply supplier_card hr h4
  intro x hx
  obtain ⟨ran, nx, hd, e, _, he⟩ := Finset.mem_filter.mp hx
  exact ⟨Nat.pos_of_ne_zero (fun z => nx (z ▸ dvd_zero r)), Finset.mem_range.mp ran, nx, hd, e, he⟩

/-- Passing from a supplier to its representative preserves its Fermat and supplier congruences. -/
theorem supplier_class_mem {r p t e : ℕ} (hr : r.Prime) (pn : ¬ r ∣ p) (d : e < r - 1)
    (deep : r^(t+1) ∣ p^(r-1)-1) (donates : r ∣ p^e+1) :
    let M := r^(t+1)
    p % M ∈ (Finset.range M).filter (fun x => ¬ r ∣ x ∧ M ∣ x^(r-1)-1 ∧ ∃ e < r-1, r ∣ x^e+1) := by
  dsimp only
  let M := r^(t+1)
  let x := p%M
  have modM : p ≡ x [MOD M] := by simp [Nat.ModEq, x]
  have modr := Nat.ModEq.of_dvd (show r ∣ M from dvd_pow_self r (by omega)) modM
  have xr : ¬r ∣ x := fun hd => pn ((modr.dvd_iff dvd_rfl).mpr hd)
  have x0 : 0 < x := Nat.pos_of_ne_zero (fun e => xr (e ▸ dvd_zero r))
  have p0 : 0 < p := Nat.pos_of_ne_zero (fun e => pn (e ▸ dvd_zero r))
  have pd : 1 ≡ p^(r-1) [MOD M] := (Nat.modEq_iff_dvd' (show 1 ≤ p^(r-1) from pow_pos p0 _)).mpr deep
  have xd : M ∣ x^(r-1)-1 := (Nat.modEq_iff_dvd' (show 1 ≤ x^(r-1) from pow_pos x0 _)).mp (pd.trans (modM.pow _))
  have supplier := (((modr.pow e).add (Nat.ModEq.refl 1)).dvd_iff dvd_rfl).mp donates
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (pow_pos hr.pos _)),xr,xd,e,d,supplier⟩

end OMASupplierLift

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H2.R2.H2.R2.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H2.R2.H2.R2.H1
-- Credit: @kumagi

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2_H2_R2_H1_R1

open OMASupplierLift

/-- The canonical lifted supplier classes for primes that are 1 modulo 4. -/
def H1 : Prop :=
  ∀ r : ℕ, r < 250100 → r.Prime → r % 4 = 1 → ∃ t : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → r ∈ S →
    (¬ r ∣ 2 ^ padicValNat 2 n + 1) →
    ((∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ r ∧ r ^ 2 ∣ p ^ n.factorization p + 1) ∨
      (∃ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors, p ≠ q ∧ p ≠ 2 ∧ p ≠ r ∧ q ≠ 2 ∧ q ≠ r ∧
        r ∣ p ^ n.factorization p + 1 ∧ r ∣ q ^ n.factorization q + 1)) →
    ∀ p ∈ S, p ≠ r → r ∣ p ^ (n.factorization p % (r - 1)) + 1 →
    (r % 4 = 3 → p % 3 = 1 ∧ Odd (n.factorization p) ∧ 3 ≤ S.card) →
    p ≡ (p%r)^(r^t) [MOD r^(t+1)] →
    p % r^(t+1) ∈ ((Finset.range (r^(t+1))).filter
      (fun x => ¬ r ∣ x ∧ r^(t+1) ∣ x^(r-1)-1 ∧ ∃ e < r-1, r ∣ x^e+1)) →
    ∀ a : ℕ, t + 1 ≤ a → ¬ r ^ (2 ^ a) + 1 ∣ 2 * n

/-- For primes that are 3 modulo 4, there are at most half as many lifted classes as nonzero residues. -/
def H2 : Prop :=
  ∀ r : ℕ, r < 250100 → r.Prime → r % 4 = 3 → ∃ t : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → r ∈ S →
    (¬ r ∣ 2 ^ padicValNat 2 n + 1) →
    ((∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ r ∧ r ^ 2 ∣ p ^ n.factorization p + 1) ∨
      (∃ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors, p ≠ q ∧ p ≠ 2 ∧ p ≠ r ∧ q ≠ 2 ∧ q ≠ r ∧
        r ∣ p ^ n.factorization p + 1 ∧ r ∣ q ^ n.factorization q + 1)) →
    ∀ p ∈ S, p ≠ r → r ∣ p ^ (n.factorization p % (r - 1)) + 1 →
    (r % 4 = 3 → p % 3 = 1 ∧ Odd (n.factorization p) ∧ 3 ≤ S.card) →
    p ≡ (p%r)^(r^t) [MOD r^(t+1)] →
    p % r^(t+1) ∈ ((Finset.range (r^(t+1))).filter
      (fun x => ¬ r ∣ x ∧ r^(t+1) ∣ x^(r-1)-1 ∧ ∃ e < r-1, r ∣ x^e+1)) →
    ((Finset.range (r^(t+1))).filter
      (fun x => ¬ r ∣ x ∧ r^(t+1) ∣ x^(r-1)-1 ∧ ∃ e < r-1, r ∣ x^e+1)).card ≤ (r-1)/2 →
    ((p%r : ℕ) : ZMod r)^((r-1)/2) = -1 →
    ∀ a : ℕ, t + 1 ≤ a → ¬ r ^ (2 ^ a) + 1 ∣ 2 * n

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2_H2_R2.H1 := by
  intro h1 h2 r rlt
  by_cases valid : r.Prime ∧ r ≠ 2
  · obtain ⟨rp,r2⟩ := valid
    have odd := Nat.odd_iff.mp (rp.odd_of_ne_two r2)
    have epos : 0 < r - 1 := by have := rp.two_le; omega
    have supplier (p : ℕ) (pp : p.Prime) (ne : p ≠ r) : ¬ r ∣ p := fun d =>
      ne ((Nat.prime_dvd_prime_iff_eq rp pp).mp d).symm
    by_cases r1 : r % 4 = 1
    · obtain ⟨t, b⟩ := h1 r rlt rp r1
      refine ⟨t+1, ?_⟩
      intro n hn nonSq S hs large adm four h3 h5 h7 h19 hN h16 n64 h31 small h223 h991 h1783 h48
        thick c20 rS noSeed sources p ps ne donate branch deep
      have pp := ((hs p).mp ps).1
      have unit := supplier p pp ne
      have cast := (canonical_lift rp r2 pp.pos unit).mp deep
      have member := supplier_class_mem rp unit (Nat.mod_lt _ epos) deep donate
      exact b n hn nonSq S hs large adm four h3 h5 h7 h19 hN h16 n64 h31 small h223 h991 h1783 h48
        thick c20 rS noSeed sources p ps ne donate branch cast member
    · have r3 : r % 4 = 3 := by omega
      obtain ⟨t, b⟩ := h2 r rlt rp r3
      refine ⟨t+1, ?_⟩
      intro n hn nonSq S hs large adm four h3 h5 h7 h19 hN h16 n64 h31 small h223 h991 h1783 h48
        thick c20 rS noSeed sources p ps ne donate branch deep
      have pp := ((hs p).mp ps).1
      have unit := supplier p pp ne
      have cast := (canonical_lift rp r2 pp.pos unit).mp deep
      have member := supplier_class_mem rp unit (Nat.mod_lt _ epos) deep donate
      have half : ((p%r : ℕ) : ZMod r)^((r-1)/2) = -1 := by
        simpa only [ZMod.natCast_mod] using OMASupplierLift.half_power rp r3 unit donate
      exact b n hn nonSq S hs large adm four h3 h5 h7 h19 hN h16 n64 h31 small h223 h991 h1783 h48
        thick c20 rS noSeed sources p ps ne donate branch cast member (bounded_supplier_classes (t := t) rp r3) half
  · refine ⟨0, ?_⟩
    intro n hn nonSq S hs large adm four h3 h5 h7 h19 hN h16 n64 h31 small h223 h991 h1783 h48
      thick c20 rS
    exact (valid ⟨((hs r).mp rS).1, ((hs r).mp rS).2.1⟩).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2_H2_R2_H1_R1
