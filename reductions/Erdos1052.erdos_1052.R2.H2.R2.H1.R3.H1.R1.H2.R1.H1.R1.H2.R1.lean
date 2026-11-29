import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1_H1_R1
import Mathlib
/-! STATUS: PARTIAL

Cancel all fixed simple-prime shifts forced by the base 3 times the unitary
divisor sum of the odd core. The resulting odd denominator bounds the total
number of prime factors of the exponent with multiplicity. A thresholded
cyclotomic count bounds all squarefree divisor indices involving a large
prime. Large primes two modulo three use up the same factors of three
as the small simple primes two modulo three and the threes in the exponent.

Next remove 5 and 7 if present. Each surviving exponent prime now needs a
proper factor of the residual denominator other than 3 or 5, a complementary
bad residue, and sufficient room in the abundancy ratio. This solves the odd
composite cases for cores 9, 25, 27, 81, 225, and 1225. The two remaining
steps concern prime bases one and two modulo three, respectively.

The packet and Mersenne estimates come from accepted PR #59324. The
squarefree cyclotomic congruence is due to @Mapika, building on
@VestigeClub and @Pixelstorm44. The prime-index witness is adapted from
accepted PR #61784. All three ingredients are specialized below to the
remaining odd denominator after explicit cancellation.
-/
-- Credit: @sarrazola
section
/-! Packet allocation and the dyadic leaf estimates below are from accepted PR #59324 by @sarrazola. -/
open Finset
namespace RootLegacy
/- Distribute the exact shifted-prime balance over any factorization of its
numerator. Removing the largest remaining prime ensures no unprocessed shift
can still supply that prime. -/
theorem distribute_packets (I S : Finset ℕ) (B : ℕ → ℕ) (C : ℕ)
    (primes : ∀ p ∈ S, p.Prime ∧ 3 ≤ p)
    (bal : (∏ i ∈ I, B i)*(∏ p ∈ S, (1+p)) = C*(∏ p ∈ S, p)) :
    ∃ M : ℕ → ℕ, ∃ T : ℕ → Finset ℕ, (∏ i ∈ I, M i) = C ∧
      ∀ i ∈ I, T i ⊆ S ∧ B i*(∏ p ∈ T i, (1+p)) = M i*(∏ p ∈ T i, p) := by
  classical
  induction S using Finset.induction_on_max generalizing B with
  | empty =>
    refine ⟨B,fun _ => ∅, by simpa using bal,?_⟩
    simp
  | insert p S smaller ih =>
    have off : p ∉ S := fun h => (smaller p h).false
    have pp := (primes p (mem_insert_self _ _)).1
    have lo := (primes p (mem_insert_self _ _)).2
    have rest (r : ℕ) (hr : r ∈ S) := primes r (mem_insert_of_mem hr)
    have notShift (r : ℕ) (hr : r ∈ insert p S) : ¬ p ∣ 1+r := by
      rcases mem_insert.mp hr with heq|hr
      · subst r
        intro h; have : p ∣ 1 := (Nat.dvd_add_left (dvd_refl p)).mp h; exact pp.not_dvd_one this
      · have lt := smaller r hr
        have ro := (rest r hr).1.odd_of_ne_two (by have := (rest r hr).2; omega)
        have po := pp.odd_of_ne_two (by omega)
        obtain ⟨i,hi⟩ := ro
        obtain ⟨j,hj⟩ := po
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hit : p ∣ (∏ i ∈ I, B i)*(∏ r ∈ insert p S, (1+r)) := bal ▸
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun t : ℕ => t) (mem_insert_self p S)) C
    have into := (pp.dvd_mul.mp hit).resolve_right
      (fun h => by obtain ⟨r,hr,dh⟩ := (pp.prime.dvd_finsetProd_iff _).mp h; exact notShift r hr dh)
    obtain ⟨j,hj,dj⟩ := (pp.prime.dvd_finsetProd_iff _).mp into
    obtain ⟨z,hz⟩ := dj
    let B' := Function.update B j (z*(1+p))
    have bnew : (∏ i ∈ I, B' i) = z*(1+p)*∏ i ∈ I.erase j, B i := by
      simpa [B', Finset.sdiff_singleton_eq_erase] using Finset.prod_update_of_mem hj B (z*(1+p))
    have bold : (∏ i ∈ I, B i) = p*z*∏ i ∈ I.erase j, B i := by
      rw [← hz, Finset.mul_prod_erase _ _ hj]
    rw [bold, Finset.prod_insert off, Finset.prod_insert off] at bal
    have newBal : (∏ i ∈ I, B' i)*(∏ r ∈ S,(1+r)) = C*(∏ r ∈ S,r) := by
      rw [bnew]
      apply Nat.eq_of_mul_eq_mul_left pp.pos
      linear_combination bal
    obtain ⟨M,T,product,tracks⟩ := ih B' rest newBal
    refine ⟨M,Function.update T j (insert p (T j)),product,?_⟩
    intro i hi
    obtain ⟨sub,track⟩ := tracks i hi
    by_cases eq : i=j
    · subst i
      rw [Function.update_self]
      have nf : p ∉ T j := fun h => off (sub h)
      refine ⟨insert_subset_insert _ sub,?_⟩
      simp only [B',Function.update_self] at track
      rw [hz,prod_insert nf,prod_insert nf]
      linear_combination p*track
    · rw [Function.update_of_ne eq]
      rw [show B' i = B i by simp [B',eq]] at track
      exact ⟨sub.trans (subset_insert _ _),track⟩
/- Pure dyadic outputs force their odd shift divisors back into their denominator. -/
theorem pure_leaf_estimate {F k : ℕ} {T : Finset ℕ}
    (primes : ∀ p ∈ T, p.Prime ∧ 3 ≤ p)
    (eq : F*(∏ p ∈ T,(1+p))=2^k*(∏ p ∈ T,p)) :
    ∃ L ⊆ T, (∀ p ∈ L, ∃ j : ℕ, p+1=2^j) ∧
      (∑ p ∈ T, (1:ℝ)/((p:ℝ)-1)) ≤ 2*(∑ p ∈ L, (1:ℝ)/((p:ℝ)-1)) := by
  let oddPart := fun n : ℕ => n/2^(n.factorization 2)
  let cost := fun n : ℕ => ArithmeticFunction.cardFactors (oddPart n)
  classical
  let L := T.filter (fun p => ∃ j : ℕ, p+1=2^j)
  let N := T \ L
  have sub : L ⊆ T := filter_subset _ _
  have tpos : (∏ p ∈ T, p) ≠ 0 := prod_ne_zero_iff.mpr (fun p hp => (primes p hp).1.ne_zero)
  have spos : (∏ p ∈ T, (1+p)) ≠ 0 := prod_ne_zero_iff.mpr (fun _ _ => by omega)
  have fpos : F≠0 := by rintro rfl; simp [tpos] at eq
  have one (r : ℕ) (hr : r ∈ T) : (∑ p ∈ T,(1+p).factorization r) ≤ 1 := by
    have pr := (primes r hr).1
    have r2 : r ≠ 2 := by have := (primes r hr).2; omega
    have not2 : ¬ r ∣ 2^k := fun dv => r2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow dv))
    have val : (∏ p ∈ T,p).factorization r=1 := by
      rw [Nat.factorization_prod (fun p hp => (primes p hp).1.ne_zero), Finsupp.finsetSum_apply]
      rw [sum_congr rfl (fun p hp => by rw [(primes p hp).1.factorization,Finsupp.single_apply])]
      simp [hr]
    have factor := congrArg (fun m : ℕ => m.factorization r) eq
    simp only [Nat.factorization_mul fpos spos, Nat.factorization_mul (by positivity : 2^k ≠ 0) tpos,
      Finsupp.add_apply, val, Nat.factorization_eq_zero_of_not_dvd not2, zero_add,
      Nat.factorization_prod_apply (g:=fun p : ℕ => 1+p) (fun _ _ => by omega)] at factor
    omega
  have child (p : ℕ) (hp : p ∈ N) : ∃ r ∈ T, r ∣ 1+p ∧ 2*r ≤ 1+p := by
    obtain ⟨ht,notleaf⟩ := mem_sdiff.mp hp
    have nz : 1+p ≠ 0 := by omega
    let j := (1+p) / 2^((1+p).factorization 2)
    have notone : j ≠ 1 := by
      intro hj
      have fac := Nat.ordProj_mul_ordCompl_eq_self (1+p) 2
      change 2^((1+p).factorization 2)*j = 1+p at fac
      rw [hj,mul_one] at fac
      exact notleaf (mem_filter.mpr ⟨ht,_,by simpa [Nat.add_comm] using fac.symm⟩)
    obtain ⟨r,prime,dvdj⟩ := Nat.exists_prime_and_dvd notone
    have dvd : r ∣ 1+p := dvdj.trans (Nat.ordCompl_dvd _ _)
    have r2 : r≠2 := by rintro rfl; exact Nat.not_dvd_ordCompl Nat.prime_two nz dvdj
    have notpow : ¬r ∣ 2^k := fun h => r2 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp (prime.dvd_of_dvd_pow h))
    have rhs : r ∣ 2^k*(∏ p ∈ T,p) := eq ▸ dvd_mul_of_dvd_right (dvd.trans (dvd_prod_of_mem _ ht)) _
    obtain ⟨s,hs,ds⟩ := (prime.prime.dvd_finsetProd_iff _).mp ((prime.dvd_mul.mp rhs).resolve_left notpow)
    have rt : r ∈ T := (Nat.prime_dvd_prime_iff_eq prime (primes s hs).1).mp ds ▸ hs
    have op := (primes p ht).1.odd_of_ne_two (by have := (primes p ht).2; omega)
    obtain ⟨v,hv⟩ := op
    have d2 : 2 ∣ 1+p := by omega
    have both := ((Nat.coprime_primes Nat.prime_two prime).mpr (Ne.symm r2)).mul_dvd_of_dvd_of_dvd d2 dvd
    exact ⟨r,rt,dvd,Nat.le_of_dvd (by omega) both⟩
  let successor := fun p : ℕ => if hp : p ∈ N then (child p hp).choose else 0
  have good (p : ℕ) (hp : p ∈ N) : successor p ∈ T ∧ successor p ∣ 1+p ∧ 2*successor p ≤ 1+p := by
    simpa [successor,hp] using (child p hp).choose_spec
  have inject : Set.InjOn successor N := by
    intro p hp s hs same
    by_contra different
    let r := successor p
    have rp := good p hp
    have rs := good s hs
    rw [← same] at rs
    have pr := (primes r rp.1).1
    have pair : ({p,s} : Finset ℕ) ⊆ T := by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl
      · exact (mem_sdiff.mp hp).1
      · exact (mem_sdiff.mp hs).1
    have sumle := sum_le_sum_of_subset_of_nonneg (f:=fun t : ℕ => (1+t).factorization r) pair (fun _ _ _ => Nat.zero_le _)
    rw [sum_pair different] at sumle
    have first := pr.factorization_pos_of_dvd (by omega : 1+p ≠ 0) rp.2.1
    have second := pr.factorization_pos_of_dvd (by omega : 1+s ≠ 0) rs.2.1
    have total := one r rp.1
    omega
  let w := fun p : ℕ => (1:ℝ)/((p:ℝ)-1)
  have contract (p : ℕ) (hp : p∈N) : 2*w p ≤ w (successor p) := by
    obtain ⟨hit,_,bound⟩ := good p hp
    have pbound := (primes p (mem_sdiff.mp hp).1).2
    have sbound := (primes _ hit).2
    have preal : (1:ℝ) < p := by exact_mod_cast (by omega : 1 < p)
    have sreal : (1:ℝ) < successor p := by exact_mod_cast (by omega : 1 < successor p)
    have chain : 2*(successor p:ℝ) ≤ 1+p := by exact_mod_cast bound
    dsimp [w]
    rw [← mul_div_assoc, mul_one]
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    linarith
  have shrink := sum_le_sum contract
  rw [← mul_sum,← sum_image inject] at shrink
  have inside : N.image successor ⊆ T := by
    intro r hr
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
    exact (good p hp).1
  have cost := sum_le_sum_of_subset_of_nonneg (f:=w) inside (fun p hp _ => by
    have h := (primes p hp).2
    have : (1:ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
    exact div_nonneg (by norm_num) (by linarith))
  have split : (∑ p ∈ N,w p)+(∑ p ∈ L,w p) = ∑ p ∈ T,w p := sum_sdiff sub
  refine ⟨L,sub,fun p hp => (mem_filter.mp hp).2,?_⟩
  change (∑ p ∈ T,w p) ≤ 2*(∑ p ∈ L,w p)
  linarith

theorem ratio_budget {b u : ℕ} {S T : Finset ℕ} (bnz : 0 < b)
    (bu : b ≤ u) (pr : ∀ p ∈ S, p.Prime) (sub : T ⊆ S)
    (eq : u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S,p)) :
    (∏ p ∈ T, (1+1/(p:ℝ))) ≤ 2 := by
  have subset := Finset.prod_le_prod_of_subset_of_one_le (f:=fun p : ℕ => 1+1/(p:ℝ)) sub
    (fun _ _ => by positivity) (fun p _ _ => by linarith [show 0 ≤ 1/(p:ℝ) by positivity])
  apply subset.trans
  have den0 : (0:ℝ) < ∏ p ∈ S,(p:ℝ) := Finset.prod_pos (fun p hp => by exact_mod_cast (pr p hp).pos)
  have eqr := congrArg (fun n : ℕ => (n : ℝ)) eq
  push_cast at eqr
  have mono : (b:ℝ) ≤ u := by exact_mod_cast bu
  have upos : (0:ℝ) < u := by exact_mod_cast bnz.trans_le bu
  have prod : (∏ p ∈ S, (1+1/(p:ℝ))) =
      (∏ p ∈ S, (1+(p:ℝ))) / ∏ p ∈ S,(p:ℝ) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have non : (p:ℝ) ≠ 0 := by exact_mod_cast (pr p hp).ne_zero
    field_simp
    <;> ring
  rw [prod]
  apply (div_le_iff₀ den0).mpr
  apply le_of_mul_le_mul_left (a:= (u:ℝ)) _ upos
  rw [eqr]
  nlinarith [mul_nonneg (sub_nonneg.mpr mono) den0.le]

namespace ForestBound

lemma leaf_weights (L : Finset ℕ) (i : ℕ → ℕ) (X : ℝ) (hX : 8 ≤ X)
    (shape : ∀ p ∈ L, (p : ℝ) + 1 = 4 * X * 4 ^ i p) :
    X * (∑ p ∈ L, 1 / ((p : ℝ) - 1)) ≤ 16 / 45 := by
  classical
  have inj : Set.InjOn i ↑L := by
    intro a ha b hb he
    have hab := shape a ha
    rw [he, ← shape b hb] at hab
    exact_mod_cast (show (a : ℝ) = b by linarith)
  have single (p : ℕ) (hp : p ∈ L) : X * (1 / ((p : ℝ)-1)) ≤
      (4/15 : ℝ) * (1/4 : ℝ) ^ i p := by
    have pows : 1 ≤ (4:ℝ)^i p := one_le_pow₀ (by norm_num)
    have prod : 8 ≤ X * 4 ^ i p := by nlinarith [mul_nonneg (sub_nonneg.mpr hX) (sub_nonneg.mpr pows)]
    have form := shape p hp
    have pos : 0 < (p : ℝ)-1 := by nlinarith
    rw [div_pow, one_pow, mul_one_div, mul_one_div]
    apply (div_le_div_iff₀ pos (by positivity)).mpr
    nlinarith
  have series := hasSum_geometric_of_lt_one (r := (1/4:ℝ)) (by norm_num) (by norm_num)
  have hs := series.summable.sum_le_tsum (L.image i) (fun n _ => by positivity)
  rw [series.tsum_eq, Finset.sum_image inj] at hs
  norm_num only [show (1-(1/4:ℝ))⁻¹ = 4/3 by norm_num] at hs
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ p ∈ L, (4/15 : ℝ) * (1/4 : ℝ)^i p := Finset.sum_le_sum single
    _ ≤ 16/45 := by rw [← Finset.mul_sum]; linarith

lemma reciprocal_product (T : Finset ℕ) (hp : ∀ p ∈ T, 2 ≤ p) :
    1 - (∑ p ∈ T, 1 / ((p : ℝ) - 1)) ≤
      ∏ p ∈ T, (1 + 1 / (p : ℝ))⁻¹ := by
  let den := fun (c : ℕ) (F : Finset ℕ) => c*(∏p∈F,p)
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T ht ih =>
    have p2 : 2 ≤ p := hp p (by simp)
    have pr : (2 : ℝ) ≤ p := by exact_mod_cast p2
    have sub : ∀ k ∈ T, 2 ≤ k := fun k hk => hp k (by simp [hk])
    have acc := ih sub
    have sumNonneg : 0 ≤ ∑ k ∈ T, 1 / ((k : ℝ)-1) := by
      apply Finset.sum_nonneg
      intro k hk
      have bound : (2:ℝ) ≤ k := by exact_mod_cast sub k hk
      exact one_div_nonneg.mpr (by linarith)
    have pos : 0 < (p:ℝ) := by linarith
    have den : 0 < (p:ℝ)-1 := by linarith
    have scal : (1 + 1 / (p:ℝ))⁻¹ = (p:ℝ) / (p + 1) := by field_simp
    rw [Finset.sum_insert ht, Finset.prod_insert ht, scal]
    apply le_trans _ (mul_le_mul_of_nonneg_left acc (by positivity))
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have hdiv : 1 ≤ (1 / ((p:ℝ)-1)) * (p+1) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ den]; linarith
    linarith

lemma forest_impossible (T L : Finset ℕ) (i : ℕ → ℕ) (X : ℝ) (q : ℕ)
    (hX : 8 ≤ X) (hq : 2 ≤ q) (hp : ∀ p ∈ T, 2 ≤ p)
    (shape : ∀ p ∈ L, (p : ℝ)+1 = 4*X*4^i p)
    (tree : (∑ p ∈ T, 1/((p:ℝ)-1)) ≤ 2 * ∑ p ∈ L, 1/((p:ℝ)-1))
    (ratio : (∏ p ∈ T, (1 + 1/(p:ℝ))⁻¹) = (1 + 1 / X^q) / (1 + 1/X)) : False := by
  have b := leaf_weights L i X hX shape
  have a := reciprocal_product T hp
  rw [ratio] at a
  have xp : 0 < X := by linarith
  have havePow : X^2 ≤ X^q := pow_le_pow_right₀ (by linarith) hq
  have hi : 1/X^q ≤ 1/X^2 := one_div_le_one_div_of_le (by positivity) havePow
  have scaled := mul_le_mul_of_nonneg_left tree xp.le
  have cut : (1 - 32/(45*X)) ≤ (1+1/X^2)/(1+1/X) := by
    apply le_trans _ (a.trans (div_le_div_of_nonneg_right (by linarith) (by positivity)))
    have : (∑ p ∈ T, 1/((p:ℝ)-1)) ≤ 32/(45*X) := by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith
    linarith
  field_simp [ne_of_gt xp] at cut
  nlinarith [mul_nonneg (sub_nonneg.mpr hX) xp.le]

end ForestBound

namespace ForestBound

lemma pure_packet_impossible (x q : ℕ) (T L : Finset ℕ) (ox : Odd x) (hx : 3 ≤ x)
    (hq : 2 ≤ q) (sub : L ⊆ T) (ps : ∀ p ∈ T, p.Prime ∧ 2^x < p)
    (leaves : ∀ p ∈ L, ∃ k : ℕ, p+1 = 2^k)
    (tree : (∑ p ∈ T, 1/((p:ℝ)-1)) ≤ 2 * ∑ p ∈ L, 1/((p:ℝ)-1))
    (ratio : (∏ p ∈ T, (1 + 1/(p:ℝ))) =
        (1 + 1/(2:ℝ)^x) / (1 + 1/((2:ℝ)^x)^q)) : False := by
  classical
  have lift (p : ℕ) (hp : p ∈ L) : ∃ i : ℕ, (p:ℝ)+1 = 4*(2:ℝ)^x*4^i := by
    obtain ⟨k, hk⟩ := leaves p hp
    obtain ⟨pp, g⟩ := ps p (sub hp)
    have xk : x < k := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0 < 2) h
      omega
    have mm : mersenne k = p := by unfold mersenne; omega
    have oddk := (Nat.Prime.of_mersenne (mm ▸ pp)).odd_of_ne_two (by omega)
    obtain ⟨u,hu⟩ := oddk
    obtain ⟨v,hv⟩ := ox
    let i := (k-x-2)/2
    have ki : k = x + 2 + 2*i := by dsimp [i]; omega
    refine ⟨i, ?_⟩
    have realHK : (p:ℝ)+1 = 2^k := by exact_mod_cast hk
    rw [realHK, ki, pow_add, pow_add, pow_mul]
    ring
  let i : ℕ → ℕ := fun p => if hp : p∈L then (lift p hp).choose else 0
  have shape (p : ℕ) (hp : p∈L) : (p:ℝ)+1 = 4*(2:ℝ)^x*4^(i p) := by
    simpa [i,hp] using (lift p hp).choose_spec
  apply forest_impossible T L i ((2:ℝ)^x) q _ hq (fun p h => (ps p h).1.two_le) shape tree
  · rw [Finset.prod_inv_distrib, ratio, inv_div]
  · calc
      (8:ℝ) = 2^3 := by norm_num
      _ ≤ 2^x := pow_le_pow_right₀ (by norm_num) hx

end ForestBound

namespace ForestBound

lemma packet_ratio (x q F k : ℕ) (T : Finset ℕ) (hx : 3 ≤ x) (hq : 2 ≤ q)
    (ps : ∀ p ∈ T, p.Prime)
    (block : F * (2^x+1) = (2^x)^q + 1)
    (track : F * (∏ p ∈ T, (1+p)) = 2^k * (∏ p ∈ T, p))
    (budget : (∏ p ∈ T, (1 + 1/(p:ℝ))) ≤ 2) :
    (∀ p ∈ T, 2^x < p) ∧ (∏ p ∈ T, (1 + 1/(p:ℝ))) =
        (1 + 1/(2:ℝ)^x) / (1 + 1/((2:ℝ)^x)^q) := by
  classical
  let X : ℕ := 2^x
  let w := x*(q-1)
  let W : ℕ := 2^w
  let P := ∏ p ∈ T, (1+1/(p:ℝ))
  have xbig : 8 ≤ X := Nat.pow_le_pow_right (by decide : 0 < 2) hx
  have ab : X^q = W*X := by
    have : q = (q-1)+1 := by omega
    conv_lhs => rw [this, pow_succ]
    simp [X,W,w,pow_mul]
  have wbig : 2 ≤ W := by
    have : 1 ≤ w := by dsimp [w]; exact Nat.mul_pos (by omega) (by omega)
    exact Nat.pow_le_pow_right (by decide : 0<2) this
  have bc : F*(X+1) = W*X + 1 := by simpa only [← ab] using block
  have fw : F < W := by
    by_contra! bad
    have := Nat.mul_le_mul_right (X+1) bad
    nlinarith
  have wf : W < 2*F := by
    by_contra! bad
    have := Nat.mul_le_mul_right X bad
    nlinarith [Nat.mul_le_mul_left F (by omega : 1 ≤ X)]
  have ft : 0 < F := by omega
  have scale : (F:ℝ)*P = 2^k := by
    have nz : (∏ p ∈ T, (p:ℝ)) ≠ 0 :=
      prod_ne_zero_iff.mpr (fun p hp => by exact_mod_cast (ps p hp).ne_zero)
    have z : (F:ℝ) * (∏ p ∈ T, (1+(p:ℝ))) = (2:ℝ)^k * (∏ p ∈ T, (p:ℝ)) := by
      have eq := congrArg (Nat.castRingHom ℝ) track
      simpa using eq
    apply mul_right_cancel₀ nz
    dsimp [P]
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    convert z using 2
    apply Finset.prod_congr rfl
    intro p hp
    have pn : (p:ℝ) ≠ 0 := by exact_mod_cast (ps p hp).ne_zero
    field_simp
    <;> ring
  have p1 : 1 ≤ P := Finset.one_le_prod (fun p _ => by linarith [show 0 ≤ 1/(p:ℝ) by positivity])
  have sk1 : F ≤ 2^k := by
    exact_mod_cast (show (F:ℝ) ≤ (2:ℝ)^k by nlinarith [show 0 ≤ (F:ℝ) by positivity])
  have sk2 : 2^k ≤ 2*F := by
    change P ≤ 2 at budget
    exact_mod_cast (show (2:ℝ)^k ≤ 2*F by nlinarith [mul_nonneg (show 0 ≤ (F:ℝ) by positivity) (sub_nonneg.mpr budget)])
  have kw : k = w := by
    rcases lt_trichotomy k w with h|h|h
    · have a : 2^(k+1) ≤ W := Nat.pow_le_pow_right (by decide) h
      rw [pow_succ] at a
      omega
    · exact h
    · have a := Nat.pow_le_pow_right (by decide : 0<2) (show w+1 ≤ k by omega)
      rw [pow_succ] at a
      change W*2 ≤ 2^k at a
      omega
  have wb : (W:ℝ) > 0 := by exact_mod_cast (show 0<W by omega)
  have xb : (X:ℝ) > 0 := by exact_mod_cast (show 0<X by omega)
  have fb : (F:ℝ) > 0 := by exact_mod_cast ft
  have sr : (F:ℝ)*P = W := by simpa [W,kw] using scale
  have br : (F:ℝ)*((X:ℝ)+1) = (W:ℝ)*X + 1 := by exact_mod_cast bc
  have wr : (X:ℝ)^q = (W:ℝ)*X := by exact_mod_cast ab
  have key : P = (1+1/(X:ℝ))/(1+1/(X:ℝ)^q) := by
    rw [wr]
    apply (eq_div_iff (by positivity)).mpr
    field_simp
    linear_combination ((X:ℝ)+1)*sr - P*br
  have small : P < 1+1/(X:ℝ) := by
    rw [key]
    apply div_lt_self (by positivity) (by linarith [show 0 < 1/(X:ℝ)^q by positivity])
  refine ⟨?_, by simpa [X,P] using key⟩
  intro p hp
  have pn : 0 < (p:ℝ) := by exact_mod_cast (ps p hp).pos
  have term : 1+1/(p:ℝ) ≤ P := by
    have h := Finset.prod_le_prod_of_subset_of_one_le (f:=fun r : ℕ => 1+1/(r:ℝ))
      (Finset.singleton_subset_iff.mpr hp)
      (fun _ _ => by positivity) (fun r _ _ => by linarith [show 0 ≤ 1/(r:ℝ) by positivity])
    simpa [P] using h
  have lt : 1/(p:ℝ) < 1/(X:ℝ) := by linarith
  exact_mod_cast (lt_of_not_ge (fun h => (not_lt_of_ge (one_div_le_one_div_of_le pn h)) lt) : (X:ℝ)<p)

end ForestBound
end RootLegacy
end


section
/-! The modular seed-prime witness lemmas follow the accepted proof of the
sibling H1 (PR #61784, @sarrazola). The residual-denominator argument below
allows odd cores with primes equal to three or two modulo three. -/
open Finset
namespace RootClean
theorem mem_of_prime_dvd_prod {S : Finset ℕ} (hS : ∀ t ∈ S, t.Prime) {s : ℕ} (hs : s.Prime)
    (h : s ∣ ∏ t ∈ S, t) : s ∈ S := by
  obtain ⟨t, ht, hst⟩ := (hs.prime.dvd_finsetProd_iff (fun t : ℕ => t)).mp h
  have := ((hS t ht).dvd_iff_eq hs.ne_one).mp hst
  exact this ▸ ht

theorem exists_prime_two_mod_three (n : ℕ) (hn : n % 3 = 2) :
    ∃ s, s.Prime ∧ s ∣ n ∧ s % 3 = 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    by_cases h : p % 3 = 2
    · exact ⟨p, hp, hpn, h⟩
    · obtain ⟨k, rfl⟩ := hpn
      have hp3 : p % 3 = 1 := by
        have h0 : p % 3 ≠ 0 := by
          intro h0
          have : 3 ∣ p * k := dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h0) k
          omega
        omega
      have hk : k % 3 = 2 := by
        rw [Nat.mul_mod, hp3, one_mul, Nat.mod_mod] at hn
        exact hn
      have hk0 : k ≠ 0 := by rintro rfl; simp at hn
      have hlt : k < p * k := by
        have := hp.two_le
        nlinarith [Nat.pos_of_ne_zero hk0]
      obtain ⟨s, hs, hsk, hs3⟩ := ih k hlt hk
      exact ⟨s, hs, dvd_mul_of_dvd_right hsk p, hs3⟩

theorem seed_mod_eight {a s : ℕ} (ha : Odd a) (hs : s.Prime) (hd : s ∣ 2^a+1) :
    s % 8 = 1 ∨ s % 8 = 3 := by
  obtain ⟨k, hk⟩ := ha
  have hne : s ≠ 2 := by
    rintro rfl
    have : 2 ∣ 2^a := dvd_pow_self 2 (by omega)
    omega
  have : Fact s.Prime := ⟨hs⟩
  have hz : (2:ZMod s)^a + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff (2^a+1) s).2 hd
  apply (ZMod.exists_sq_eq_neg_two_iff hne).mp
  refine ⟨(2:ZMod s)^(k+1), ?_⟩
  rw [← pow_add, show k+1+(k+1) = a+1 by omega, pow_succ]
  linear_combination -2*hz

/- A number that is 3 mod 8, all of whose prime factors are 1 or 3 mod 8, has a prime factor 3 mod 8. -/
theorem exists_prime_three_mod_eight (n : ℕ) (hn : n % 8 = 3)
    (hall : ∀ p, p.Prime → p ∣ n → p % 8 = 1 ∨ p % 8 = 3) :
    ∃ s, s.Prime ∧ s ∣ n ∧ s % 8 = 3 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    rcases hall p hp hpn with h1 | h3
    · obtain ⟨k, rfl⟩ := hpn
      have hk : k % 8 = 3 := by
        rw [Nat.mul_mod, h1, one_mul, Nat.mod_mod] at hn
        exact hn
      have hk0 : k ≠ 0 := by rintro rfl; simp at hn
      have hlt : k < p * k := by
        have := hp.two_le
        nlinarith [Nat.pos_of_ne_zero hk0]
      obtain ⟨s, hs, hsk, hs3⟩ := ih k hlt hk (fun r hr hrk => hall r hr (dvd_mul_of_dvd_right hrk p))
      exact ⟨s, hs, dvd_mul_of_dvd_right hsk p, hs3⟩
    · exact ⟨p, hp, hpn, h3⟩

/- Nine does not divide 2^q+1 when 3 does not divide q. -/
theorem not_nine_dvd_pow_add_one {q : ℕ} (hq : ¬ 3 ∣ q) : ¬ 9 ∣ 2^q+1 := by
  intro h
  have e : 2^q = 64^(q/6) * 2^(q%6) := by
    rw [show (64:ℕ) = 2^6 by norm_num, ← pow_mul, ← pow_add, Nat.div_add_mod]
  have hm : (2^q+1) % 9 = (2^(q%6) + 1) % 9 := by
    rw [e, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have hr : q % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have h3 : q % 6 ≠ 0 ∧ q % 6 ≠ 3 := by omega
  interval_cases hq6 : q % 6 <;> simp_all <;> omega


theorem large_seed_witness {a q : ℕ} (hodd : Odd a) (hq : q.Prime)
    (hqa : q ∣ a) (big : 3 < q) :
    ∃ s : ℕ, s.Prime ∧ q<s ∧ s%8=3 ∧ s∣2^a+1 ∧ q∣s-1 := by
  have hq2 : q≠2 := by omega
  have hqo := hq.odd_of_ne_two hq2
  have hq3' : ¬3∣q := by
    intro d
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp d
    omega
  have hqge : 3 ≤ q := by omega
  obtain ⟨k, rfl⟩ := hqa
  obtain ⟨-, hk⟩ := Nat.odd_mul.mp hodd
  -- 2^q+1 divides 2^a+1
  have hdivq : 2^q+1 ∣ 2^(q*k)+1 := by
    have := hk.nat_add_dvd_pow_add_pow (2^q) 1
    simpa [← pow_mul] using this
  -- W = (2^q+1)/3 is 3 mod 8
  have h3q : 3 ∣ 2^q+1 := by
    have := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1.twoPowOddModThree hqo
    omega
  obtain ⟨W, hW⟩ := h3q
  have h8 : (2^q+1) % 8 = 1 := by
    have h83 : 2^3 ∣ 2^q := pow_dvd_pow 2 hqge
    norm_num at h83
    omega
  have hW8 : W % 8 = 3 := by omega
  have hWall : ∀ p, p.Prime → p ∣ W → p % 8 = 1 ∨ p % 8 = 3 := fun p hp hpW =>
    seed_mod_eight hodd hp ((dvd_mul_of_dvd_right hpW 3).trans (hW ▸ hdivq))
  obtain ⟨s, hs, hsW, hs8⟩ := exists_prime_three_mod_eight W hW8 hWall
  have hsq : s ∣ 2^q+1 := hW ▸ dvd_mul_of_dvd_right hsW 3
  have hsA : s ∣ 2^(q*k)+1 := hsq.trans hdivq
  have hs3 : s ≠ 3 := by
    rintro rfl
    exact not_nine_dvd_pow_add_one hq3' (hW ▸ Nat.mul_dvd_mul_left 3 hsW)
  -- q < s by the order of -2 mod s
  have ord : q∣s-1 := by
    have : Fact s.Prime := ⟨hs⟩
    have hz : (2:ZMod s)^q + 1 = 0 := by simpa using (ZMod.natCast_eq_zero_iff (2^q+1) s).2 hsq
    have hy : (-2 : ZMod s)^q = 1 := by rw [hqo.neg_pow]; linear_combination -hz
    rcases (Nat.dvd_prime hq).mp (orderOf_dvd_of_pow_eq_one hy) with h1 | hqq
    · exfalso
      rw [orderOf_eq_one_iff] at h1
      have h3s : ((3 : ℕ) : ZMod s) = 0 := by push_cast; linear_combination -h1
      have := (ZMod.natCast_eq_zero_iff 3 s).mp h3s
      exact hs3 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_three).mp this)
    · have hne : (-2 : ZMod s) ≠ 0 := by
        intro h0; rw [h0, zero_pow hq.ne_zero] at hy; exact zero_ne_one hy
      have hdvd := ZMod.orderOf_dvd_card_sub_one hne
      rw [hqq] at hdvd
      exact hdvd
  have hqs := Nat.le_of_dvd (by have := hs.two_le; omega : 0<s-1) ord
  exact ⟨s,hs,by omega,hs8,hsA,ord⟩

theorem clean_shifts {D k : ℕ} {T : Finset ℕ}
    (prime : ∀p∈T,p.Prime) (three : 3∉T)
    (clean : ∀r,r.Prime → r≠2 → r∣D → r%3=1)
    (track : (∏p∈T,(1+p)) ∣ 2^k*D*(∏p∈T,p)) :
    ∀p∈T,p%3=1 ∧ p%8≠3 := by
  have reach {p r : ℕ} (hp : p∈T) (pr : r.Prime) (odd : r≠2) (hit : r∣1+p) :
      r∣D ∨ r∈T := by
    have d := (hit.trans (Finset.dvd_prod_of_mem (fun t : ℕ => 1+t) hp)).trans track
    rcases pr.dvd_mul.mp d with left|right
    · rcases pr.dvd_mul.mp left with two|core
      · exact (odd ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow two))).elim
      · exact Or.inl core
    · exact Or.inr (mem_of_prime_dvd_prod prime pr right)
  have residues (p : ℕ) (hp : p∈T) : p%3=1 := by
    have nonzero : ¬3∣p := fun d => three (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (prime p hp)).mp d).symm ▸ hp)
    have notTwo : ¬3∣1+p := by
      intro d
      rcases reach hp Nat.prime_three (by decide) d with core|mem
      · have h := clean 3 Nat.prime_three (by decide) core
        omega
      · exact three mem
    omega
  intro p hp
  refine ⟨residues p hp,?_⟩
  intro h8
  let z := (1+p)/4
  have split : 1+p=4*z := by dsimp [z];omega
  have odd : z%2=1 := by dsimp [z]; omega
  have mod3 := residues p hp
  obtain ⟨r,pr,d,modr⟩ := exists_prime_two_mod_three z (by omega)
  have r2 : r≠2 := by rintro rfl; omega
  rcases reach hp pr r2 (split ▸ dvd_mul_of_dvd_right d 4) with core|mem
  · have := clean r pr r2 core; omega
  · have := residues r mem;omega

/- Unitary-product factorization from the preceding event reduction on the same balance. -/
lemma sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) =
      (2 ^ a + 1) * (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) := by
  have hb : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have hc0 : c ≠ 0 := hc.pos.ne'
  have h2c : ¬ 2 ∣ c := by obtain ⟨i, hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2 ^ a * c).factorization p =
      (if 2 = p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0, Nat.prime_two.factorization_pow]
    simp only [Finsupp.add_apply, Finsupp.single_apply, eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0, Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert h2, hfac]
  simp only [if_true, h2val, add_zero, Nat.add_comm 1 (2 ^ a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]


theorem cancel_packet {S F : Finset ℕ} {U c a g D : ℕ} (sub : F ⊆ S)
    (gp : 0<g) (gleft : g ∣ U*(∏p∈F,(1+p))) (right : c*(∏p∈F,p)=g*D)
    (bal : U*(∏p∈S,(1+p))=2*(2^a*c)*(∏p∈S,p)) :
    (∏p∈S\F,(1+p)) ∣ 2^(a+1)*D*(∏p∈S\F,p) := by
  apply (Nat.mul_dvd_mul_iff_left gp).mp
  have eq : (U*(∏p∈F,(1+p)))*(∏p∈S\F,(1+p)) =
      g*(2^(a+1)*D*(∏p∈S\F,p)) := by
    calc
      _ = U*(∏p∈S,(1+p)) := by rw [←Finset.prod_sdiff (f:=fun p => 1+p) sub]; ac_rfl
      _ = 2*(2^a*c)*(∏p∈S,p) := bal
      _ = 2^(a+1)*(c*(∏p∈F,p))*(∏p∈S\F,p) := by
        rw [←Finset.prod_sdiff (f:=fun p => p) sub,pow_succ]; ac_rfl
      _ = _ := by rw [right]; ac_rfl
  exact eq ▸ Nat.mul_dvd_mul gleft (dvd_refl _)

/- An odd prime forced by the fixed numerator or by a previously included
shift is itself a divisor of the core or a simple prime. -/
theorem forced_mem {a c U : ℕ} {S : Finset ℕ} (ps : ∀p∈S,p.Prime)
    (bal : U*(∏p∈S,(1+p))=2*(2^a*c)*(∏p∈S,p))
    {r:ℕ} (rp:r.Prime) (r2:r≠2) (rc:¬r∣c)
    (use : r∣U ∨ ∃p∈S,r∣1+p) : r∈S := by
  let oddPart := fun n : ℕ => n/2^(n.factorization 2)
  let cost := fun n : ℕ => ArithmeticFunction.cardFactors (oddPart n)
  have cost : r ∣ U*(∏p∈S,(1+p)) := by
    rcases use with h|⟨p,hp,d⟩
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right (d.trans (Finset.dvd_prod_of_mem (fun p : ℕ => 1+p) hp)) _
  rw [bal] at cost
  rcases rp.dvd_mul.mp cost with h|h
  · rcases rp.dvd_mul.mp h with t|h
    · exact (r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp t)).elim
    · rcases rp.dvd_mul.mp h with t|t
      · exact (r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow t))).elim
      · exact (rc t).elim
  · exact mem_of_prime_dvd_prod ps rp h

/- In a fully canceled packet the extra seed factor is itself free of
three, even when three was a repeated prime of the starting core. -/
theorem no_three_extra {a c L g D : ℕ} {S F : Finset ℕ} (sub:F⊆S)
    (ps : ∀p∈S,p.Prime) (h3 : 3∉S\F) (cert:g∣3*L*(∏p∈F,(1+p)))
    (gpos:0<g) (right:c*(∏p∈F,p)=g*D) (hD:¬3∣D)
    (bal: (2^a+1)*L*(∏p∈S,(1+p))=2*(2^a*c)*(∏p∈S,p)) : ¬9∣2^a+1 := by
  intro nine
  obtain ⟨w,hw⟩ := nine
  have lift : 3*g ∣ (2^a+1)*L*(∏p∈F,(1+p)) := by
    apply (Nat.mul_dvd_mul (dvd_refl 3) cert).trans
    rw [hw]
    use w
    ring
  have whole : 3*g ∣ (2^a+1)*L*(∏p∈S,(1+p)) := by
    rw [← Finset.prod_sdiff (f:=fun p => 1+p) sub]
    exact lift.trans (by use (∏p∈S\F,(1+p)); ac_rfl)
  rw [bal, ←Finset.prod_sdiff (f:=fun p => p) sub] at whole
  have aligned : 2*(2^a*c)*((∏p∈S\F,p)*(∏p∈F,p))=g*(2^(a+1)*D*(∏p∈S\F,p)) := by
    calc
      _ = 2^(a+1)*(c*(∏p∈F,p))*(∏p∈S\F,p) := by rw [pow_succ]; ac_rfl
      _ = _ := by rw [right]; ac_rfl
  rw [aligned,mul_comm 3 g] at whole
  rcases Nat.prime_three.dvd_mul.mp ((Nat.mul_dvd_mul_iff_left gpos).mp whole) with h|h
  · rcases Nat.prime_three.dvd_mul.mp h with h|h
    · exact (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow h)
    · exact hD h
  · exact h3 (mem_of_prime_dvd_prod (fun p hp => ps p (mem_sdiff.mp hp).1) Nat.prime_three h)


theorem rigid_indices {a c g D : ℕ} {S F : Finset ℕ} (hc : Odd c) (ha : Odd a)
    (sub : F ⊆ S) (ps : ∀p∈S,p.Prime) (three : 3∉S\F)
    (gp : 0<g) (left : g∣3*(∏s∈c.primeFactors,(1+s^c.factorization s))*(∏p∈F,(1+p)))
    (right : c*(∏p∈F,p)=g*D)
    (clean : ∀r,r.Prime → r≠2 → r∣D → r%3=1)
    (bal : (∏s∈(2^a*c).primeFactors,(1+s^(2^a*c).factorization s))*
              (∏p∈S,(1+p))=2*(2^a*c)*(∏p∈S,p)) :
    ∀q,q.Prime → q∣a → ∃s∈c.primeFactors∪F, s.Prime ∧ s%8=3 ∧ q<s ∧ q∣s-1 := by
  let L := ∏s∈c.primeFactors,(1+s^c.factorization s)
  have bal' := bal
  rw [sigma_power_two_times ha.pos hc] at bal'
  have d3 : ¬3∣D := by intro d; have := clean 3 Nat.prime_three (by decide) d; omega
  have nine := no_three_extra sub ps three left gp right d3 bal'
  have seed9 : ¬3∣a := by
    rintro ⟨k,hk⟩
    have odd : Odd k := (Nat.odd_mul.mp (hk ▸ ha)).2
    have dvd := odd.nat_add_dvd_pow_add_pow (2^3) 1
    apply nine
    rw [hk,pow_mul]
    simpa only [one_pow, show (2:ℕ)^3+1=9 by norm_num] using dvd
  have hin := OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility ha.pos hc S bal
  have seed : 2^a+1∣c*∏p∈S,p := (dvd_mul_right _ _).trans hin
  have th : 3∣2^a+1 := by
    have := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1.twoPowOddModThree ha
    omega
  have gl : g∣(2^a+1)*L*(∏p∈F,(1+p)) := left.trans (Nat.mul_dvd_mul (Nat.mul_dvd_mul th (dvd_refl _)) (dvd_refl _))
  have track := cancel_packet sub gp gl right bal'
  have rule := clean_shifts (fun p hp => ps p (mem_sdiff.mp hp).1) three clean track
  intro q qp qa
  have big : 3<q := by
    have lo := qp.two_le
    have q2 : q ≠ 2 := by rintro rfl; exact ha.not_two_dvd_nat qa
    have q3 : q ≠ 3 := by rintro rfl; exact seed9 qa
    omega
  obtain ⟨s,sp,lt,mod,ds,order⟩ := large_seed_witness ha qp qa big
  have mem : s∈c.primeFactors∪F := by
    rcases sp.dvd_mul.mp (ds.trans seed) with sc|ss
    · exact mem_union_left _ (Nat.mem_primeFactors.mpr ⟨sp,sc,hc.pos.ne'⟩)
    · have h := mem_of_prime_dvd_prod ps sp ss
      by_cases sf : s∈F
      · exact mem_union_right _ sf
      · exact ((rule s (mem_sdiff.mpr ⟨h,sf⟩)).2 mod).elim
  exact ⟨s,mem,sp,mod,lt,order⟩


/- Simple primes forced by a known divisor of the seed and all previous
successors. Every iteration is a finite calculation in the fixed core. -/
theorem forces :
  let sigma := fun c : ℕ => ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let forced := fun c b k : ℕ =>
      Nat.rec (motive := fun _ => Finset ℕ) ∅ (fun _ F =>
        F ∪ ((b*sigma c*(∏p∈F,(1+p))).primeFactors.filter (fun r => r≠2 ∧ ¬r∣c))) k
  ∀ {c a b : ℕ} {S : Finset ℕ} (hc:Odd c) (ha:Odd a) (base:b∣2^a+1) (ps:∀p∈S,p.Prime) (bal:(∏s∈(2^a*c).primeFactors,(1+s^(2^a*c).factorization s))*
         (∏p∈S,(1+p))=2*(2^a*c)*(∏p∈S,p)) (k : ℕ),
    forced c b k ⊆ S := by
  intro sigma forced c a b S hc ha base ps bal k
  induction k with
  | zero => simp [forced]
  | succ k ih =>
    intro r hr
    rcases mem_union.mp hr with old|new
    · exact ih old
    obtain ⟨fac,r2,rc⟩ := mem_filter.mp new
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp fac
    apply forced_mem ps bal pr r2 rc
    rcases pr.dvd_mul.mp d with source|shift
    · left
      rw [sigma_power_two_times ha.pos hc]
      exact source.trans (Nat.mul_dvd_mul base (dvd_refl _))
    · obtain ⟨p,hp,hit⟩ := (pr.prime.dvd_finsetProd_iff _).mp shift
      exact Or.inr ⟨p,ih hp,hit⟩

theorem anywhere_three :
  let sigma := fun c : ℕ => ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let forced := fun c b k : ℕ =>
      Nat.rec (motive := fun _ => Finset ℕ) ∅ (fun _ F =>
        F ∪ ((b*sigma c*(∏p∈F,(1+p))).primeFactors.filter (fun r => r≠2 ∧ ¬r∣c))) k
  ∀ {c a : ℕ} {S : Finset ℕ} (ps:∀p∈S,p.Prime ∧ ¬p∣2^a*c) (k:ℕ),
    3∉S\forced c 3 (k+1) := by
  intro sigma forced c a S ps k
  intro h
  obtain ⟨hs,off⟩ := mem_sdiff.mp h
  have nc : ¬3∣c := fun d => (ps 3 hs).2 (dvd_mul_of_dvd_right d _)
  apply off
  apply mem_union_right
  apply mem_filter.mpr
  refine ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_three,?_,?_⟩,by decide,nc⟩
  · exact (dvd_mul_right 3 _).trans (dvd_mul_right _ _)
  · exact Nat.mul_ne_zero (Nat.mul_ne_zero (by decide) (Finset.prod_ne_zero_iff.mpr (by intros; omega)))
      (Finset.prod_ne_zero_iff.mpr (by intros; omega))

/- A fixed, decidable certificate that the odd cofactor remaining after
the forced primes contains only primes one modulo three. -/
theorem clean_core_indices :
  let sigma := fun c : ℕ => ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let forced := fun c b k : ℕ =>
      Nat.rec (motive := fun _ => Finset ℕ) ∅ (fun _ F =>
        F ∪ ((b*sigma c*(∏p∈F,(1+p))).primeFactors.filter (fun r => r≠2 ∧ ¬r∣c))) k
  let den := fun (c : ℕ) (F : Finset ℕ) => c*(∏p∈F,p)
  let cleanCore := fun c b k : ℕ =>
      let F := forced c b k
      let M := den c F
      let N := b*sigma c*(∏p∈F,(1+p))
      ∀ r∈(M/M.gcd N).primeFactors, r=2 ∨ r%3=1
  ∀ {a c : ℕ} {S : Finset ℕ} (ha:Odd a) (hc:Odd c) (ps:∀p∈S,p.Prime ∧ ¬p∣2^a*c) (bal:(∏s∈(2^a*c).primeFactors,(1+s^(2^a*c).factorization s))*
         (∏p∈S,(1+p))=2*(2^a*c)*(∏p∈S,p)) (k:ℕ) (cert:cleanCore c 3 (k+1)),
    ∀q,q.Prime → q∣a → ∃s∈c.primeFactors∪forced c 3 (k+1),s.Prime ∧ s%8=3 ∧ q<s ∧ q∣s-1 := by
  intro sigma forced den cleanCore a c S ha hc ps bal k cert
  let F := forced c 3 (k+1)
  let M := c*(∏p∈F,p)
  let N := 3*(∏s∈c.primeFactors,(1+s^c.factorization s))*(∏p∈F,(1+p))
  let g := M.gcd N
  have base : 3∣2^a+1 := by
    have := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1.twoPowOddModThree ha
    omega
  have sub := forces hc ha base (fun p hp => (ps p hp).1) bal (k+1)
  have mp : 0<M := Nat.mul_pos hc.pos (Finset.prod_pos (fun p hp => (ps p (sub hp)).1.pos))
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ mp
  have right : M=g*(M/g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left M N)).symm
  apply rigid_indices hc ha sub (fun p hp => (ps p hp).1) (anywhere_three ps k)
    gp (Nat.gcd_dvd_right M N) right _ bal
  intro r rp r2 rd
  have dn : M/g≠0 := by intro zero; rw [zero,mul_zero] at right; omega
  exact (cert r (Nat.mem_primeFactors.mpr ⟨rp,rd,dn⟩)).resolve_left r2

theorem clean_forces_one :
  let sigma := fun c : ℕ => ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let forced := fun c b k : ℕ =>
      Nat.rec (motive := fun _ => Finset ℕ) ∅ (fun _ F =>
        F ∪ ((b*sigma c*(∏p∈F,(1+p))).primeFactors.filter (fun r => r≠2 ∧ ¬r∣c))) k
  let den := fun (c : ℕ) (F : Finset ℕ) => c*(∏p∈F,p)
  let cleanCore := fun c b k : ℕ =>
      let F := forced c b k
      let M := den c F
      let N := b*sigma c*(∏p∈F,(1+p))
      ∀ r∈(M/M.gcd N).primeFactors, r=2 ∨ r%3=1
  ∀ {a c : ℕ} {S : Finset ℕ} (ha:Odd a) (hc:Odd c) (ps:∀p∈S,p.Prime ∧ ¬p∣2^a*c) (bal:(∏s∈(2^a*c).primeFactors,(1+s^(2^a*c).factorization s))*
         (∏p∈S,(1+p))=2*(2^a*c)*(∏p∈S,p)) (k:ℕ) (cert:cleanCore c 3 (k+1)) (none:∀s∈c.primeFactors∪forced c 3 (k+1),s%8=3 → s=3),
    a=1 := by
  intro sigma forced den cleanCore a c S ha hc ps bal k cert none
  by_contra h
  obtain ⟨q,qp,qa⟩ := Nat.exists_prime_and_dvd h
  obtain ⟨s,sm,sp,mod,lt,ord⟩ := clean_core_indices ha hc ps bal k cert q qp qa
  have eq := none s sm mod
  have two := qp.two_le
  have ne : q≠2 := by rintro rfl; exact ha.not_two_dvd_nat qa
  omega

theorem core_nine_or_1225 {a c : ℕ} {S : Finset ℕ} (h:c=9 ∨ c=1225) (ha:Odd a)
    (ps:∀p∈S,p.Prime ∧ ¬p∣2^a*c)
    (bal:(∏s∈(2^a*c).primeFactors,(1+s^(2^a*c).factorization s))*
         (∏p∈S,(1+p))=2*(2^a*c)*(∏p∈S,p)) : a=1 := by
  rcases h with rfl|rfl
  · apply clean_forces_one ha (by decide) ps bal 0
    · decide +kernel
    · decide +kernel
  · apply clean_forces_one ha (by decide) ps bal 0
    · decide +kernel
    · decide +kernel

end RootClean
end


section
/-! Odd-prime costs of mixed cyclotomic layers after forcing the fixed core. -/
open Finset ArithmeticFunction
namespace RootLayers

theorem cost_mul :
  let oddPart := fun n : ℕ => n/2^(n.factorization 2)
  let cost := fun n : ℕ => ArithmeticFunction.cardFactors (oddPart n)
  ∀ {x y : ℕ} (hx:x≠0) (hy:y≠0),
    cost (x*y)=cost x+cost y := by
  intro oddPart cost x y hx hy
  have h : oddPart (x*y)=oddPart x*oddPart y := Nat.ordCompl_mul x y 2
  simp only [cost,h]
  exact cardFactors_mul (Nat.ordCompl_pos 2 hx).ne' (Nat.ordCompl_pos 2 hy).ne'

theorem cost_positive :
  let oddPart := fun n : ℕ => n/2^(n.factorization 2)
  let cost := fun n : ℕ => ArithmeticFunction.cardFactors (oddPart n)
  ∀ {M : ℕ} (hm:M≠0) (impure:∀k:ℕ,M≠2^k),
    0<cost M := by
  intro oddPart cost M hm impure
  apply cardFactors_pos_iff_one_lt.mpr
  have h : 0<oddPart M := Nat.ordCompl_pos 2 hm
  by_contra! small
  have eq : oddPart M=1 := by omega
  have f := Nat.ordProj_mul_ordCompl_eq_self M 2
  change 2^M.factorization 2*oddPart M=M at f
  rw [eq,mul_one] at f
  exact impure _ f.symm

theorem split {X Y M : ℕ} {S : Finset ℕ} (ps:∀p∈S,p.Prime ∧ 3≤p)
    (track:X*Y*(∏p∈S,(1+p))=M*(∏p∈S,p)) :
    ∃ M₁ M₂, ∃ T₁ ⊆ S, ∃ T₂ ⊆ S, M₁*M₂=M ∧
      X*(∏p∈T₁,(1+p))=M₁*(∏p∈T₁,p) ∧ Y*(∏p∈T₂,(1+p))=M₂*(∏p∈T₂,p) := by
  let A : ℕ → ℕ := fun i => if i=0 then X else Y
  have two : (∏i∈range 2,A i)=X*Y := by simp [prod_range_succ,A]
  obtain ⟨B,T,total,each⟩ := RootLegacy.distribute_packets (range 2) S A M ps (two ▸ track)
  obtain ⟨s0,b0⟩ := each 0 (by decide)
  obtain ⟨s1,b1⟩ := each 1 (by decide)
  exact ⟨B 0,B 1,T 0,s0,T 1,s1,by simpa [prod_range_succ] using total,
    by simpa [A] using b0,by simpa [A] using b1⟩

theorem three_seed {x:ℕ} (hx:Odd x) : 3∣2^x+1 := by
  have := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1.twoPowOddModThree hx
  omega

theorem prime_layer :
  let oddPart := fun n : ℕ => n/2^(n.factorization 2)
  let cost := fun n : ℕ => ArithmeticFunction.cardFactors (oddPart n)
  ∀ {q V M:ℕ} {T : Finset ℕ} (qp:q.Prime) (qo:Odd q) (hm:M≠0) (ps:∀p∈T,p.Prime) (no:3∉T) (track:((2^q+1)/3)*V*(∏p∈T,(1+p))=M*(∏p∈T,p)),
    0<cost M := by
  intro oddPart cost q V M T qp qo hm ps no track
  apply cost_positive hm
  intro k eq
  rw [eq] at track
  have seed (s : ℕ) (sp:s.Prime) (s2:s≠2) (hs:s∣(2^q+1)/3) : s∈T := by
    have whole : s∣((2^q+1)/3)*V*(∏p∈T,(1+p)) := (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hs _) _)
    rw [track] at whole
    rcases sp.dvd_mul.mp whole with h|h
    · exact (s2 ((Nat.prime_dvd_prime_iff_eq sp Nat.prime_two).mp (sp.dvd_of_dvd_pow h))).elim
    · exact RootClean.mem_of_prime_dvd_prod ps sp h
  by_cases three : q=3
  · subst q
    exact no (seed 3 Nat.prime_three (by decide) (by decide))
  have q2 : q≠2 := by rintro rfl; exact (by decide : ¬Odd 2) qo
  have big : 3<q := by have := qp.two_le; omega
  obtain ⟨s,sp,lt,mod,hit,_⟩ := RootClean.large_seed_witness qo qp (dvd_refl q) big
  have product := Nat.div_mul_cancel (three_seed qo)
  rw [←product] at hit
  have hs : s∣(2^q+1)/3 := (sp.dvd_mul.mp hit).resolve_right (by
    intro h; have := Nat.le_of_dvd (by decide : 0<3) h; omega)
  have sm := seed s sp (by omega) hs
  apply (RootClean.clean_shifts (D:=1) ps no (fun r rp _ d => (rp.not_dvd_one d).elim)
    (by rw [mul_one,←track]; exact dvd_mul_left _ _) s sm).2 mod

theorem layer_cost :
  let oddPart := fun n : ℕ => n/2^(n.factorization 2)
  let cost := fun n : ℕ => ArithmeticFunction.cardFactors (oddPart n)
  ∀ {x q H M:ℕ} {T:Finset ℕ} (ox:Odd x) (hx:3≤x) (hq:2≤q) (ps:∀p∈T,p.Prime ∧ 3≤p) (hm:M≠0) (block:H*(2^x+1)=(2^x)^q+1) (bud:(∏p∈T,(1+1/(p:ℝ)))≤2) (track:H*(∏p∈T,(1+p))=M*(∏p∈T,p)),
    0<cost M := by
  intro oddPart cost x q H M T ox hx hq ps hm block bud track
  apply cost_positive hm
  rintro k rfl
  obtain ⟨minimum,ratio⟩ := RootLegacy.ForestBound.packet_ratio x q H k T hx hq (fun t ht => (ps t ht).1)
    block track bud
  obtain ⟨L,sub,shape,mass⟩ := RootLegacy.pure_leaf_estimate ps track
  exact RootLegacy.ForestBound.pure_packet_impossible x q T L ox hx hq sub
    (fun t ht => ⟨(ps t ht).1,minimum t ht⟩) shape mass ratio

/- Each prime factor of an odd exponent, counted with its multiplicity,
consumes a separate odd prime factor of the reduced denominator. -/
theorem exponent_cost :
  let oddPart := fun n : ℕ => n/2^(n.factorization 2)
  let cost := fun n : ℕ => ArithmeticFunction.cardFactors (oddPart n)
  ∀ (a:ℕ) (ha:Odd a) {T:Finset ℕ} {V M:ℕ} (hm:M≠0) (ps:∀p∈T,p.Prime ∧ 3≤p) (no:3∉T) (budget:∀U⊆T,(∏p∈U,(1+1/(p:ℝ)))≤2) (track:((2^a+1)/3)*V*(∏p∈T,(1+p))=M*(∏p∈T,p)),
    cardFactors a ≤ cost M := by
  intro oddPart cost a ha T V M hm ps no budget track
  have cost_mul {x y : ℕ} (hx:x≠0) (hy:y≠0) : cost (x*y)=cost x+cost y := RootLayers.cost_mul hx hy
  induction a using Nat.strong_induction_on generalizing T V M with
  | h a ih =>
    by_cases h1 : a=1
    · subst a; simp
    by_cases ap : a.Prime
    · rw [cardFactors_apply_prime ap]
      exact prime_layer ap ha hm (fun p hp => (ps p hp).1) no track
    let q := a.minFac
    have qp : q.Prime := Nat.minFac_prime h1
    obtain ⟨x,hx⟩ := Nat.minFac_dvd a
    change a=q*x at hx
    have qlo := qp.two_le
    have ox := (Nat.odd_mul.mp (hx ▸ ha)).2
    have xp := ox.pos
    have x1 : x≠1 := by rintro rfl; simp at hx; exact ap (hx ▸ qp)
    have x3 : 3≤x := by obtain ⟨w,hw⟩ := ox; omega
    have lt : x<a := by rw [hx]; nlinarith
    let H := (2^a+1)/(2^x+1)
    have dh : 2^x+1 ∣ 2^a+1 := by
      have oddq := (Nat.odd_mul.mp (hx ▸ ha)).1
      rw [hx,mul_comm q x,pow_mul]
      simpa using oddq.nat_add_dvd_pow_add_pow (2^x) 1
    have blk : H*(2^x+1)=2^a+1 := Nat.div_mul_cancel dh
    have tel : H*((2^x+1)/3)=(2^a+1)/3 := by
      apply (Nat.mul_left_inj (by decide : 3≠0)).mp
      rw [Nat.div_mul_cancel (three_seed ha),mul_assoc,Nat.div_mul_cancel (three_seed ox),blk]
    have splitTrack : H*(((2^x+1)/3)*V)*(∏p∈T,(1+p))=M*(∏p∈T,p) := by
      rw [←mul_assoc H, tel,track]
    obtain ⟨M₁,M₂,T₁,s₁,T₂,s₂,eq,t₁,t₂⟩ := split ps splitTrack
    have nz := mul_ne_zero_iff.mp (eq ▸ hm)
    have positive := layer_cost ox x3 qlo (fun p hp => ps p (s₁ hp)) nz.1
      (by simpa [hx,pow_mul,mul_comm q x] using blk) (budget T₁ s₁) t₁
    change 0<cost M₁ at positive
    have rest := ih x lt ox nz.2 (fun p hp => ps p (s₂ hp)) (fun z => no (s₂ z))
      (fun U sub => budget U (sub.trans s₂)) t₂
    rw [←eq,cost_mul nz.1 nz.2,hx,cardFactors_mul qp.ne_zero xp.ne',cardFactors_apply_prime qp]
    omega

theorem balance_after :
  let sigma := fun c : ℕ => ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let den := fun (c : ℕ) (F : Finset ℕ) => c*(∏p∈F,p)
  let num := fun (c : ℕ) (F : Finset ℕ) => 3*sigma c*(∏p∈F,(1+p))
  let residual := fun (c : ℕ) (F : Finset ℕ) => den c F / (den c F).gcd (num c F)
  ∀ {a c:ℕ} {S F:Finset ℕ} (ha:Odd a) (hc:Odd c) (sub:F⊆S) (ps:∀p∈S,p.Prime) (bal:sigma (2^a*c)*(∏p∈S,(1+p))=2*(2^a*c)*(∏p∈S,p)),
    ((2^a+1)/3)*(num c F/((den c F).gcd (num c F)))*(∏p∈S\F,(1+p))=
      (2^(a+1)*residual c F)*(∏p∈S\F,p) := by
  intro sigma den num residual a c S F ha hc sub ps bal
  let g := (den c F).gcd (num c F)
  have pos : 0<den c F := Nat.mul_pos hc.pos (prod_pos fun p hp => (ps p (sub hp)).pos)
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ pos
  have numeq : g*(num c F/g)=num c F := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have deneq : g*residual c F=den c F := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have seed := Nat.div_mul_cancel (three_seed ha)
  apply (Nat.mul_right_inj gp.ne').mp
  change g*(((2^a+1)/3)*(num c F/g)*(∏p∈S\F,(1+p)))=_
  calc
    _ = ((2^a+1)/3)*(g*(num c F/g))*(∏p∈S\F,(1+p)) := by ac_rfl
    _ = ((2^a+1)/3)*num c F*(∏p∈S\F,(1+p)) := by rw [numeq]
    _ = (((2^a+1)/3)*3)*sigma c*(∏p∈S,(1+p)) := by
      rw [←prod_sdiff (f:=fun p=>1+p) sub]; unfold num; ac_rfl
    _ = sigma (2^a*c)*(∏p∈S,(1+p)) := by
      rw [seed,show sigma (2^a*c)=(2^a+1)*sigma c from RootClean.sigma_power_two_times ha.pos hc]
    _ = 2*(2^a*c)*(∏p∈S,p) := bal
    _ = 2^(a+1)*den c F*(∏p∈S\F,p) := by
      rw [←prod_sdiff (f:=fun p=>p) sub,pow_succ]; unfold den; ac_rfl
    _ = _ := by rw [←deneq]; ac_rfl

theorem forced_cost :
  let sigma := fun c : ℕ => ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let forced := fun c b k : ℕ =>
      Nat.rec (motive := fun _ => Finset ℕ) ∅ (fun _ F =>
        F ∪ ((b*sigma c*(∏p∈F,(1+p))).primeFactors.filter (fun r => r≠2 ∧ ¬r∣c))) k
  let den := fun (c : ℕ) (F : Finset ℕ) => c*(∏p∈F,p)
  let num := fun (c : ℕ) (F : Finset ℕ) => 3*sigma c*(∏p∈F,(1+p))
  let residual := fun (c : ℕ) (F : Finset ℕ) => den c F / (den c F).gcd (num c F)
  ∀ {a c:ℕ} {S:Finset ℕ} (ha:Odd a) (hc:Odd c) (ps:∀p∈S,p.Prime ∧ 3≤p ∧ ¬p∣2^a*c) (bal:sigma (2^a*c)*(∏p∈S,(1+p))=2*(2^a*c)*(∏p∈S,p)) (k:ℕ),
    cardFactors a ≤ cardFactors (residual c (forced c 3 (k+1))) := by
  intro sigma forced den num residual a c S ha hc ps bal k
  let F := forced c 3 (k+1)
  have sub : F⊆S := RootClean.forces hc ha (three_seed ha) (fun p hp => (ps p hp).1) bal (k+1)
  have nz : 2^a*c≠0 := mul_ne_zero (by positivity) hc.pos.ne'
  have bu : 2^a*c ≤ sigma (2^a*c) := by
    calc
      _ = ∏p∈(2^a*c).primeFactors,p^(2^a*c).factorization p := (Nat.prod_factorization_pow_eq_self nz).symm
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => by omega)
  have bud (U:Finset ℕ) (s:U⊆S\F) := RootLegacy.ratio_budget (Nat.pos_of_ne_zero nz) bu
    (fun p hp => (ps p hp).1) (s.trans sdiff_subset) bal
  have track := balance_after ha hc sub (fun p hp => (ps p hp).1) bal
  have none : 3∉S\F := RootClean.anywhere_three (fun p hp => ⟨(ps p hp).1,(ps p hp).2.2⟩) k
  have two : ¬2∣den c F := by
    intro d
    rcases Nat.prime_two.dvd_mul.mp d with e|e
    · exact hc.not_two_dvd_nat e
    · have h := RootClean.mem_of_prime_dvd_prod (fun p hp => (ps p (sub hp)).1) Nat.prime_two e
      have := (ps 2 (sub h)).2.1; omega
  have resdvd : residual c F ∣ den c F := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have hodd : ¬2∣residual c F := fun d => two (d.trans resdvd)
  have rn : residual c F≠0 := by intro e; apply hodd; simp [e]
  have h := exponent_cost a ha (mul_ne_zero (by positivity) rn)
    (fun p hp => ⟨(ps p (sdiff_subset hp)).1,(ps p (sdiff_subset hp)).2.1⟩) none bud track
  change cardFactors a ≤ cardFactors ((2^(a+1)*residual c F)/2^((2^(a+1)*residual c F).factorization 2)) at h
  rwa [Nat.ordCompl_pow_mul_of_not_dvd _ Nat.prime_two hodd] at h

end RootLayers
end


section
/-! The cyclotomic product and its residue modulo eight are from @Mapika's ancestor reduction, which credits @VestigeClub and @Pixelstorm44. The size threshold and the forced residual denominator enter the count below. -/
open Finset Polynomial
namespace RootCount
private lemma expand_eval {p d : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d)
    {R : Type*} [CommRing R] (x : R) :
    (cyclotomic (d * p) R).eval x * (cyclotomic d R).eval x =
      (cyclotomic d R).eval (x ^ p) := by
  have h := congrArg (Polynomial.eval x)
    (cyclotomic_expand_eq_cyclotomic_mul hp hpd R)
  simpa only [expand_eq_comp_X_pow, eval_comp, eval_pow, eval_X, eval_mul] using h.symm

private lemma neg_two_pow_eight {p : ℕ} (hp : 3 ≤ p) : (-2 : ZMod 8) ^ p = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [pow_add, show (-2 : ZMod 8) ^ 3 = 0 by decide, zero_mul]

private lemma piece_cast {d k : ℕ} (hd : 2 < d) :
    (((cyclotomic d ℤ).eval (-2)).natAbs : ZMod k) = (cyclotomic d (ZMod k)).eval (-2) := by
  have hp := (cyclotomic_pos hd (-2 : ℤ)).le
  have hc : ((((cyclotomic d ℤ).eval (-2)).natAbs : ℕ) : ℤ) = (cyclotomic d ℤ).eval (-2) := by
    rw [Int.natCast_natAbs, abs_of_nonneg hp]
  have h := eval_intCast_map (Int.castRingHom (ZMod k)) (cyclotomic d ℤ) (-2)
  have hcast := congrArg (Int.castRingHom (ZMod k)) hc
  calc
    _ = (Int.castRingHom (ZMod k)) ((cyclotomic d ℤ).eval (-2)) := by
      simpa only [Int.coe_castRingHom, Int.cast_natCast] using hcast
    _ = _ := by
      simpa only [map_cyclotomic, Int.cast_neg, Int.cast_ofNat, Int.coe_castRingHom] using h.symm

private lemma prime_dvd_product_iff {p : ℕ} (hp : p.Prime) (S : Finset ℕ)
    (hS : ∀ q ∈ S, q.Prime) : p ∣ ∏ q ∈ S, q ↔ p ∈ S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hp.not_dvd_one]
  | @insert q S hq ih =>
    have hq' := hS q (by simp)
    have hS' : ∀ r ∈ S, r.Prime := fun r hr => hS r (by simp [hr])
    rw [Finset.prod_insert hq, hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp hq',
      ih hS', Finset.mem_insert]

private lemma abs_prod (S : Finset ℕ) (f : ℕ → ℤ) :
    (∏ p ∈ S, (f p).natAbs) = (∏ p ∈ S, f p).natAbs := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih => rw [Finset.prod_insert hp, Finset.prod_insert hp, Int.natAbs_mul, ih]

private lemma product_pieces {a : ℕ} (ha : Odd a) :
    (∏ d ∈ a.divisors, ((cyclotomic d ℤ).eval (-2)).natAbs) = 2 ^ a + 1 := by
  have hpoly := prod_cyclotomic_eq_X_pow_sub_one ha.pos ℤ
  have hv := congrArg (Polynomial.eval (-2 : ℤ)) hpoly
  simp only [eval_prod, eval_sub, eval_pow, eval_X, eval_one] at hv
  calc
    (∏ d ∈ a.divisors, ((cyclotomic d ℤ).eval (-2)).natAbs) =
        (∏ d ∈ a.divisors, (cyclotomic d ℤ).eval (-2)).natAbs := abs_prod _ _
    _ = ((-2 : ℤ) ^ a - 1).natAbs := congrArg Int.natAbs hv
    _ = 2 ^ a + 1 := by
      rw [ha.neg_pow]
      have hneg : -(2 : ℤ)^a - 1 = -((2 ^ a + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hneg, Int.natAbs_neg, Int.natAbs_natCast]

private lemma product_index_injective {S T : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hT : ∀ p ∈ T, p.Prime) (he : (∏ p ∈ S, p) = ∏ p ∈ T, p) : S = T := by
  ext p
  constructor
  · intro hp
    have hprime := hS p hp
    exact (prime_dvd_product_iff hprime T hT).mp
      (he ▸ (prime_dvd_product_iff hprime S hS).mpr hp)
  · intro hp
    have hprime := hT p hp
    exact (prime_dvd_product_iff hprime S hS).mp
      (he.symm ▸ (prime_dvd_product_iff hprime T hT).mpr hp)

private theorem piece_mod_eight (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime ∧ 3 ≤ p) :
    ((cyclotomic (∏ p ∈ T, p) ℤ).eval (-2)).natAbs % 8 = 3 := by
  classical
  by_cases h0 : T = ∅
  · subst T
    norm_num [cyclotomic_one]
  have aux (U : Finset ℕ) (ne : U.Nonempty) (hU : ∀ q ∈ U, q.Prime ∧ 3 ≤ q) :
      2 < ∏ q ∈ U, q ∧ (cyclotomic (∏ q ∈ U, q) (ZMod 8)).eval (-2) = 3 := by
    induction U using Finset.induction_on with
    | empty => simp at ne
    | @insert p S hps ih =>
      obtain ⟨hp,h3⟩ := hU p (by simp)
      have hs : ∀ q ∈ S, q.Prime ∧ 3 ≤ q := fun q hq => hU q (by simp [hq])
      rw [Finset.prod_insert hps]
      by_cases empty : S = ∅
      · subst S
        simp only [Finset.prod_empty, mul_one]
        refine ⟨h3,?_⟩
        have hh := expand_eval hp hp.not_dvd_one (-2 : ZMod 8)
        rw [one_mul,neg_two_pow_eight h3,cyclotomic_one,eval_sub,eval_X,eval_one,eval_sub,eval_X,eval_one] at hh
        have h' : (cyclotomic p (ZMod 8)).eval (-2) * (-3) = -1 := by
          simpa only [show (-2 : ZMod 8) - 1 = -3 by decide, zero_sub] using hh
        calc (cyclotomic p (ZMod 8)).eval (-2) =
                 (cyclotomic p (ZMod 8)).eval (-2) * ((-3)*(-3)) := by
                   rw [show (-3 : ZMod 8)*(-3) = 1 by decide,mul_one]
             _ = 3 := by rw [← mul_assoc,h']; decide
      · obtain ⟨hd, hv⟩ := ih (Finset.nonempty_iff_ne_empty.mpr empty) hs
        let d := ∏ q ∈ S, q
        have hpd : ¬p ∣ d := fun h => hps ((prime_dvd_product_iff hp S (fun q hq => (hs q hq).1)).mp h)
        have hh := expand_eval hp hpd (-2 : ZMod 8)
        change (cyclotomic d (ZMod 8)).eval (-2) = 3 at hv
        rw [neg_two_pow_eight h3,← coeff_zero_eq_eval_zero,cyclotomic_coeff_zero _ (show 1 < d by omega),hv] at hh
        rw [Nat.mul_comm p]
        exact ⟨hd.trans_le (Nat.le_mul_of_pos_right _ hp.pos),by
          change (cyclotomic (d*p) (ZMod 8)).eval (-2) = 3
          calc _ = (cyclotomic (d*p) (ZMod 8)).eval (-2) * (3*3) := by rw [show (3 : ZMod 8)*3=1 by decide,mul_one]
               _ = 3 := by rw [← mul_assoc,hh,one_mul]⟩
  obtain ⟨hd,hv⟩ := aux T (Finset.nonempty_iff_ne_empty.mpr h0) hT
  have h := (piece_cast (k:=8) hd).trans hv
  simpa only [ZMod.val_natCast,show (3 : ZMod 8).val = 3 by decide] using congrArg ZMod.val h

/- All prime divisors of the cyclotomic block with index d are at least
as large as every prime divisor of d. -/
theorem index_prime_le :
  let piece := fun d : ℕ => ((Polynomial.cyclotomic d ℤ).eval (-2)).natAbs
  ∀ {s d q : ℕ} (sp:s.Prime) (qp:q.Prime) (dq:q∣d) (d3:2<d) (hs:s∣piece d),
    q ≤ s := by
  intro piece s d q sp qp dq d3 hs
  by_cases same : q=s
  · omega
  letI : Fact s.Prime := ⟨sp⟩
  let k := d.factorization s
  let m := d/(s^k)
  have eq : s^k*m=d := Nat.ordProj_mul_ordCompl_eq_self d s
  have mpos : 0 < m := Nat.ordCompl_pos s (by omega : d≠0)
  have off : ¬s∣m := Nat.not_dvd_ordCompl sp (by omega : d≠0)
  haveI : NeZero (m : ZMod s) := ⟨fun e => off ((ZMod.natCast_eq_zero_iff m s).mp e)⟩
  have root : (cyclotomic (s^k*m) (ZMod s)).IsRoot (-2) := by
    rw [eq,Polynomial.IsRoot.def,←piece_cast d3]
    exact (ZMod.natCast_eq_zero_iff _ s).mpr hs
  have prim := Polynomial.isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mp root
  have qm : q∣m := (qp.dvd_mul.mp (eq.symm ▸ dq)).resolve_left (fun h =>
    same ((Nat.prime_dvd_prime_iff_eq qp sp).mp (qp.dvd_of_dvd_pow h)))
  have non : (-2 : ZMod s)≠0 := by
    intro h
    have h' := prim.pow_eq_one
    rw [h,zero_pow mpos.ne'] at h'
    exact zero_ne_one h'
  have order := ZMod.orderOf_dvd_card_sub_one non
  rw [←prim.eq_orderOf] at order
  have := Nat.le_of_dvd (by have := sp.two_le; omega : 0<s-1) (qm.trans order)
  omega

theorem weight_mul :
  let largeMark := fun B p : ℕ => decide (p≠2 ∧ (p%3≠1 ∨ (B<p ∧ p%8=3)))
  let largeWeight := fun B n : ℕ => (n.primeFactorsList.filter (largeMark B)).length
  ∀ (B:ℕ) {x y:ℕ} (hx:x≠0) (hy:y≠0),
    largeWeight B (x*y)=largeWeight B x+largeWeight B y := by
  intro largeMark largeWeight B x y hx hy
  simpa [largeWeight,List.filter_append] using ((Nat.perm_primeFactorsList_mul hx hy).filter (largeMark B)).length_eq

theorem weight_prod :
  let largeMark := fun B p : ℕ => decide (p≠2 ∧ (p%3≠1 ∨ (B<p ∧ p%8=3)))
  let largeWeight := fun B n : ℕ => (n.primeFactorsList.filter (largeMark B)).length
  ∀ {ι:Type*} (B:ℕ) (F:Finset ι) (f:ι→ℕ) (nz:∀i∈F,f i≠0),
    largeWeight B (∏i∈F,f i)=∑i∈F,largeWeight B (f i) := by
  intro largeMark largeWeight ι B F f nz
  have weight_mul (B:ℕ) {x y:ℕ} (hx:x≠0) (hy:y≠0) : largeWeight B (x*y)=largeWeight B x+largeWeight B y := RootCount.weight_mul B hx hy
  classical
  induction F using Finset.induction_on with
  | empty => simp [largeWeight]
  | @insert i F off ih =>
    have nz' (j:ι) (hj:j∈F) := nz j (mem_insert_of_mem hj)
    rw [prod_insert off,sum_insert off,weight_mul B (nz i (mem_insert_self _ _)) (prod_ne_zero_iff.mpr nz'),ih nz']

theorem weight_dvd :
  let largeMark := fun B p : ℕ => decide (p≠2 ∧ (p%3≠1 ∨ (B<p ∧ p%8=3)))
  let largeWeight := fun B n : ℕ => (n.primeFactorsList.filter (largeMark B)).length
  ∀ {x y:ℕ} (B:ℕ) (h:x∣y) (nz:y≠0),
    largeWeight B x ≤ largeWeight B y := by
  intro largeMark largeWeight x y B h nz
  have weight_mul (B:ℕ) {x y:ℕ} (hx:x≠0) (hy:y≠0) : largeWeight B (x*y)=largeWeight B x+largeWeight B y := RootCount.weight_mul B hx hy
  obtain ⟨t,rfl⟩:=h
  rw [weight_mul B (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)]
  omega

theorem prime_weight :
  let largeMark := fun B p : ℕ => decide (p≠2 ∧ (p%3≠1 ∨ (B<p ∧ p%8=3)))
  let largeWeight := fun B n : ℕ => (n.primeFactorsList.filter (largeMark B)).length
  ∀ (B:ℕ) {p:ℕ} (hp:p.Prime),
    largeWeight B p=if largeMark B p then 1 else 0 := by
  intro largeMark largeWeight B p hp
  simp [largeWeight,Nat.primeFactorsList_prime hp]
  split <;> simp_all

theorem shift_weight :
  let largeMark := fun B p : ℕ => decide (p≠2 ∧ (p%3≠1 ∨ (B<p ∧ p%8=3)))
  let largeWeight := fun B n : ℕ => (n.primeFactorsList.filter (largeMark B)).length
  ∀ (B:ℕ) {p:ℕ} (hp:p.Prime) (p2:3<p),
    largeWeight B p≤largeWeight B (1+p) := by
  intro largeMark largeWeight B p hp p2
  have prime_weight (B:ℕ) {p:ℕ} (hp:p.Prime) : largeWeight B p=if largeMark B p then 1 else 0 := RootCount.prime_weight B hp
  rw [prime_weight B hp]
  split_ifs with h
  · obtain ⟨_,cut⟩ := of_decide_eq_true (show decide _=true from h)
    by_cases hr:p%3=1
    · have h8 := (cut.resolve_left (by simpa using hr)).2
      let z := (1+p)/4
      have hsplit : 1+p=4*z := by dsimp [z]; omega
      have odd : z%2=1 := by dsimp [z]; omega
      obtain ⟨r,rp,dv,rr⟩ := RootClean.exists_prime_two_mod_three z (by omega)
      have r2 : r≠2 := by rintro rfl; omega
      have one : largeWeight B r=1 := by rw [prime_weight B rp]; simp [largeMark,r2,show r%3≠1 by omega]
      apply one.ge.trans
      exact weight_dvd B (hsplit ▸ dvd_mul_of_dvd_right dv _) (by omega)
    · have nz : p%3≠0 := fun h0 => (show p≠3 by omega)
        ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
      have one : largeWeight B 3=1 := by rw [prime_weight B Nat.prime_three]; simp [largeMark]
      apply one.ge.trans
      exact weight_dvd B (show 3∣1+p by omega) (by omega)
  · omega

theorem residual_weight :
  let largeMark := fun B p : ℕ => decide (p≠2 ∧ (p%3≠1 ∨ (B<p ∧ p%8=3)))
  let largeWeight := fun B n : ℕ => (n.primeFactorsList.filter (largeMark B)).length
  ∀ {T:Finset ℕ} {A V k D:ℕ} (B:ℕ) (dn:D≠0) (ps:∀p∈T,p.Prime ∧ 3<p) (bal:A*V*(∏p∈T,(1+p))=2^k*D*(∏p∈T,p)),
    largeWeight B A ≤ largeWeight B D := by
  intro largeMark largeWeight T A V k D B dn ps bal
  have weight_mul (B:ℕ) {x y:ℕ} (hx:x≠0) (hy:y≠0) : largeWeight B (x*y)=largeWeight B x+largeWeight B y := RootCount.weight_mul B hx hy
  have weight_prod (B:ℕ) (F:Finset ℕ) (f:ℕ→ℕ) (nz:∀i∈F,f i≠0) : largeWeight B (∏i∈F,f i)=∑i∈F,largeWeight B (f i) := RootCount.weight_prod B F f nz
  have prime_weight (B:ℕ) {p:ℕ} (hp:p.Prime) : largeWeight B p=if largeMark B p then 1 else 0 := RootCount.prime_weight B hp
  have nz (p:ℕ) (h:p∈T) := (ps p h).1.ne_zero
  have shifts (p:ℕ) (_:p∈T) : 1+p≠0 := by omega
  have n := prod_ne_zero_iff.mpr nz
  have u : A*V≠0 := by intro e; rw [e,zero_mul] at bal; apply (mul_ne_zero (mul_ne_zero (by positivity) dn) n) bal.symm
  have wp (i:ℕ) : largeWeight B (2^i)=0 := by
    induction i with
    | zero => simp [largeWeight]
    | succ i ih => rw [pow_succ,weight_mul B (by positivity) (by decide),ih,prime_weight B Nat.prime_two]; simp [largeMark]
  have eq := congrArg (largeWeight B) bal
  rw [weight_mul B u (prod_ne_zero_iff.mpr shifts),weight_mul B (left_ne_zero_of_mul u) (right_ne_zero_of_mul u),
      weight_prod B T _ shifts,weight_mul B (mul_ne_zero (by positivity) dn) n,weight_prod B T _ nz,
      weight_mul B (by positivity) dn,wp] at eq
  have le : (∑p∈T,largeWeight B p) ≤ ∑p∈T,largeWeight B (1+p) := Finset.sum_le_sum (fun p hp => shift_weight B (ps p hp).1 (ps p hp).2)
  omega

/- Every squarefree divisor involving a prime above the threshold consumes
a marked factor of the seed quotient, even when two cyclotomic factors share a prime. -/
theorem large_indices :
  let largeMark := fun B p : ℕ => decide (p≠2 ∧ (p%3≠1 ∨ (B<p ∧ p%8=3)))
  let largeWeight := fun B n : ℕ => (n.primeFactorsList.filter (largeMark B)).length
  ∀ (a B : ℕ) (ha:Odd a),
    2^a.primeFactors.card - 2^(a.primeFactors.filter (·≤B)).card ≤ largeWeight B ((2^a+1)/3) := by
  intro largeMark largeWeight a B ha
  let piece := fun d : ℕ => ((Polynomial.cyclotomic d ℤ).eval (-2)).natAbs
  have weight_prod (B:ℕ) (F:Finset ℕ) (f:ℕ→ℕ) (nz:∀i∈F,f i≠0) : largeWeight B (∏i∈F,f i)=∑i∈F,largeWeight B (f i) := RootCount.weight_prod B F f nz
  have prime_weight (B:ℕ) {p:ℕ} (hp:p.Prime) : largeWeight B p=if largeMark B p then 1 else 0 := RootCount.prime_weight B hp
  classical
  let P := a.primeFactors
  let small := P.filter (·≤B)
  let H := P.powerset \ small.powerset
  let g := fun T : Finset ℕ => ∏p∈T,p
  have prime (p:ℕ) (hp:p∈P) : p.Prime ∧ 3≤p := by
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
    have ne : p≠2 := by rintro rfl; exact ha.not_two_dvd_nat dv
    exact ⟨pr,by have := pr.two_le; omega⟩
  have inc (T:Finset ℕ) (h:T∈H) : T⊆P := mem_powerset.mp (mem_sdiff.mp h).1
  have pick (T:Finset ℕ) (h:T∈H) : ∃q∈T,B<q := by
    by_contra! missing
    exact (mem_sdiff.mp h).2 (mem_powerset.mpr (fun q hq => mem_filter.mpr ⟨inc T h hq,missing q hq⟩))
  have index (T:Finset ℕ) (h:T∈H) : g T∈a.divisors.erase 1 := by
    refine mem_erase.mpr ⟨?_,Nat.mem_divisors.mpr ⟨(prod_dvd_prod_of_subset T P id (inc T h)).trans
        (Nat.prod_primeFactors_dvd a),ha.pos.ne'⟩⟩
    obtain ⟨q,hq,_⟩:= pick T h
    have d : q∣g T := dvd_prod_of_mem id hq
    exact fun e => (prime q (inc T h hq)).1.not_dvd_one (e ▸ d)
  have hinj : Set.InjOn g (H:Set (Finset ℕ)) := by
    intro T ht U hu e
    exact product_index_injective (fun p hp => (prime p (inc T ht hp)).1)
      (fun p hp => (prime p (inc U hu hp)).1) e
  have dvd (d:ℕ) (h:d∈a.divisors) : piece d∣2^a+1 := by
    rw [←product_pieces ha]
    exact dvd_prod_of_mem piece h
  have nz (d:ℕ) (hd:d∈a.divisors) : piece d≠0 := by intro e; have h:=dvd d hd; simp [e] at h
  have charge (T:Finset ℕ) (h:T∈H) : 1≤largeWeight B (piece (g T)) := by
    obtain ⟨q,hq,big⟩:=pick T h
    have d := g T
    have qd : q∣g T := dvd_prod_of_mem id hq
    have qp := prime q (inc T h hq)
    have gt : 2< g T := by
      have pos : 0<g T := prod_pos (fun t ht => (prime t (inc T h ht)).1.pos)
      have le := Nat.le_of_dvd pos qd
      omega
    have factor := dvd _ (mem_of_mem_erase (index T h))
    have res := piece_mod_eight T (fun p hp => prime p (inc T h hp))
    obtain ⟨s,sp,sc,mod⟩ := RootClean.exists_prime_three_mod_eight (piece (g T)) res
      (fun s sp sc => RootClean.seed_mod_eight ha sp (sc.trans factor))
    have large := index_prime_le sp qp.1 qd gt sc
    have one : largeWeight B s=1 := by
      rw [prime_weight B sp]
      simp [largeMark,show s≠2 by omega,show B<s by omega,mod]
    exact one.ge.trans (weight_dvd B sc (nz _ (mem_of_mem_erase (index T h))))
  have covering : H.image g ⊆ a.divisors.erase 1 := by
    intro d hd; obtain ⟨T,hT,rfl⟩:= mem_image.mp hd; exact index T hT
  have mh : 1∈a.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,ha.pos.ne'⟩
  have total : (∏d∈a.divisors.erase 1,piece d)=(2^a+1)/3 := by
    apply (Nat.mul_left_inj (by decide : 3≠0)).mp
    rw [Nat.div_mul_cancel (RootLayers.three_seed ha),←product_pieces ha]
    have e : piece 1=3 := by norm_num [piece,cyclotomic_one]
    change (∏ d ∈ a.divisors.erase 1,piece d)*3 = ∏d∈a.divisors,piece d
    simpa only [e] using prod_erase_mul a.divisors piece mh
  calc
    _ = H.card := by rw [card_sdiff_of_subset (powerset_mono.mpr (filter_subset _ _)),card_powerset,card_powerset]
    _ = ∑ T∈H,1 := by simp
    _ ≤ ∑ T∈H,largeWeight B (piece (g T)) := sum_le_sum charge
    _ = ∑ d∈H.image g,largeWeight B (piece d) := (sum_image (f:=fun d => largeWeight B (piece d)) hinj).symm
    _ ≤ ∑ d∈a.divisors.erase 1,largeWeight B (piece d) := sum_le_sum_of_subset_of_nonneg covering (by intros; omega)
    _ = _ := by rw [←weight_prod B _ _ (fun d hd => nz d (mem_of_mem_erase hd)),total]

theorem forced_threshold :
  let sigma := fun c : ℕ => ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let forced := fun c b k : ℕ =>
      Nat.rec (motive := fun _ => Finset ℕ) ∅ (fun _ F =>
        F ∪ ((b*sigma c*(∏p∈F,(1+p))).primeFactors.filter (fun r => r≠2 ∧ ¬r∣c))) k
  let den := fun (c : ℕ) (F : Finset ℕ) => c*(∏p∈F,p)
  let num := fun (c : ℕ) (F : Finset ℕ) => 3*sigma c*(∏p∈F,(1+p))
  let residual := fun (c : ℕ) (F : Finset ℕ) => den c F / (den c F).gcd (num c F)
  let largeMark := fun B p : ℕ => decide (p≠2 ∧ (p%3≠1 ∨ (B<p ∧ p%8=3)))
  let largeWeight := fun B n : ℕ => (n.primeFactorsList.filter (largeMark B)).length
  ∀ {a c:ℕ} {S:Finset ℕ} (ha:Odd a) (hc:Odd c) (ps:∀p∈S,p.Prime ∧ 3≤p ∧ ¬p∣2^a*c) (bal:sigma (2^a*c)*(∏p∈S,(1+p))=2*(2^a*c)*(∏p∈S,p)) (k B:ℕ),
    2^a.primeFactors.card - 2^(a.primeFactors.filter (·≤B)).card ≤
      largeWeight B (residual c (forced c 3 (k+1))) := by
  intro sigma forced den num residual largeMark largeWeight a c S ha hc ps bal k B
  let F := forced c 3 (k+1)
  have sub : F⊆S := RootClean.forces hc ha (RootLayers.three_seed ha) (fun p hp => (ps p hp).1) bal (k+1)
  have track := RootLayers.balance_after ha hc sub (fun p hp => (ps p hp).1) bal
  have n3 : 3∉S\F := RootClean.anywhere_three (fun p hp => ⟨(ps p hp).1,(ps p hp).2.2⟩) k
  have dn : residual c F≠0 := by
    have h : 0<den c F := Nat.mul_pos hc.pos (prod_pos fun p hp => (ps p (sub hp)).1.pos)
    exact (Nat.div_pos (Nat.le_of_dvd h (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ h)).ne'
  exact (large_indices a B ha).trans (residual_weight B dn (fun p hp =>
    ⟨(ps p (sdiff_subset hp)).1,by have := (ps p (sdiff_subset hp)).2.1; have e:p≠3:=fun z => n3 (z ▸ hp); omega⟩) track)

theorem prime_piece :
  let piece := fun d : ℕ => ((Polynomial.cyclotomic d ℤ).eval (-2)).natAbs
  ∀ {q:ℕ} (qp:q.Prime) (qo:Odd q),
    (2^q+1)/3=piece q := by
  intro piece q qp qo
  have e := product_pieces qo
  change (∏d∈q.divisors,piece d)=_ at e
  rw [qp.divisors,prod_insert (by simpa using qp.ne_one.symm),prod_singleton] at e
  have one : piece 1=3 := by norm_num [piece,cyclotomic_one]
  rw [one] at e
  rw [←e]; omega

end RootCount
end


section
/-! The forced set is finite and stabilizes; every stalled numerator must be dyadic. -/
open Finset RootLayers RootClean
namespace RootStable

theorem ascending :
  let sigma := fun c : ℕ => ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let forced := fun c b k : ℕ =>
      Nat.rec (motive := fun _ => Finset ℕ) ∅ (fun _ F =>
        F ∪ ((b*sigma c*(∏p∈F,(1+p))).primeFactors.filter (fun r => r≠2 ∧ ¬r∣c))) k
  ∀ (c k:ℕ),
    forced c 3 k ⊆ forced c 3 (k+1) := by
  intro sigma forced c k
  exact subset_union_left

theorem bounded :
  let sigma := fun c : ℕ => ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let forced := fun c b k : ℕ =>
      Nat.rec (motive := fun _ => Finset ℕ) ∅ (fun _ F =>
        F ∪ ((b*sigma c*(∏p∈F,(1+p))).primeFactors.filter (fun r => r≠2 ∧ ¬r∣c))) k
  ∀ (c k:ℕ),
    ∀ p∈forced c 3 k,p.Prime ∧ p≠2 ∧ p≤3*sigma c := by
  intro sigma forced c k
  induction k with
  | zero => simp [forced]
  | succ k ih =>
    intro r hr
    rcases mem_union.mp hr with old|new
    · exact ih r old
    obtain ⟨fac,r2,-⟩:=mem_filter.mp new
    obtain ⟨rp,hit,-⟩:=Nat.mem_primeFactors.mp fac
    refine ⟨rp,r2,?_⟩
    rcases rp.dvd_mul.mp hit with base|sh
    · apply Nat.le_of_dvd _ base
      exact Nat.mul_pos (by decide) (prod_pos fun _ _ => by omega)
    · obtain ⟨p,hp,d⟩:=(rp.prime.dvd_finsetProd_iff _).mp sh
      obtain ⟨pp,p2,lim⟩:=ih p hp
      have le:=Nat.le_of_dvd (show 0<1+p by omega) d
      obtain ⟨i,hi⟩:= pp.odd_of_ne_two p2
      obtain ⟨j,hj⟩:= rp.odd_of_ne_two r2
      omega

theorem stationary :
  let sigma := fun c : ℕ => ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let forced := fun c b k : ℕ =>
      Nat.rec (motive := fun _ => Finset ℕ) ∅ (fun _ F =>
        F ∪ ((b*sigma c*(∏p∈F,(1+p))).primeFactors.filter (fun r => r≠2 ∧ ¬r∣c))) k
  ∀ (c : ℕ),
    ∃ k ≤ 3*sigma c+1, forced c 3 (k+2)=forced c 3 (k+1) := by
  intro sigma forced c
  let B := 3*sigma c
  have small (i:ℕ) : (forced c 3 i).card ≤ B+1 := by
    rw [←card_range (B+1)]
    exact card_le_card (fun p hp => mem_range.mpr (Nat.lt_succ_of_le (show p≤B from (bounded c i p hp).2.2)))
  by_contra! none
  have grow (i:ℕ) (hi:i≤B+2) : i ≤ (forced c 3 (i+1)).card := by
    induction i with
    | zero => omega
    | succ i ih =>
      have smaller := ih (by omega)
      have ne := none i (by dsimp [B] at hi; omega)
      have strict : (forced c 3 (i+1)).card < (forced c 3 (i+1+1)).card := card_lt_card (ssubset_of_subset_of_ne (ascending c (i+1)) (Ne.symm ne))
      omega
  have h := grow (B+2) (le_refl _)
  have s := small (B+2+1)
  omega

theorem fixed_num :
  let sigma := fun c : ℕ => ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let forced := fun c b k : ℕ =>
      Nat.rec (motive := fun _ => Finset ℕ) ∅ (fun _ F =>
        F ∪ ((b*sigma c*(∏p∈F,(1+p))).primeFactors.filter (fun r => r≠2 ∧ ¬r∣c))) k
  let den := fun (c : ℕ) (F : Finset ℕ) => c*(∏p∈F,p)
  let num := fun (c : ℕ) (F : Finset ℕ) => 3*sigma c*(∏p∈F,(1+p))
  ∀ {c a:ℕ} {S:Finset ℕ} (ha:Odd a) (hc:Odd c) (ps:∀p∈S,p.Prime ∧ ¬p∣2^a*c) (bal:sigma (2^a*c)*(∏p∈S,(1+p))=2*(2^a*c)*(∏p∈S,p)) (k:ℕ) (stable:forced c 3 (k+2)=forced c 3 (k+1)),
    let F := forced c 3 (k+1)
    let V := num c F / (den c F).gcd (num c F)
    ∃ i, V=2^i := by
  intro sigma forced den num c a S ha hc ps bal k stable
  let residual := fun (c : ℕ) (F : Finset ℕ) => den c F / (den c F).gcd (num c F)
  let oddPart := fun n : ℕ => n/2^(n.factorization 2)
  let F := forced c 3 (k+1)
  let g := (den c F).gcd (num c F)
  let V := num c F/g
  change ∃i,V=2^i
  have sub : F⊆S := forces hc ha (three_seed ha) (fun p hp => (ps p hp).1) bal (k+1)
  have dp : 0<den c F := Nat.mul_pos hc.pos (prod_pos fun p hp => (ps p (sub hp)).1.pos)
  have np : 0<num c F := Nat.mul_pos (Nat.mul_pos (by decide) (prod_pos fun _ _ => by omega))
    (prod_pos fun _ _ => by omega)
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ dp
  have vpos : 0<V := Nat.div_pos (Nat.le_of_dvd np (Nat.gcd_dvd_right _ _)) gp
  have dv : V∣num c F := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)
  have cop : Nat.Coprime (residual c F) V := Nat.coprime_div_gcd_div_gcd gp
  have track := balance_after ha hc sub (fun p hp => (ps p hp).1) bal
  have only (s:ℕ) (sp:s.Prime) (s2:s≠2) (hit:s∣V) : False := by
    have st : s∣((2^a+1)/3)*V*(∏p∈S\F,(1+p)) := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hit _) _
    rw [track] at st
    rcases sp.dvd_mul.mp st with left|right
    · rcases sp.dvd_mul.mp left with dy|d
      · exact s2 ((Nat.prime_dvd_prime_iff_eq sp Nat.prime_two).mp (sp.dvd_of_dvd_pow dy))
      · exact (Nat.not_coprime_of_dvd_of_dvd sp.one_lt d hit) cop
    · have sm := mem_of_prime_dvd_prod (fun r hr => (ps r (sdiff_subset hr)).1) sp right
      have rc : ¬s∣c := fun e => (ps s (sdiff_subset sm)).2 (dvd_mul_of_dvd_right e _)
      apply (mem_sdiff.mp sm).2
      change s∈forced c 3 (k+1)
      rw [←stable]
      exact mem_union_right _ (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨sp,hit.trans dv,np.ne'⟩,s2,rc⟩)
  have h := Nat.ordProj_mul_ordCompl_eq_self V 2
  have one : oddPart V=1 := by
    by_contra ne
    obtain ⟨s,sp,sd⟩:=Nat.exists_prime_and_dvd ne
    have s2 : s≠2 := by rintro rfl; exact Nat.not_dvd_ordCompl Nat.prime_two vpos.ne' sd
    exact only s sp s2 (sd.trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd _ _)))
  refine ⟨V.factorization 2,?_⟩
  change 2^V.factorization 2*oddPart V=V at h
  rwa [one,mul_one,eq_comm] at h

end RootStable
end


section
/-! Large prime factors two modulo three, counted with exponent, compete
directly with the threes in the exponent for the residual factors of three. -/
open RootClean RootLayers Finset
namespace RootThree

theorem mulw :
  let threeMark := fun B p : ℕ => decide (p=3 ∨ (B<p ∧ p%3=2))
  let threeWeight := fun B n : ℕ => (n.primeFactorsList.filter (threeMark B)).length
  ∀ (B:ℕ) {x y:ℕ} (hx:x≠0) (hy:y≠0),
    threeWeight B (x*y)=threeWeight B x+threeWeight B y := by
  intro threeMark threeWeight B x y hx hy
  simpa [threeWeight,List.filter_append] using ((Nat.perm_primeFactorsList_mul hx hy).filter (threeMark B)).length_eq

theorem primew :
  let threeMark := fun B p : ℕ => decide (p=3 ∨ (B<p ∧ p%3=2))
  let threeWeight := fun B n : ℕ => (n.primeFactorsList.filter (threeMark B)).length
  ∀ (B:ℕ) {p:ℕ} (hp:p.Prime),
    threeWeight B p=if threeMark B p then 1 else 0 := by
  intro threeMark threeWeight B p hp
  simp [threeWeight,Nat.primeFactorsList_prime hp]; split <;> simp_all

theorem divw :
  let threeMark := fun B p : ℕ => decide (p=3 ∨ (B<p ∧ p%3=2))
  let threeWeight := fun B n : ℕ => (n.primeFactorsList.filter (threeMark B)).length
  ∀ (B:ℕ) {x y:ℕ} (d:x∣y) (ny:y≠0),
    threeWeight B x≤threeWeight B y := by
  intro threeMark threeWeight B x y d ny
  have mulw (B:ℕ) {x y:ℕ} (hx:x≠0) (hy:y≠0) : threeWeight B (x*y)=threeWeight B x+threeWeight B y := RootThree.mulw B hx hy
  obtain ⟨z,rfl⟩:=d
  rw [mulw B (left_ne_zero_of_mul ny) (right_ne_zero_of_mul ny)]
  omega

theorem prodw :
  let threeMark := fun B p : ℕ => decide (p=3 ∨ (B<p ∧ p%3=2))
  let threeWeight := fun B n : ℕ => (n.primeFactorsList.filter (threeMark B)).length
  ∀ (B:ℕ) (T:Finset ℕ) (f:ℕ→ℕ) (nz:∀p∈T,f p≠0),
    threeWeight B (∏p∈T,f p)=∑p∈T,threeWeight B (f p) := by
  intro threeMark threeWeight B T f nz
  have mulw (B:ℕ) {x y:ℕ} (hx:x≠0) (hy:y≠0) : threeWeight B (x*y)=threeWeight B x+threeWeight B y := RootThree.mulw B hx hy
  induction T using Finset.induction_on with
  | empty => simp [threeWeight]
  | @insert p S off ih =>
    have n (t:ℕ) (ht:t∈S) := nz t (mem_insert_of_mem ht)
    rw [prod_insert off,sum_insert off,mulw B (nz p (mem_insert_self _ _)) (prod_ne_zero_iff.mpr n),ih n]

theorem residue_bound :
  let threeMark := fun B p : ℕ => decide (p=3 ∨ (B<p ∧ p%3=2))
  let threeWeight := fun B n : ℕ => (n.primeFactorsList.filter (threeMark B)).length
  ∀ {T:Finset ℕ} {A V k D:ℕ} (B:ℕ) (B2:2≤B) (dn:D≠0) (ps:∀p∈T,p.Prime ∧ 3<p) (bal:A*V*(∏p∈T,(1+p))=2^k*D*(∏p∈T,p)),
    threeWeight B A + (T.filter (fun p => p≤B ∧ p%3=2)).card ≤ threeWeight B D := by
  intro threeMark threeWeight T A V k D B B2 dn ps bal
  let oddPart := fun n : ℕ => n/2^(n.factorization 2)
  let cost := fun n : ℕ => ArithmeticFunction.cardFactors (oddPart n)
  have mulw (B:ℕ) {x y:ℕ} (hx:x≠0) (hy:y≠0) : threeWeight B (x*y)=threeWeight B x+threeWeight B y := RootThree.mulw B hx hy
  have prodw (B:ℕ) (F:Finset ℕ) (f:ℕ→ℕ) (nz:∀i∈F,f i≠0) : threeWeight B (∏i∈F,f i)=∑i∈F,threeWeight B (f i) := RootThree.prodw B F f nz
  have primew (B:ℕ) {p:ℕ} (hp:p.Prime) : threeWeight B p=if threeMark B p then 1 else 0 := RootThree.primew B hp
  have nz (p:ℕ) (h:p∈T) := (ps p h).1.ne_zero
  have shifts (p:ℕ) (_:p∈T) : 1+p≠0 := by omega
  have n := prod_ne_zero_iff.mpr nz
  have u : A*V≠0 := by intro e; rw [e,zero_mul] at bal; apply (mul_ne_zero (mul_ne_zero (by positivity) dn) n) bal.symm
  have wp (i:ℕ) : threeWeight B (2^i)=0 := by
    induction i with
    | zero => simp [threeWeight]
    | succ i ih => rw [pow_succ,mulw B (by positivity) (by decide),ih,primew B Nat.prime_two]; simp [threeMark,show ¬B<2 by omega]
  have eq := congrArg (threeWeight B) bal
  rw [mulw B u (prod_ne_zero_iff.mpr shifts),mulw B (left_ne_zero_of_mul u) (right_ne_zero_of_mul u),
      prodw B T _ shifts,mulw B (mul_ne_zero (by positivity) dn) n,prodw B T _ nz,
      mulw B (by positivity) dn,wp] at eq
  have step (p:ℕ) (hp:p∈T) : threeWeight B p + (if p≤B ∧ p%3=2 then 1 else 0) ≤ threeWeight B (1+p) := by
    have big := (ps p hp).2
    have pr := (ps p hp).1
    by_cases cost:p%3=2
    · have one : threeWeight B 3=1 := by rw [primew B Nat.prime_three]; simp [threeMark]
      have paid : 1≤threeWeight B (1+p) := one.ge.trans (divw B (show 3∣1+p by omega) (by omega))
      rw [primew B pr]
      by_cases small:p≤B
      · simpa [threeMark,show p≠3 by omega,show ¬B<p by omega,small,cost] using paid
      · simpa [threeMark,show B<p by omega,small,cost] using paid
    · simp [primew B pr,threeMark,show p≠3 by omega,cost]
  have order := sum_le_sum step
  rw [sum_add_distrib, sum_boole] at order
  change (∑p∈T,threeWeight B p)+(T.filter (fun p => p≤B ∧ p%3=2)).card ≤ ∑p∈T,threeWeight B (1+p) at order
  omega

theorem geom_block {X q H:ℕ} (qo:Odd q) (eq:H*(X+1)=X^q+1) :
    (H:ℤ) = ∑i∈range q, (-(X:ℤ))^i := by
  have id := geom_sum_mul (-(X:ℤ)) q
  rw [qo.neg_pow] at id
  have e := congrArg (fun u:ℕ => (u:ℤ)) eq
  push_cast at e
  apply (mul_right_inj' (show (X:ℤ)+1≠0 by omega)).mp
  linear_combination e + id

theorem block_cast {X q H:ℕ} (qo:Odd q) (eq:H*(X+1)=X^q+1) (s:ℕ) :
    (H:ZMod s)=∑i∈range q, (-(X:ZMod s))^i := by
  have h:=congrArg (Int.castRingHom (ZMod s)) (geom_block qo eq)
  simpa only [eq_intCast,map_sum,map_pow,map_neg,map_natCast,Int.cast_natCast] using h

theorem divisor_large {X q H s:ℕ} (qo:Odd q) (qp:q.Prime) (eq:H*(X+1)=X^q+1)
    (sp:s.Prime) (div:s∣H) : q ≤ s := by
  let : Fact s.Prime := ⟨sp⟩
  have zero := (ZMod.natCast_eq_zero_iff H s).2 div
  rw [block_cast qo eq] at zero
  by_cases unity : (-(X:ZMod s))=1
  · simp [unity] at zero
    have hit := (ZMod.natCast_eq_zero_iff q s).mp zero
    exact ((Nat.prime_dvd_prime_iff_eq sp qp).mp hit).symm.le
  have g := geom_sum_mul (-(X:ZMod s)) q
  have pow : (-(X:ZMod s))^q=1 := by rw [zero,zero_mul] at g; linear_combination -g
  have ord : orderOf (-(X:ZMod s))=q := ((Nat.dvd_prime qp).mp (orderOf_dvd_of_pow_eq_one pow)).resolve_left
    (fun e => unity (orderOf_eq_one_iff.mp e))
  have non : (-(X:ZMod s))≠0 := by intro e; rw [e,zero_pow qp.ne_zero] at pow; exact zero_ne_one pow
  have d:=ZMod.orderOf_dvd_card_sub_one non
  rw [ord] at d
  have := Nat.le_of_dvd (by have := sp.two_le; omega : 0<s-1) d
  omega

theorem mixed :
  let threeMark := fun B p : ℕ => decide (p=3 ∨ (B<p ∧ p%3=2))
  let threeWeight := fun B n : ℕ => (n.primeFactorsList.filter (threeMark B)).length
  ∀ (B a:ℕ) (ha:Odd a),
    threeWeight B a≤threeWeight B ((2^a+1)/3) := by
  intro threeMark threeWeight B a ha
  let oddPart := fun n : ℕ => n/2^(n.factorization 2)
  let cost := fun n : ℕ => ArithmeticFunction.cardFactors (oddPart n)
  have mulw (B:ℕ) {x y:ℕ} (hx:x≠0) (hy:y≠0) : threeWeight B (x*y)=threeWeight B x+threeWeight B y := RootThree.mulw B hx hy
  have primew (B:ℕ) {p:ℕ} (hp:p.Prime) : threeWeight B p=if threeMark B p then 1 else 0 := RootThree.primew B hp
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases one : a=1
    · subst a; simp [threeWeight]
    let q:=a.minFac
    have qp:q.Prime:=Nat.minFac_prime one
    obtain ⟨x,e⟩:=Nat.minFac_dvd a
    change a=q*x at e
    have ⟨qo,xo⟩:=Nat.odd_mul.mp (e ▸ ha)
    have lt:x<a := by rw [e]; nlinarith [qp.two_le,xo.pos]
    let X := 2^x
    let H := (2^a+1)/(X+1)
    have div : X+1∣2^a+1 := by
      rw [e,mul_comm q x,pow_mul]; simpa [X] using qo.nat_add_dvd_pow_add_pow X 1
    have eq : H*(X+1)=2^a+1 := Nat.div_mul_cancel div
    have blk : H*(X+1)=X^q+1 := by simpa only [X,e,mul_comm q x,pow_mul] using eq
    have hp : H≠0 := by intro z; exact Nat.succ_ne_zero _ (by simpa only [z,zero_mul] using eq.symm)
    have tel : H*((2^x+1)/3)=(2^a+1)/3 := by
      apply (Nat.mul_left_inj (by decide : 3≠0)).mp
      rw [Nat.div_mul_cancel (three_seed ha),mul_assoc,Nat.div_mul_cancel (three_seed xo),←eq]
    have rest:= ih x lt xo
    have gn : (2^x+1)/3≠0 := by
      have hx := xo.pos; have m:=Nat.lt_two_pow_self (n:=x); omega
    have nx : (-(X:ZMod 3))=1 := by
      have c := (ZMod.natCast_eq_zero_iff (2^x+1) 3).mpr (three_seed xo)
      change (-((2^x:ℕ):ZMod 3))=1
      push_cast at c ⊢
      linear_combination -c
    have cast : (H:ZMod 3)=(q:ZMod 3) := by rw [block_cast qo blk]; simp [nx]
    have mod : H%3=q%3 := by simpa using congrArg ZMod.val cast
    have cost : threeWeight B q≤threeWeight B H := by
      rw [primew B qp]
      split_ifs with hq
      · rcases of_decide_eq_true (show decide _=true from hq) with tri|⟨big,qr⟩
        · have d:3∣H := by omega
          have w:threeWeight B 3=1 := by rw [primew B Nat.prime_three]; simp [threeMark]
          exact w.ge.trans (divw B d hp)
        · obtain ⟨s,sp,sd,r⟩:=exists_prime_two_mod_three H (by omega)
          have ge:=divisor_large qo qp blk sp sd
          have w:threeWeight B s=1 := by rw [primew B sp]; simp [threeMark,show B<s by omega,r]
          exact w.ge.trans (divw B sd hp)
      · omega
    rw [←tel,mulw B hp gn,e,mulw B qp.ne_zero xo.pos.ne']
    omega

theorem forced_three :
  let sigma := fun c : ℕ => ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let forced := fun c b k : ℕ =>
      Nat.rec (motive := fun _ => Finset ℕ) ∅ (fun _ F =>
        F ∪ ((b*sigma c*(∏p∈F,(1+p))).primeFactors.filter (fun r => r≠2 ∧ ¬r∣c))) k
  let den := fun (c : ℕ) (F : Finset ℕ) => c*(∏p∈F,p)
  let num := fun (c : ℕ) (F : Finset ℕ) => 3*sigma c*(∏p∈F,(1+p))
  let residual := fun (c : ℕ) (F : Finset ℕ) => den c F / (den c F).gcd (num c F)
  let threeMark := fun B p : ℕ => decide (p=3 ∨ (B<p ∧ p%3=2))
  let threeWeight := fun B n : ℕ => (n.primeFactorsList.filter (threeMark B)).length
  ∀ {a c:ℕ} {S:Finset ℕ} (ha:Odd a) (hc:Odd c) (ps:∀p∈S,p.Prime ∧ 3≤p ∧ ¬p∣2^a*c) (bal:sigma (2^a*c)*(∏p∈S,(1+p))=2*(2^a*c)*(∏p∈S,p)) (k B:ℕ) (low:2≤B),
    threeWeight B a + ((S\forced c 3 (k+1)).filter (fun p=>p≤B ∧ p%3=2)).card ≤
    threeWeight B (residual c (forced c 3 (k+1))) := by
  intro sigma forced den num residual threeMark threeWeight a c S ha hc ps bal k B low
  let F:=forced c 3 (k+1)
  have sub : F⊆S := forces hc ha (three_seed ha) (fun p hp => (ps p hp).1) bal (k+1)
  have track := balance_after ha hc sub (fun p hp => (ps p hp).1) bal
  have n3 : 3∉S\F := anywhere_three (fun p hp => ⟨(ps p hp).1,(ps p hp).2.2⟩) k
  have pn : 0<den c F := Nat.mul_pos hc.pos (prod_pos fun p hp => (ps p (sub hp)).1.pos)
  have dn : residual c F≠0 := (Nat.div_pos (Nat.le_of_dvd pn (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ pn)).ne'
  exact (Nat.add_le_add_right (mixed B a ha) _).trans (residue_bound B low dn (fun p hp =>
    ⟨(ps p (sdiff_subset hp)).1,by have := (ps p (sdiff_subset hp)).2.1; have e:p≠3:=fun z => n3 (z ▸ hp); omega⟩) track)

end RootThree
end


section
/-! A modified leaf estimate for packets with one odd output prime. The descending matching and dyadic tail estimates are adapted from accepted PR #59324 by @sarrazola. -/
open RootClean RootLayers Finset
namespace RootTail
theorem one_external_leaf {F k h : ℕ} {T : Finset ℕ}
    (primes : ∀ p ∈ T, p.Prime ∧ 3 ≤ p)
    (hh:h.Prime) (hodd:h≠2) (ht:h∉T)
    (eq : F*(∏ p ∈ T,(1+p))=2^k*h*(∏ p ∈ T,p)) :
    ∃ L ⊆ T, (∀ p ∈ L, (∃ j : ℕ, p+1=2^j) ∨ h∣p+1) ∧
      ((T.filter (fun p=>h∣p+1)).card≤1) ∧
      (∑ p ∈ T, (1:ℝ)/((p:ℝ)-1)) ≤ 2*(∑ p ∈ L, (1:ℝ)/((p:ℝ)-1)) := by
  let oddPart := fun n : ℕ => n/2^(n.factorization 2)
  let cost := fun n : ℕ => ArithmeticFunction.cardFactors (oddPart n)
  classical
  let L := T.filter (fun p => (∃ j : ℕ, p+1=2^j) ∨ h∣p+1)
  let N := T \ L
  have sub : L ⊆ T := filter_subset _ _
  have tpos : (∏ p ∈ T, p) ≠ 0 := prod_ne_zero_iff.mpr (fun p hp => (primes p hp).1.ne_zero)
  have spos : (∏ p ∈ T, (1+p)) ≠ 0 := prod_ne_zero_iff.mpr (fun _ _ => by omega)
  have fpos : F≠0 := by rintro rfl; simp [tpos,hh.ne_zero] at eq
  have val (r:ℕ) (pr:r.Prime) : (∏ p ∈ T,p).factorization r = if r∈T then 1 else 0 := by
    rw [Nat.factorization_prod (fun p hp => (primes p hp).1.ne_zero), Finsupp.finsetSum_apply]
    rw [sum_congr rfl (fun p hp => by rw [(primes p hp).1.factorization,Finsupp.single_apply])]
    simp
  have capacity (r:ℕ) (pr:r.Prime) (r2:r≠2) : (∑ p∈T,(1+p).factorization r) ≤ 1 := by
    have not2 : ¬r∣2^k := fun dv => r2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow dv))
    have f := congrArg (fun m:ℕ=>m.factorization r) eq
    simp only [Nat.factorization_mul fpos spos,Nat.factorization_mul (mul_ne_zero (by positivity : 2^k≠0) hh.ne_zero) tpos,
      Nat.factorization_mul (by positivity : 2^k≠0) hh.ne_zero,Finsupp.add_apply,val r pr,hh.factorization,
      Finsupp.single_apply,Nat.factorization_eq_zero_of_not_dvd not2,zero_add,
      Nat.factorization_prod_apply (g:=fun p:ℕ=>1+p) (fun _ _ => by omega)] at f
    by_cases he:h=r
    · subst r; simp [ht] at f; omega
    · simp [he] at f; split at f <;> omega
  have one (r:ℕ) (hr:r∈T) := capacity r (primes r hr).1 (by have := (primes r hr).2; omega)
  have single : (T.filter (fun p=>h∣p+1)).card≤1 := by
    have total:=capacity h hh hodd
    have cut (p:ℕ) (_:p∈T) : (if h∣p+1 then 1 else 0)≤(1+p).factorization h := by
      split_ifs with d
      · exact hh.factorization_pos_of_dvd (by omega) (by simpa only [Nat.add_comm] using d)
      · omega
    have s:=sum_le_sum cut
    rw [sum_boole] at s
    exact s.trans total
  have child (p : ℕ) (hp : p ∈ N) : ∃ r ∈ T, r ∣ 1+p ∧ 2*r ≤ 1+p := by
    obtain ⟨ht,notleaf⟩ := mem_sdiff.mp hp
    have nz : 1+p ≠ 0 := by omega
    let j := (1+p) / 2^((1+p).factorization 2)
    have notone : j ≠ 1 := by
      intro hj
      have fac := Nat.ordProj_mul_ordCompl_eq_self (1+p) 2
      change 2^((1+p).factorization 2)*j = 1+p at fac
      rw [hj,mul_one] at fac
      exact notleaf (mem_filter.mpr ⟨ht,Or.inl ⟨_,by simpa [Nat.add_comm] using fac.symm⟩⟩)
    obtain ⟨r,prime,dvdj⟩ := Nat.exists_prime_and_dvd notone
    have dvd : r ∣ 1+p := dvdj.trans (Nat.ordCompl_dvd _ _)
    have r2 : r≠2 := by rintro rfl; exact Nat.not_dvd_ordCompl Nat.prime_two nz dvdj
    have notpow : ¬r ∣ 2^k := fun h => r2 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp (prime.dvd_of_dvd_pow h))
    have rhs : r ∣ 2^k*h*(∏ p ∈ T,p) := eq ▸ dvd_mul_of_dvd_right (dvd.trans (dvd_prod_of_mem _ ht)) _
    obtain ⟨s,hs,ds⟩ := (prime.prime.dvd_finsetProd_iff _).mp ((prime.dvd_mul.mp rhs).resolve_left (fun dv => by
      rcases prime.dvd_mul.mp dv with a|b
      · exact notpow a
      · have er := (Nat.prime_dvd_prime_iff_eq prime hh).mp b
        exact notleaf (mem_filter.mpr ⟨ht,Or.inr (by simpa [er,Nat.add_comm] using dvd)⟩)))
    have rt : r ∈ T := (Nat.prime_dvd_prime_iff_eq prime (primes s hs).1).mp ds ▸ hs
    have op := (primes p ht).1.odd_of_ne_two (by have := (primes p ht).2; omega)
    obtain ⟨v,hv⟩ := op
    have d2 : 2 ∣ 1+p := by omega
    have both := ((Nat.coprime_primes Nat.prime_two prime).mpr (Ne.symm r2)).mul_dvd_of_dvd_of_dvd d2 dvd
    exact ⟨r,rt,dvd,Nat.le_of_dvd (by omega) both⟩
  let successor := fun p : ℕ => if hp : p ∈ N then (child p hp).choose else 0
  have good (p : ℕ) (hp : p ∈ N) : successor p ∈ T ∧ successor p ∣ 1+p ∧ 2*successor p ≤ 1+p := by
    simpa [successor,hp] using (child p hp).choose_spec
  have inject : Set.InjOn successor N := by
    intro p hp s hs same
    by_contra different
    let r := successor p
    have rp := good p hp
    have rs := good s hs
    rw [← same] at rs
    have pr := (primes r rp.1).1
    have pair : ({p,s} : Finset ℕ) ⊆ T := by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl
      · exact (mem_sdiff.mp hp).1
      · exact (mem_sdiff.mp hs).1
    have sumle := sum_le_sum_of_subset_of_nonneg (f:=fun t : ℕ => (1+t).factorization r) pair (fun _ _ _ => Nat.zero_le _)
    rw [sum_pair different] at sumle
    have first := pr.factorization_pos_of_dvd (by omega : 1+p ≠ 0) rp.2.1
    have second := pr.factorization_pos_of_dvd (by omega : 1+s ≠ 0) rs.2.1
    have total := one r rp.1
    omega
  let w := fun p : ℕ => (1:ℝ)/((p:ℝ)-1)
  have contract (p : ℕ) (hp : p∈N) : 2*w p ≤ w (successor p) := by
    obtain ⟨hit,_,bound⟩ := good p hp
    have pbound := (primes p (mem_sdiff.mp hp).1).2
    have sbound := (primes _ hit).2
    have preal : (1:ℝ) < p := by exact_mod_cast (by omega : 1 < p)
    have sreal : (1:ℝ) < successor p := by exact_mod_cast (by omega : 1 < successor p)
    have chain : 2*(successor p:ℝ) ≤ 1+p := by exact_mod_cast bound
    dsimp [w]
    rw [← mul_div_assoc, mul_one]
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    linarith
  have shrink := sum_le_sum contract
  rw [← mul_sum,← sum_image inject] at shrink
  have inside : N.image successor ⊆ T := by
    intro r hr
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
    exact (good p hp).1
  have cost := sum_le_sum_of_subset_of_nonneg (f:=w) inside (fun p hp _ => by
    have h := (primes p hp).2
    have : (1:ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
    exact div_nonneg (by norm_num) (by linarith))
  have split : (∑ p ∈ N,w p)+(∑ p ∈ L,w p) = ∑ p ∈ T,w p := sum_sdiff sub
  refine ⟨L,sub,fun p hp => (mem_filter.mp hp).2,single,?_⟩
  change (∑ p ∈ T,w p) ≤ 2*(∑ p ∈ L,w p)
  linarith

theorem pure_sum (P:Finset ℕ) (ps:∀p∈P,p.Prime ∧ 8<p) (shape:∀p∈P,∃j:ℕ,p+1=2^j) :
    (∑p∈P,1/((p:ℝ)-1)) ≤ 2/45 := by
  classical
  have lift (p:ℕ) (hp:p∈P) : ∃i:ℕ,(p:ℝ)+1=4*8*4^i := by
    obtain ⟨k,hk⟩:=shape p hp
    obtain ⟨pr,lt⟩:=ps p hp
    have big : 3<k := by by_contra! e; have := Nat.pow_le_pow_right (by decide : 0<2) e; norm_num at this; omega
    have mm : mersenne k=p := by unfold mersenne; omega
    obtain ⟨v,hv⟩:=(Nat.Prime.of_mersenne (mm ▸ pr)).odd_of_ne_two (by omega)
    let i := (k-5)/2
    have ki : k=5+2*i := by dsimp [i]; omega
    use i
    have H : (p:ℝ)+1=2^k := by exact_mod_cast hk
    rw [H,ki,pow_add,pow_mul]; norm_num
  let i (p:ℕ) := if hp:p∈P then (lift p hp).choose else 0
  have sh (p:ℕ) (hp:p∈P) : (p:ℝ)+1=4*8*4^i p := by simpa [i,hp] using (lift p hp).choose_spec
  have cap := RootLegacy.ForestBound.leaf_weights P i 8 (by norm_num) sh
  linarith

theorem one_tail {F k h:ℕ} {T:Finset ℕ} (ps:∀p∈T,p.Prime ∧ 3≤p)
    (hh:h.Prime) (h2:h≠2) (out:h∉T) (no3:3∉T) (no7:7∉T)
    (eq:F*(∏p∈T,(1+p))=2^k*h*(∏p∈T,p)) (C:ℝ) (c0:0≤C)
    (exception:∀p∈T,h∣p+1 → 1/((p:ℝ)-1)≤C) :
    1 - 2*(2/45+C) ≤ ∏p∈T,(1+1/(p:ℝ))⁻¹ := by
  obtain ⟨L,sub,shape,card,tree⟩:=one_external_leaf ps hh h2 out eq
  let E := L.filter (fun p=>h∣p+1)
  have inL : E⊆L := filter_subset _ _
  have ecard : E.card≤1 := (card_le_card (filter_subset_filter _ sub)).trans card
  have eSum : (∑p∈E,1/((p:ℝ)-1))≤C := by
    have per (p:ℕ) (hp:p∈E) := exception p (sub (mem_filter.mp hp).1) (mem_filter.mp hp).2
    have sum := sum_le_sum per
    calc
      _ ≤ ∑ _∈E,C := sum
      _ = (E.card:ℝ)*C := by simp
      _ ≤ 1*C := mul_le_mul_of_nonneg_right (by exact_mod_cast ecard) c0
      _ = _ := one_mul _
  have sh (p:ℕ) (hp:p∈L\E) : ∃j:ℕ,p+1=2^j := by
    obtain ⟨pl,pe⟩:=mem_sdiff.mp hp
    exact (shape p pl).resolve_right (fun e => pe (mem_filter.mpr ⟨pl,e⟩))
  have pp (p:ℕ) (hp:p∈L\E) : p.Prime ∧ 8<p := by
    have pt := sub (sdiff_subset hp)
    obtain ⟨pr,p3⟩:=ps p pt
    refine ⟨pr,?_⟩
    by_contra! p8
    have not3:p≠3 := fun e => no3 (e ▸ pt)
    have not7:p≠7 := fun e => no7 (e ▸ pt)
    have five : p=5 := by interval_cases p <;> norm_num at *
    obtain ⟨j,ej⟩:= sh p hp
    have le : j≤2 := by by_contra! e; have := Nat.pow_le_pow_right (by decide : 0<2) e; omega
    interval_cases j <;> omega
  have sum:=pure_sum _ pp sh
  have split := sum_sdiff (f:=fun p:ℕ=>1/((p:ℝ)-1)) inL
  have recip := RootLegacy.ForestBound.reciprocal_product T (fun p hp => (ps p hp).1.two_le)
  linarith

theorem reciprocal_track {T:Finset ℕ} {F M:ℕ} (ps:∀p∈T,p.Prime)
    (eq:F*(∏p∈T,(1+p))=M*(∏p∈T,p)) :
    (M:ℝ)*(∏p∈T,(1+1/(p:ℝ))⁻¹)=F := by
  have E:=congrArg (fun n:ℕ=>(n:ℝ)) eq
  push_cast at E
  have algebra : (∏p∈T,(1+1/(p:ℝ))⁻¹)*(∏p∈T,(1+(p:ℝ)))=∏p∈T,(p:ℝ) := by
    rw [←prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have ppos : (0:ℝ)<p := by exact_mod_cast (ps p hp).pos
    field_simp <;> ring
  apply mul_right_cancel₀ (b:=∏p∈T,(1+(p:ℝ))) (ne_of_gt (prod_pos fun _ _ => by positivity))
  rw [mul_assoc,algebra,←E]

/- With both 3 and 7 removed, an output with odd part 5 has reciprocal
abundance at least 4/5. With 5 removed as well an output with odd part 3
has reciprocal abundance at least 2/3. -/
theorem tiny_output {T:Finset ℕ} {F k h:ℕ} (ps:∀p∈T,p.Prime ∧ 3≤p)
    (no3:3∉T) (no7:7∉T) (choice:h=5 ∨ (h=3 ∧ 5∉T))
    (eq:F*(∏p∈T,(1+p))=2^k*h*(∏p∈T,p)) :
    (2^k*h)*2^Nat.log 2 h ≤ F*h := by
  have tr:=reciprocal_track (fun p hp => (ps p hp).1) eq
  rcases choice with rfl|⟨rfl,no5⟩
  · have clean (p:ℕ) (hp:p∈T) : p%3≠2 := by
      intro mod
      have d:= ((show 3∣1+p by omega).trans (dvd_prod_of_mem (fun r:ℕ=>1+r) hp)).trans
        (show (∏r∈T,(1+r))∣2^k*5*(∏r∈T,r) by rw [←eq]; exact dvd_mul_left _ _)
      rcases Nat.prime_three.dvd_mul.mp d with l|r
      · rcases Nat.prime_three.dvd_mul.mp l with u|v
        · exact (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow u)
        · exact (by decide : ¬3∣5) v
      · exact no3 (mem_of_prime_dvd_prod (fun r hr => (ps r hr).1) Nat.prime_three r)
    have no5 : 5∉T := fun m => clean 5 m (by decide)
    have cut (p:ℕ) (hp:p∈T) (d:5∣p+1) : 1/((p:ℝ)-1)≤1/18 := by
      have mod:=clean p hp
      have pp:=(ps p hp).1
      have p3 := (ps p hp).2
      have gt : 19≤p := by by_contra! lt; interval_cases p <;> norm_num at *
      have rr : (19:ℝ)≤p := by exact_mod_cast gt
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have bound:=one_tail ps (by norm_num : Nat.Prime 5) (by decide) no5 no3 no7 eq (1/18) (by norm_num) cut
    norm_num only [show (1-2*(2/45+1/18):ℝ)=4/5 by norm_num] at bound
    norm_num [show Nat.log 2 5=2 by decide]
    change (↑(2^k*5:ℕ):ℝ) * _ = _ at tr
    exact_mod_cast (show (↑(2^k*5:ℕ):ℝ)*4 ≤ (F:ℝ)*5 by
      nlinarith [mul_le_mul_of_nonneg_left bound (show 0≤(↑(2^k*5:ℕ):ℝ) by positivity)])
  · have cut (p:ℕ) (hp:p∈T) (d:3∣p+1) : 1/((p:ℝ)-1)≤1/10 := by
      have pp:=(ps p hp).1
      have p3 := (ps p hp).2
      have ne:p≠5 := fun e=>no5 (e ▸ hp)
      have gt : 11≤p := by by_contra! lt; interval_cases p <;> norm_num at *
      have rr : (11:ℝ)≤p := by exact_mod_cast gt
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have bound:=one_tail ps Nat.prime_three (by decide) no3 no3 no7 eq (1/10) (by norm_num) cut
    norm_num only [show (1-2*(2/45+1/10):ℝ)=32/45 by norm_num] at bound
    norm_num [show Nat.log 2 3=1 by decide]
    exact_mod_cast (show (↑(2^k*3:ℕ):ℝ)*2 ≤ (F:ℝ)*3 by
      nlinarith [mul_le_mul_of_nonneg_left bound (show 0≤(↑(2^k*3:ℕ):ℝ) by positivity)])

end RootTail
end


section
/-! The abundance available after forcing the core can rule out odd output
factors even when the residual denominator has several bad primes. -/
open RootClean RootLayers Finset
namespace RootCarry

theorem output_ge {T:Finset ℕ} {A M:ℕ} (ps:∀p∈T,p.Prime)
    (track:A*(∏p∈T,(1+p))=M*(∏p∈T,p)) : A≤M := by
  have pos : 0< ∏p∈T,p := prod_pos fun p hp => (ps p hp).pos
  apply Nat.le_of_mul_le_mul_right _ pos
  exact (Nat.mul_le_mul_left A (prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => by omega))).trans_eq track

theorem dyadic_floor {X L H h t : ℕ} (hp:0<h) (large:h<X) (low:H≤2^t*h)
    (block:H*(X+1)=2^L*X+1) : 2^L≤2^t*h := by
  by_contra! less
  have lt : t<L := by
    by_contra! e
    have le := Nat.pow_le_pow_right (by decide : 0<2) e
    nlinarith
  have dy : (2:ℕ)^L=2^t*(2^(L-t)) := by rw [←pow_add]; congr 1; omega
  rw [dy] at less block
  have gap := (Nat.mul_lt_mul_left (by positivity : 0<2^t)).mp less
  have bound : 2^t*((2^(L-t))*X) ≤ 2^t*(h*(X+1)) := by
    calc
      _ ≤ H*(X+1) := by rw [block]; nlinarith
      _ ≤ _ := by simpa only [mul_assoc] using Nat.mul_le_mul_right (X+1) low
  have gap' := Nat.le_of_mul_le_mul_left bound (by positivity : 0<2^t)
  nlinarith [Nat.mul_le_mul_right X (show h+1≤2^(L-t) by omega)]

theorem normalize {L t h:ℕ} (hp:0<h) (ge:2^L≤2^t*h) :
    2^L*h ≤ (2^t*h)*2^(Nat.log 2 h) := by
  have near := Nat.lt_pow_succ_log_self (by decide : 1<2) h
  have le : L≤t+Nat.log 2 h := by
    by_contra! lt
    have high := Nat.pow_le_pow_right (by decide : 0<2)
      (show t+(Nat.log 2 h+1)≤L by omega)
    rw [pow_add] at high
    exact (Nat.mul_lt_mul_of_pos_left near (by positivity : 0<2^t)).not_ge (high.trans ge)
  have exp := Nat.pow_le_pow_right (by decide : 0<2) le
  rw [pow_add] at exp
  simpa only [mul_assoc,mul_comm h (2^Nat.log 2 h)] using Nat.mul_le_mul_right h exp

/- The first prime-index layer must draw a bad residue from its own output.
At an index congruent to two modulo three it needs a factor of three itself. -/
theorem first_restrictions :
  let oddPart := fun n : ℕ => n/2^(n.factorization 2)
  ∀ {q V A:ℕ} {T:Finset ℕ} (qp:q.Prime) (qo:Odd q) (apos:A≠0) (q3:3<q) (big:oddPart A<q) (ps:∀p∈T,p.Prime) (no:3∉T) (track:((2^q+1)/3)*V*(∏p∈T,(1+p))=A*(∏p∈T,p)),
    (∃r,r.Prime ∧ r≠2 ∧ r%3≠1 ∧ r∣oddPart A) ∧ (q%3=2 → 3∣oddPart A) := by
  intro oddPart q V A T qp qo apos q3 big ps no track
  let den := fun (c : ℕ) (F : Finset ℕ) => c*(∏p∈F,p)
  let G := (2^q+1)/3
  have closure (s:ℕ) (sp:s.Prime) (div:s∣G) : s∈T := by
    have ge := RootCount.index_prime_le sp qp (dvd_refl q) (by omega)
      (RootCount.prime_piece qp qo ▸ div)
    have h : s∣G*V*(∏p∈T,(1+p)) := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left div _) _
    rw [track] at h
    rcases sp.dvd_mul.mp h with out|right
    · have eq : 2^A.factorization 2*oddPart A=A := Nat.ordProj_mul_ordCompl_eq_self A 2
      rw [←eq] at out
      rcases sp.dvd_mul.mp out with two|odd
      · have e: s=2 := (Nat.prime_dvd_prime_iff_eq sp Nat.prime_two).mp (sp.dvd_of_dvd_pow two)
        omega
      · have op : 0<oddPart A := Nat.ordCompl_pos 2 apos
        have := Nat.le_of_dvd op odd
        omega
    · exact mem_of_prime_dvd_prod ps sp right
  have htrack : (∏p∈T,(1+p)) ∣ 2^A.factorization 2*oddPart A*(∏p∈T,p) := by
    rw [show 2^A.factorization 2*oddPart A=A from Nat.ordProj_mul_ordCompl_eq_self A 2,←track]
    exact dvd_mul_left _ _
  constructor
  · by_contra! good
    have k := clean_shifts ps no (fun r rp r2 rd => by by_contra ne; exact good r rp r2 ne rd) htrack
    obtain ⟨s,sp,gt,mod,hit,_⟩:=large_seed_witness qo qp (dvd_refl q) q3
    have den:= Nat.div_mul_cancel (three_seed qo)
    rw [←den] at hit
    have dv : s∣G := (sp.dvd_mul.mp hit).resolve_right (fun d => by
      have := Nat.le_of_dvd (by decide : 0<3) d; omega)
    exact (k s (closure s sp dv)).2 mod
  · intro mod
    have qq : q=6*(q/6)+5 := by obtain ⟨j,hj⟩:=qo; omega
    have val (j:ℕ) : (2^(6*j+5):ℕ)%9=5 := by
      induction j with
      | zero => decide
      | succ j ih => rw [show 6*(j+1)+5=(6*j+5)+6 by omega,pow_add,Nat.mul_mod,ih]; decide
    have v:=val (q/6)
    rw [←qq] at v
    have g3 : G%3=2 := by dsimp [G]; omega
    obtain ⟨s,sp,div,mod3⟩ := exists_prime_two_mod_three G g3
    have sm:=closure s sp div
    have dv := ((show 3∣1+s by omega).trans (dvd_prod_of_mem (fun p:ℕ=>1+p) sm)).trans htrack
    rcases Nat.prime_three.dvd_mul.mp dv with left|right
    · exact (Nat.prime_three.dvd_mul.mp left).resolve_left (fun h => (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow h))
    · exact (no (mem_of_prime_dvd_prod ps Nat.prime_three right)).elim

set_option maxHeartbeats 800000 in
theorem partition_test :
  let outputTest := fun q D V h : ℕ =>
      1<h ∧ h<D ∧ h∣D ∧
        (max D 3 < q → (∃r,r.Prime ∧ r≠2 ∧ r%3≠1 ∧ r∣D/h) ∧ (q%3=2 → 3∣D/h)) ∧
        (2^q≤h ∨ V*h < 6*D*2^Nat.log 2 h)
  ∀ {a q w D V K:ℕ} {R:Finset ℕ} (qp:q.Prime) (qa:a=q*w) (ha:Odd a) (wbig:2≤w) (db:0<D) (Vpos:0<V) (dodd:¬2∣D) (ps:∀p∈R,p.Prime ∧ 3≤p) (n3:3∉R) (budget:∀T⊆R,(∏p∈T,(1+1/(p:ℝ)))≤2) (track:((2^a+1)/3)*V*(∏p∈R,(1+p))=2^K*D*(∏p∈R,p)) (Kval:K=a+1),
    ∃h,outputTest q D V h ∧ (7∉R → h≠5 ∧ (5∉R → h≠3)) := by
  intro outputTest a q w D V K R qp qa ha wbig db Vpos dodd ps n3 budget track Kval
  let oddPart := fun n : ℕ => n/2^(n.factorization 2)
  subst K
  have op := Nat.odd_mul.mp (qa ▸ ha)
  have qbig : 3≤q := by
    have := qp.two_le
    obtain ⟨i,hi⟩:=op.1
    omega
  let X := 2^q
  let L := q*(w-1)
  let H := (2^a+1)/(X+1)
  let G := (2^q+1)/3
  have qpwr : (2:ℕ)^a = 2^L*X := by
    change 2^a=2^L*2^q
    rw [←pow_add]; congr 1
    dsimp [L]; rw [qa,←Nat.mul_succ]; congr 1; omega
  have div : X+1∣2^a+1 := by
    rw [qa,pow_mul]; simpa [X] using op.2.nat_add_dvd_pow_add_pow X 1
  have block : H*(X+1)=2^a+1 := Nat.div_mul_cancel div
  have gthree : G*3=X+1 := Nat.div_mul_cancel (three_seed op.1)
  have tel : G*H=(2^a+1)/3 := by
    apply (Nat.mul_left_inj (by decide : 3≠0)).mp
    rw [Nat.div_mul_cancel (three_seed ha),mul_comm G H,mul_assoc,gthree,block]
  have track' : (G*V)*H*(∏p∈R,(1+p))=2^(a+1)*D*(∏p∈R,p) := by
    rw [show G*V*H=G*H*V by ring,tel,track]
  obtain ⟨A,M,T,s,U,v,eq,first,second⟩:=split ps track'
  have nz := mul_ne_zero_iff.mp (eq ▸ mul_ne_zero (by positivity : (2:ℕ)^(a+1)≠0) db.ne')
  have hpart : oddPart A*oddPart M=D := by
    rw [show oddPart A*oddPart M=oddPart (A*M) from (Nat.ordCompl_mul A M 2).symm,eq]
    exact Nat.ordCompl_pow_mul_of_not_dvd _ Nat.prime_two dodd
  have big1 := prime_layer qp op.1 nz.1 (fun p hp => (ps p (s hp)).1) (fun z => n3 (s z)) first
  have big2 := layer_cost op.1 qbig wbig (fun p hp => ps p (v hp)) nz.2
    (by simpa [qa,pow_mul,X] using block) (budget U v) second
  have h1 := ArithmeticFunction.cardFactors_pos_iff_one_lt.mp big1
  have h2 := ArithmeticFunction.cardFactors_pos_iff_one_lt.mp big2
  change 1<oddPart A at h1
  change 1<oddPart M at h2
  let h := oddPart M
  have hpos : 0<h := by dsimp [h]; omega
  have hd : h∣D := hpart ▸ dvd_mul_left _ _
  have hlt : h<D := by dsimp [h]; nlinarith
  let t := M.factorization 2
  have mt : 2^t*h=M := Nat.ordProj_mul_ordCompl_eq_self M 2
  have hw : H≤M := output_ge (fun p hp => (ps p (v hp)).1) second
  have pureBound (small:h<X) : 2^L*h ≤ M*2^Nat.log 2 h := by
    have floor := dyadic_floor hpos small (mt.symm ▸ hw) (by simpa only [qpwr] using block)
    simpa only [mt] using normalize hpos floor
  have forest (no7:7∉R) : h≠5 ∧ (5∉R → h≠3) := by
    have never (target:h=5 ∨ (h=3 ∧ 5∉R)) : False := by
      have choices : h=5 ∨ (h=3 ∧ 5∉U) := target.imp_right (fun e => ⟨e.1,fun u=>e.2 (v u)⟩)
      have tail := RootTail.tiny_output (fun p hp=>ps p (v hp)) (fun z=>n3 (v z))
        (fun z=>no7 (v z)) choices (mt.symm ▸ second)
      rw [mt] at tail
      have hlt8 : h<8 := by rcases target with f|⟨f,_⟩ <;> omega
      have small : h<X := lt_of_lt_of_le hlt8 (Nat.pow_le_pow_right (by decide : 0<2) qbig)
      have ord := Nat.le_of_mul_le_mul_right ((pureBound small).trans tail) hpos
      have lp : 0<L := Nat.mul_pos qp.pos (by omega)
      have positive : 1<2^L := one_lt_pow₀ (by decide : 1<2) lp.ne'
      have e : H*(X+1)=2^L*X+1 := by simpa only [qpwr] using block
      nlinarith [Nat.mul_le_mul_right (X+1) ord]
    exact ⟨fun e=>never (Or.inl e),fun no5 e=>never (Or.inr ⟨e,no5⟩)⟩
  refine ⟨h,⟨h2,hlt,hd,?_,?_⟩,forest⟩
  · intro limit
    have q3 := (le_max_right D 3).trans_lt limit
    have le := Nat.le_of_dvd db (hpart ▸ dvd_mul_right (oddPart A) (oddPart M))
    have bound := le.trans_lt ((le_max_left D 3).trans_lt limit)
    have part : D/h=oddPart A := by dsimp [h]; rw [←hpart,Nat.mul_div_cancel _ hpos]
    rw [part]
    exact first_restrictions qp op.1 nz.1 q3 bound (fun p hp => (ps p (s hp)).1)
      (fun z => n3 (s z)) first
  by_cases small : h<X
  swap
  · exact Or.inl (Nat.le_of_not_gt small)
  right
  have sc:=pureBound small
  have first_le := output_ge (fun p hp => (ps p (s hp)).1) first
  have Xpos : 0<X := by dsimp [X]; positivity
  have lhs : X*V<3*A := by nlinarith [Nat.mul_le_mul_left 3 first_le,congrArg (·*V) gthree]
  have total : 3*(A*M)=6*D*((2^L)*X) := by rw [eq,pow_succ,qpwr]; ring
  have cross : (X*2^L)*(V*h) < (X*2^L)*(6*D*2^Nat.log 2 h) := by
    calc
      _ ≤ (X*V)*(M*2^Nat.log 2 h) := by
        simpa only [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul_left (X*V) sc
      _ < (3*A)*(M*2^Nat.log 2 h) := Nat.mul_lt_mul_of_pos_right lhs (Nat.mul_pos (Nat.pos_of_ne_zero nz.2) (by positivity))
      _ = _ := by linear_combination (2^Nat.log 2 h)*total
  exact (Nat.mul_lt_mul_left (Nat.mul_pos Xpos (by positivity))).mp cross

theorem free_partition :
  let sigma := fun c : ℕ => ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let den := fun (c : ℕ) (F : Finset ℕ) => c*(∏p∈F,p)
  let num := fun (c : ℕ) (F : Finset ℕ) => 3*sigma c*(∏p∈F,(1+p))
  let residual := fun (c : ℕ) (F : Finset ℕ) => den c F / (den c F).gcd (num c F)
  let extra := fun (c : ℕ) (F : Finset ℕ) => num c F / (den c F).gcd (num c F)
  let outputTest := fun q D V h : ℕ =>
      1<h ∧ h<D ∧ h∣D ∧
        (max D 3 < q → (∃r,r.Prime ∧ r≠2 ∧ r%3≠1 ∧ r∣D/h) ∧ (q%3=2 → 3∣D/h)) ∧
        (2^q≤h ∨ V*h < 6*D*2^Nat.log 2 h)
  ∀ {a c:ℕ} {S F:Finset ℕ} (ha:Odd a) (hc:Odd c) (ps:∀p∈S,p.Prime ∧ 3≤p ∧ ¬p∣2^a*c) (bal:sigma (2^a*c)*(∏p∈S,(1+p))=2*(2^a*c)*(∏p∈S,p)) (sub:F⊆S) (n3:3∉S\F) (q:ℕ) (qp:q.Prime) (qa:q∣a) (neq:¬a.Prime),
    ∃h,outputTest q (residual c F) (extra c F) h ∧ (7∉S\F → h≠5 ∧ (5∉S\F → h≠3)) := by
  intro sigma den num residual extra outputTest a c S F ha hc ps bal sub n3 q qp qa neq
  have neq0 : 2^a*c≠0 := mul_ne_zero (by positivity) hc.pos.ne'
  have bu : 2^a*c ≤ sigma (2^a*c) := by
    calc
      _ = ∏p∈(2^a*c).primeFactors,p^(2^a*c).factorization p := (Nat.prod_factorization_pow_eq_self neq0).symm
      _ ≤ _ := prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => by omega)
  have budget (U:Finset ℕ) (s:U⊆S\F) := RootLegacy.ratio_budget (Nat.pos_of_ne_zero neq0) bu
    (fun p hp => (ps p hp).1) (s.trans sdiff_subset) bal
  have track := balance_after ha hc sub (fun p hp => (ps p hp).1) bal
  have dp : 0<den c F := Nat.mul_pos hc.pos (prod_pos fun p hp => (ps p (sub hp)).1.pos)
  have np : 0<num c F := Nat.mul_pos (Nat.mul_pos (by decide) (prod_pos fun _ _ => by omega))
    (prod_pos fun _ _ => by omega)
  have gp := Nat.gcd_pos_of_pos_left (num c F) dp
  have rv : 0<residual c F := Nat.div_pos (Nat.le_of_dvd dp (Nat.gcd_dvd_left _ _)) gp
  have vp : 0<extra c F := Nat.div_pos (Nat.le_of_dvd np (Nat.gcd_dvd_right _ _)) gp
  have ro : ¬2∣residual c F := by
    intro d
    have e : 2∣den c F := d.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
    rcases Nat.prime_two.dvd_mul.mp e with h|h
    · exact hc.not_two_dvd_nat h
    · have m := mem_of_prime_dvd_prod (fun p hp => (ps p (sub hp)).1) Nat.prime_two h
      have := (ps 2 (sub m)).2.1; omega
  obtain ⟨w,eq⟩:=qa
  have wb : 2≤w := by
    by_contra! small
    interval_cases w
    · simp at eq; exact ha.pos.ne' eq
    · simp at eq; exact neq (eq ▸ qp)
  exact partition_test qp eq ha wb rv vp ro (fun p hp =>
    ⟨(ps p (sdiff_subset hp)).1,(ps p (sdiff_subset hp)).2.1⟩) n3 budget track rfl

/- The fixed repeated-prime core 5² rules out every odd composite exponent
without a search through exponents or an a priori bound on their size. -/
theorem core25 :
  let sigma := fun c : ℕ => ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  ∀ {a:ℕ} {S:Finset ℕ} (ha:Odd a) (a1:a≠1) (ps:∀p∈S,p.Prime ∧ 3≤p ∧ ¬p∣2^a*25) (bal:sigma (2^a*25)*(∏p∈S,(1+p))=2*(2^a*25)*(∏p∈S,p)),
    a.Prime := by
  intro sigma a S ha a1 ps bal
  let forced := fun c b k : ℕ =>
      Nat.rec (motive := fun _ => Finset ℕ) ∅ (fun _ F =>
        F ∪ ((b*sigma c*(∏p∈F,(1+p))).primeFactors.filter (fun r => r≠2 ∧ ¬r∣c))) k
  let den := fun (c : ℕ) (F : Finset ℕ) => c*(∏p∈F,p)
  let num := fun (c : ℕ) (F : Finset ℕ) => 3*sigma c*(∏p∈F,(1+p))
  let residual := fun (c : ℕ) (F : Finset ℕ) => den c F / (den c F).gcd (num c F)
  let extra := fun (c : ℕ) (F : Finset ℕ) => num c F / (den c F).gcd (num c F)
  let outputTest := fun q D V h : ℕ =>
      1<h ∧ h<D ∧ h∣D ∧
        (max D 3 < q → (∃r,r.Prime ∧ r≠2 ∧ r%3≠1 ∧ r∣D/h) ∧ (q%3=2 → 3∣D/h)) ∧
        (2^q≤h ∨ V*h < 6*D*2^Nat.log 2 h)
  by_contra composite
  obtain ⟨q,qp,qa⟩:=Nat.exists_prime_and_dvd a1
  let F := forced 25 3 (1+1)
  have sub : F⊆S := forces (by decide : Odd 25) ha (three_seed ha) (fun p hp => (ps p hp).1) bal 2
  have n3 : 3∉S\F := anywhere_three (fun p hp=>⟨(ps p hp).1,(ps p hp).2.2⟩) 1
  obtain ⟨h,hh,_⟩:=free_partition ha (by decide) ps bal sub n3 q qp qa composite
  change outputTest q (residual 25 (forced 25 3 (1+1))) (extra 25 (forced 25 3 (1+1))) h at hh
  have sd : residual 25 (forced 25 3 (1+1))=25 := by decide +kernel
  have sn : extra 25 (forced 25 3 (1+1))=128 := by decide +kernel
  rw [sd,sn] at hh
  obtain ⟨hl,hu,hd,_,test⟩:=hh
  have he : h=5 := by interval_cases h <;> norm_num at *
  subst h
  have q2 : q≠2 := by rintro rfl; exact ha.not_two_dvd_nat qa
  have q3 : 3≤q := by have := qp.two_le; omega
  have pow := Nat.pow_le_pow_right (by decide : 0<2) q3
  rcases test with h|h
  · norm_num at pow; omega
  · exact (by decide : ¬(128*5 < 6*25*2^Nat.log 2 5)) h

end RootCarry
end


section
open Finset RootClean RootLayers RootCarry
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1_H1_R1_H2_R1

/- The four cases for the membership of 5 and 7 are determined by the
actual set of simple primes. All remaining shifts avoid 3, 5, and 7. -/
theorem enlarged_sub :
  let sigma := fun c : ℕ => ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let forced := fun c b k : ℕ =>
      Nat.rec (motive := fun _ => Finset ℕ) ∅ (fun _ F =>
        F ∪ ((b*sigma c*(∏p∈F,(1+p))).primeFactors.filter (fun r => r≠2 ∧ ¬r∣c))) k
  let enlarged := fun (c k : ℕ) (S : Finset ℕ) => forced c 3 (k+1) ∪ (S∩{5,7})
  ∀ {c a k:ℕ} {S:Finset ℕ} (hc:Odd c) (ha:Odd a) (ps:∀p∈S,p.Prime) (bal:sigma (2^a*c)*(∏p∈S,(1+p))=2*(2^a*c)*(∏p∈S,p)),
    enlarged c k S ⊆ S := by
  intro sigma forced enlarged c a k S hc ha ps bal
  exact union_subset (forces hc ha (three_seed ha) ps bal (k+1)) inter_subset_left

theorem absent :
  let sigma := fun c : ℕ => ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let forced := fun c b k : ℕ =>
      Nat.rec (motive := fun _ => Finset ℕ) ∅ (fun _ F =>
        F ∪ ((b*sigma c*(∏p∈F,(1+p))).primeFactors.filter (fun r => r≠2 ∧ ¬r∣c))) k
  let enlarged := fun (c k : ℕ) (S : Finset ℕ) => forced c 3 (k+1) ∪ (S∩{5,7})
  ∀ {c a k:ℕ} {S:Finset ℕ} (ps:∀p∈S,p.Prime ∧ ¬p∣2^a*c),
    3∉S\enlarged c k S ∧ 5∉S\enlarged c k S ∧ 7∉S\enlarged c k S := by
  intro sigma forced enlarged c a k S ps
  refine ⟨?_,?_,?_⟩
  · intro h
    obtain ⟨a,b⟩:=mem_sdiff.mp h
    apply anywhere_three ps k
    exact mem_sdiff.mpr ⟨a,fun z=>b (mem_union_left _ z)⟩
  · intro h
    obtain ⟨a,b⟩:=mem_sdiff.mp h
    exact b (mem_union_right _ (mem_inter.mpr ⟨a,by simp⟩))
  · intro h
    obtain ⟨a,b⟩:=mem_sdiff.mp h
    exact b (mem_union_right _ (mem_inter.mpr ⟨a,by simp⟩))

/- The residual denominators 9, 15, or 25 have no admissible proper
output factor after the small simple primes have been removed. -/
theorem no_small_residual :
  let sigma := fun c : ℕ => ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let den := fun (c : ℕ) (F : Finset ℕ) => c*(∏p∈F,p)
  let num := fun (c : ℕ) (F : Finset ℕ) => 3*sigma c*(∏p∈F,(1+p))
  let residual := fun (c : ℕ) (F : Finset ℕ) => den c F / (den c F).gcd (num c F)
  ∀ {a c:ℕ} {S F:Finset ℕ} (ha:Odd a) (hc:Odd c) (a1:a≠1) (ps:∀p∈S,p.Prime ∧ 3≤p ∧ ¬p∣2^a*c) (bal:sigma (2^a*c)*(∏p∈S,(1+p))=2*(2^a*c)*(∏p∈S,p)) (sub:F⊆S) (n3:3∉S\F) (n5:5∉S\F) (n7:7∉S\F) (small:residual c F=9 ∨ residual c F=15 ∨ residual c F=25),
    a.Prime := by
  intro sigma den num residual a c S F ha hc a1 ps bal sub n3 n5 n7 small
  by_contra composite
  obtain ⟨q,qp,qa⟩:=Nat.exists_prime_and_dvd a1
  obtain ⟨h,⟨lo,hi,dv,_,_⟩,ex⟩:=free_partition ha hc ps bal sub n3 q qp qa composite
  have h3: h≠3 := (ex n7).2 n5
  have h5: h≠5 := (ex n7).1
  change h<residual c F at hi
  change h∣residual c F at dv
  have cases : (h<9 ∧ h∣9) ∨ (h<15 ∧ h∣15) ∨ (h<25 ∧ h∣25) := by
    rcases small with e|e|e
    · left; exact ⟨e ▸ hi,e ▸ dv⟩
    · right; left; exact ⟨e ▸ hi,e ▸ dv⟩
    · right; right; exact ⟨e ▸ hi,e ▸ dv⟩
  have bound : h<26 := by rcases cases with a|a|a <;> omega
  have tested : ∀j:Fin 26, 1<j.val → j.val≠3 → j.val≠5 →
      ¬((j.val<9 ∧ j.val∣9) ∨ (j.val<15 ∧ j.val∣15) ∨ (j.val<25 ∧ j.val∣25)) := by decide +kernel
  exact tested ⟨h,bound⟩ lo h3 h5 cases

/- For 3³ and 3⁴, whether 5 occurs as a simple prime leaves denominators
15 or 9. For 3²5² the denominator is 15. These three bad cores exclude
every odd composite exponent. -/
theorem cores_27_81_225 :
  let sigma := fun c : ℕ => ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  ∀ {a c:ℕ} {S:Finset ℕ} (cs:c=27 ∨ c=81 ∨ c=225) (ha:Odd a) (a1:a≠1) (ps:∀p∈S,p.Prime ∧ 3≤p ∧ ¬p∣2^a*c) (bal:sigma (2^a*c)*(∏p∈S,(1+p))=2*(2^a*c)*(∏p∈S,p)),
    a.Prime := by
  intro sigma a c S cs ha a1 ps bal
  let forced := fun c b k : ℕ =>
      Nat.rec (motive := fun _ => Finset ℕ) ∅ (fun _ F =>
        F ∪ ((b*sigma c*(∏p∈F,(1+p))).primeFactors.filter (fun r => r≠2 ∧ ¬r∣c))) k
  have hc : Odd c := by rcases cs with rfl|rfl|rfl <;> decide
  let F₀:=forced c 3 2
  let F:=if 5∈S then insert 5 F₀ else F₀
  have base:F₀⊆S := forces hc ha (three_seed ha) (fun p hp=>(ps p hp).1) bal 2
  have inc:F₀⊆F := by dsimp [F]; split <;> simp
  have sub:F⊆S := by dsimp [F]; split_ifs with z; exact insert_subset z base; exact base
  have seven : 7∈F₀ := by rcases cs with rfl|rfl|rfl <;> decide +kernel
  have three : 3∉S\F := fun m => anywhere_three (fun p hp=>⟨(ps p hp).1,(ps p hp).2.2⟩) 1
    (mem_sdiff.mpr ⟨(mem_sdiff.mp m).1,fun z=>(mem_sdiff.mp m).2 (inc z)⟩)
  have five : 5∉S\F := by
    intro mem
    obtain ⟨sm,off⟩:=mem_sdiff.mp mem
    exact off (by simp [F,sm])
  apply no_small_residual ha hc a1 ps bal sub three five (fun m=>(mem_sdiff.mp m).2 (inc seven))
  rcases cs with rfl|rfl|rfl
  · by_cases hit:5∈S
    · right; left; simp only [F,hit,if_true]; decide +kernel
    · left; simp only [F,hit,if_false]; decide +kernel
  · by_cases hit:5∈S
    · right; left; simp only [F,hit,if_true]; decide +kernel
    · left; simp only [F,hit,if_false]; decide +kernel
  · have off:5∉S := fun h => (ps 5 h).2.2 (dvd_mul_of_dvd_right (by decide : 5∣225) _)
    right; left; simp only [F,off,if_false]; decide +kernel

/- Uniformly bound the remaining prime bases one modulo three when the
second layer has an admissible odd output and the complementary layer
still has a bad prime. The two finite sets track fixed shifts and the
small simple primes 5 and 7. -/
def H1 : Prop :=
  ∀ (c m:ℕ) (F₀ F:Finset ℕ), Odd c → (∀t∈c.primeFactors,2≤c.factorization t) →
  (∃t∈c.primeFactors,t%3≠1) → ∃L:ℕ, ∀ (a:ℕ) (S:Finset ℕ),
  let b:=2^a*c
  let u:=∏t∈b.primeFactors,(1+t^b.factorization t)
  let M:Finset ℕ→ℕ:=fun T=>c*(∏p∈T,p)
  let N:Finset ℕ→ℕ:=fun T=>3*(∏p∈c.primeFactors,(1+p^c.factorization p))*(∏p∈T,(1+p))
  let D₀:=M F₀/(M F₀).gcd (N F₀)
  let D:=M F/(M F).gcd (N F)
  let V:=N F/(M F).gcd (N F)
  let W:=fun B n:ℕ=>(n.primeFactorsList.filter (fun p=>decide (p=3 ∨ (B<p ∧ p%3=2)))).length
  5≤a → 4≤S.card → S⊆Icc 3 u → (∀t∈S,t.Prime ∧ ¬t∣b) →
  u*(∏t∈S,(1+t))=2*b*(∏t∈S,t) → Odd a → a.primeFactors.card=m → ¬a.Prime →
  c∉({9,25,27,81,225,1225}:Finset ℕ) → F=F₀∪(S∩{5,7}) → F⊆S →
  (∃i,N F₀/(M F₀).gcd (N F₀)=2^i) → (∃t∈D₀.primeFactors,t≠2 ∧ t%3≠1) →
  a.primeFactorsList.length≤D₀.primeFactorsList.length →
  (∀B:ℕ,2^m-2^(a.primeFactors.filter (·≤B)).card ≤ (D₀.primeFactorsList.filter
    (fun z=>decide (z≠2 ∧ (z%3≠1 ∨ (B<z ∧ z%8=3))))).length) →
  (∀B:ℕ,2≤B → W B a + ((S\F₀).filter (fun z=>z≤B ∧ z%3=2)).card ≤ W B D₀) →
  ∀p r:ℕ,p∈S → r∈S → p*r∣2^a+1 → 1<orderOf (-2:ZMod p) →
  orderOf (-2:ZMod p)<orderOf (-2:ZMod r) →
  ∀q∈(orderOf (-2:ZMod p)).primeFactors, max D 3<q → q%3=1 →
  (∃h,1<h ∧ h<D ∧ h∣D ∧ h≠3 ∧ h≠5 ∧ V*h<6*D*2^Nat.log 2 h ∧ ∃t,t.Prime ∧ t≠2 ∧ t%3≠1 ∧ t∣D/h) → q≤L

/- Uniformly bound the remaining prime bases two modulo three. Their
complementary layer must actually carry a factor of three. -/
def H2 : Prop :=
  ∀ (c m:ℕ) (F₀ F:Finset ℕ), Odd c → (∀t∈c.primeFactors,2≤c.factorization t) →
  (∃t∈c.primeFactors,t%3≠1) → ∃L:ℕ, ∀ (a:ℕ) (S:Finset ℕ),
  let b:=2^a*c
  let u:=∏t∈b.primeFactors,(1+t^b.factorization t)
  let M:Finset ℕ→ℕ:=fun T=>c*(∏p∈T,p)
  let N:Finset ℕ→ℕ:=fun T=>3*(∏p∈c.primeFactors,(1+p^c.factorization p))*(∏p∈T,(1+p))
  let D₀:=M F₀/(M F₀).gcd (N F₀)
  let D:=M F/(M F).gcd (N F)
  let V:=N F/(M F).gcd (N F)
  let W:=fun B n:ℕ=>(n.primeFactorsList.filter (fun p=>decide (p=3 ∨ (B<p ∧ p%3=2)))).length
  5≤a → 4≤S.card → S⊆Icc 3 u → (∀t∈S,t.Prime ∧ ¬t∣b) →
  u*(∏t∈S,(1+t))=2*b*(∏t∈S,t) → Odd a → a.primeFactors.card=m → ¬a.Prime →
  c∉({9,25,27,81,225,1225}:Finset ℕ) → F=F₀∪(S∩{5,7}) → F⊆S →
  (∃i,N F₀/(M F₀).gcd (N F₀)=2^i) → (∃t∈D₀.primeFactors,t≠2 ∧ t%3≠1) →
  a.primeFactorsList.length≤D₀.primeFactorsList.length →
  (∀B:ℕ,2^m-2^(a.primeFactors.filter (·≤B)).card ≤ (D₀.primeFactorsList.filter
    (fun z=>decide (z≠2 ∧ (z%3≠1 ∨ (B<z ∧ z%8=3))))).length) →
  (∀B:ℕ,2≤B → W B a + ((S\F₀).filter (fun z=>z≤B ∧ z%3=2)).card ≤ W B D₀) →
  ∀p r:ℕ,p∈S → r∈S → p*r∣2^a+1 → 1<orderOf (-2:ZMod p) →
  orderOf (-2:ZMod p)<orderOf (-2:ZMod r) →
  ∀q∈(orderOf (-2:ZMod p)).primeFactors, max D 3<q → q%3=2 →
  (∃h,1<h ∧ h<D ∧ h∣D ∧ h≠3 ∧ h≠5 ∧ V*h<6*D*2^Nat.log 2 h ∧ 3∣D/h) → q≤L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1_H1_R1.H2 := by
  let sigma := fun c : ℕ => ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  let forced := fun c b k : ℕ =>
      Nat.rec (motive := fun _ => Finset ℕ) ∅ (fun _ F =>
        F ∪ ((b*sigma c*(∏p∈F,(1+p))).primeFactors.filter (fun r => r≠2 ∧ ¬r∣c))) k
  let den := fun (c : ℕ) (F : Finset ℕ) => c*(∏p∈F,p)
  let num := fun (c : ℕ) (F : Finset ℕ) => 3*sigma c*(∏p∈F,(1+p))
  let residual := fun (c : ℕ) (F : Finset ℕ) => den c F / (den c F).gcd (num c F)
  let cleanCore := fun c b k : ℕ =>
      let F := forced c b k
      let M := den c F
      let N := b*sigma c*(∏p∈F,(1+p))
      ∀ r∈(M/M.gcd N).primeFactors, r=2 ∨ r%3=1
  let oddPart := fun n : ℕ => n/2^(n.factorization 2)
  let cost := fun n : ℕ => ArithmeticFunction.cardFactors (oddPart n)
  let enlarged := fun (c k : ℕ) (S : Finset ℕ) => forced c 3 (k+1) ∪ (S∩{5,7})
  classical
  intro h₁ h₂ c hc powc bad m
  obtain ⟨k,_,stable⟩:=RootStable.stationary c
  let F₀ := forced c 3 (k+1)
  let cap := max 3 (den c (F₀∪{5,7}))
  choose L₁ bd₁ using (fun F:Finset ℕ=>h₁ c m F₀ F hc powc bad)
  choose L₂ bd₂ using (fun F:Finset ℕ=>h₂ c m F₀ F hc powc bad)
  let choices:=({5,7}:Finset ℕ).powerset
  let lim:=∑U∈choices,max (L₁ (F₀∪U)) (L₂ (F₀∪U))
  refine ⟨max cap lim,?_⟩
  intro a S b u a5 sc domain ps bal parity am composite p r pm rm source d gt lt q qm
  by_cases small : q≤cap
  · exact small.trans (le_max_left _ _)
  have beyond := Nat.lt_of_not_ge small
  have ha := Nat.odd_iff.mpr parity
  have pp (t:ℕ) (ht:t∈S) : t.Prime ∧ 3≤t ∧ ¬t∣2^a*c :=
    ⟨(ps t ht).1,(mem_Icc.mp (domain ht)).1,(ps t ht).2⟩
  have idx := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1.odd_index
    ha (pp p pm).1 (by have := (pp p pm).2.1; omega) ((dvd_mul_right p r).trans source)
  obtain ⟨qp,qd,_⟩:=Nat.mem_primeFactors.mp qm
  have qa : q∣a := qd.trans idx.1
  let F:=enlarged c k S
  let D:=residual c F
  have sub : F⊆S := enlarged_sub hc ha (fun t ht => (ps t ht).1) bal
  obtain ⟨no3,no5,no7⟩:=absent (k:=k) ps
  obtain ⟨h,test,tail⟩:=free_partition ha hc pp bal sub no3 q qp qa composite
  obtain ⟨h3u,h5u⟩ := tail no7
  obtain ⟨h1,hD,hd,slots,ratio⟩:=test
  have fn : F⊆F₀∪{5,7} := union_subset_union (subset_refl _) inter_subset_right
  have bigPos : 0<den c (F₀∪{5,7}) := Nat.mul_pos hc.pos (prod_pos fun t ht => by
    rcases mem_union.mp ht with x|x
    · exact (RootStable.bounded c (k+1) t x).1.pos
    · simp at x; omega)
  have exc : c∉({9,25,27,81,225,1225}:Finset ℕ) := by
    intro hit
    simp only [mem_insert,mem_singleton] at hit
    rcases hit with n|n|n|n|n|n
    · have e:=core_nine_or_1225 (Or.inl n) ha ps bal
      omega
    · subst c
      exact composite (core25 ha (by omega) pp bal)
    · exact composite (cores_27_81_225 (Or.inl n) ha (by omega) pp bal)
    · exact composite (cores_27_81_225 (Or.inr (Or.inl n)) ha (by omega) pp bal)
    · exact composite (cores_27_81_225 (Or.inr (Or.inr n)) ha (by omega) pp bal)
    · have e:=core_nine_or_1225 (Or.inr n) ha ps bal
      omega
  have dirty : ¬cleanCore c 3 (k+1) := by
    intro clean
    obtain ⟨z,zm,_,_,lt,_⟩:=clean_core_indices ha hc ps bal k clean q qp qa
    have zd:z∣den c (F₀∪{5,7}) := by
      rcases mem_union.mp zm with x|x
      · exact dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors x) _
      · exact dvd_mul_of_dvd_right (dvd_prod_of_mem id (mem_union_left {5,7} x)) _
    have zle:= Nat.le_of_dvd bigPos zd
    exact (lt.trans_le (zle.trans (le_max_right _ _))).not_ge beyond.le
  have dy := RootStable.fixed_num ha hc ps bal k stable
  have bad₀ : ∃t∈(residual c F₀).primeFactors,t≠2 ∧ t%3≠1 := by
    by_contra! good
    apply dirty
    intro r hr
    by_cases e:r=2
    · exact Or.inl e
    · exact Or.inr (good r hr e)
  have co := forced_cost ha hc pp bal k
  have count := RootCount.forced_threshold ha hc pp bal k
  rw [am] at count
  have tri:=RootThree.forced_three ha hc pp bal k
  have fs : F=F₀∪(S∩{5,7}) := rfl
  have mc : S∩{5,7}∈choices := mem_powerset.mpr inter_subset_right
  have top : max (L₁ F) (L₂ F) ≤ lim := single_le_sum
    (f:=fun U:Finset ℕ=>max (L₁ (F₀∪U)) (L₂ (F₀∪U))) (fun _ _ => Nat.zero_le _) mc
  have dv : den c F∣den c (F₀∪{5,7}) := Nat.mul_dvd_mul (dvd_refl c) (prod_dvd_prod_of_subset F _ id fn)
  have capD : D≤den c (F₀∪{5,7}) := (Nat.div_le_self _ _).trans (Nat.le_of_dvd bigPos dv)
  have qD : max D 3<q := max_lt (capD.trans_lt ((le_max_right _ _).trans_lt beyond))
    ((le_max_left _ _).trans_lt beyond)
  have H := slots qD
  change h<D at hD
  have hq : q<2^q := Nat.lt_two_pow_self
  have cost := ratio.resolve_left (hD.trans (((le_max_left D 3).trans_lt qD).trans hq)).not_ge
  have q3 := (le_max_right D 3).trans_lt qD
  have nonzero : q%3≠0 := by
    intro e
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp (Nat.dvd_of_mod_eq_zero e)
    omega
  by_cases mod:q%3=1
  · have H' := bd₁ F a S a5 sc domain ps bal ha am composite exc fs sub dy bad₀ co count tri
      p r pm rm source gt lt q qm qD mod ⟨h,h1,hD,hd,h5u no5,h3u,cost,H.1⟩
    exact H'.trans ((le_max_left _ _).trans (top.trans (le_max_right _ _)))
  · have qr : q%3=2 := by omega
    have H' := bd₂ F a S a5 sc domain ps bal ha am composite exc fs sub dy bad₀ co count tri
      p r pm rm source gt lt q qm qD qr ⟨h,h1,hD,hd,h5u no5,h3u,cost,H.2 qr⟩
    exact H'.trans ((le_max_right _ _).trans (top.trans (le_max_right _ _)))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H2_R1_H1_R1_H2_R1
end
