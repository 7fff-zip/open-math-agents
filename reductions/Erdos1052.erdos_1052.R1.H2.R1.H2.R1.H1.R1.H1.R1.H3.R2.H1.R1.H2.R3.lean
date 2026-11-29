import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1
/-!
A finite order sieve for the case v₂(n) = 64 modulo 128.
Each table entry records (r, ordᵣ(2)/128). The second entry divides
v₂(n)/64. When r = 2 modulo 3 the residual cofactor supplies another
repeated odd prime. The product bounds rule out every kernel of size at most three. The entry
(3329,13) also rules out all multiples of 13 in the odd part of the exponent.
The remaining tables contain 26 primes congruent to 2 modulo 3 and eight
congruent to 1. A row (r,k,v) includes the divisibility 2^v ∣ νᵣ(n).
For instance, the multiplicities of 110849 and 143873 are divisible by 64.
-/
-- Credit: @Pixelstorm44
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R3

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1.Erdos1052H3R2H1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (setup7)

/- The order divides both r−1 and 2a. Testing its odd part k and the quotient
(r−1)/(128k) uses only pairs with product at most 1953. Four nonminimal
half-periods pass the first test and are excluded by shorter periods. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem of_order {a r : ℕ} (pr : r.Prime) (lo : 1899 ≤ r) (hi : r < 250100)
    (h128 : 128 ∣ orderOf (2 : ZMod r)) (h256 : ¬ 256 ∣ orderOf (2 : ZMod r))
    (h3 : ¬ 3 ∣ orderOf (2 : ZMod r)) (seed : r ∣ 2^a+1) :
    ∃ k, ((r,k) ∈ ([
        (3329,13), (7937,31), (11777,23), (14081,55), (23297,91),
        (40193,157), (46337,181), (57089,223), (60161,235), (75521,59),
        (84737,331), (98561,77), (107777,421), (110849,433), (113921,445),
        (119297,233), (129281,505), (130817,511), (138497,541), (143873,281),
        (169217,661), (176129,43), (184577,103), (193793,757), (222977,871),
        (224513,877), (232961,455), (239873,937), (240641,235), (244481,191)] : List (ℕ × ℕ)) ∨ (r,k) ∈ ([
        (91393,119), (100609,131), (112129,73), (128257,167), (134401,175),
        (158209,103), (168193,73), (174337,227)] : List (ℕ × ℕ))) ∧
      orderOf (2 : ZMod r) = 128*k ∧ k ∣ a/64 := by
  let tbl := ([
      (3329,13), (7937,31), (11777,23), (14081,55), (23297,91),
      (40193,157), (46337,181), (57089,223), (60161,235), (75521,59),
      (84737,331), (98561,77), (107777,421), (110849,433), (113921,445),
      (119297,233), (129281,505), (130817,511), (138497,541), (143873,281),
      (169217,661), (176129,43), (184577,103), (193793,757), (222977,871),
      (224513,877), (232961,455), (239873,937), (240641,235), (244481,191)] : List (ℕ × ℕ)) ++ ([
      (91393,119), (100609,131), (112129,73), (128257,167), (134401,175),
      (158209,103), (168193,73), (174337,227)] : List (ℕ × ℕ)) ++ ([(75521,295), (98561,385), (184577,721), (244481,955)] : List (ℕ × ℕ))
  let covered (k t : ℕ) : Bool :=
    let r := 128*k*t+1
    t == 0 || k % 2 != 1 || k % 3 == 0 || (2^(64*k)+1) % r != 0 ||
      tbl.contains (r,k)
  let line (k : ℕ) := (List.range (1953/k+1)).all (covered k)
  have sweep : (List.range 1954).all line = true := by decide
  let : Fact r.Prime := ⟨pr⟩
  obtain ⟨k, ok⟩ := h128
  have n0 : (2 : ZMod r) ≠ 0 := by
    intro e
    have dv := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using e)
    have := Nat.le_of_dvd (by decide : 0 < 2) dv
    omega
  have ft := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one n0)
  rw [ok] at ft
  obtain ⟨t, ht⟩ := ft
  have tpos : 0 < t := by
    by_contra! h
    have hz : t = 0 := by omega
    rw [hz] at ht
    simp only [Nat.mul_zero] at ht
    omega
  have kpos : 0 < k := by
    by_contra! h
    have hz : k = 0 := by omega
    rw [hz] at ht
    simp only [Nat.mul_zero, Nat.zero_mul] at ht
    omega
  have rk : r = 128*k*t+1 := by omega
  have kt : k*t ≤ 1953 := by rw [Nat.mul_assoc] at rk; omega
  have klt : k < 1954 := by have := Nat.le_mul_of_pos_right k tpos; omega
  have tlt : t < 1953/k+1 := by
    have := (Nat.le_div_iff_mul_le kpos).mpr (by simpa [Nat.mul_comm] using kt)
    omega
  have ko : k % 2 = 1 := by rw [ok] at h256; omega
  have k3 : k % 3 ≠ 0 := by rw [ok] at h3; omega
  have small : (2 : ZMod r)^(64*k) = -1 := by
    have sq : ((2 : ZMod r)^(64*k))^2 = 1 := by
      rw [← pow_mul, show 64*k*2 = 128*k by omega, ← ok, pow_orderOf_eq_one]
    rcases sq_eq_one_iff.mp sq with h | h
    · have dv := orderOf_dvd_of_pow_eq_one h
      rw [ok] at dv
      have := Nat.le_of_dvd (by omega : 0 < 64*k) dv
      omega
    · exact h
  have sd : r ∣ 2^(64*k)+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [small]; simp
  have row := List.all_eq_true.mp sweep k (List.mem_range.mpr klt)
  have cell := List.all_eq_true.mp row t (List.mem_range.mpr tlt)
  have mem : (r,k) ∈ ([
      (3329,13), (7937,31), (11777,23), (14081,55), (23297,91),
      (40193,157), (46337,181), (57089,223), (60161,235), (75521,59),
      (84737,331), (98561,77), (107777,421), (110849,433), (113921,445),
      (119297,233), (129281,505), (130817,511), (138497,541), (143873,281),
      (169217,661), (176129,43), (184577,103), (193793,757), (222977,871),
      (224513,877), (232961,455), (239873,937), (240641,235), (244481,191)] : List (ℕ × ℕ)) ++ ([
      (91393,119), (100609,131), (112129,73), (128257,167), (134401,175),
      (158209,103), (168193,73), (174337,227)] : List (ℕ × ℕ)) ++ ([(75521,295), (98561,385), (184577,721), (244481,955)] : List (ℕ × ℕ)) := by
    change (r,k) ∈ tbl
    simpa [covered, ← rk, tpos.ne', ko, k3, Nat.mod_eq_zero_of_dvd sd] using cell
  have clean : (r,k) ∉ ([(75521,295), (98561,385), (184577,721), (244481,955)] : List (ℕ × ℕ)) := by
    intro e
    simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at e
    rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have h := orderOf_dvd_of_pow_eq_one (zmod_pow_one_bits (p := 75521) (a := 2) (e := 7552) [true, true, true, false, true, true, false, false, false, false, false, false, false] (by decide) (by decide))
      simp only [Nat.cast_ofNat] at h
      rw [ok] at h
      exact (by decide : ¬ _ ∣ 7552) h
    · have h := orderOf_dvd_of_pow_eq_one (zmod_pow_one_bits (p := 98561) (a := 2) (e := 9856) [true, false, false, true, true, false, true, false, false, false, false, false, false, false] (by decide) (by decide))
      simp only [Nat.cast_ofNat] at h
      rw [ok] at h
      exact (by decide : ¬ _ ∣ 9856) h
    · have h := orderOf_dvd_of_pow_eq_one (zmod_pow_one_bits (p := 184577) (a := 2) (e := 13184) [true, true, false, false, true, true, true, false, false, false, false, false, false, false] (by decide) (by decide))
      simp only [Nat.cast_ofNat] at h
      rw [ok] at h
      exact (by decide : ¬ _ ∣ 13184) h
    · have h := orderOf_dvd_of_pow_eq_one (zmod_pow_one_bits (p := 244481) (a := 2) (e := 24448) [true, false, true, true, true, true, true, true, false, false, false, false, false, false, false] (by decide) (by decide))
      simp only [Nat.cast_ofNat] at h
      rw [ok] at h
      exact (by decide : ¬ _ ∣ 24448) h
  have z := (ZMod.natCast_eq_zero_iff _ r).mpr seed
  push_cast at z
  have neg : (2 : ZMod r)^a = -1 := eq_neg_of_add_eq_zero_left z
  have big : (2 : ZMod r)^(a*2) = 1 := by rw [pow_mul, neg]; norm_num
  obtain ⟨u, hu⟩ := ok ▸ orderOf_dvd_of_pow_eq_one big
  rw [Nat.mul_assoc] at hu
  refine ⟨k, List.mem_append.mp ((List.mem_append.mp mem).resolve_right clean), ok, u, ?_⟩
  omega

private theorem repeated {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (hz : ∀ p ∈ S, 128 ≤ p)
    (h2 : 2 ∣ n) (h5 : 5 ∣ n) (pr : q.Prime) (q2 : q ≠ 2) (q5 : q ≠ 5)
    (qd : q ∣ 2 ^ padicValNat 2 n + 1) (qm : q % 3 = 2) : q ∈ S := by
  obtain ⟨K,K',P,hP,hK,_,_,eqn,mem⟩ := setup7 hn hs h2
  obtain ⟨_,seed,uniqueParent,_⟩ := facts hP hK eqn
  have small {p : ℕ} (h : p < 128) : p ∉ S := fun z ↦ (not_le.mpr h) (hz p z)
  have five := (mem 5).mpr ⟨by decide, by decide, h5, small (by decide)⟩
  by_contra out
  exact q5 (uniqueParent 3 (by decide) (by decide) (small (by decide))
    q (seed q pr q2 out qd) 5 five (by omega) (by decide))

/- Removing the factors 2^64+1 and r leaves a cofactor congruent to 2 modulo 3.
Its certified exclusions make the resulting repeated prime distinct from r and Q. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem companions {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (hz : ∀ p ∈ S, 128 ≤ p)
    (h5 : 5 ∣ n) (ha : padicValNat 2 n % 128 = 64) : ∀ r k : ℕ, (r,k) ∈ ([
        (3329,13), (7937,31), (11777,23), (14081,55), (23297,91),
        (40193,157), (46337,181), (57089,223), (60161,235), (75521,59),
        (84737,331), (98561,77), (107777,421), (110849,433), (113921,445),
        (119297,233), (129281,505), (130817,511), (138497,541), (143873,281),
        (169217,661), (176129,43), (184577,103), (193793,757), (222977,871),
        (224513,877), (232961,455), (239873,937), (240641,235), (244481,191)] : List (ℕ × ℕ)) → r.Prime → k ∣ padicValNat 2 n / 64 →
    r ∈ S ∧ ∃ q ∈ S, q % 3 = 2 ∧ q ≠ r ∧ q ≠ 67280421310721 ∧ q ∣ ((2^(64*k)+1)/(2^64+1)/r) := by
  let certified (x : ℕ × ℕ) : Bool :=
    let r := x.1
    let k := x.2
    let c := ((2^(64*k)+1)/(2^64+1)/r)
    let f := 2^(64*k)+1
    decide (r % 3 = 2 ∧ r ≠ 2 ∧ r ≠ 5 ∧ r ≠ 67280421310721 ∧ k % 2 = 1 ∧
      r ∣ f ∧ c ∣ f ∧ c % 3 = 2 ∧ ¬ r ∣ c ∧ ¬ 67280421310721 ∣ c ∧ ¬ 2 ∣ c ∧ ¬ 5 ∣ c)
  have certificates : ([
      (3329,13), (7937,31), (11777,23), (14081,55), (23297,91),
      (40193,157), (46337,181), (57089,223), (60161,235), (75521,59),
      (84737,331), (98561,77), (107777,421), (110849,433), (113921,445),
      (119297,233), (129281,505), (130817,511), (138497,541), (143873,281),
      (169217,661), (176129,43), (184577,103), (193793,757), (222977,871),
      (224513,877), (232961,455), (239873,937), (240641,235), (244481,191)] : List (ℕ × ℕ)).all certified = true := by decide +kernel
  intro r k member rp divides
  let a := padicValNat 2 n
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  have data := of_decide_eq_true (List.all_eq_true.mp certificates (r,k) member)
  obtain ⟨rm,r2,r5,_,ko,rd,cd,cm,cr,cQ,c2,c5⟩ := data
  obtain ⟨v,hv⟩ := divides
  change a/64 = k*v at hv
  have odd : Odd v := by
    have m : (k*v)%2 = 1 := by dsimp [a] at hv; omega
    rw [Nat.mul_mod,ko] at m
    exact Nat.odd_iff.mpr (by simpa using m)
  have ea : a = 64*k*v := by rw [Nat.mul_assoc, ← hv]; dsimp [a]; omega
  have lift : 2^(64*k)+1 ∣ 2^a+1 := by
    rw [ea, pow_mul 2 (64*k) v]
    simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (2^(64*k)) 1
  obtain ⟨q,qp,qd,qm⟩ := exists_prime_mod3 _ cm
  refine ⟨repeated hn hs hz h2 h5 rp r2 r5 (rd.trans lift) rm, q, ?_, qm, ?_, ?_, qd⟩
  · exact repeated hn hs hz h2 h5 qp (fun e ↦ c2 (e ▸ qd)) (fun e ↦ c5 (e ▸ qd))
      ((qd.trans cd).trans lift) qm
  · exact fun e ↦ cr (e ▸ qd)
  · exact fun e ↦ cQ (e ▸ qd)

private theorem four_of_pair {S : Finset ℕ} {r q : ℕ}
    (hr : r ∈ S) (hq : q ∈ S) (big : 67280421310721 ∈ S) (b : 274177 ∈ S ∨ 137089 ∈ S)
    (rm : r % 3 = 2) (qm : q % 3 = 2) (rq : r ≠ q) (rQ : r ≠ 67280421310721)
    (qQ : q ≠ 67280421310721) : 4 ≤ S.card := by
  obtain ⟨z,hz,fixed⟩ : ∃ z ∈ S, z = 274177 ∨ z = 137089 := by
    rcases b with h | h
    · exact ⟨_,h,Or.inl rfl⟩
    · exact ⟨_,h,Or.inr rfl⟩
  have rz : r ≠ z := by rcases fixed with rfl | rfl <;> omega
  have qz : q ≠ z := by rcases fixed with rfl | rfl <;> omega
  have zQ : z ≠ 67280421310721 := by omega
  have sub : ({r,q,z,67280421310721} : Finset ℕ) ⊆ S := by
    simp [Finset.insert_subset_iff, hr, hq, hz, big]
  simpa [rq,rz,rQ,qz,qQ,zQ] using Finset.card_le_card sub

-- The pointwise product estimate follows the sibling thick-kernel reduction.
lemma kernel_pointwise_budget {S : Finset ℕ} {p : ℕ} (hp : p ∈ S)
    (hz : ∀ z ∈ S, S.card + 3 ≤ z)
    (hupper : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    2101 * S.card + 6299 ≤ 4 * p := by
  let f (w : ℕ) : ℚ := ((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))
  have hden (w : ℕ) (hw : w ∈ S) : 0 < (w : ℚ) - 2 - S.card := by
    have ha : (S.card : ℚ) + 3 ≤ w := by exact_mod_cast hz w hw
    linarith
  have hOne (w : ℕ) (hw : w ∈ S) : 1 ≤ f w := by
    apply (le_div_iff₀ (hden w hw)).2
    have : (0 : ℚ) ≤ S.card := by positivity
    linarith
  have hsub : {p} ⊆ S := Finset.singleton_subset_iff.mpr hp
  have hle : f p ≤ ∏ w ∈ S, f w := by
    simpa using Finset.prod_le_prod_of_subset_of_one_le (f := f) hsub
      (fun w hw ↦ (by norm_num : (0 : ℚ) ≤ 1).trans (hOne w (hsub hw)))
      (fun w hw _ ↦ hOne w hw)
  have h := hle.trans hupper
  change ((p : ℚ) + 1) / ((p : ℚ) - 2 - S.card) ≤ 2101 / 2097 at h
  exact_mod_cast (show 2101 * (S.card : ℚ) + 6299 ≤ 4 * p by
    linarith only [(div_le_iff₀ (hden p hp)).mp h])


private theorem no_thirteen {a : ℕ} {S : Finset ℕ} (pair : 13 ∣ a/64 →
    3329 ∈ S ∧ ∃ q ∈ S, q % 3 = 2 ∧ q ≠ 3329 ∧ q ≠ 67280421310721 ∧ q ∣ ((2^(64*13)+1)/(2^64+1)/3329 : ℕ))
    (big : 67280421310721 ∈ S) (b : 274177 ∈ S ∨ 137089 ∈ S)
    (hz : ∀ z ∈ S, S.card + 3 ≤ z)
    (upper : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101 / 2097) :
    ¬ 13 ∣ a/64 := by
  intro hd
  obtain ⟨rS,q,qS,qm,qr,qQ,_⟩ := pair hd
  have four := four_of_pair rS qS big b (by decide) qm qr.symm (by decide) qQ
  have point := kernel_pointwise_budget rS hz upper
  omega

/-- All eight witnesses in this residue class are too large to meet the lower
product bound with just the two fixed Fermat-related primes. -/
private theorem four_large {r k : ℕ} {S : Finset ℕ} (member : (r,k) ∈ ([
    (91393,119), (100609,131), (112129,73), (128257,167), (134401,175),
    (158209,103), (168193,73), (174337,227)] : List (ℕ × ℕ)))
    (rS : r ∈ S) (big : 67280421310721 ∈ S) (b : 274177 ∈ S ∨ 137089 ∈ S)
    (thick : 2501/2500 < ∏ z ∈ S, (1+5/(z : ℚ))) : 4 ≤ S.card := by
  have limits : ([
      (91393,119), (100609,131), (112129,73), (128257,167), (134401,175),
      (158209,103), (168193,73), (174337,227)] : List (ℕ × ℕ)).all (fun x ↦ decide (90000 ≤ x.1 ∧ x.1 ≠ 137089 ∧ x.1 < 250100)) = true := by decide
  obtain ⟨lo,ne,hi⟩ := of_decide_eq_true (List.all_eq_true.mp limits (r,k) member)
  obtain ⟨z,zS,fixed⟩ : ∃ z ∈ S, z = 137089 ∨ z = 274177 := by
    rcases b with h | h
    · exact ⟨_,h,Or.inr rfl⟩
    · exact ⟨_,h,Or.inl rfl⟩
  have rz : r ≠ z := by change 90000 ≤ r at lo; change r ≠ 137089 at ne; change r < 250100 at hi; omega
  have rQ : r ≠ 67280421310721 := by change r < 250100 at hi; omega
  have zQ : z ≠ 67280421310721 := by omega
  have sub : ({r,z,67280421310721} : Finset ℕ) ⊆ S := by simp [Finset.insert_subset_iff,rS,zS,big]
  by_contra! small
  have eqs := Finset.eq_of_subset_of_card_le sub (by simp [rz,rQ,zQ]; omega)
  rw [← eqs, Finset.prod_insert (by simp [rz,rQ]), Finset.prod_pair zQ] at thick
  have rlo : (90000 : ℚ) ≤ r := by exact_mod_cast lo
  have cap : 5/(r : ℚ) ≤ 5/90000 := by gcongr
  rcases fixed with rfl | rfl <;> norm_num at thick <;> linarith only [cap,thick]

/-- The third entry gives a certified lower bound on v₂ of the multiplicity of r. -/
private theorem powers {n r k : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (hz : ∀ p ∈ S, 128 ≤ p)
    (rS : r ∈ S) (h19 : 19 ∣ n) (parity : r % 3 = 2 → Even (n.factorization r))
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (members : (r,k) ∈ ([
        (3329,13), (7937,31), (11777,23), (14081,55), (23297,91),
        (40193,157), (46337,181), (57089,223), (60161,235), (75521,59),
        (84737,331), (98561,77), (107777,421), (110849,433), (113921,445),
        (119297,233), (129281,505), (130817,511), (138497,541), (143873,281),
        (169217,661), (176129,43), (184577,103), (193793,757), (222977,871),
        (224513,877), (232961,455), (239873,937), (240641,235), (244481,191)] : List (ℕ × ℕ)) ∨ (r,k) ∈ ([
        (91393,119), (100609,131), (112129,73), (128257,167), (134401,175),
        (158209,103), (168193,73), (174337,227)] : List (ℕ × ℕ))) (h13 : ¬13 ∣ k) :
    ∃ v : ℕ, ((r,k,v) ∈ ([
        (7937,31,3), (11777,23,3), (14081,55,1), (40193,157,2), (46337,181,2),
        (57089,223,2), (60161,235,1), (75521,59,5), (84737,331,3), (98561,77,4),
        (107777,421,2), (110849,433,6), (113921,445,2), (119297,233,3), (129281,505,2),
        (130817,511,3), (138497,541,3), (143873,281,6), (169217,661,3), (176129,43,3),
        (184577,103,5), (193793,757,5), (224513,877,5), (239873,937,2), (240641,235,1),
        (244481,191,2)] : List (ℕ × ℕ × ℕ)) ∨ (r,k,v) ∈ ([
        (91393,119,0), (100609,131,5), (112129,73,2), (128257,167,3), (134401,175,1),
        (158209,103,1), (168193,73,2), (174337,227,3)] : List (ℕ × ℕ × ℕ))) ∧ 2^v ∣ n.factorization r := by
  let old := ([
      (3329,13), (7937,31), (11777,23), (14081,55), (23297,91),
      (40193,157), (46337,181), (57089,223), (60161,235), (75521,59),
      (84737,331), (98561,77), (107777,421), (110849,433), (113921,445),
      (119297,233), (129281,505), (130817,511), (138497,541), (143873,281),
      (169217,661), (176129,43), (184577,103), (193793,757), (222977,871),
      (224513,877), (232961,455), (239873,937), (240641,235), (244481,191)] : List (ℕ × ℕ)) ++ ([
      (91393,119), (100609,131), (112129,73), (128257,167), (134401,175),
      (158209,103), (168193,73), (174337,227)] : List (ℕ × ℕ))
  let tab := ([
      (7937,31,3), (11777,23,3), (14081,55,1), (40193,157,2), (46337,181,2),
      (57089,223,2), (60161,235,1), (75521,59,5), (84737,331,3), (98561,77,4),
      (107777,421,2), (110849,433,6), (113921,445,2), (119297,233,3), (129281,505,2),
      (130817,511,3), (138497,541,3), (143873,281,6), (169217,661,3), (176129,43,3),
      (184577,103,5), (193793,757,5), (224513,877,5), (239873,937,2), (240641,235,1),
      (244481,191,2)] : List (ℕ × ℕ × ℕ)) ++ ([
      (91393,119,0), (100609,131,5), (112129,73,2), (128257,167,3), (134401,175,1),
      (158209,103,1), (168193,73,2), (174337,227,3)] : List (ℕ × ℕ × ℕ))
  let qs : List ℕ := [5, 13, 17, 29, 37, 41, 61, 97, 113, 173, 193, 257, 521, 577, 593, 673, 769, 1193, 1409]
  have index : old.all (fun x ↦ decide (13 ∣ x.2) || tab.any (fun y ↦ (y.1,y.2.1) == x)) = true := by decide +kernel
  have tested : tab.all (fun x ↦ (List.range x.2.2).all (fun i ↦
    (i == 0 && x.1 % 3 == 2) || qs.any (fun q ↦ (x.1^(2^i)+1)%q == 0))) = true := by decide +kernel
  have primes : qs.all (fun q ↦ decide (q.Prime ∧ q < 1899 ∧ q ≠ 2 ∧ q ≠ 3 ∧
      q ≠ 7 ∧ q ≠ 19 ∧ q ≠ 31 ∧ q ≠ 223 ∧ q ≠ 991 ∧ q ≠ 1783)) = true := by decide +kernel
  have om : (r,k) ∈ old := List.mem_append.mpr members
  have hit := List.all_eq_true.mp index (r,k) om
  simp only [decide_eq_false h13, Bool.false_or] at hit
  obtain ⟨⟨u,l,v⟩,mem,key⟩ := List.any_eq_true.mp hit
  obtain ⟨eu,el⟩ := Prod.mk.inj (eq_of_beq key)
  change u = r at eu
  change l = k at el
  subst u
  subst l
  refine ⟨v, List.mem_append.mp mem, ?_⟩
  have valid := List.all_eq_true.mp tested (_,_,v) mem
  have rp := ((hs _).mp rS).1
  have rn := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans ((hs _).mp rS).2.2
  have ne19 : r ≠ 19 := by have := hz _ rS; omega
  have blocked (i : ℕ) (lt : i < v) : n.factorization r % (2*2^i) ≠ 2^i := by
    have atI := List.all_eq_true.mp valid i (List.mem_range.mpr lt)
    rcases Bool.or_eq_true_iff.mp atI with mod3 | witness
    · obtain ⟨idx,rm⟩ := Bool.and_eq_true_iff.mp mod3
      have iz : i = 0 := eq_of_beq idx
      obtain ⟨t,et⟩ := parity (eq_of_beq rm)
      simp [iz,et] <;> omega
    · obtain ⟨q,qsMem,edge⟩ := List.any_eq_true.mp witness
      obtain ⟨qp,ql,q2,q3,q7,q19,q31,q223,q991,q1783⟩ :=
        of_decide_eq_true (List.all_eq_true.mp primes q qsMem)
      have dvd : q ∣ r^(2^i)+1 := Nat.dvd_of_mod_eq_zero (eq_of_beq edge)
      by_cases five : q = 5
      · subst q; exact not_mod_five hn hs hz h19 rp rn ne19 dvd
      · exact not_mod_of_witness hn rp rn qp q2 ql ⟨q2,q3,five,q7,q19,q31,q223,q991,q1783⟩ small dvd
  have grow (i : ℕ) (hi : i ≤ v) : 2^i ∣ n.factorization r := by
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨t,et⟩ := ih (by omega)
      have no := blocked i (by omega)
      have even : 2 ∣ t := by
        by_contra h
        have ht : t = 2*(t/2)+1 := by omega
        have eq : n.factorization r = (2*2^i)*(t/2)+2^i := by
          calc
            _ = 2^i * t := et
            _ = 2^i * (2*(t/2)+1) := congrArg ((2^i) * ·) ht
            _ = _ := by ring
        have pos : 0 < 2^i := by positivity
        exact no (by rw [eq,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega : 2^i < 2*2^i)])
      obtain ⟨c,hc⟩ := even
      exact ⟨c, by rw [et,hc,pow_succ]; ring⟩
  exact grow v le_rfl

def H1 : Prop :=
  ∀ r : ℕ, ∃ A : ℕ, ∀ k v n : ℕ, ∀ S : Finset ℕ, (r,k,v) ∈ ([
      (7937,31,3), (11777,23,3), (14081,55,1), (40193,157,2), (46337,181,2),
      (57089,223,2), (60161,235,1), (75521,59,5), (84737,331,3), (98561,77,4),
      (107777,421,2), (110849,433,6), (113921,445,2), (119297,233,3), (129281,505,2),
      (130817,511,3), (138497,541,3), (143873,281,6), (169217,661,3), (176129,43,3),
      (184577,103,5), (193793,757,5), (224513,877,5), (239873,937,2), (240641,235,1),
      (244481,191,2)] : List (ℕ × ℕ × ℕ)) →
    Erdos1052.IsUnitaryPerfect n → (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ)+1)/(z-2-(S.card : ℚ))) ≤ 2101/2097 →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    (3 ∣ n ∧ 5 ∣ n ∧ 7 ∣ n ∧ 19 ∣ n ∧ 31 ∣ n ∧ 223 ∣ n ∧ 991 ∣ n ∧ 1783 ∣ n) →
    2501/2500 < ∏ z ∈ S, (1+5/(z : ℚ)) → 4 ≤ S.card → S.card ≤ 20 →
    67280421310721 ∈ S → (274177 ∈ S ∨ 137089 ∈ S) → r ∈ S →
    r ∣ 2^(padicValNat 2 n)+1 → padicValNat 2 n % 128 = 64 →
    ¬3 ∣ padicValNat 2 n → ¬13 ∣ padicValNat 2 n / 64 →
    orderOf (2 : ZMod r) = 128*k → k ∣ padicValNat 2 n / 64 →
    2^v ∣ n.factorization r → 8 ∣ n.factorization 67280421310721 →
    n.factorization 67280421310721 % 32 ≠ 16 → n.factorization 67280421310721 % 128 ≠ 64 →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card+3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ)+1)/(z-2-(N.card : ℚ))) ≤ 2101/2097 →
      (∃ z ∈ N, z ∣ 2^padicValNat 2 n+1 ∧ z%3 = 2) ∧ ∀ z ∈ N, z%3 = 2 → Even (n.factorization z)) →
    (∃ q ∈ S, q % 3 = 2 ∧ q ≠ r ∧ q ≠ 67280421310721 ∧ q ∣ (2^(64*k)+1)/(2^64+1)/r) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∀ r : ℕ, ∃ A : ℕ, ∀ k v n : ℕ, ∀ S : Finset ℕ, (r,k,v) ∈ ([
      (91393,119,0), (100609,131,5), (112129,73,2), (128257,167,3), (134401,175,1),
      (158209,103,1), (168193,73,2), (174337,227,3)] : List (ℕ × ℕ × ℕ)) →
    Erdos1052.IsUnitaryPerfect n → (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ)+1)/(z-2-(S.card : ℚ))) ≤ 2101/2097 →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    (3 ∣ n ∧ 5 ∣ n ∧ 7 ∣ n ∧ 19 ∣ n ∧ 31 ∣ n ∧ 223 ∣ n ∧ 991 ∣ n ∧ 1783 ∣ n) →
    2501/2500 < ∏ z ∈ S, (1+5/(z : ℚ)) → 4 ≤ S.card → S.card ≤ 20 →
    67280421310721 ∈ S → (274177 ∈ S ∨ 137089 ∈ S) → r ∈ S →
    r ∣ 2^(padicValNat 2 n)+1 → padicValNat 2 n % 128 = 64 →
    ¬3 ∣ padicValNat 2 n → ¬13 ∣ padicValNat 2 n / 64 →
    orderOf (2 : ZMod r) = 128*k → k ∣ padicValNat 2 n / 64 →
    2^v ∣ n.factorization r → 8 ∣ n.factorization 67280421310721 →
    n.factorization 67280421310721 % 32 ≠ 16 → n.factorization 67280421310721 % 128 ≠ 64 →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card+3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ)+1)/(z-2-(N.card : ℚ))) ≤ 2101/2097 →
      (∃ z ∈ N, z ∣ 2^padicValNat 2 n+1 ∧ z%3 = 2) ∧ ∀ z ∈ N, z%3 = 2 → Even (n.factorization z)) →
    padicValNat 2 n ≤ A

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1.H2 := by
  intro h1 h2 r hi lo _ h128 h256 h3ord
  obtain ⟨A,hA⟩ := h1 r
  obtain ⟨B,hB⟩ := h2 r
  refine ⟨max A B, ?_⟩
  intro n hn _ S hs hz upper _ d3 d5 d7 d19 universal _ _ d31 small d223 d991 d1783 _
    thick cap rS seed ha n3 big b _ e8 e32 e128
  have rp := ((hs r).mp rS).1
  obtain ⟨k,member,ord,dk⟩ := of_order rp lo hi h128 h256 h3ord seed
  have lower := fun z zs ↦ (hz z zs).1
  have pair := companions hn hs lower d5 ha
  have no13 := no_thirteen (a := padicValNat 2 n) (S := S) (pair 3329 13 (by decide) (by norm_num)) big b (fun z zs ↦ (hz z zs).2) upper
  have h13 : ¬13 ∣ k := fun kd ↦ no13 (kd.trans dk)
  have parity := (universal S (Finset.Subset.refl _) (fun z zs ↦ ⟨((hs z).mp zs).1,hz z zs⟩) upper).2
  obtain ⟨v,rows,power⟩ := powers hn hs lower rS d19 (parity r rS) small member h13
  have linkTwo : ([
      (7937,31,3), (11777,23,3), (14081,55,1), (40193,157,2), (46337,181,2),
      (57089,223,2), (60161,235,1), (75521,59,5), (84737,331,3), (98561,77,4),
      (107777,421,2), (110849,433,6), (113921,445,2), (119297,233,3), (129281,505,2),
      (130817,511,3), (138497,541,3), (143873,281,6), (169217,661,3), (176129,43,3),
      (184577,103,5), (193793,757,5), (224513,877,5), (239873,937,2), (240641,235,1),
      (244481,191,2)] : List (ℕ × ℕ × ℕ)).all (fun x ↦ ([
      (3329,13), (7937,31), (11777,23), (14081,55), (23297,91),
      (40193,157), (46337,181), (57089,223), (60161,235), (75521,59),
      (84737,331), (98561,77), (107777,421), (110849,433), (113921,445),
      (119297,233), (129281,505), (130817,511), (138497,541), (143873,281),
      (169217,661), (176129,43), (184577,103), (193793,757), (222977,871),
      (224513,877), (232961,455), (239873,937), (240641,235), (244481,191)] : List (ℕ × ℕ)).contains (x.1,x.2.1)) = true := by decide
  have linkOne : ([
      (91393,119,0), (100609,131,5), (112129,73,2), (128257,167,3), (134401,175,1),
      (158209,103,1), (168193,73,2), (174337,227,3)] : List (ℕ × ℕ × ℕ)).all (fun x ↦ ([
      (91393,119), (100609,131), (112129,73), (128257,167), (134401,175),
      (158209,103), (168193,73), (174337,227)] : List (ℕ × ℕ)).contains (x.1,x.2.1)) = true := by decide
  rcases rows with row | row
  · have old := List.contains_iff_mem.mp (List.all_eq_true.mp linkTwo (r,k,v) row)
    obtain ⟨_,q,qS,qm,qr,qQ,cq⟩ := pair r k old rp dk
    have am : ([
        (3329,13), (7937,31), (11777,23), (14081,55), (23297,91),
        (40193,157), (46337,181), (57089,223), (60161,235), (75521,59),
        (84737,331), (98561,77), (107777,421), (110849,433), (113921,445),
        (119297,233), (129281,505), (130817,511), (138497,541), (143873,281),
        (169217,661), (176129,43), (184577,103), (193793,757), (222977,871),
        (224513,877), (232961,455), (239873,937), (240641,235), (244481,191)] : List (ℕ × ℕ)).all (fun x ↦ decide (x.1%3 = 2 ∧ x.1 ≠ 67280421310721)) = true := by decide
    obtain ⟨rm,rQ⟩ := of_decide_eq_true (List.all_eq_true.mp am (r,k) old)
    have four := four_of_pair rS qS big b rm qm qr.symm rQ qQ
    exact (hA k v n S row hn hs hz upper small ⟨d3,d5,d7,d19,d31,d223,d991,d1783⟩ thick
      four cap big b rS seed ha n3 no13 ord dk power e8 e32 e128 universal ⟨q,qS,qm,qr,qQ,cq⟩).trans (le_max_left _ _)
  · have old := List.contains_iff_mem.mp (List.all_eq_true.mp linkOne (r,k,v) row)
    have four := four_large old rS big b thick
    exact (hB k v n S row hn hs hz upper small ⟨d3,d5,d7,d19,d31,d223,d991,d1783⟩ thick
      four cap big b rS seed ha n3 no13 ord dk power e8 e32 e128 universal).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H2_R3
