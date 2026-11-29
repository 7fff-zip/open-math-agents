import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R1.H1.R2.H2.R2 of step Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R1.H1.R2.H2
-- Credit: @romius

/-!
For a prime q counted in the parent, write v for the last prime before the
first composite half h. There are at most 28 permitted positions for v.
H1 concerns forks with a prime another generation below h. H2 counts the
different smallest Mersenne leaves that can occur when the tree ends at h's
prime factors. In this second case the valuation of q-1 fixes the leaf
exponent once the position is fixed.

The odd-part balance and exceptional-parent bounds used below are from the
merged reductions of this problem. The interpretation via disjoint Mersenne
leaves follows Graham and the R1 reduction of this same step by npnelson.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H2_R2

open Finset
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3 (demand_budget)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1 (odd_balance_eq)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2
  (exceptional_parents exceptional_roots half_support odd_part_next)

/-- Bound the last prime before a fork that supplies a large nonseed
grandchild through one of the factors of its odd part. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M K : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 1 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1+p)) = (2*b) * (∏ p ∈ S, p) →
      ∀ V ⊆ S, (∀ v ∈ V, ∃ m k : ℕ, k < 28 ∧ v = 2^(k+2)*m+1 ∧
        max 29 (max c M) < m ∧ 2^29*m+1 ∣ 2^(2^a.factorization 2)+1 ∧
        (∀ j : ℕ, k < j → j ≤ 28 → 2^(j+1)*m+1 ∈ S) ∧
        ¬ (ordCompl[2] (1+v)).Prime ∧ Squarefree (ordCompl[2] (1+v)) ∧
        (∀ p ∈ (ordCompl[2] (1+v)).primeFactors, max c M < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1) ∧
        ∃ p ∈ (ordCompl[2] (1+v)).primeFactors, ∃ l ∈ (ordCompl[2] (1+p)).primeFactors,
          max c M < l ∧ l ∈ S ∧ ¬ l ∣ 2^a+1) → V.card ≤ K

/-- Bound the number of distinct least Mersenne leaves of even products
representing a Fermat divisor along a prime chain. Each exponent is prime.
The least exponent lies within 28 of the valuation of q-1. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 1 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1+p)) = (2*b) * (∏ p ∈ S, p) →
      ∀ W ⊆ S, (∀ p ∈ W, ∃ q ∈ S, q ∣ 2^(2^a.factorization 2)+1 ∧
        ∃ j ∈ Icc 1 28, ∃ (E : Finset ℕ) (hE : E.Nonempty), Even E.card ∧
          (∀ e ∈ E, e.Prime ∧ 2^e-1 ∈ S) ∧
          q-1 = 2^j*((∏ e ∈ E, (2^e-1 : ℕ))-1) ∧
          (∀ i < j, 2^(i+1)*((∏ e ∈ E, (2^e-1 : ℕ))-1)+1 ∈ S) ∧
          p+1 = 2^(E.min' hE) ∧ (q-1).factorization 2 = j+E.min' hE) → W.card ≤ K

/-- A product of Mersenne factors with exponents at least s reduces
to its sign modulo 2^s. -/
theorem product_modulus {B : Finset ℕ} {s : ℕ}
    (higher : ∀ e ∈ B, s ≤ e) :
    ((∏ e ∈ B, (2^e - 1 : ℕ) : ℕ) : ZMod (2^s)) = (-1)^B.card := by
  rw [Nat.cast_prod]
  calc (∏ e ∈ B, ((2^e - 1 : ℕ) : ZMod (2^s))) = ∏ _e ∈ B, (-1 : ZMod (2^s)) := by
         apply prod_congr rfl
         intro e he
         have hz := (ZMod.natCast_eq_zero_iff (2^e) (2^s)).mpr (pow_dvd_pow 2 (higher e he))
         have hpow : 0 < (2:ℕ)^e := pow_pos (by decide) e
         rw [Nat.cast_sub (show 1 ≤ 2^e by omega), hz, Nat.cast_one, zero_sub]
       _ = _ := by simp

theorem terminal_minimum (E : Finset ℕ) (hne : E.Nonempty)
    (he : ∀ e ∈ E, 2 ≤ e) (hpar : Even E.card) :
    ((∏ e ∈ E, (2^e - 1 : ℕ)) - 1).factorization 2 = E.min' hne := by
  let s := E.min' hne
  let B := E.erase s
  let A := 2^s - 1
  let R := ∏ e ∈ B, (2^e - 1 : ℕ)
  have hs : s ∈ E := E.min'_mem hne
  have hpos : 1 < 2^s := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by have := he s hs; omega)
  have ha : A+1=2^s := by dsimp [A]; omega
  have hpA : 0 < A := by omega
  have hodd : Odd B.card := by
    have h := card_erase_add_one hs
    dsimp [B]
    rw [Nat.odd_iff]
    rw [Nat.even_iff] at hpar
    omega
  have hv := product_modulus (B:=B) (s:=s+1) (by
    intro e h
    have hmem := mem_erase.mp h
    have hle := E.min'_le e hmem.2
    change s ≤ e at hle
    omega)
  have hd : 2^(s+1) ∣ R+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add, Nat.cast_one, show (R : ZMod (2^(s+1))) = _ from hv, hodd.neg_one_pow]
    simp
  obtain ⟨k, hk⟩ := hd
  rw [pow_succ] at hk
  have hkpos : 0 < k := by by_contra! h; simp [show k=0 by omega] at hk
  have hR : 0 < R := by
    apply prod_pos
    intro e hh
    have eh := he e (mem_erase.mp hh).2
    have hpow : 1 < 2^e := one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega)
    omega
  have hAK : 0 < A*k := Nat.mul_pos hpA hkpos
  have hAR : 0 < A*R := Nat.mul_pos hpA hR
  have hc : 2*(A*k)-1+1=2*(A*k) := by omega
  have hfactor : A*R - 1 = 2^s * (2*(A*k)-1) := by
    have hk' : R+1=(A+1)*2*k := by rw [ha]; exact hk
    rw [← ha]
    nlinarith only [congrArg (A * ·) hk', congrArg ((A+1) * ·) hc,
      show A*R-1+1=A*R by omega]
  have hprod : (∏ e ∈ E, (2^e-1 : ℕ)) = A*R :=
    (mul_prod_erase E (fun e : ℕ => 2^e-1) hs).symm
  rw [hprod, hfactor, Nat.factorization_mul (by positivity) (by omega),
    Finsupp.add_apply, Nat.prime_two.factorization_pow,
    Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 2*(A*k)-1)]
  simp [s]

private theorem even_parameter {q t m : ℕ} (ht : 29 ≤ t) (pp : q.Prime)
    (odd : q ≠ 2) (div : q ∣ 2^(2^t)+1) (param : q = 2^29*m+1) : Even m := by
  obtain ⟨v, hv⟩ := Nat.pow_pow_add_primeFactors_one_lt pp odd div
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ht
  have hshift : t+1 = 29+(d+1) := by omega
  have heq : 2^29*m = 2^29*(2*(v*2^d)) := by
    apply Nat.add_right_cancel (m := 1)
    rw [← param, hv, hshift, pow_add, pow_succ (2:ℕ) d]
    ring
  exact ⟨v*2^d, by have := Nat.eq_of_mul_eq_mul_left (by positivity) heq; omega⟩

/-- Recover the leaf of smallest exponent and the exact valuation of the
root shift when all factors of h are Mersenne primes. -/
private theorem terminal_leaf {h q j : ℕ} (hg : 1 < h) (sf : Squarefree h)
    (modfour : 4 ∣ h-1) (shape : q-1 = 2^j*(h-1))
    (leaves : ∀ p ∈ h.primeFactors, ordCompl[2] (1+p) = 1) :
    ∃ p ∈ h.primeFactors, ∃ (E : Finset ℕ) (ne : E.Nonempty),
      Even E.card ∧ (∀ e ∈ E, 2 ≤ e ∧ 2^e-1 ∈ h.primeFactors) ∧
      h = (∏ e ∈ E, (2^e-1 : ℕ)) ∧ p+1 = 2^(E.min' ne) ∧
      (q-1).factorization 2 = j+E.min' ne := by
  let f (p : ℕ) := (1+p).factorization 2
  have form (p) (hp : p ∈ h.primeFactors) : 2^(f p) = 1+p := by
    simpa only [f, leaves p hp, mul_one] using Nat.ordProj_mul_ordCompl_eq_self (1+p) 2
  have inj : Set.InjOn f (h.primeFactors : Set ℕ) := by
    intro p hp r hr eq
    have a := form p hp
    have b := form r hr
    rw [eq] at a
    omega
  let E := h.primeFactors.image f
  have ne : E.Nonempty := (Nat.nonempty_primeFactors.mpr hg).image f
  have digits (e) (hE : e ∈ E) : 2 ≤ e ∧ 2^e-1 ∈ h.primeFactors := by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hE
    have eq := form p hp
    have lower := (Nat.prime_of_mem_primeFactors hp).two_le
    refine ⟨?_, by simpa [eq] using hp⟩
    by_contra! small
    have hle := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show f p ≤ 1 by omega)
    rw [pow_one] at hle
    omega
  have repr : h = ∏ e ∈ E, (2^e-1 : ℕ) := by
    dsimp only [E]
    rw [prod_image (fun p hp r hr eq => inj hp hr eq)]
    calc h = ∏ p ∈ h.primeFactors, p := (Nat.prod_primeFactors_of_squarefree sf).symm
         _ = _ := prod_congr rfl (fun p hp => by rw [form p hp]; omega)
  have par : Even E.card := by
    by_contra hnot
    have odd := Nat.not_even_iff_odd.mp hnot
    have hmod := product_modulus (B := E) (s := 2) (fun e he => (digits e he).1)
    rw [← repr, odd.neg_one_pow] at hmod
    obtain ⟨v, hv⟩ := modfour
    have hval : h = 4*v+1 := by omega
    have hone : (h : ZMod 4) = 1 := by
      rw [hval]
      push_cast
      rw [show (4 : ZMod 4) = 0 by decide, zero_mul, zero_add]
    exact (by decide : (1 : ZMod 4) ≠ -1) (hone.symm.trans hmod)
  obtain ⟨emin, pmin⟩ := digits (E.min' ne) (E.min'_mem ne)
  have minpos : 0 < (2:ℕ)^(E.min' ne) := by positivity
  refine ⟨2^(E.min' ne)-1, pmin, E, ne, par, digits, repr, by omega, ?_⟩
  have val : (h-1).factorization 2 = E.min' ne := by
    rw [repr]; exact terminal_minimum E ne (fun e he => (digits e he).1) par
  rw [shape, Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
    Nat.prime_two.factorization_pow, Finsupp.single_eq_same, val]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2.H2 := by
  classical
  intro continuing terminal c hc powerful
  obtain ⟨M, K₁, countV⟩ := continuing c hc powerful
  obtain ⟨K₂, countW⟩ := terminal c hc powerful
  let Z := max c M
  let budget := ∑ p ∈ range (Z+1), (c.factorization p+1)
  let Low := (range 29).biUnion fun t : ℕ => (2^(2^t)+1 : ℕ).primeFactors
  refine ⟨M, Low.card + 28*(K₁+budget+K₂), ?_⟩
  intro a S
  dsimp only
  intro ha ht card box hp bal
  specialize countV a S ha ht card box hp bal
  specialize countW a S ha ht card box hp bal
  let F := 2^(2^a.factorization 2)+1
  let d (p : ℕ) := ordCompl[2] (1+p)
  let V := S.filter fun v => ∃ m k : ℕ, k < 28 ∧ v = 2^(k+2)*m+1 ∧
    max 29 Z < m ∧ 2^29*m+1 ∣ F ∧
    (∀ j : ℕ, k < j → j ≤ 28 → 2^(j+1)*m+1 ∈ S) ∧
    ¬ (d v).Prime ∧ Squarefree (d v) ∧
    (∀ p ∈ (d v).primeFactors, Z < p ∧ p ∈ S ∧ ¬ p ∣ 2^a+1) ∧
    ∃ p ∈ (d v).primeFactors, ∃ l ∈ (d p).primeFactors, Z < l ∧ l ∈ S ∧ ¬ l ∣ 2^a+1
  let W := S.filter fun p => ∃ q ∈ S, q ∣ F ∧ ∃ j ∈ Icc 1 28,
    ∃ (E : Finset ℕ) (hE : E.Nonempty), Even E.card ∧
      (∀ e ∈ E, e.Prime ∧ 2^e-1 ∈ S) ∧ q-1 = 2^j*((∏ e ∈ E, (2^e-1 : ℕ))-1) ∧
      (∀ i < j, 2^(i+1)*((∏ e ∈ E, (2^e-1 : ℕ))-1)+1 ∈ S) ∧
      p+1 = 2^(E.min' hE) ∧ (q-1).factorization 2 = j+E.min' hE
  have hV : V.card ≤ K₁ := countV V (filter_subset ..) (fun _ h => (mem_filter.mp h).2)
  have hW : W.card ≤ K₂ := countW W (filter_subset ..) (fun _ h => (mem_filter.mp h).2)
  have prime (p) (ps : p ∈ S) := (hp p ps).1
  have odd (p) (ps : p ∈ S) : p ≠ 2 := by have := (mem_Icc.mp (box ps)).1; omega
  have pos (p) (_ : p ∈ S) : d p ≠ 0 := (Nat.ordCompl_pos 2 (by omega : 1+p ≠ 0)).ne'
  let core := ordCompl[2] (∏ p ∈ c.primeFactors, (1+p^c.factorization p))
  have ledger := odd_balance_eq (by omega : 0<a) hc (fun p ps => ⟨prime p ps, odd p ps⟩) bal
  change (2^a+1)*core*(∏ p ∈ S, d p) = c*(∏ p ∈ S, p) at ledger
  have div : (∏ p ∈ S, d p) ∣ c*(∏ p ∈ S, p) := ledger ▸ dvd_mul_left _ _
  obtain ⟨B, hB, large⟩ := exceptional_parents Z hc.pos.ne' prime pos div
  let P := (B ∩ S) ∪ W
  have inside : P ⊆ S := union_subset inter_subset_right (filter_subset ..)
  let parents := P.biUnion fun p => S.filter fun v => p ∣ d v
  have one (p) (pm : p ∈ P) : (S.filter fun v => p ∣ d v).card ≤ 1 := by
    have ps := inside pm
    have pc : ¬ p ∣ c := fun dvd => (hp p ps).2 (dvd_mul_of_dvd_right dvd _)
    simpa [Nat.factorization_eq_zero_of_not_dvd pc, ps] using
      demand_budget hc.pos.ne' prime pos div (prime p ps)
  have hparents : parents.card ≤ P.card := calc
    _ ≤ ∑ p ∈ P, (S.filter fun v => p ∣ d v).card := card_biUnion_le
    _ ≤ ∑ _p ∈ P, 1 := sum_le_sum one
    _ = _ := by simp
  have hP : P.card ≤ budget+K₂ :=
    (card_union_le ..).trans (Nat.add_le_add ((card_le_card inter_subset_left).trans hB) hW)
  obtain ⟨exc, hexc, hit⟩ := exceptional_roots (V ∪ parents)
  refine (card_le_card (t := Low ∪ exc) ?_).trans ((card_union_le ..).trans ?_)
  · intro q qr
    obtain ⟨qs, qF, m, qm, hm, k, hk, chain, comp, sf, support⟩ := mem_filter.mp qr
    by_cases low : a.factorization 2 < 29
    · exact mem_union_left _ (mem_biUnion.mpr ⟨_, mem_range.mpr low,
        Nat.mem_primeFactors.mpr ⟨prime q qs, qF, Nat.succ_ne_zero _⟩⟩)
    let v := 2^(k+2)*m+1
    let h := 2^(k+1)*m+1
    have vs : v ∈ S := chain (k+1) (by omega) (by omega)
    have dv : d v = h := odd_part_next m k
    have child (p) (ph : p ∈ h.primeFactors) (pm : p ∈ P) : v ∈ parents :=
      mem_biUnion.mpr ⟨p, pm, mem_filter.mpr ⟨vs, dv ▸ Nat.dvd_of_mem_primeFactors ph⟩⟩
    have vhit : v ∈ V ∪ parents := by
      by_cases bad : ∃ p ∈ h.primeFactors, p ∈ B
      · obtain ⟨p, ph, pb⟩ := bad
        exact mem_union_right _ (child p ph
          (mem_union_left _ (mem_inter.mpr ⟨pb, (support p ph).2.1⟩)))
      by_cases deeper : ∃ p ∈ h.primeFactors, d p ≠ 1
      · obtain ⟨p, ph, nonleaf⟩ := deeper
        have ps := (support p ph).2.1
        have nz := pos p ps
        obtain ⟨l, lh⟩ := Nat.nonempty_primeFactors.mpr (show 1 < d p by omega)
        have big (l') (lh' : l' ∈ (d p).primeFactors) : Z < l' :=
          large p ps (fun pb => bad ⟨p, ph, pb⟩) l' lh'
        have sep : (2^a+1)*d p ∣ c*(∏ v ∈ S, v) := by
          rw [← ledger, mul_assoc]
          exact Nat.mul_dvd_mul_left _ ((dvd_prod_of_mem d ps).trans (dvd_mul_left _ _))
        have info := (half_support hc.pos.ne' (Nat.succ_ne_zero _) nz prime sep
          (fun l' lh' => ⟨le_max_left c M, big l' lh'⟩)).2 l lh
        apply mem_union_left
        apply mem_filter.mpr
        refine ⟨vs, m, k, hk, rfl, hm, qm ▸ qF, chain, ?_⟩
        rw [dv]
        exact ⟨comp, sf, support, p, ph, l, lh, info⟩
      · have mEven := even_parameter (by omega) (prime q qs) (odd q qs) qF qm
        have modfour : 4 ∣ h-1 := by
          obtain ⟨w, hw⟩ := mEven
          refine ⟨2^k*w, ?_⟩
          change 2^(k+1)*m = 4*(2^k*w)
          rw [pow_succ, hw]
          ring
        have shape : q-1 = 2^(28-k)*(h-1) := by
          rw [qm]
          change 2^29*m = 2^(28-k)*(2^(k+1)*m)
          rw [← mul_assoc, ← pow_add, show 28-k+(k+1)=29 by omega]
        have mpos : 0 < m := by omega
        have gt : 1 < h := by
          have := Nat.mul_pos (show 0 < (2:ℕ)^(k+1) by positivity) mpos
          dsimp [h]; omega
        obtain ⟨p, ph, E, ne, par, mem, repr, least, val⟩ :=
          terminal_leaf gt sf modfour shape (fun p ph => by
            by_contra hn
            exact deeper ⟨p, ph, hn⟩)
        have path (i : ℕ) (hi : i < 28-k) : 2^(i+1)*(h-1)+1 ∈ S := by
          change 2^(i+1)*(2^(k+1)*m)+1 ∈ S
          rw [← mul_assoc, ← pow_add, show i+1+(k+1) = (i+k+1)+1 by omega]
          exact chain (i+k+1) (by omega) (by omega)
        have pw : p ∈ W := mem_filter.mpr ⟨(support p ph).2.1, q, qs, qF,
          28-k, mem_Icc.mpr ⟨by omega, by omega⟩, E, ne, par,
          fun e ee => ⟨(Nat.prime_of_pow_sub_one_prime (by have := (mem e ee).1; omega)
            (Nat.prime_of_mem_primeFactors (mem e ee).2)).2, (support _ (mem e ee).2).2.1⟩,
          repr ▸ shape, repr ▸ path, least, val⟩
        exact mem_union_right _ (child p ph (mem_union_right _ pw))
    exact mem_union_right _ (qm ▸ hit m k hk vhit)
  · have hpool := (card_union_le V parents).trans (Nat.add_le_add hV (hparents.trans hP))
    have hr := hexc.trans (Nat.mul_le_mul_left 28 hpool)
    omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H2_R2
