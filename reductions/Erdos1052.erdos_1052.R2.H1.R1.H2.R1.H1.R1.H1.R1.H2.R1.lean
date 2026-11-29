import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H1_R1

/-!
When two simple shifts account for the full exponent of a shared odd prime, trace
both suppliers to prime-power sources through simple shifts. Different components have
disjoint simple support. If both traces end at one prime-power component, the odd part of its shift
exceeds twice the shared prime power. In particular, the common source differs
from the shared prime.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R2
open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1

open scoped BigOperators

private lemma oddSubset_abundancy {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2 : 2 ∈ n.primeFactors) {D : Finset ℕ} (hD : D ⊆ n.primeFactors) (hD2 : 2 ∉ D) :
    let part := ∏ p ∈ D, p ^ n.factorization p
    let shifts := ∏ p ∈ D, (1 + p ^ n.factorization p)
    shifts < 2 * part := by
  intro part shifts
  obtain ⟨hnpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hnpos.ne'] at hsum
  let C := n.primeFactors \ D
  let rest := ∏ p ∈ C, p ^ n.factorization p
  let restShifts := ∏ p ∈ C, (1 + p ^ n.factorization p)
  have hC : C.Nonempty := ⟨2, Finset.mem_sdiff.mpr ⟨h2, hD2⟩⟩
  have hfactor : part * rest = n := by
    rw [mul_comm]
    exact (Finset.prod_sdiff hD).trans (prod_primeFactors_pow_self hnpos.ne')
  have hshift : shifts * restShifts = 2 * n := by
    rw [mul_comm]
    exact (Finset.prod_sdiff hD).trans hsum
  have hsmall : rest < restShifts := by
    apply Finset.prod_lt_prod_of_nonempty _ _ hC
    · intro p hp
      exact pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).pos _
    · intro p _
      omega
  have hpartPos : 0 < part := Nat.pos_of_ne_zero (ppart_ne_zero hD)
  by_contra! hbad
  have hlt := Nat.mul_lt_mul_of_pos_left hsmall (Nat.mul_pos (by decide : 0 < 2) hpartPos)
  have hle := Nat.mul_le_mul_right restShifts hbad
  have hcancel : 2 * part * rest = 2 * n := by rw [mul_assoc, hfactor]
  rw [hcancel] at hlt
  rw [hshift] at hle
  omega

/-- A common source's odd part bounds the product of the binary and q-parts of the simple shifts. -/
private lemma single_root_supply_bound {n q e B : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2 : 2 ∈ n.primeFactors) {U : Finset ℕ}
    (hU : U ⊆ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1))
    (hq : q.Prime) (hq2 : q ≠ 2) (hqU : q ∉ U) (hB : 0 < B)
    (hsource : ∀ t ∈ U, t ∣ B ∨ ∃ r ∈ U, t ∣ 1 + r)
    (hsupply : q ^ e ∣ ∏ p ∈ U, (1 + p)) :
    2 ^ (∑ p ∈ U, (1 + p).factorization 2) * q ^ e < 2 * ordCompl[2] B := by
  let A := ordCompl[2] B
  let a := ∑ p ∈ U, (1 + p).factorization 2
  have hA : 0 < A := Nat.ordCompl_pos 2 hB.ne'
  let part := ∏ p ∈ U, p
  let shifts := ∏ p ∈ U, (1 + p)
  have hUn : U ⊆ n.primeFactors := fun p hp => (Finset.mem_filter.mp (hU hp)).1
  have hU2 : 2 ∉ U := fun h => (Finset.mem_filter.mp (hU h)).2.1 rfl
  have hprime {p : ℕ} (hp : p ∈ U) : p.Prime := Nat.prime_of_mem_primeFactors (hUn hp)
  have hval {p : ℕ} (hp : p ∈ U) : n.factorization p = 1 :=
    (Finset.mem_filter.mp (hU hp)).2.2
  have hodd {p : ℕ} (hp : p ∈ U) : Odd p :=
    (hprime hp).odd_of_ne_two (fun h => hU2 (h ▸ hp))
  have hpartEq : (∏ p ∈ U, p ^ n.factorization p) = part :=
    Finset.prod_congr rfl fun p hp => by rw [hval hp, pow_one]
  have hshiftEq : (∏ p ∈ U, (1 + p ^ n.factorization p)) = shifts :=
    Finset.prod_congr rfl fun p hp => by rw [hval hp, pow_one]
  have hsmall : shifts < 2 * part := by
    rw [← hpartEq, ← hshiftEq]
    exact oddSubset_abundancy hn h2 hUn hU2
  have hpart0 : part ≠ 0 := (Finset.prod_pos fun p hp => (hprime hp).pos).ne'
  have hshiftPos : 0 < shifts := Finset.prod_pos fun p _ => by omega
  have htotalPos := Nat.mul_pos hA hshiftPos
  have hpartDvd : part ∣ A * shifts := by
    apply (Nat.factorization_le_iff_dvd hpart0 htotalPos.ne').mp
    intro p
    rw [← hpartEq, factorization_ppart hUn]
    split_ifs with hp
    · rw [hval hp, ← (hprime hp).dvd_iff_one_le_factorization htotalPos.ne']
      rcases hsource p hp with hd | ⟨r, hr, hd⟩
      · exact (Nat.dvd_ordCompl_of_dvd_not_dvd hd (hodd hp).not_two_dvd_nat).trans (dvd_mul_right _ _)
      · exact (hd.trans (Finset.dvd_prod_of_mem (fun r => 1 + r) hr)).trans (dvd_mul_left _ _)
    · exact Nat.zero_le _
  have hqCoprime : (q ^ e).Coprime part := by
    apply Nat.Coprime.pow_left
    apply hq.coprime_iff_not_dvd.mpr
    intro hd
    obtain ⟨p, hp, hqp⟩ := (hq.prime.dvd_finsetProd_iff _).mp hd
    exact hqU ((Nat.prime_dvd_prime_iff_eq hq (hprime hp)).mp hqp ▸ hp)
  have hqPartDvd : q ^ e * part ∣ A * shifts :=
    hqCoprime.mul_dvd_of_dvd_of_dvd (hsupply.trans (dvd_mul_left _ _)) hpartDvd
  have hTwoDvd : 2 ^ a ∣ shifts := by
    change 2 ^ (∑ p ∈ U, (1 + p).factorization 2) ∣ shifts
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun p _ => Nat.ordProj_dvd (1 + p) 2
  have hpartOdd : Odd part := Finset.prod_induction (fun p => p) Odd
    (fun _ _ => Odd.mul) odd_one fun p hp => hodd hp
  have hcop : (2 ^ a).Coprime (q ^ e * part) :=
    ((hq.odd_of_ne_two hq2).pow.mul hpartOdd).coprime_two_left.pow_left _
  have hdiv : 2 ^ a * (q ^ e * part) ∣ A * shifts :=
    hcop.mul_dvd_of_dvd_of_dvd (hTwoDvd.trans (dvd_mul_left _ _)) hqPartDvd
  exact Nat.lt_of_mul_lt_mul_right (calc
    (2 ^ a * q ^ e) * part = 2 ^ a * (q ^ e * part) := mul_assoc _ _ _
    _ ≤ A * shifts := Nat.le_of_dvd htotalPos hdiv
    _ < A * (2 * part) := Nat.mul_lt_mul_of_pos_left hsmall hA
    _ = (2 * A) * part := by ring)

private lemma shift_ledger {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hq : q ≠ 2) :
    (∑ r ∈ n.primeFactors, (1 + r ^ n.factorization r).factorization q) =
      n.factorization q := by
  simpa using sink_balance (T := ∅) hn (Finset.empty_subset _) hq

private lemma positive_supply {q m : ℕ} (hq : q.Prime) (hm : m ≠ 0) (h : q ∣ m) :
    0 < m.factorization q := hq.factorization_pos_of_dvd hm h

private lemma simple_supplier {n s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : s ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) :
    ∃ x ∈ n.primeFactors, s ∣ 1 + x ^ n.factorization x := by
  obtain ⟨hsP, hs2, hsE⟩ := Finset.mem_filter.mp hs
  have bal := shift_ledger hn hs2
  rw [hsE] at bal
  by_contra! noSource
  have zero : (∑ r ∈ n.primeFactors, (1 + r ^ n.factorization r).factorization s) = 0 :=
    Finset.sum_eq_zero fun r hr => Nat.factorization_eq_zero_of_not_dvd (noSource r hr)
  omega

private lemma simple_source_unique {n s x y : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : s ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1))
    (hx : x ∈ n.primeFactors) (hy : y ∈ n.primeFactors)
    (hdx : s ∣ 1 + x ^ n.factorization x) (hdy : s ∣ 1 + y ^ n.factorization y) : x = y := by
  classical
  obtain ⟨hsP, hs2, hsE⟩ := Finset.mem_filter.mp hs
  have sp := Nat.prime_of_mem_primeFactors hsP
  let f := fun r => (1 + r ^ n.factorization r).factorization s
  have xp : 0 < f x := positive_supply sp (by positivity) hdx
  have yp : 0 < f y := positive_supply sp (by positivity) hdy
  by_contra hxy
  have sub : ({x, y} : Finset ℕ) ⊆ n.primeFactors := Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
  have two := Finset.sum_le_sum_of_subset_of_nonneg (f := f) sub (fun _ _ _ => Nat.zero_le _)
  change (∑ r ∈ ({x, y} : Finset ℕ), f r) ≤ ∑ r ∈ n.primeFactors, f r at two
  simp only [Finset.sum_insert (Finset.notMem_singleton.mpr hxy), Finset.sum_singleton] at two
  have bal : (∑ r ∈ n.primeFactors, f r) = 1 := (shift_ledger hn hs2).trans hsE
  omega

private lemma simple_edge_decreases {n u v : ℕ}
    (hu : u ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1))
    (hv : v ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1))
    (hd : u ∣ v + 1) : u < v := by
  obtain ⟨huP, hu2, _⟩ := Finset.mem_filter.mp hu
  obtain ⟨hvP, hv2, _⟩ := Finset.mem_filter.mp hv
  have up := Nat.prime_of_mem_primeFactors huP
  have vp := Nat.prime_of_mem_primeFactors hvP
  have cop := (Nat.coprime_primes Nat.prime_two up).mpr (Ne.symm hu2)
  obtain ⟨k, hk⟩ := vp.odd_of_ne_two hv2
  have two : 2 ∣ v + 1 := ⟨k + 1, by omega⟩
  have bound := Nat.le_of_dvd (Nat.succ_pos v) (cop.mul_dvd_of_dvd_of_dvd two hd)
  have := up.two_le
  omega

private lemma simple_le_n {n s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : s ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) : s ≤ n :=
  Nat.le_of_dvd hn.2 (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hs).1)

private lemma trace_exists {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    ∀ p ∈ S, ∃ x ∈ n.primeFactors \ S, ∃ U : Finset ℕ, p ∈ U ∧ U ⊆ S ∧
      ∀ u ∈ U, u ∣ 1 + x ^ n.factorization x ∨ ∃ t ∈ U, u ∣ t + 1 := by
  classical
  intro S
  let P := fun p => p ∈ S → ∃ x ∈ n.primeFactors \ S, ∃ U : Finset ℕ,
    p ∈ U ∧ U ⊆ S ∧ ∀ u ∈ U, u ∣ 1 + x ^ n.factorization x ∨ ∃ t ∈ U, u ∣ t + 1
  change ∀ p, P p
  intro start
  refine ((measure (fun p : ℕ => n - p)).wf).induction start ?_
  intro p ih hp
  obtain ⟨x, hx, hd⟩ := simple_supplier hn hp
  by_cases hxS : x ∈ S
  · have he := (Finset.mem_filter.mp hxS).2.2
    have edge : p ∣ x + 1 := by simpa [he, add_comm] using hd
    have less := simple_edge_decreases hp hxS edge
    have xLe := simple_le_n hn hxS
    have step : n - x < n - p := by omega
    obtain ⟨y, hy, U, hxU, hUS, hU⟩ := ih x step hxS
    refine ⟨y, hy, insert p U, Finset.mem_insert_self p U, ?_, ?_⟩
    · exact Finset.insert_subset hp hUS
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact Or.inr ⟨x, Finset.mem_insert_of_mem hxU, edge⟩
      · rcases hU _ hu with h | ⟨t, ht, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨t, Finset.mem_insert_of_mem ht, h⟩
  · refine ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxS⟩, {p}, by simp, by simpa, ?_⟩
    intro u hu
    rw [Finset.mem_singleton.mp hu]
    exact Or.inl hd

private lemma trees_disjoint {n x y : ℕ} {U V : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    x ∈ n.primeFactors \ S → y ∈ n.primeFactors \ S → x ≠ y → U ⊆ S → V ⊆ S →
    (∀ u ∈ U, u ∣ 1 + x ^ n.factorization x ∨ ∃ t ∈ U, u ∣ t + 1) →
    (∀ u ∈ V, u ∣ 1 + y ^ n.factorization y ∨ ∃ t ∈ V, u ∣ t + 1) → Disjoint U V := by
  intro S hx hy hxy hUS hVS hU hV
  have hxS := Finset.mem_sdiff.mp hx
  have hyS := Finset.mem_sdiff.mp hy
  have simple {t : ℕ} (ht : t ∈ S) : t ∈ n.primeFactors ∧ n.factorization t = 1 :=
    ⟨(Finset.mem_filter.mp ht).1, (Finset.mem_filter.mp ht).2.2⟩
  rw [Finset.disjoint_left]
  let P := fun u => u ∈ U → u ∈ V → False
  change ∀ u, P u
  intro start
  refine ((measure (fun p : ℕ => n - p)).wf).induction start ?_
  intro u ih hu hv
  have huS := hUS hu
  rcases hU _ hu with huFrom | ⟨s, hs, hsFrom⟩ <;>
    rcases hV _ hv with hvFrom | ⟨t, ht, htFrom⟩
  · exact hxy (simple_source_unique hn huS hxS.1 hyS.1 huFrom hvFrom)
  · have htS := hVS ht
    have h := simple_source_unique hn huS hxS.1 (simple htS).1 huFrom
      (by simpa [(simple htS).2, add_comm] using htFrom)
    exact hxS.2 (h.symm ▸ htS)
  · have hsS := hUS hs
    have h := simple_source_unique hn huS hyS.1 (simple hsS).1 hvFrom
      (by simpa [(simple hsS).2, add_comm] using hsFrom)
    exact hyS.2 (h.symm ▸ hsS)
  · have hsS := hUS hs
    have htS := hVS ht
    have h := simple_source_unique hn huS (simple hsS).1 (simple htS).1
      (by simpa [(simple hsS).2, add_comm] using hsFrom)
      (by simpa [(simple htS).2, add_comm] using htFrom)
    have less := simple_edge_decreases huS hsS hsFrom
    have sLe := simple_le_n hn hsS
    exact ih s (show n - s < n - u by omega) hs (h.symm ▸ ht)

private lemma two_source_balance {n p b q : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hq2 : q ≠ 2)
    (hp : p ∈ n.primeFactors.filter (fun s => s ≠ 2 ∧ n.factorization s = 1))
    (hb : b ∈ n.primeFactors.filter (fun s => s ≠ 2 ∧ n.factorization s = 1)) (hpb : p ≠ b)
    (only : ¬ ∃ r ∈ n.primeFactors, r ≠ p ∧ r ≠ b ∧ q ∣ 1 + r ^ n.factorization r) :
    (1 + p).factorization q + (1 + b).factorization q = n.factorization q := by
  classical
  let f := fun r => (1 + r ^ n.factorization r).factorization q
  have sub : ({p, b} : Finset ℕ) ⊆ n.primeFactors :=
    Finset.insert_subset (Finset.mem_filter.mp hp).1
      (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hb).1)
  have outside : (∑ r ∈ n.primeFactors \ {p, b}, f r) = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    obtain ⟨hrP, hrOut⟩ := Finset.mem_sdiff.mp hr
    have hrp : r ≠ p := fun e => hrOut (e.symm ▸ Finset.mem_insert_self p {b})
    have hrb : r ≠ b := fun e => hrOut (e.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    exact Nat.factorization_eq_zero_of_not_dvd (fun h => only ⟨r, hrP, hrp, hrb, h⟩)
  have bal := shift_ledger hn hq2
  change (∑ r ∈ n.primeFactors, f r) = _ at bal
  rw [← Finset.sum_sdiff (f := f) sub, outside, zero_add,
    Finset.sum_insert (Finset.notMem_singleton.mpr hpb), Finset.sum_singleton] at bal
  simpa [f, (Finset.mem_filter.mp hp).2.2, (Finset.mem_filter.mp hb).2.2] using bal

private lemma power_from_pair {U : Finset ℕ} {p b q : ℕ} (hq : q.Prime)
    (hp : p ∈ U) (hb : b ∈ U) (hpb : p ≠ b) :
    q ^ ((1 + p).factorization q + (1 + b).factorization q) ∣ ∏ r ∈ U, (1 + r) := by
  classical
  apply (hq.pow_dvd_iff_le_factorization (by positivity)).mpr
  rw [Nat.factorization_prod_apply (fun r _ => show 1 + r ≠ 0 by omega)]
  let f := fun r : ℕ => (1 + r).factorization q
  have sub : ({p, b} : Finset ℕ) ⊆ U := Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hb)
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := f) sub (fun _ _ _ => Nat.zero_le _)
  simpa only [Finset.sum_insert (Finset.notMem_singleton.mpr hpb), Finset.sum_singleton] using h

private lemma power_from_one {U : Finset ℕ} {p q : ℕ} (hq : q.Prime) (hp : p ∈ U) :
    q ^ (1 + p).factorization q ∣ ∏ r ∈ U, (1 + r) := by
  classical
  apply (hq.pow_dvd_iff_le_factorization (by positivity)).mpr
  rw [Nat.factorization_prod_apply (fun r _ => show 1 + r ≠ 0 by omega)]
  exact Finset.single_le_sum (f := fun r : ℕ => (1 + r).factorization q) (fun _ _ => Nat.zero_le _) hp

/- If a third shift contributes, the two selected shifts leave a positive deficit. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ r ∈ R, r ^ n.factorization r
    let T := S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c)
    4 ≤ S.card → R.Nonempty → 4 ≤ n.factorization 2 →
    ∀ p ∈ T, ∀ q ∈ R, 2 * q ∣ p + 1 → ∀ b ∈ S, b ≠ p → 2 * q ∣ b + 1 →
      (∃ r ∈ n.primeFactors, r ≠ p ∧ r ≠ b ∧ q ∣ 1 + r ^ n.factorization r) → q ≤ B

/- A common prime-power source differs from q and has a large odd part in its shift. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ r ∈ R, r ^ n.factorization r
    let T := S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c)
    4 ≤ S.card → R.Nonempty → 4 ≤ n.factorization 2 →
    ∀ p ∈ T, ∀ q ∈ R, 2 * q ∣ p + 1 → ∀ b ∈ S, b ≠ p → 2 * q ∣ b + 1 →
      (1 + p).factorization q + (1 + b).factorization q = n.factorization q →
      ∀ x ∈ n.primeFactors \ S, x ≠ q → ∀ U : Finset ℕ, p ∈ U → b ∈ U → U ⊆ S →
        (∀ u ∈ U, u ∣ 1 + x ^ n.factorization x ∨ ∃ t ∈ U, u ∣ t + 1) →
        2 ^ (∑ u ∈ U, (1 + u).factorization 2) * q ^ n.factorization q <
          2 * ordCompl[2] (1 + x ^ n.factorization x) → q ≤ B

/- Distinct prime-power sources support disjoint simple sets with separate shift bounds. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ r ∈ R, r ^ n.factorization r
    let T := S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c)
    4 ≤ S.card → R.Nonempty → 4 ≤ n.factorization 2 →
    ∀ p ∈ T, ∀ q ∈ R, 2 * q ∣ p + 1 → ∀ b ∈ S, b ≠ p → 2 * q ∣ b + 1 →
      (1 + p).factorization q + (1 + b).factorization q = n.factorization q →
      ∀ x ∈ n.primeFactors \ S, ∀ y ∈ n.primeFactors \ S, x ≠ y →
      ∀ U V : Finset ℕ, p ∈ U → b ∈ V → U ⊆ S → V ⊆ S → Disjoint U V →
        (∀ u ∈ U, u ∣ 1 + x ^ n.factorization x ∨ ∃ t ∈ U, u ∣ t + 1) →
        (∀ v ∈ V, v ∣ 1 + y ^ n.factorization y ∨ ∃ t ∈ V, v ∣ t + 1) →
        2 ^ (∑ u ∈ U, (1 + u).factorization 2) * q ^ (1 + p).factorization q <
          2 * ordCompl[2] (1 + x ^ n.factorization x) →
        2 ^ (∑ v ∈ V, (1 + v).factorization 2) * q ^ (1 + b).factorization q <
          2 * ordCompl[2] (1 + y ^ n.factorization y) → q ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max A (max B C), ?_⟩
  rintro n hn S R c T hs hr htwo p hp q hq pd ⟨b, hb, hbp, bd⟩
  by_cases third : ∃ r ∈ n.primeFactors, r ≠ p ∧ r ≠ b ∧ q ∣ 1 + r ^ n.factorization r
  · exact (hA n hn hs hr htwo p hp q hq pd b hb hbp bd third).trans (le_max_left _ _)
  have hpS : p ∈ S := (Finset.mem_filter.mp hp).1
  have hqP := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  have hq2 := (Finset.mem_filter.mp hq).2.1
  have hqOut : q ∉ S := fun hsQ => (Finset.mem_filter.mp hq).2.2 (Finset.mem_filter.mp hsQ).2.2
  have h2P : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have exactQ := two_source_balance hn hq2 hpS hb hbp.symm third
  obtain ⟨x, hx, U, hpU, hUS, hU⟩ := trace_exists hn p hpS
  obtain ⟨y, hy, V, hbV, hVS, hV⟩ := trace_exists hn b hb
  by_cases hxy : x = y
  · subst y
    let W := U ∪ V
    have hpW : p ∈ W := Finset.mem_union_left _ hpU
    have hbW : b ∈ W := Finset.mem_union_right _ hbV
    have hWS : W ⊆ S := Finset.union_subset hUS hVS
    have hW (w : ℕ) (hw : w ∈ W) : w ∣ 1 + x ^ n.factorization x ∨ ∃ t ∈ W, w ∣ t + 1 := by
      rcases Finset.mem_union.mp hw with hw | hw
      · rcases hU w hw with hd | ⟨t, ht, hd⟩
        · exact Or.inl hd
        · exact Or.inr ⟨t, Finset.mem_union_left _ ht, hd⟩
      · rcases hV w hw with hd | ⟨t, ht, hd⟩
        · exact Or.inl hd
        · exact Or.inr ⟨t, Finset.mem_union_right _ ht, hd⟩
    have hpow := power_from_pair hqP hpW hbW hbp.symm
    rw [exactQ] at hpow
    have big := single_root_supply_bound hn h2P hWS hqP hq2 (fun h => hqOut (hWS h))
      (show 0 < 1 + x ^ n.factorization x by positivity) (by simpa [Nat.add_comm] using hW) hpow
    have hxq : x ≠ q := by
      intro hxq
      have card : 2 ≤ W.card := Finset.one_lt_card.mpr ⟨p, hpW, b, hbW, hbp.symm⟩
      have card_le : W.card ≤ ∑ w ∈ W, (1 + w).factorization 2 := by
        calc
          W.card = ∑ _w ∈ W, 1 := by simp
          _ ≤ _ := Finset.sum_le_sum fun w hw => by
            obtain ⟨hwP, hw2, _⟩ := Finset.mem_filter.mp (hWS hw)
            have wo := (Nat.prime_of_mem_primeFactors hwP).odd_of_ne_two hw2
            exact positive_supply Nat.prime_two (by omega) (odd_one.add_odd wo).two_dvd
      have four : 4 ≤ 2 ^ (∑ w ∈ W, (1 + w).factorization 2) :=
        Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) (card.trans card_le)
      have lower := Nat.mul_le_mul_right (q ^ n.factorization q) four
      have positive : 0 < q ^ n.factorization q := pow_pos hqP.pos _
      have upper : ordCompl[2] (1 + q ^ n.factorization q) ≤ 1 + q ^ n.factorization q :=
        Nat.le_of_dvd (by positivity) (Nat.ordCompl_dvd _ _)
      rw [hxq] at big
      omega
    exact (hB n hn hs hr htwo p hp q hq pd b hb hbp bd exactQ x hx hxq W hpW hbW hWS hW big).trans
      ((le_max_left B C).trans (le_max_right A _))
  · have dis := trees_disjoint hn hx hy hxy hUS hVS hU hV
    have bu := single_root_supply_bound hn h2P hUS hqP hq2 (fun h => hqOut (hUS h))
      (show 0 < 1 + x ^ n.factorization x by positivity) (by simpa [Nat.add_comm] using hU)
      (power_from_one hqP hpU)
    have bv := single_root_supply_bound hn h2P hVS hqP hq2 (fun h => hqOut (hVS h))
      (show 0 < 1 + y ^ n.factorization y by positivity) (by simpa [Nat.add_comm] using hV)
      (power_from_one hqP hbV)
    exact (hC n hn hs hr htwo p hp q hq pd b hb hbp bd exactQ x hx y hy hxy
      U V hpU hbV hUS hVS dis hU hV bu bv).trans ((le_max_right B C).trans (le_max_right A _))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
