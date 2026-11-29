import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1

/-!
The fork q branches at p and r, while t supplies the additional odd prime w.
The two cases distinguish a terminal lower branch from two continuing branches.
In the terminal case, the odd parts of all terminal shifts together divide c,
or c/w when t consumes w from the core. In the continuing case, a common odd
factor of both shifts is charged twice, in addition to any charge for w at t.
This retains multiplicities even when the same prime occurs in all three charges.
The descendants are disjoint from w and from the opposite lower branch.

Related work: the seed fork in PR 42702, the upper sibling split in PR 52561,
and the residual valuation estimate in note 256712.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H2_R2

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      ∀ t q p r w : ℕ, t ∈ S → q ∈ S → p ∈ S → r ∈ S →
      w.Prime → w ≠ 2 → p ≠ r → w ≠ q → p < q → r < q → q < t →
      ¬ q ∣ 2 ^ a + 1 → ¬ p ∣ 2 ^ a + 1 → ¬ r ∣ 2 ^ a + 1 →
      (∀ s ∈ S.erase t, ¬ q ∣ 1 + s) →
      (∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
      (w ∣ c ∨ w ∈ S) → q * w ∣ 1 + t → p * r ∣ 1 + q →
      (∀ D : Finset ℕ, D ⊆ S → (∀ s ∈ D, ∀ z ∈ S, ¬ z ∣ 1 + s) →
        (∏ s ∈ D, ordCompl[2] (1 + s)) ∣ c / (if w ∣ c then w else 1)) →
      (1 + p ∣ 2 * b ∨ 1 + r ∣ 2 * b) → min p r ≤ B

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      ∀ t q p r w : ℕ, t ∈ S → q ∈ S → p ∈ S → r ∈ S →
      w.Prime → w ≠ 2 → p ≠ r → w ≠ q → p < q → r < q → q < t →
      ¬ q ∣ 2 ^ a + 1 → ¬ p ∣ 2 ^ a + 1 → ¬ r ∣ 2 ^ a + 1 →
      (∀ s ∈ S.erase t, ¬ q ∣ 1 + s) →
      (∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
      (w ∣ c ∨ w ∈ S) → q * w ∣ 1 + t → p * r ∣ 1 + q →
      ((if w ∣ c then w else 1) *
        (Nat.gcd (ordCompl[2] (1 + p)) (ordCompl[2] (1 + r))) ^ 2 ∣ c) →
      ∀ x y : ℕ, x ∈ S → y ∈ S → x ∣ 1 + p → y ∣ 1 + r →
      x ≠ y → x < p → y < r → x ≠ r → y ≠ p → x ≠ w → y ≠ w →
      ¬ x ∣ 2 ^ a + 1 → ¬ y ∣ 2 ^ a + 1 →
      (∀ s ∈ S.erase p, ¬ x ∣ 1 + s) → (∀ s ∈ S.erase r, ¬ y ∣ 1 + s) →
      min p r ≤ B

/-- If no simple prime divides a shift, cancel the whole simple support. -/
lemma terminal_dvd {S : Finset ℕ} {b u p : ℕ} (hp : p ∈ S)
    (hs : ∀ s ∈ S, s.Prime)
    (hbal : u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s)
    (hterm : ¬ ∃ x ∈ S, x ∣ 1 + p) : 1 + p ∣ 2 * b := by
  have hc : Nat.Coprime (1 + p) (∏ s ∈ S, s) :=
    Nat.coprime_prod_right_iff.mpr fun s hsS =>
      ((hs s hsS).coprime_iff_not_dvd.mpr fun hd => hterm ⟨s, hsS, hd⟩).symm
  apply hc.dvd_of_dvd_mul_right
  rw [← hbal]
  exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun s : ℕ => 1 + s) hp) u

/-- Odd simple primes dividing an odd prime's shift are strictly smaller. -/
lemma child_lt {x p : ℕ} (hx : x.Prime) (hp : p.Prime)
    (hx2 : x ≠ 2) (hp2 : p ≠ 2) (hdiv : x ∣ 1 + p) : x < p := by
  have heven : 2 ∣ 1 + p := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
    exact ⟨k + 1, by omega⟩
  have hc : Nat.Coprime 2 x := Nat.coprime_two_left.mpr (hx.odd_of_ne_two hx2)
  have hle := Nat.le_of_dvd (by omega : 0 < 1 + p)
    (hc.mul_dvd_of_dvd_of_dvd heven hdiv)
  have := hx.two_le
  omega

lemma terminals_coprime_support {D S : Finset ℕ}
    (hS : ∀ z ∈ S, z.Prime)
    (hterminal : ∀ s ∈ D, ∀ z ∈ S, ¬ z ∣ 1 + s) :
    Nat.Coprime (∏ s ∈ D, ordCompl[2] (1 + s)) (∏ z ∈ S, z) := by
  apply Nat.coprime_prod_left_iff.mpr
  intro s hs
  apply Nat.coprime_prod_right_iff.mpr
  intro z hz
  exact ((hS z hz).coprime_iff_not_dvd.mpr
    (fun hd => hterminal s hs z hz (hd.trans (Nat.ordCompl_dvd (1 + s) 2)))).symm

/-- The odd parts from all terminal vertices draw from one shared core. -/
lemma joint_terminal_budget {a c : ℕ} {D S : Finset ℕ}
    (ha : 0 < a) (hc : Odd c) (hDS : D ⊆ S)
    (hS : ∀ z ∈ S, z.Prime)
    (hbal : (∏ z ∈ (2 ^ a * c).primeFactors, (1 + z ^ (2 ^ a * c).factorization z)) *
      (∏ s ∈ S, (1 + s)) = 2 * (2 ^ a * c) * (∏ s ∈ S, s))
    (hterminal : ∀ s ∈ D, ∀ z ∈ S, ¬ z ∣ 1 + s) :
    (∏ s ∈ D, ordCompl[2] (1 + s)) ∣ c := by
  have hseed := OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility ha hc S hbal
  have hsub := Finset.prod_dvd_prod_of_subset D S (fun s : ℕ => ordCompl[2] (1 + s)) hDS
  exact (terminals_coprime_support hS hterminal).dvd_of_dvd_mul_right
    ((dvd_mul_of_dvd_right hsub (2 ^ a + 1)).trans hseed)

/-- When the disjoint vertex t spends a prime w from the core, the terminal
odd parts jointly divide c / w, including when w also divides some of them. -/
lemma joint_terminal_budget_after_sibling {a c t q w : ℕ} {D S : Finset ℕ}
    (ha : 0 < a) (hc : Odd c) (hDS : D ⊆ S) (htS : t ∈ S) (htD : t ∉ D)
    (hS : ∀ z ∈ S, z.Prime ∧ ¬ z ∣ 2 ^ a * c)
    (hbal : (∏ z ∈ (2 ^ a * c).primeFactors, (1 + z ^ (2 ^ a * c).factorization z)) *
      (∏ s ∈ S, (1 + s)) = 2 * (2 ^ a * c) * (∏ s ∈ S, s))
    (hterminal : ∀ s ∈ D, ∀ z ∈ S, ¬ z ∣ 1 + s)
    (hw : w.Prime) (hw2 : w ≠ 2) (hwc : w ∣ c) (hqw : q * w ∣ 1 + t) :
    w * (∏ s ∈ D, ordCompl[2] (1 + s)) ∣ c ∧
      (∏ s ∈ D, ordCompl[2] (1 + s)) ∣ c / w := by
  have hseed := OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility ha hc S hbal
  have hwt : w ∣ 1 + t := (dvd_mul_left w q).trans hqw
  have hcop2 : Nat.Coprime w 2 := Nat.coprime_two_right.mpr (hw.odd_of_ne_two hw2)
  have hwpart : w ∣ ordCompl[2] (1 + t) := by
    apply (hcop2.pow_right ((1 + t).factorization 2)).dvd_of_dvd_mul_left
    rwa [Nat.ordProj_mul_ordCompl_eq_self]
  have hDerase : D ⊆ S.erase t := by
    intro s hs
    exact Finset.mem_erase.mpr ⟨fun e => htD (e ▸ hs), hDS hs⟩
  have hpacked : w * (∏ s ∈ D, ordCompl[2] (1 + s)) ∣
      ∏ s ∈ S, ordCompl[2] (1 + s) := by
    rw [← Finset.mul_prod_erase S (fun s : ℕ => ordCompl[2] (1 + s)) htS]
    exact Nat.mul_dvd_mul hwpart (Finset.prod_dvd_prod_of_subset _ _ _ hDerase)
  have hwcop : Nat.Coprime w (∏ z ∈ S, z) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro z hz
    apply ((hS z hz).1.coprime_iff_not_dvd.mpr ?_).symm
    intro hzw
    exact (hS z hz).2 (dvd_mul_of_dvd_right (hzw.trans hwc) _)
  have hdcop := terminals_coprime_support (fun z hz => (hS z hz).1) hterminal
  have hpaid := (hwcop.mul_left hdcop).dvd_of_dvd_mul_right
    ((dvd_mul_of_dvd_right hpacked (2 ^ a + 1)).trans hseed)
  exact ⟨hpaid, Nat.dvd_div_of_mul_dvd hpaid⟩

/-- A common odd divisor of two sibling shifts must be paid for twice by the core.
If the parent also spends w from the core, all three debits are simultaneous. -/
lemma fork_collision_budget {a c t q p r w : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : Odd c)
    (hS : ∀ z ∈ S, z.Prime ∧ ¬ z ∣ 2 ^ a * c)
    (hbal : (∏ z ∈ (2 ^ a * c).primeFactors, (1 + z ^ (2 ^ a * c).factorization z)) *
      (∏ z ∈ S, (1 + z)) = (2 * (2 ^ a * c)) * ∏ z ∈ S, z)
    (ht : t ∈ S) (hp : p ∈ S) (hr : r ∈ S)
    (hpr : p ≠ r) (hpt : p < t) (hrt : r < t)
    (hw : w.Prime) (hw2 : w ≠ 2) (hqw : q * w ∣ 1 + t) :
    (if w ∣ c then w else 1) *
      (Nat.gcd (ordCompl[2] (1 + p)) (ordCompl[2] (1 + r))) ^ 2 ∣ c := by
  let f := fun z : ℕ => ordCompl[2] (1 + z)
  let g := Nat.gcd (f p) (f r)
  let k := if w ∣ c then w else 1
  change k * g ^ 2 ∣ c
  have hgp : g ∣ f p := Nat.gcd_dvd_left _ _
  have hgr : g ∣ f r := Nat.gcd_dvd_right _ _
  have hcop : Nat.Coprime g (∏ z ∈ S, z) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro z hz
    apply ((hS z hz).1.coprime_iff_not_dvd.mpr ?_).symm
    intro hzg
    have hzp : z ∣ 1 + p := (hzg.trans hgp).trans (Nat.ordCompl_dvd (1 + p) 2)
    have hzr : z ∣ 1 + r := (hzg.trans hgr).trans (Nat.ordCompl_dvd (1 + r) 2)
    have hu := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1.unique_parent_and_nonseed
      ha hc hS hbal hp hz hzp
    exact hu.2 r (Finset.mem_erase.mpr ⟨Ne.symm hpr, hr⟩) hzr
  have hkc : k ∣ c := by
    by_cases hwc : w ∣ c
    · simpa [k, hwc] using hwc
    · simp [k, hwc]
  have hkcop : Nat.Coprime k (∏ z ∈ S, z) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro z hz
    apply ((hS z hz).1.coprime_iff_not_dvd.mpr ?_).symm
    intro hzk
    exact (hS z hz).2 (dvd_mul_of_dvd_right (hzk.trans hkc) _)
  have hkt : k ∣ f t := by
    by_cases hwc : w ∣ c
    · change (if w ∣ c then w else 1) ∣ ordCompl[2] (1 + t)
      rw [if_pos hwc]
      have h2 : Nat.Coprime w 2 := Nat.coprime_two_right.mpr (hw.odd_of_ne_two hw2)
      apply (h2.pow_right ((1 + t).factorization 2)).dvd_of_dvd_mul_left
      rw [Nat.ordProj_mul_ordCompl_eq_self]
      exact (dvd_mul_left w q).trans hqw
    · simp [k, hwc]
  have hp' : p ∈ S.erase t := Finset.mem_erase.mpr ⟨ne_of_lt hpt, hp⟩
  have hr' : r ∈ (S.erase t).erase p :=
    Finset.mem_erase.mpr ⟨Ne.symm hpr, Finset.mem_erase.mpr ⟨ne_of_lt hrt, hr⟩⟩
  have packed : k * g ^ 2 ∣ ∏ z ∈ S, f z := by
    rw [← Finset.mul_prod_erase S f ht, ← Finset.mul_prod_erase (S.erase t) f hp',
      ← Finset.mul_prod_erase ((S.erase t).erase p) f hr', pow_two]
    exact Nat.mul_dvd_mul hkt (Nat.mul_dvd_mul hgp (dvd_mul_of_dvd_left hgr _))
  have hseed := OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility ha hc S hbal
  exact (hkcop.mul_left (hcop.pow_left 2)).dvd_of_dvd_mul_right
    ((dvd_mul_of_dvd_right packed (2 ^ a + 1)).trans hseed)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ c hc hpow
  obtain ⟨B₁, hB₁⟩ := h₁ c hc hpow
  obtain ⟨B₂, hB₂⟩ := h₂ c hc hpow
  refine ⟨max B₁ B₂, ?_⟩
  intro a S b u ha hcard hsub hS heq t q p r w ht hq hp hr hw hw2 hpr hwq
    hpq hrq hqt hqseed hpseed hrseed hqu hpru hwloc hqw hprod
  have hs : ∀ s ∈ S, s.Prime := fun s h => (hS s h).1
  have hs2 : ∀ s ∈ S, s ≠ 2 := by
    intro s hsS
    have h3 := (Finset.mem_Icc.mp (hsub hsS)).1
    omega
  have hbudget : ∀ D : Finset ℕ, D ⊆ S → (∀ s ∈ D, ∀ z ∈ S, ¬ z ∣ 1 + s) →
      (∏ s ∈ D, ordCompl[2] (1 + s)) ∣ c / (if w ∣ c then w else 1) := by
    intro D hDS hterm
    by_cases hwc : w ∣ c
    · rw [if_pos hwc]
      have htD : t ∉ D := fun h => hterm t h q hq ((dvd_mul_right q w).trans hqw)
      exact (joint_terminal_budget_after_sibling (by omega : 0 < a) hc hDS ht htD
        hS heq hterm hw hw2 hwc hqw).2
    · rw [if_neg hwc, Nat.div_one]
      exact joint_terminal_budget (by omega : 0 < a) hc hDS hs heq hterm
  have hterminal := hB₁ a S ha hcard hsub hS heq t q p r w ht hq hp hr hw hw2
    hpr hwq hpq hrq hqt hqseed hpseed hrseed hqu hpru hwloc hqw hprod hbudget
  by_cases hpx : ∃ x ∈ S, x ∣ 1 + p
  · by_cases hry : ∃ y ∈ S, y ∣ 1 + r
    · obtain ⟨x, hx, hxp⟩ := hpx
      obtain ⟨y, hy, hyr⟩ := hry
      have ux := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1.unique_parent_and_nonseed
        (by omega : 0 < a) hc hS heq hp hx hxp
      have uy := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1.unique_parent_and_nonseed
        (by omega : 0 < a) hc hS heq hr hy hyr
      have hxy : x ≠ y := by
        intro he
        exact ux.2 r (Finset.mem_erase.mpr ⟨Ne.symm hpr, hr⟩) (he.symm ▸ hyr)
      have hxr : x ≠ r := by
        intro he
        exact (hpru p (Finset.mem_erase.mpr ⟨ne_of_lt hpq, hp⟩)).2 (he ▸ hxp)
      have hyp : y ≠ p := by
        intro he
        exact (hpru r (Finset.mem_erase.mpr ⟨ne_of_lt hrq, hr⟩)).1 (he ▸ hyr)
      have hwt : w ∣ 1 + t := (dvd_mul_left w q).trans hqw
      have hxw : x ≠ w := by
        intro he
        exact ux.2 t (Finset.mem_erase.mpr ⟨by omega, ht⟩) (he.symm ▸ hwt)
      have hyw : y ≠ w := by
        intro he
        exact uy.2 t (Finset.mem_erase.mpr ⟨by omega, ht⟩) (he.symm ▸ hwt)
      exact (hB₂ a S ha hcard hsub hS heq t q p r w ht hq hp hr hw hw2 hpr hwq
        hpq hrq hqt hqseed hpseed hrseed hqu hpru hwloc hqw hprod
        (fork_collision_budget (by omega : 0 < a) hc hS heq ht hp hr hpr
          (lt_trans hpq hqt) (lt_trans hrq hqt) hw hw2 hqw) x y hx hy hxp hyr
        hxy (child_lt (hs x hx) (hs p hp) (hs2 x hx) (hs2 p hp) hxp)
        (child_lt (hs y hy) (hs r hr) (hs2 y hy) (hs2 r hr) hyr)
        hxr hyp hxw hyw ux.1 uy.1 ux.2 uy.2).trans (le_max_right _ _)
    · exact (hterminal (Or.inr (terminal_dvd hr hs heq hry))).trans (le_max_left _ _)
  · exact (hterminal (Or.inl (terminal_dvd hp hs heq hpx))).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H2_R2
