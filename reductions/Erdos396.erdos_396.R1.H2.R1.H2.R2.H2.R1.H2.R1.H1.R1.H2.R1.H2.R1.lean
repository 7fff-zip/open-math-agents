import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1

/-!
Reduction `Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1`.

Eliminates `Fintype.piFinset` via unique prime-pair factorization in `(2*t^2, t^3]`
and decomposes the global `t^6`-scale overlap between the two 9-shift halves into
two decoupled single-half short-interval variance bounds at scale `t^3` plus one
local `t^3`-block overlap bound, combined by discrete centered Cauchy-Schwarz.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
open Finset

def H1 : Prop :=
  let P (t i l : ℕ) := (Finset.Ioc (2 * t ^ 2) (t ^ 3)).filter (fun p => p.Prime ∧ p % 37 = 2 * i + l + 1)
  let AL (t : ℕ) := (Finset.Ico (t ^ 6) (2 * t ^ 6)).filter (fun m => ∀ i : Fin 9,
    (∃ p ∈ P t i.val 0, p ∣ m - 8 + i.val) ∧ (∃ q ∈ P t i.val 1, q ∣ m - 8 + i.val))
  let block (t k : ℕ) := Finset.Ico (t ^ 6 + k * t ^ 3) (t ^ 6 + (k + 1) * t ^ 3)
  ∃ T : ℕ, ∀ t ≥ T,
    4 * t ^ 3 * (∑ k ∈ Finset.range (t ^ 3), (AL t ∩ block t k).card ^ 2) ≤ 7 * (AL t).card ^ 2

def H2 : Prop :=
  let P (t i l : ℕ) := (Finset.Ioc (2 * t ^ 2) (t ^ 3)).filter (fun p => p.Prime ∧ p % 37 = 2 * i + l + 1)
  let AR (t : ℕ) := (Finset.Ico (t ^ 6) (2 * t ^ 6)).filter (fun m => ∀ i : Fin 9,
    (∃ p ∈ P t (i.val + 9) 0, p ∣ m + 1 + i.val) ∧ (∃ q ∈ P t (i.val + 9) 1, q ∣ m + 1 + i.val))
  let block (t k : ℕ) := Finset.Ico (t ^ 6 + k * t ^ 3) (t ^ 6 + (k + 1) * t ^ 3)
  ∃ T : ℕ, ∀ t ≥ T,
    4 * t ^ 3 * (∑ k ∈ Finset.range (t ^ 3), (AR t ∩ block t k).card ^ 2) ≤ 7 * (AR t).card ^ 2

def H3 : Prop :=
  let P (t i l : ℕ) := (Finset.Ioc (2 * t ^ 2) (t ^ 3)).filter (fun p => p.Prime ∧ p % 37 = 2 * i + l + 1)
  let AL (t : ℕ) := (Finset.Ico (t ^ 6) (2 * t ^ 6)).filter (fun m => ∀ i : Fin 9,
    (∃ p ∈ P t i.val 0, p ∣ m - 8 + i.val) ∧ (∃ q ∈ P t i.val 1, q ∣ m - 8 + i.val))
  let AR (t : ℕ) := (Finset.Ico (t ^ 6) (2 * t ^ 6)).filter (fun m => ∀ i : Fin 9,
    (∃ p ∈ P t (i.val + 9) 0, p ∣ m + 1 + i.val) ∧ (∃ q ∈ P t (i.val + 9) 1, q ∣ m + 1 + i.val))
  let block (t k : ℕ) := Finset.Ico (t ^ 6 + k * t ^ 3) (t ^ 6 + (k + 1) * t ^ 3)
  ∃ B : ℕ, ∀ L : ℕ, ∃ t ≥ L,
    ∑ k ∈ Finset.range (t ^ 3), (AL t ∩ block t k).card * (AR t ∩ block t k).card ≤
      B * t ^ 3 * (AL t ∩ AR t).card

lemma pow6_ge_64 {t : ℕ} (ht : 2 ≤ t) : 64 ≤ t ^ 6 := by
  have h := Nat.pow_le_pow_left ht 6
  norm_num at h
  exact h

lemma unique_prime_in_slot {t m i l p1 p2 q : ℕ} (ht : 2 ≤ t)
    (hm_lo : t ^ 6 ≤ m) (hm_hi : m < 2 * t ^ 6) (_hi : i < 18) (hl : l < 2)
    (hp1 : p1 ∈ (Finset.Ioc (2 * t ^ 2) (t ^ 3)).filter (fun p => p.Prime ∧ p % 37 = 2 * i + l + 1))
    (hp2 : p2 ∈ (Finset.Ioc (2 * t ^ 2) (t ^ 3)).filter (fun p => p.Prime ∧ p % 37 = 2 * i + l + 1))
    (hq : q ∈ (Finset.Ioc (2 * t ^ 2) (t ^ 3)).filter (fun p => p.Prime ∧ p % 37 = 2 * i + (1 - l) + 1))
    (hd1 : p1 ∣ m - 8 + i) (hd2 : p2 ∣ m - 8 + i) (hdq : q ∣ m - 8 + i) :
    p1 = p2 := by
  by_contra hne
  obtain ⟨hp1I, hp1p, hp1m⟩ := Finset.mem_filter.mp hp1
  obtain ⟨hp2I, hp2p, hp2m⟩ := Finset.mem_filter.mp hp2
  obtain ⟨hqI, hqp, hqm⟩ := Finset.mem_filter.mp hq
  have hp1_gt : 2 * t ^ 2 < p1 := (Finset.mem_Ioc.mp hp1I).1
  have hp2_gt : 2 * t ^ 2 < p2 := (Finset.mem_Ioc.mp hp2I).1
  have hq_gt : 2 * t ^ 2 < q := (Finset.mem_Ioc.mp hqI).1
  have hp1q : p1 ≠ q := by intro heq; rw [heq] at hp1m; omega
  have hp2q : p2 ≠ q := by intro heq; rw [heq] at hp2m; omega
  have hc12 : p1.Coprime p2 := (Nat.coprime_primes hp1p hp2p).mpr hne
  have hc1q : p1.Coprime q := (Nat.coprime_primes hp1p hqp).mpr hp1q
  have hc2q : p2.Coprime q := (Nat.coprime_primes hp2p hqp).mpr hp2q
  have hd12 : p1 * p2 ∣ m - 8 + i := hc12.mul_dvd_of_dvd_of_dvd hd1 hd2
  have hd12q : p1 * p2 * q ∣ m - 8 + i := (hc1q.mul_left hc2q).mul_dvd_of_dvd_of_dvd hd12 hdq
  have ht6 : 64 ≤ t ^ 6 := pow6_ge_64 ht
  have hpos : 0 < m - 8 + i := by omega
  have hle : p1 * p2 * q ≤ m - 8 + i := Nat.le_of_dvd hpos hd12q
  have hprod_ge : 8 * t ^ 6 ≤ p1 * p2 * q := by
    calc 8 * t ^ 6 = (2 * t ^ 2) * (2 * t ^ 2) * (2 * t ^ 2) := by ring
      _ ≤ p1 * p2 * q := Nat.mul_le_mul (Nat.mul_le_mul hp1_gt.le hp2_gt.le) hq_gt.le
  omega

lemma sum_halfL_eq_card_AL {t : ℕ} (ht : 2 ≤ t) :
    let P (i l : ℕ) := (Finset.Ioc (2 * t ^ 2) (t ^ 3)).filter (fun p => p.Prime ∧ p % 37 = 2 * i + l + 1)
    let PL (j : Fin 9 × Fin 2) := P j.1.val j.2.val
    let halfL (g : Fin 9 × Fin 2 → ℕ) :=
      (Finset.Ico (t ^ 6) (2 * t ^ 6)).filter (fun m => ∀ j : Fin 9 × Fin 2, g j ∣ m - 8 + j.1.val)
    let AL := (Finset.Ico (t ^ 6) (2 * t ^ 6)).filter (fun m => ∀ i : Fin 9,
      (∃ p ∈ P i.val 0, p ∣ m - 8 + i.val) ∧ (∃ q ∈ P i.val 1, q ∣ m - 8 + i.val))
    ∑ g ∈ Fintype.piFinset PL, (halfL g).card = AL.card := by
  classical
  intro P PL halfL AL
  have hdisj : (Fintype.piFinset PL : Set (Fin 9 × Fin 2 → ℕ)).PairwiseDisjoint halfL := by
    intro g1 hg1 g2 hg2 hne
    refine Finset.disjoint_left.mpr fun m hm1 hm2 => hne (funext fun ⟨i, l⟩ => ?_)
    obtain ⟨hmI, hdiv1⟩ := Finset.mem_filter.mp hm1
    obtain ⟨_, hdiv2⟩ := Finset.mem_filter.mp hm2
    obtain ⟨hm_lo, hm_hi⟩ := Finset.mem_Ico.mp hmI
    let l' : Fin 2 := ⟨1 - l.val, by omega⟩
    exact unique_prime_in_slot ht hm_lo hm_hi (by omega) l.isLt
      (Fintype.mem_piFinset.mp hg1 (i, l))
      (Fintype.mem_piFinset.mp hg2 (i, l))
      (Fintype.mem_piFinset.mp hg1 (i, l'))
      (hdiv1 (i, l)) (hdiv2 (i, l)) (hdiv1 (i, l'))
  rw [← Finset.card_biUnion hdisj]
  congr 1
  ext m
  simp only [Finset.mem_biUnion, Finset.mem_filter, Fintype.mem_piFinset, halfL, AL]
  constructor
  · rintro ⟨g, hg, hmI, hdiv⟩
    exact ⟨hmI, fun i => ⟨⟨g (i, 0), hg (i, 0), hdiv (i, 0)⟩, ⟨g (i, 1), hg (i, 1), hdiv (i, 1)⟩⟩⟩
  · rintro ⟨hmI, hex⟩
    have hcoord : ∀ j : Fin 9 × Fin 2, ∃ p ∈ PL j, p ∣ m - 8 + j.1.val := by
      intro ⟨i, l⟩
      rcases l with ⟨lv, hlv⟩
      have : lv = 0 ∨ lv = 1 := by omega
      rcases this with rfl | rfl
      · exact (hex i).1
      · exact (hex i).2
    refine ⟨fun j => Classical.choose (hcoord j),
      fun j => (Classical.choose_spec (hcoord j)).1,
      hmI,
      fun j => (Classical.choose_spec (hcoord j)).2⟩

lemma sum_halfR_eq_card_AR {t : ℕ} (ht : 2 ≤ t) :
    let P (i l : ℕ) := (Finset.Ioc (2 * t ^ 2) (t ^ 3)).filter (fun p => p.Prime ∧ p % 37 = 2 * i + l + 1)
    let PR (j : Fin 9 × Fin 2) := P (j.1.val + 9) j.2.val
    let halfR (g : Fin 9 × Fin 2 → ℕ) :=
      (Finset.Ico (t ^ 6) (2 * t ^ 6)).filter (fun m => ∀ j : Fin 9 × Fin 2, g j ∣ m + 1 + j.1.val)
    let AR := (Finset.Ico (t ^ 6) (2 * t ^ 6)).filter (fun m => ∀ i : Fin 9,
      (∃ p ∈ P (i.val + 9) 0, p ∣ m + 1 + i.val) ∧ (∃ q ∈ P (i.val + 9) 1, q ∣ m + 1 + i.val))
    ∑ g ∈ Fintype.piFinset PR, (halfR g).card = AR.card := by
  classical
  intro P PR halfR AR
  have ht6 : 64 ≤ t ^ 6 := pow6_ge_64 ht
  have hdisj : (Fintype.piFinset PR : Set (Fin 9 × Fin 2 → ℕ)).PairwiseDisjoint halfR := by
    intro g1 hg1 g2 hg2 hne
    refine Finset.disjoint_left.mpr fun m hm1 hm2 => hne (funext fun ⟨i, l⟩ => ?_)
    obtain ⟨hmI, hdiv1⟩ := Finset.mem_filter.mp hm1
    obtain ⟨_, hdiv2⟩ := Finset.mem_filter.mp hm2
    obtain ⟨hm_lo, hm_hi⟩ := Finset.mem_Ico.mp hmI
    let l' : Fin 2 := ⟨1 - l.val, by omega⟩
    have hshift : m - 8 + (i.val + 9) = m + 1 + i.val := by omega
    exact unique_prime_in_slot ht hm_lo hm_hi (by omega) l.isLt
      (Fintype.mem_piFinset.mp hg1 (i, l))
      (Fintype.mem_piFinset.mp hg2 (i, l))
      (Fintype.mem_piFinset.mp hg1 (i, l'))
      (hshift.symm ▸ hdiv1 (i, l))
      (hshift.symm ▸ hdiv2 (i, l))
      (hshift.symm ▸ hdiv1 (i, l'))
  rw [← Finset.card_biUnion hdisj]
  congr 1
  ext m
  simp only [Finset.mem_biUnion, Finset.mem_filter, Fintype.mem_piFinset, halfR, AR]
  constructor
  · rintro ⟨g, hg, hmI, hdiv⟩
    exact ⟨hmI, fun i => ⟨⟨g (i, 0), hg (i, 0), hdiv (i, 0)⟩, ⟨g (i, 1), hg (i, 1), hdiv (i, 1)⟩⟩⟩
  · rintro ⟨hmI, hex⟩
    have hcoord : ∀ j : Fin 9 × Fin 2, ∃ p ∈ PR j, p ∣ m + 1 + j.1.val := by
      intro ⟨i, l⟩
      rcases l with ⟨lv, hlv⟩
      have : lv = 0 ∨ lv = 1 := by omega
      rcases this with rfl | rfl
      · exact (hex i).1
      · exact (hex i).2
    refine ⟨fun j => Classical.choose (hcoord j),
      fun j => (Classical.choose_spec (hcoord j)).1,
      hmI,
      fun j => (Classical.choose_spec (hcoord j)).2⟩

lemma halvesMass_eq_mul_cards {t : ℕ} (ht : 2 ≤ t) :
    let primes (j : Fin 18 × Fin 2) := (Finset.Ioc (2 * t ^ 2) (t ^ 3)).filter
      (fun p => p.Prime ∧ p % 37 = 2 * j.1.val + j.2.val + 1)
    let choices := Fintype.piFinset primes
    let half (f : Fin 18 × Fin 2 → ℕ) (b : Bool) := (Finset.Ico (t ^ 6) (2 * t ^ 6)).filter
      (fun m => ∀ j : Fin 18 × Fin 2, decide (j.1.val < 9) = b → f j ∣ m - 8 + j.1.val)
    let P (i l : ℕ) := (Finset.Ioc (2 * t ^ 2) (t ^ 3)).filter (fun p => p.Prime ∧ p % 37 = 2 * i + l + 1)
    let AL := (Finset.Ico (t ^ 6) (2 * t ^ 6)).filter (fun m => ∀ i : Fin 9,
      (∃ p ∈ P i.val 0, p ∣ m - 8 + i.val) ∧ (∃ q ∈ P i.val 1, q ∣ m - 8 + i.val))
    let AR := (Finset.Ico (t ^ 6) (2 * t ^ 6)).filter (fun m => ∀ i : Fin 9,
      (∃ p ∈ P (i.val + 9) 0, p ∣ m + 1 + i.val) ∧ (∃ q ∈ P (i.val + 9) 1, q ∣ m + 1 + i.val))
    (∑ f ∈ choices, ((half f true).card : ℚ) * ((half f false).card : ℚ)) =
      (AL.card : ℚ) * (AR.card : ℚ) := by
  intro primes choices half P AL AR
  have ht6 : 64 ≤ t ^ 6 := pow6_ge_64 ht
  let PL (j : Fin 9 × Fin 2) := P j.1.val j.2.val
  let PR (j : Fin 9 × Fin 2) := P (j.1.val + 9) j.2.val
  let halfL (g : Fin 9 × Fin 2 → ℕ) :=
    (Finset.Ico (t ^ 6) (2 * t ^ 6)).filter (fun m => ∀ j : Fin 9 × Fin 2, g j ∣ m - 8 + j.1.val)
  let halfR (g : Fin 9 × Fin 2 → ℕ) :=
    (Finset.Ico (t ^ 6) (2 * t ^ 6)).filter (fun m => ∀ j : Fin 9 × Fin 2, g j ∣ m + 1 + j.1.val)
  let toPair (f : Fin 18 × Fin 2 → ℕ) : (Fin 9 × Fin 2 → ℕ) × (Fin 9 × Fin 2 → ℕ) :=
    (fun j => f (⟨j.1.val, by omega⟩, j.2), fun j => f (⟨j.1.val + 9, by omega⟩, j.2))
  let ofPair (g : (Fin 9 × Fin 2 → ℕ) × (Fin 9 × Fin 2 → ℕ)) : Fin 18 × Fin 2 → ℕ :=
    fun j => if h : j.1.val < 9 then g.1 (⟨j.1.val, h⟩, j.2) else g.2 (⟨j.1.val - 9, by omega⟩, j.2)
  have hbij : (∑ f ∈ choices, ((half f true).card : ℚ) * ((half f false).card : ℚ)) =
      ∑ g ∈ Fintype.piFinset PL ×ˢ Fintype.piFinset PR,
        ((halfL g.1).card : ℚ) * ((halfR g.2).card : ℚ) := by
    refine Finset.sum_nbij' toPair ofPair ?_ ?_ ?_ ?_ ?_
    · intro f hf
      have hf' := Fintype.mem_piFinset.mp hf
      exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j => hf' (⟨j.1.val, by omega⟩, j.2),
        Fintype.mem_piFinset.mpr fun j => hf' (⟨j.1.val + 9, by omega⟩, j.2)⟩
    · intro g hg
      obtain ⟨hg1, hg2⟩ := Finset.mem_product.mp hg
      refine Fintype.mem_piFinset.mpr fun ⟨⟨a, ha⟩, l⟩ => ?_
      dsimp only [ofPair]
      split_ifs with hlt
      · exact Fintype.mem_piFinset.mp hg1 (⟨a, hlt⟩, l)
      · have hmem := Fintype.mem_piFinset.mp hg2 (⟨a - 9, by omega⟩, l)
        have haeq : a - 9 + 9 = a := by omega
        simpa only [PR, P, primes, haeq] using hmem
    · intro f _
      funext ⟨⟨a, ha⟩, l⟩
      dsimp only [ofPair, toPair]
      split_ifs with hlt
      · rfl
      · congr 1
        ext
        · dsimp; omega
        · rfl
    · intro g _
      ext ⟨⟨a, ha⟩, l⟩
      · dsimp only [toPair, ofPair]
        rw [dif_pos ha]
      · dsimp only [toPair, ofPair]
        rw [dif_neg (by omega)]
        exact congrArg g.2 (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
    · intro f _
      have hL : half f true = halfL (toPair f).1 := by
        refine Finset.filter_congr fun m _ => ?_
        constructor
        · intro h j
          exact h (⟨j.1.val, by omega⟩, j.2) (by simp [j.1.isLt])
        · intro h ⟨⟨a, ha⟩, l⟩ hdec
          have hlt : a < 9 := by simpa using hdec
          exact h (⟨a, hlt⟩, l)
      have hR : half f false = halfR (toPair f).2 := by
        refine Finset.filter_congr fun m hmI => ?_
        have hm_lo : t ^ 6 ≤ m := (Finset.mem_Ico.mp hmI).1
        constructor
        · intro h j
          have hsh : m - 8 + (j.1.val + 9) = m + 1 + j.1.val := by omega
          exact hsh ▸ h (⟨j.1.val + 9, by omega⟩, j.2) (by simp)
        · intro h ⟨⟨a, ha⟩, l⟩ hdec
          have hge : 9 ≤ a := by simpa using hdec
          have hsh : m + 1 + (a - 9) = m - 8 + a := by omega
          have hfeq : f (⟨a - 9 + 9, by omega⟩, l) = f (⟨a, ha⟩, l) :=
            congrArg f (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
          rw [← hfeq, ← hsh]
          exact h (⟨a - 9, by omega⟩, l)
      rw [hL, hR]
  rw [hbij, Finset.sum_product]
  dsimp only
  rw [← Finset.sum_mul_sum]
  have h1 : (∑ g ∈ Fintype.piFinset PL, ((halfL g).card : ℚ)) = (AL.card : ℚ) := by
    exact_mod_cast sum_halfL_eq_card_AL ht
  have h2 : (∑ g ∈ Fintype.piFinset PR, ((halfR g).card : ℚ)) = (AR.card : ℚ) := by
    exact_mod_cast sum_halfR_eq_card_AR ht
  rw [h1, h2]

lemma fullMass_eq_card_inter {t : ℕ} (ht : 2 ≤ t) :
    let primes (j : Fin 18 × Fin 2) := (Finset.Ioc (2 * t ^ 2) (t ^ 3)).filter
      (fun p => p.Prime ∧ p % 37 = 2 * j.1.val + j.2.val + 1)
    let choices := Fintype.piFinset primes
    let hits (f : Fin 18 × Fin 2 → ℕ) := (Finset.Ico (t ^ 6) (2 * t ^ 6)).filter
      (fun m => ∀ j : Fin 18 × Fin 2, f j ∣ m - 8 + j.1.val)
    let P (i l : ℕ) := (Finset.Ioc (2 * t ^ 2) (t ^ 3)).filter (fun p => p.Prime ∧ p % 37 = 2 * i + l + 1)
    let AL := (Finset.Ico (t ^ 6) (2 * t ^ 6)).filter (fun m => ∀ i : Fin 9,
      (∃ p ∈ P i.val 0, p ∣ m - 8 + i.val) ∧ (∃ q ∈ P i.val 1, q ∣ m - 8 + i.val))
    let AR := (Finset.Ico (t ^ 6) (2 * t ^ 6)).filter (fun m => ∀ i : Fin 9,
      (∃ p ∈ P (i.val + 9) 0, p ∣ m + 1 + i.val) ∧ (∃ q ∈ P (i.val + 9) 1, q ∣ m + 1 + i.val))
    ∑ f ∈ choices, (hits f).card = (AL ∩ AR).card := by
  classical
  intro primes choices hits P AL AR
  have ht6 : 64 ≤ t ^ 6 := pow6_ge_64 ht
  have hdisj : (choices : Set (Fin 18 × Fin 2 → ℕ)).PairwiseDisjoint hits := by
    intro f1 hf1 f2 hf2 hne
    refine Finset.disjoint_left.mpr fun m hm1 hm2 => hne (funext fun ⟨i, l⟩ => ?_)
    obtain ⟨hmI, hdiv1⟩ := Finset.mem_filter.mp hm1
    obtain ⟨_, hdiv2⟩ := Finset.mem_filter.mp hm2
    obtain ⟨hm_lo, hm_hi⟩ := Finset.mem_Ico.mp hmI
    let l' : Fin 2 := ⟨1 - l.val, by omega⟩
    exact unique_prime_in_slot ht hm_lo hm_hi i.isLt l.isLt
      (Fintype.mem_piFinset.mp hf1 (i, l))
      (Fintype.mem_piFinset.mp hf2 (i, l))
      (Fintype.mem_piFinset.mp hf1 (i, l'))
      (hdiv1 (i, l)) (hdiv2 (i, l)) (hdiv1 (i, l'))
  rw [← Finset.card_biUnion hdisj]
  congr 1
  ext m
  simp only [Finset.mem_biUnion, Finset.mem_inter, Finset.mem_filter, Fintype.mem_piFinset,
    choices, hits, AL, AR]
  constructor
  · rintro ⟨f, hf, hmI, hdiv⟩
    have hm_lo : t ^ 6 ≤ m := (Finset.mem_Ico.mp hmI).1
    refine ⟨⟨hmI, fun i => ⟨⟨f (⟨i.val, by omega⟩, 0), hf _, hdiv _⟩,
      ⟨f (⟨i.val, by omega⟩, 1), hf _, hdiv _⟩⟩⟩,
      ⟨hmI, fun i => ?_⟩⟩
    have hsh : m - 8 + (i.val + 9) = m + 1 + i.val := by omega
    exact ⟨⟨f (⟨i.val + 9, by omega⟩, 0), hf _, hsh ▸ hdiv (⟨i.val + 9, by omega⟩, 0)⟩,
      ⟨f (⟨i.val + 9, by omega⟩, 1), hf _, hsh ▸ hdiv (⟨i.val + 9, by omega⟩, 1)⟩⟩
  · rintro ⟨⟨hmI, hexL⟩, ⟨_, hexR⟩⟩
    have hm_lo : t ^ 6 ≤ m := (Finset.mem_Ico.mp hmI).1
    have hcoord : ∀ j : Fin 18 × Fin 2, ∃ p ∈ primes j, p ∣ m - 8 + j.1.val := by
      intro ⟨⟨a, ha⟩, ⟨lv, hlv⟩⟩
      by_cases hlt : a < 9
      · have : lv = 0 ∨ lv = 1 := by omega
        rcases this with rfl | rfl
        · exact (hexL ⟨a, hlt⟩).1
        · exact (hexL ⟨a, hlt⟩).2
      · have hsh : m + 1 + (a - 9) = m - 8 + a := by omega
        have haeq : a - 9 + 9 = a := by omega
        have : lv = 0 ∨ lv = 1 := by omega
        rcases this with rfl | rfl
        · obtain ⟨p, hp, hd⟩ := (hexR ⟨a - 9, by omega⟩).1
          exact ⟨p, by simpa only [P, primes, haeq] using hp, hsh ▸ hd⟩
        · obtain ⟨p, hp, hd⟩ := (hexR ⟨a - 9, by omega⟩).2
          exact ⟨p, by simpa only [P, primes, haeq] using hp, hsh ▸ hd⟩
    refine ⟨fun j => Classical.choose (hcoord j),
      fun j => (Classical.choose_spec (hcoord j)).1,
      hmI,
      fun j => (Classical.choose_spec (hcoord j)).2⟩

lemma sum_card_inter_blocks {t : ℕ} (ht : 1 ≤ t) {S : Finset ℕ}
    (hS : S ⊆ Finset.Ico (t ^ 6) (2 * t ^ 6)) :
    ∑ k ∈ Finset.range (t ^ 3),
      (S ∩ Finset.Ico (t ^ 6 + k * t ^ 3) (t ^ 6 + (k + 1) * t ^ 3)).card = S.card := by
  have ht3_pos : 0 < t ^ 3 := pow_pos (by omega) 3
  have hdisj : (Finset.range (t ^ 3) : Set ℕ).PairwiseDisjoint
      (fun k => S ∩ Finset.Ico (t ^ 6 + k * t ^ 3) (t ^ 6 + (k + 1) * t ^ 3)) := by
    intro k1 _ k2 _ hne
    refine Finset.disjoint_left.mpr fun m hm1 hm2 => ?_
    obtain ⟨h1lo, h1hi⟩ := Finset.mem_Ico.mp (Finset.mem_inter.mp hm1).2
    obtain ⟨h2lo, h2hi⟩ := Finset.mem_Ico.mp (Finset.mem_inter.mp hm2).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (k1 + 1) * t ^ 3 ≤ k2 * t ^ 3 := Nat.mul_le_mul_right (t ^ 3) hlt
      omega
    · have hle : (k2 + 1) * t ^ 3 ≤ k1 * t ^ 3 := Nat.mul_le_mul_right (t ^ 3) hgt
      omega
  rw [← Finset.card_biUnion hdisj]
  congr 1
  ext m
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_inter, Finset.mem_Ico]
  constructor
  · rintro ⟨_, _, hmS, _⟩
    exact hmS
  · intro hmS
    obtain ⟨hmlo, hmhi⟩ := Finset.mem_Ico.mp (hS hmS)
    refine ⟨(m - t ^ 6) / t ^ 3, ?_, hmS, ?_, ?_⟩
    · apply Nat.div_lt_of_lt_mul
      have hsq : t ^ 3 * t ^ 3 = t ^ 6 := by ring
      omega
    · have hmul := Nat.div_mul_le_self (m - t ^ 6) (t ^ 3)
      omega
    · have hlt := Nat.lt_mul_div_succ (m - t ^ 6) ht3_pos
      rw [Nat.mul_comm] at hlt
      omega

lemma centered_sq_sum (M : ℕ) (a : ℕ → ℕ) :
    let m : ℤ := M
    let A : ℤ := ∑ k ∈ Finset.range M, (a k : ℤ)
    ∑ k ∈ Finset.range M, (m * (a k : ℤ) - A) ^ 2 =
      m * (m * (∑ k ∈ Finset.range M, (a k : ℤ) ^ 2) - A ^ 2) := by
  intro m A
  have hexp : ∀ k : ℕ, (m * (a k : ℤ) - A) ^ 2 =
      m ^ 2 * (a k : ℤ) ^ 2 - 2 * m * A * (a k : ℤ) + A ^ 2 := fun k => by ring
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  change m ^ 2 * (∑ k ∈ Finset.range M, (a k : ℤ) ^ 2) - 2 * m * A * A + m * A ^ 2 =
    m * (m * (∑ k ∈ Finset.range M, (a k : ℤ) ^ 2) - A ^ 2)
  ring

lemma centered_mul_sum (M : ℕ) (a b : ℕ → ℕ) :
    let m : ℤ := M
    let A : ℤ := ∑ k ∈ Finset.range M, (a k : ℤ)
    let B : ℤ := ∑ k ∈ Finset.range M, (b k : ℤ)
    ∑ k ∈ Finset.range M, (m * (a k : ℤ) - A) * (m * (b k : ℤ) - B) =
      m * (m * (∑ k ∈ Finset.range M, (a k : ℤ) * (b k : ℤ)) - A * B) := by
  intro m A B
  have hexp : ∀ k : ℕ, (m * (a k : ℤ) - A) * (m * (b k : ℤ) - B) =
      m ^ 2 * ((a k : ℤ) * (b k : ℤ)) - m * A * (b k : ℤ) - m * B * (a k : ℤ) + A * B :=
    fun k => by ring
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  change m ^ 2 * (∑ k ∈ Finset.range M, (a k : ℤ) * (b k : ℤ)) - m * A * B - m * B * A +
      m * (A * B) =
    m * (m * (∑ k ∈ Finset.range M, (a k : ℤ) * (b k : ℤ)) - A * B)
  ring

lemma block_cauchy_schwarz {M : ℕ} (hM : 0 < M) (a b : ℕ → ℕ)
    (hA : 4 * M * (∑ k ∈ Finset.range M, a k ^ 2) ≤ 7 * (∑ k ∈ Finset.range M, a k) ^ 2)
    (hB : 4 * M * (∑ k ∈ Finset.range M, b k ^ 2) ≤ 7 * (∑ k ∈ Finset.range M, b k) ^ 2) :
    (∑ k ∈ Finset.range M, a k) * (∑ k ∈ Finset.range M, b k) ≤
      4 * M * (∑ k ∈ Finset.range M, a k * b k) := by
  let m : ℤ := M
  let A : ℤ := ∑ k ∈ Finset.range M, (a k : ℤ)
  let B : ℤ := ∑ k ∈ Finset.range M, (b k : ℤ)
  let C : ℤ := ∑ k ∈ Finset.range M, (a k : ℤ) * (b k : ℤ)
  let Sa : ℤ := ∑ k ∈ Finset.range M, (a k : ℤ) ^ 2
  let Sb : ℤ := ∑ k ∈ Finset.range M, (b k : ℤ) ^ 2
  have hm_pos : (0 : ℤ) < m := by dsimp only [m]; exact_mod_cast hM
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hAz : 4 * m * Sa ≤ 7 * A ^ 2 := by dsimp only [m, Sa, A]; exact_mod_cast hA
  have hBz : 4 * m * Sb ≤ 7 * B ^ 2 := by dsimp only [m, Sb, B]; exact_mod_cast hB
  let u : ℕ → ℤ := fun k => m * (a k : ℤ) - A
  let v : ℕ → ℤ := fun k => m * (b k : ℤ) - B
  have hsu : ∑ k ∈ Finset.range M, u k ^ 2 = m * (m * Sa - A ^ 2) := centered_sq_sum M a
  have hsv : ∑ k ∈ Finset.range M, v k ^ 2 = m * (m * Sb - B ^ 2) := centered_sq_sum M b
  have hsuv : ∑ k ∈ Finset.range M, u k * v k = m * (m * C - A * B) := centered_mul_sum M a b
  have hu0 : 0 ≤ ∑ k ∈ Finset.range M, u k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv0 : 0 ≤ ∑ k ∈ Finset.range M, v k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hu_le : 4 * (∑ k ∈ Finset.range M, u k ^ 2) ≤ 3 * m * A ^ 2 := by
    rw [hsu]
    nlinarith
  have hv_le : 4 * (∑ k ∈ Finset.range M, v k ^ 2) ≤ 3 * m * B ^ 2 := by
    rw [hsv]
    nlinarith
  have hcs : (∑ k ∈ Finset.range M, u k * v k) ^ 2 ≤
      (∑ k ∈ Finset.range M, u k ^ 2) * (∑ k ∈ Finset.range M, v k ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.range M) u v
  have h16 : 16 * (m * (m * C - A * B)) ^ 2 ≤ (3 * m * A ^ 2) * (3 * m * B ^ 2) := by
    calc 16 * (m * (m * C - A * B)) ^ 2
        = 16 * (∑ k ∈ Finset.range M, u k * v k) ^ 2 := by rw [hsuv]
      _ ≤ 16 * ((∑ k ∈ Finset.range M, u k ^ 2) * (∑ k ∈ Finset.range M, v k ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (by norm_num)
      _ = (4 * (∑ k ∈ Finset.range M, u k ^ 2)) * (4 * (∑ k ∈ Finset.range M, v k ^ 2)) := by ring
      _ ≤ (3 * m * A ^ 2) * (3 * m * B ^ 2) :=
          mul_le_mul hu_le hv_le (by linarith) (by positivity)
  have hcancel : 16 * (A * B - m * C) ^ 2 ≤ 9 * (A * B) ^ 2 := by
    have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm_pos
    have hrew : m ^ 2 * (16 * (A * B - m * C) ^ 2) ≤ m ^ 2 * (9 * (A * B) ^ 2) := by
      linarith
    exact le_of_mul_le_mul_left hrew hm2
  have hAB : A * B ≤ 4 * m * C := by
    by_contra hlt
    have hlt' : 4 * m * C < A * B := lt_of_not_ge hlt
    have hpos_ab : 0 ≤ A * B := mul_nonneg hA0 hB0
    have hdiff : 3 * (A * B) < 4 * (A * B - m * C) := by linarith
    nlinarith
  dsimp only [A, B, m, C] at hAB
  exact_mod_cast hAB

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  rintro ⟨T1, h1⟩ ⟨T2, h2⟩ ⟨B, h3⟩
  refine ⟨4 * B, fun L => ?_⟩
  obtain ⟨t, ht, hloc⟩ := h3 (max (max L (max T1 T2)) 2)
  have ht2 : 2 ≤ t := by omega
  have htL : L ≤ t := by omega
  have htT1 : T1 ≤ t := by omega
  have htT2 : T2 ≤ t := by omega
  refine ⟨t, htL, ?_⟩
  let P (i l : ℕ) := (Finset.Ioc (2 * t ^ 2) (t ^ 3)).filter (fun p => p.Prime ∧ p % 37 = 2 * i + l + 1)
  let AL := (Finset.Ico (t ^ 6) (2 * t ^ 6)).filter (fun m => ∀ i : Fin 9,
    (∃ p ∈ P i.val 0, p ∣ m - 8 + i.val) ∧ (∃ q ∈ P i.val 1, q ∣ m - 8 + i.val))
  let AR := (Finset.Ico (t ^ 6) (2 * t ^ 6)).filter (fun m => ∀ i : Fin 9,
    (∃ p ∈ P (i.val + 9) 0, p ∣ m + 1 + i.val) ∧ (∃ q ∈ P (i.val + 9) 1, q ∣ m + 1 + i.val))
  let block (k : ℕ) := Finset.Ico (t ^ 6 + k * t ^ 3) (t ^ 6 + (k + 1) * t ^ 3)
  have hsumL : ∑ k ∈ Finset.range (t ^ 3), (AL ∩ block k).card = AL.card :=
    sum_card_inter_blocks (by omega) (Finset.filter_subset _ _)
  have hsumR : ∑ k ∈ Finset.range (t ^ 3), (AR ∩ block k).card = AR.card :=
    sum_card_inter_blocks (by omega) (Finset.filter_subset _ _)
  have hvarL : 4 * t ^ 3 * (∑ k ∈ Finset.range (t ^ 3), (AL ∩ block k).card ^ 2) ≤
      7 * (∑ k ∈ Finset.range (t ^ 3), (AL ∩ block k).card) ^ 2 := by
    rw [hsumL]
    exact h1 t htT1
  have hvarR : 4 * t ^ 3 * (∑ k ∈ Finset.range (t ^ 3), (AR ∩ block k).card ^ 2) ≤
      7 * (∑ k ∈ Finset.range (t ^ 3), (AR ∩ block k).card) ^ 2 := by
    rw [hsumR]
    exact h2 t htT2
  have hcs := block_cauchy_schwarz (pow_pos (by omega) 3)
    (fun k => (AL ∩ block k).card) (fun k => (AR ∩ block k).card) hvarL hvarR
  rw [hsumL, hsumR] at hcs
  have hnat : AL.card * AR.card ≤ (4 * B) * t ^ 6 * (AL ∩ AR).card := by
    calc AL.card * AR.card
        ≤ 4 * t ^ 3 * (∑ k ∈ Finset.range (t ^ 3), (AL ∩ block k).card * (AR ∩ block k).card) := hcs
      _ ≤ 4 * t ^ 3 * (B * t ^ 3 * (AL ∩ AR).card) := Nat.mul_le_mul_left _ hloc
      _ = (4 * B) * t ^ 6 * (AL ∩ AR).card := by ring
  have hq : (AL.card : ℚ) * (AR.card : ℚ) ≤ ((4 * B : ℕ) : ℚ) * (t : ℚ) ^ 6 * ((AL ∩ AR).card : ℚ) := by
    exact_mod_cast hnat
  dsimp only
  rw [halvesMass_eq_mul_cards ht2, fullMass_eq_card_inter ht2]
  exact hq

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
