import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4

/-!
For an odd prime r, the balance equation limits the number of shifts p + 1
divisible by r to its multiplicity in the core plus one copy if r belongs
to the completion. Apply this first to the core primes and to 3, then to
the completion primes r congruent to two modulo three, since 3 divides
r + 1 for each of these. The remaining odd parts are pairwise coprime and
supported on completion primes congruent to one modulo three.

H1 bounds the number of remaining branching shifts carrying a Mersenne
prime. H2 bounds the number of Mersenne primes carried by any single shift,
including the shifts removed in the two counting steps.
-/

-- Credit: @bennybuoy
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H2_R1

open OMA.R_Erdos1052_erdos_1052_R2_H2_R3 (demand_budget)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4 (prod_ordCompl_dvd mem_S_of_dvd_c_mul_prod)
open scoped Classical

/-- Bound a family of shifts with pairwise coprime odd parts. Each odd part
has at least two prime divisors including a Mersenne prime, and all its
prime divisors belong to the completion and equal one modulo three. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ r ∈ c.primeFactors, 2 ≤ c.factorization r) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ r ∈ b.primeFactors, (1 + r ^ b.factorization r)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      ∀ P ⊆ S,
        (∀ p ∈ P, let D := (ordCompl[2] (1 + p)).primeFactors
          2 ≤ D.card ∧ (∃ q ∈ D, 3 < q ∧ ordCompl[2] (1 + q) = 1) ∧
          ∀ r ∈ D, r ∈ S ∧ r % 3 = 1) →
        (∀ p ∈ P, ∀ t ∈ P, p ≠ t →
          (ordCompl[2] (1 + p)).Coprime (ordCompl[2] (1 + t))) →
        P.card ≤ B

/-- Bound how many different Mersenne prime factors one shifted completion
prime can carry, expressed as divisibility by a product indexed by exponents. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ r ∈ c.primeFactors, 2 ≤ c.factorization r) →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ r ∈ b.primeFactors, (1 + r ^ b.factorization r)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      ∀ p ∈ S, ∀ E : Finset ℕ,
        (∀ e ∈ E, 3 < 2 ^ e - 1 ∧ (2 ^ e - 1).Prime ∧ 2 ^ e - 1 ∈ S) →
        (∏ e ∈ E, (2 ^ e - 1)) ∣ 1 + p → E.card ≤ L

lemma exponent_bound {S : Finset ℕ} {p L : ℕ}
    (hp : ∀ q ∈ S, q.Prime)
    (hL : ∀ E : Finset ℕ,
      (∀ e ∈ E, 3 < 2 ^ e - 1 ∧ (2 ^ e - 1).Prime ∧ 2 ^ e - 1 ∈ S) →
      (∏ e ∈ E, (2 ^ e - 1)) ∣ 1 + p → E.card ≤ L) :
    (S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ q ∣ 1 + p)).card ≤ L := by
  classical
  let Q := S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ q ∣ 1 + p)
  let e (q : ℕ) := (1 + q).factorization 2
  have recover (q : ℕ) (hq : q ∈ Q) : 2 ^ e q - 1 = q := by
    have h := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
    rw [(Finset.mem_filter.mp hq).2.2.1, mul_one] at h
    change 2 ^ e q = 1 + q at h
    omega
  have inj : Set.InjOn e (↑Q) := by
    intro q hq r hr he
    rw [← recover q hq, ← recover r hr, he]
  rw [show (S.filter _).card = (Q.image e).card from (Finset.card_image_of_injOn inj).symm]
  apply hL
  · intro k hk
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hk
    rw [recover q hq]
    obtain ⟨hs, hgt, _⟩ := Finset.mem_filter.mp hq
    exact ⟨hgt, hp q hs, hs⟩
  · rw [Finset.prod_image inj]
    rw [Finset.prod_congr rfl recover]
    exact Finset.prod_primes_dvd _ (fun q hq => (hp q (Finset.mem_filter.mp hq).1).prime)
      (fun q hq => (Finset.mem_filter.mp hq).2.2.2)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4.H2 := by
  classical
  intro h₁ h₂ c hc hpower
  obtain ⟨B, hB⟩ := h₁ c hc hpower
  obtain ⟨L, hL⟩ := h₂ c hc hpower
  let T := insert 3 c.primeFactors
  let C := ∑ r ∈ T, (c.factorization r + 1)
  refine ⟨(B + C + (c.factorization 3 + 1)) * L, ?_⟩
  intro a S b u ha hs hi hp hbal
  let d (p : ℕ) := ordCompl[2] (1 + p)
  let V (r : ℕ) := S.filter (fun p => r ∣ d p)
  have hprime (p : ℕ) (h : p ∈ S) := (hp p h).1
  have hncore (p : ℕ) (h : p ∈ S) : ¬ p ∣ c := fun hd => (hp p h).2 (dvd_mul_of_dvd_right hd _)
  have hpos (p : ℕ) : d p ≠ 0 := (Nat.ordCompl_pos 2 (by omega : 1 + p ≠ 0)).ne'
  have hdiv : (∏ p ∈ S, d p) ∣ c * ∏ p ∈ S, p := prod_ordCompl_dvd (by omega) hc S hbal
  have budget {r : ℕ} (hr : r.Prime) :
      (V r).card ≤ c.factorization r + (if r ∈ S then 1 else 0) :=
    demand_budget hc.pos.ne' hprime (fun p _ => hpos p) hdiv hr
  have simple {r : ℕ} (hr : r ∈ S) : (V r).card ≤ 1 := by
    simpa [Nat.factorization_eq_zero_of_not_dvd (hncore r hr), hr] using budget (hprime r hr)
  have budget' {r : ℕ} (hr : r.Prime) : (V r).card ≤ c.factorization r + 1 := by
    have h := budget hr
    split_ifs at h <;> omega
  let X := T.biUnion V
  have hX : X.card ≤ C := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun r hr => budget' ?_)
    rcases Finset.mem_insert.mp hr with rfl | hm
    · decide
    · exact Nat.prime_of_mem_primeFactors hm
  let Y := (V 3).biUnion V
  have hY : Y.card ≤ c.factorization 3 + 1 := calc
    Y.card ≤ ∑ r ∈ V 3, (V r).card := Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ V 3, 1 := Finset.sum_le_sum fun _ h => simple (Finset.mem_filter.mp h).1
    _ = (V 3).card := by simp
    _ ≤ _ := budget' (by decide)
  let F (p : ℕ) := S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ q ∣ 1 + p)
  let P := S.filter (fun p => 2 ≤ (d p).primeFactors.card ∧ (F p).Nonempty)
  let G := P \ (X ∪ Y)
  have gps : G ⊆ S := fun _ h => (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1
  have support {p r : ℕ} (hg : p ∈ G) (hr : r ∈ (d p).primeFactors) :
      r ∈ S ∧ r % 3 = 1 := by
    obtain ⟨prime, dvd, _⟩ := Nat.mem_primeFactors.mp hr
    have hv : p ∈ V r := Finset.mem_filter.mpr ⟨gps hg, dvd⟩
    have hout := (Finset.mem_sdiff.mp hg).2
    have noT : r ∉ T := fun ht => hout (Finset.mem_union_left Y (Finset.mem_biUnion.mpr ⟨r,ht,hv⟩))
    have no3 : r ≠ 3 := fun he => noT (he ▸ Finset.mem_insert_self ..)
    have noc : ¬ r ∣ c := fun h => noT (Finset.mem_insert_of_mem
      (Nat.mem_primeFactors.mpr ⟨prime,h,hc.pos.ne'⟩))
    have hrs := mem_S_of_dvd_c_mul_prod hprime prime noc
      (dvd.trans ((Finset.dvd_prod_of_mem d (gps hg)).trans hdiv))
    refine ⟨hrs, ?_⟩
    have nz : r % 3 ≠ 0 := fun h => no3
      ((prime.dvd_iff_eq (by decide : 3 ≠ 1)).mp (Nat.dvd_of_mod_eq_zero h))
    have nt : r % 3 ≠ 2 := by
      intro h
      have hd : 3 ∣ 1 + r := by omega
      have hv3 : r ∈ V 3 := Finset.mem_filter.mpr
        ⟨hrs,Nat.dvd_ordCompl_of_dvd_not_dvd hd (by decide : ¬ 2 ∣ 3)⟩
      exact hout (Finset.mem_union_right X (Finset.mem_biUnion.mpr ⟨r,hv3,hv⟩))
    omega
  have odd_div {p r : ℕ} (hr : r.Prime) (hne : r ≠ 2) (hd : r ∣ 1 + p) : r ∣ d p :=
    Nat.dvd_ordCompl_of_dvd_not_dvd hd (fun h => hne
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h).symm)
  have hG : G.card ≤ B := by
    apply hB a S ha hs hi hp hbal G gps
    · intro p hg
      obtain ⟨hcard, q, hq⟩ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hg).1).2
      obtain ⟨hqS, hgt, hm, hd⟩ := Finset.mem_filter.mp hq
      exact ⟨hcard, ⟨q, Nat.mem_primeFactors.mpr ⟨hprime q hqS,
        odd_div (hprime q hqS) (by omega) hd, hpos p⟩, hgt, hm⟩, fun _ => support hg⟩
    · intro p hpG t htG hne
      by_contra h
      obtain ⟨r, hr, hrp, hrt⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      have hrs := (support hpG (Nat.mem_primeFactors.mpr ⟨hr,hrp,hpos p⟩)).1
      exact hne (Finset.card_le_one.mp (simple hrs) p (Finset.mem_filter.mpr ⟨gps hpG,hrp⟩)
        t (Finset.mem_filter.mpr ⟨gps htG,hrt⟩))
  have cover : P ⊆ G ∪ (X ∪ Y) := by
    intro p h
    by_cases hm : p ∈ X ∪ Y
    · exact Finset.mem_union_right _ hm
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h,hm⟩)
  have hP : P.card ≤ B + C + (c.factorization 3 + 1) := by
    have h := (Finset.card_le_card cover).trans (Finset.card_union_le ..)
    have hxy := Finset.card_union_le X Y
    omega
  apply le_trans (Finset.card_le_card (t := P.biUnion F) ?_)
  · calc
      _ ≤ ∑ p ∈ P, (F p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ P, L := Finset.sum_le_sum fun p h =>
        exponent_bound hprime (hL a S ha hs hi hp hbal p (Finset.mem_filter.mp h).1)
      _ = P.card * L := by simp
      _ ≤ _ := Nat.mul_le_mul_right L hP
  · intro q hq
    obtain ⟨hqS, hgt, _, _, hm, p, hpS, r, hr, hr2, hrq, _, hqr⟩ := Finset.mem_filter.mp hq
    have qdiv := (dvd_mul_right q r).trans hqr
    have rdiv := (dvd_mul_left r q).trans hqr
    have hF : q ∈ F p := Finset.mem_filter.mpr ⟨hqS,hgt,hm,qdiv⟩
    have qrP : q ∈ (d p).primeFactors := Nat.mem_primeFactors.mpr
      ⟨hprime q hqS, odd_div (hprime q hqS) (by omega) qdiv, hpos p⟩
    have rrP : r ∈ (d p).primeFactors := Nat.mem_primeFactors.mpr
      ⟨hr, odd_div hr hr2 rdiv, hpos p⟩
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr
      ⟨hpS, Finset.one_lt_card.mpr ⟨r,rrP,q,qrP,hrq⟩, q,hF⟩, hF⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R4_H2_R1
