import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Exclusion of the large Fermat-order core

Every prime in the simple support avoids the residue 2 modulo 3. Thus the
factor from 3 contributes exactly 4/3 and no other shifted prime uses 3.
For the remaining primes, choose one smaller divisor of each shift when
one belongs to the remaining support. These edges form disjoint paths,
since each prime occurs only once on the right of the balance equation.
The increasing path starting at p has total abundance at most (p+1)/(p-1).

An initial shift is either a pure power of two or a product of positive
powers of two and the repeated prime q. The Mersenne starts contribute
at most (4/3)(16/15)(32/31). The second class contributes at most 128/127
by a geometric sum over its two exponents and the lower bound q ≥ 257.
These bounds give less abundance than the balance equation requires.
-/

namespace LargeCoreGraph

private def A (p : ℕ) : ℚ := ((p : ℚ)+1)/p

private def G (p : ℕ) : ℚ := ((p : ℚ)+1)/((p : ℚ)-1)

private theorem A_pos {p : ℕ} (hp : 2 ≤ p) : 0 < A p := by
  unfold A
  positivity

private theorem A_le_G {p : ℕ} (h : 2 ≤ p) : A p ≤ G p := by
  have hp : (2 : ℚ) ≤ p := by exact_mod_cast h
  unfold A G
  apply div_le_div_of_nonneg_left <;> linarith

private theorem steps_down {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hr : r.Prime) (hr2 : r ≠ 2) (hd : r ∣ p+1) : r < p := by
  have hle := Nat.le_of_dvd (Nat.succ_pos p) hd
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two hp2
  obtain ⟨j,hj⟩ := hr.odd_of_ne_two hr2
  by_contra! hge
  have heq : r = p := by omega
  rw [heq] at hd
  exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_refl p)).mpr hd)

private theorem G_step {p r : ℕ} (hr : 2 ≤ r) (hlt : r < p) (hd : r ∣ p+1) :
    G p ≤ G r / A r := by
  obtain ⟨k,hk⟩ := hd
  have h : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> simp_all
    omega
  have hb : 2*r ≤ p+1 := by nlinarith
  have hr' : (2 : ℚ) ≤ r := by exact_mod_cast hr
  have hp' : (r : ℚ) < p := by exact_mod_cast hlt
  have hb' : 2*(r : ℚ) ≤ p+1 := by exact_mod_cast hb
  rw [le_div_iff₀ (A_pos hr)]
  unfold A G
  field_simp
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  nlinarith

private theorem unique_supplier {S : Finset ℕ} {a q e p r t : ℕ}
    (hq : q.Prime) (hS : ∀ s ∈ S, s.Prime ∧ s≠2 ∧ s≠q)
    (H : (∏ s ∈ S,(s+1)) ∣ 2^a*q^e*(∏ s ∈ S,s))
    (ht : t∈S) (hp : p∈S) (hr : r∈S) (hdp : t∣p+1) (hdr : t∣r+1) : p=r := by
  have hS0 : ∀ s∈S, s ≠ 0 := fun s hs => (hS s hs).1.ne_zero
  have hprod0 := Finset.prod_ne_zero_iff.mpr hS0
  have ht' := hS t ht
  have hpr0 := hq.ne_zero
  have hprod : (∏ s∈S,s).factorization t = 1 := by
    rw [Nat.factorization_prod_apply hS0]
    calc
      ∑ s∈S, s.factorization t = ∑ s∈S, if t=s then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro s hs
        simp [(hS s hs).1,Finsupp.single_apply,eq_comm]
      _ = 1 := by simp [ht]
  have hsucc : ∀ s∈S,s+1 ≠ 0 := fun s _ => Nat.succ_ne_zero s
  have hval := (Nat.factorization_le_iff_dvd (Finset.prod_ne_zero_iff.mpr hsucc)
    (by positivity)).mpr H t
  rw [Nat.factorization_prod_apply hsucc,Nat.factorization_mul (by positivity) hprod0,
    Finsupp.add_apply,Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
    Nat.prime_two.factorization_pow,hq.factorization_pow,Finsupp.single_apply,
    Finsupp.single_apply,if_neg (Ne.symm ht'.2.1),if_neg (Ne.symm ht'.2.2),hprod] at hval
  have h₁ := ht'.1.factorization_pos_of_dvd (Nat.succ_ne_zero p) hdp
  have h₂ := ht'.1.factorization_pos_of_dvd (Nat.succ_ne_zero r) hdr
  change 0 < (p + 1).factorization t at h₁
  change 0 < (r + 1).factorization t at h₂
  by_contra hne
  have hsub : ({p,r} : Finset ℕ) ⊆ S := by
    intro s hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl|rfl
    · exact hp
    · exact hr
  have hle := Finset.sum_le_sum_of_subset (f := fun s : ℕ => (s+1).factorization t) hsub
  simp [hne] at hle
  omega

private theorem leaf_primes {S : Finset ℕ} {p q a e : ℕ}
    (hq : q.Prime) (hS : ∀ s∈S, s.Prime ∧ s≠2 ∧ s≠q)
    (H : (∏ s ∈ S,(s+1)) ∣ 2^a*q^e*(∏ s ∈ S,s))
    (hp : p ∈ S.erase 3) (hres : ∀ s∈S,s%3≠2)
    (hl : ∀ t∈S.erase 3, ¬ t∣p+1) {v : ℕ} (hv : v.Prime) (hd : v ∣ p+1) :
    v=2 ∨ v=q := by
  have hpS := Finset.mem_of_mem_erase hp
  have ht := hd.trans ((Finset.dvd_prod_of_mem (fun s : ℕ => s+1) hpS).trans H)
  rcases hv.dvd_mul.mp ht with h|h
  · rcases hv.dvd_mul.mp h with h|h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hv Nat.prime_two).mp (hv.dvd_of_dvd_pow h))
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hv hq).mp (hv.dvd_of_dvd_pow h))
  · obtain ⟨s,hs,hdvd⟩ := (hv.prime.dvd_finsetProd_iff id).mp h
    have hvs := (Nat.prime_dvd_prime_iff_eq hv (hS s hs).1).mp hdvd
    subst v
    by_cases he : s=3
    · subst s
      have h3 := hres p hpS
      omega
    · exact False.elim (hl s (Finset.mem_erase.mpr ⟨he,hs⟩) hd)

private theorem charged_rep {p q : ℕ} (hp : p.Prime) (hp2 : p≠2)
    (hq : q.Prime) (hq2 : q≠2) (hd : q∣p+1)
    (hl : ∀ v : ℕ, v.Prime → v∣p+1 → v=2 ∨ v=q) :
    ∃ i j : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ p + 1 = 2 ^ i * q ^ j := by
  have hd2 := even_iff_two_dvd.mp (hp.odd_of_ne_two hp2).add_one
  have hp0 : p+1≠0 := by omega
  have hs : (p+1).primeFactors = {2,q} := by
    ext v
    simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hv,hvd,_⟩
      exact hl v hv hvd
    · rintro (rfl|rfl)
      · exact ⟨Nat.prime_two,hd2,hp0⟩
      · exact ⟨hq,hd,hp0⟩
  refine ⟨(p+1).factorization 2,(p+1).factorization q,
    Nat.prime_two.factorization_pos_of_dvd hp0 hd2,hq.factorization_pos_of_dvd hp0 hd,?_⟩
  have ht := Nat.prod_primeFactors_pow_factorization hp0
  simpa [hs,Ne.symm hq2] using ht



theorem path_cap
    (S L : Finset ℕ) (A F : ℕ → ℚ) (f : ℕ → ℕ)
    (hL : L ⊆ S)
    (hA : ∀ p ∈ S, 0 < A p)
    (hAF : ∀ p ∈ S, A p ≤ F p)
    (hmem : ∀ p ∈ S \ L, f p ∈ S)
    (hinj : Set.InjOn f (↑(S \ L) : Set ℕ))
    (hstep : ∀ p ∈ S \ L, F p ≤ F (f p) / A (f p)) :
    (∏ p ∈ S, A p) ≤ ∏ p ∈ L, F p := by
  have hF (p : ℕ) (hp : p ∈ S) : 0 < F p := (hA p hp).trans_le (hAF p hp)
  have hD : ∀ p ∈ S \ L, 0 < F p :=
    fun p hp => hF p (Finset.mem_sdiff.mp hp).1
  have hI : (S \ L).image f ⊆ S := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact hmem p hp
  have hratio (p : ℕ) (hp : p ∈ S) : 1 ≤ F p / A p := by
    apply (le_div_iff₀ (hA p hp)).2
    simpa using hAF p hp
  have hprod : (∏ p ∈ S \ L, F p) ≤ (∏ p ∈ S, F p) / ∏ p ∈ S, A p := calc
    (∏ p ∈ S \ L, F p) ≤ ∏ p ∈ S \ L, F (f p) / A (f p) :=
      Finset.prod_le_prod (fun p hp => (hD p hp).le) hstep
    _ = ∏ q ∈ (S \ L).image f, F q / A q :=
      (Finset.prod_image (f := fun p => F p / A p) hinj).symm
    _ ≤ ∏ p ∈ S, F p / A p :=
      Finset.prod_le_prod_of_subset_of_one_le hI
        (fun p hp => zero_le_one.trans (hratio p (hI hp))) (fun p hp _ => hratio p hp)
    _ = _ := Finset.prod_div_distrib ..
  have hcancel := (le_div_iff₀ (Finset.prod_pos hA)).mp hprod
  rw [← Finset.prod_sdiff hL (f := F)] at hcancel
  exact le_of_mul_le_mul_left hcancel (Finset.prod_pos hD)

end LargeCoreGraph

open LargeCoreGraph in
theorem step_products {S : Finset ℕ} {q e a : ℕ}
    (hq : q.Prime) (hlarge : 257 ≤ q) (hS : ∀ p∈S, p.Prime ∧ p≠2 ∧ p≠q)
    (h3 : 3∈S) (hres : ∀ p∈S, p%3≠2)
    (hbal : (1+2^a)*(1+q^e)*(∏ p∈S,(1+p)) = 2^(a+1)*q^e*(∏ p∈S,p)) :
    ∃ T U : Finset ℕ, (∀ p∈T,p.Prime ∧ 3 < p ∧ ∃ j : ℕ, p+1=2^j) ∧
      (∀ p∈U, ∃ i j : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ p+1=2^i*q^j) ∧
      (∏ p∈S, (((p:ℚ)+1)/p)) ≤ (4/3) *
        (∏ p∈T,((p:ℚ)+1)/(p-1)) * (∏ p∈U,((p:ℚ)+1)/(p-1)) := by
  classical
  have H : (∏ s ∈ S,(s+1)) ∣ 2^(a+1)*q^e*(∏ s∈S,s) := by
    rw [← hbal]
    simpa only [add_comm 1] using dvd_mul_left (∏ s∈S,(s+1)) ((1+2^a)*(1+q^e))
  let B := S.erase 3
  let L := B.filter (fun p => ∀ t∈B, ¬t∣p+1)
  let T := L.filter (fun p => ¬q∣p+1)
  let U := L.filter (fun p => q∣p+1)
  have hBS {p : ℕ} (hp : p ∈ B) : p ∈ S := Finset.mem_of_mem_erase hp
  have hBgt {p : ℕ} (hp : p ∈ B) : 3 < p := by
    have h := hS p (hBS hp)
    have hpr := h.1.two_le
    have hne := (Finset.mem_erase.mp hp).1
    omega
  have hex (p : ℕ) (hp : p ∈ B \ L) : ∃ t∈B,t∣p+1 := by
    obtain ⟨hp',h⟩ := Finset.mem_sdiff.mp hp
    by_contra! hh
    exact h (Finset.mem_filter.mpr ⟨hp',hh⟩)
  let f (p : ℕ) := if hp : p ∈ B \ L then (hex p hp).choose else 0
  have hf (p : ℕ) (hp : p ∈ B \ L) : f p ∈ B ∧ f p ∣ p+1 := by
    simpa only [f,dif_pos hp] using (hex p hp).choose_spec
  have hcap : (∏ p∈B, A p) ≤ ∏ p∈L,G p := by
    apply path_cap B L A G f (Finset.filter_subset _ _) (fun p hp => A_pos (by have := hBgt hp; omega))
      (fun p hp => A_le_G (by have := hBgt hp; omega)) (fun p hp => (hf p hp).1)
    · intro p hp r hr heq
      obtain ⟨ht,hd⟩ := hf p hp
      exact unique_supplier hq hS H (hBS ht) (hBS (Finset.mem_sdiff.mp hp).1)
        (hBS (Finset.mem_sdiff.mp hr).1) hd (heq ▸ (hf r hr).2)
    · intro p hp
      obtain ⟨ht,hd⟩ := hf p hp
      have hpp := hS p (hBS (Finset.mem_sdiff.mp hp).1)
      have htp := hS (f p) (hBS ht)
      exact G_step htp.1.two_le (steps_down hpp.1 hpp.2.1 htp.1 htp.2.1 hd) hd
  refine ⟨T,U,?_,?_,?_⟩
  · intro p hp
    obtain ⟨hl,hq'⟩ := Finset.mem_filter.mp hp
    obtain ⟨hb,hno⟩ := Finset.mem_filter.mp hl
    refine ⟨(hS p (hBS hb)).1,hBgt hb,_,Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero p) ?_⟩
    intro t ht hd
    exact (leaf_primes hq hS H hb hres hno ht hd).resolve_right (fun he => hq' (he ▸ hd))
  · intro p hp
    obtain ⟨hl,hd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hb,hno⟩ := Finset.mem_filter.mp hl
    have hh := hS p (hBS hb)
    exact charged_rep hh.1 hh.2.1 hq (by omega) hd fun _ ht ht' =>
      leaf_primes hq hS H hb hres hno ht ht'
  · have hs := Finset.mul_prod_erase S A h3
    have hl : (∏ x∈T,G x) * (∏ x∈U,G x) = ∏ x∈L,G x := by
      simpa [T,U,mul_comm] using (Finset.prod_filter_mul_prod_filter_not L (fun p => q∣p+1) G)
    change (∏ p∈S,A p) ≤ (4/3)*(∏ p∈T,G p)*(∏ p∈U,G p)
    rw [← hs,mul_assoc,hl]
    have ha : A 3 = 4/3 := by norm_num [A]
    rw [ha]
    exact mul_le_mul_of_nonneg_left hcap (by norm_num)

namespace OrdinaryMersenne

private def F (p : ℕ) : ℚ := ((p:ℚ)+1)/(p-1)

private theorem F_pos {p : ℕ} (hp : 3 ≤ p) : 0 < F p := by
  have h : (3 : ℚ) ≤ p := by exact_mod_cast hp
  unfold F
  exact div_pos (by positivity) (by linarith)


private def tailFactor (j : ℕ) : ℚ :=
  let d := 128 * (2 : ℚ)^j
  d / (d - 2)

private theorem tail_range (k : ℕ) :
    (∏ j ∈ Finset.range k, tailFactor j) ≤
      (32/31) * ((128 * (2 : ℚ)^k - 4) / (128 * 2^k)) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have ht : (1 : ℚ) ≤ 2^k := one_le_pow₀ (by norm_num)
    have hd : 0 < 128 * (2 : ℚ)^k - 2 := by linarith
    rw [Finset.prod_range_succ, pow_succ]
    apply (mul_le_mul_of_nonneg_right ih (show 0 ≤ tailFactor k by
      unfold tailFactor
      exact div_nonneg (by positivity) hd.le)).trans
    unfold tailFactor
    dsimp only
    field_simp
    nlinarith

theorem tail_cap (T : Finset ℕ)
    (hT : ∀ p ∈ T, ∃ j, p+1 = 2^(j+7)) : (∏ p ∈ T, F p) ≤ 32/31 := by
  classical
  let idx (p : ℕ) := if hp : p ∈ T then (hT p hp).choose else 0
  have hidx (p) (hp : p ∈ T) : p+1 = 2^(idx p+7) := by
    simpa [idx, hp] using (hT p hp).choose_spec
  have hf (p) (hp : p ∈ T) : F p ≤ tailFactor (idx p) := by
    have h : (p : ℚ)+1 = 128 * (2 : ℚ)^(idx p) := by
      have hh : p+1 = 2^(idx p) * 2^7 := by rw [← pow_add]; exact hidx p hp
      exact_mod_cast (by simpa [mul_comm] using hh : p+1 = 128 * 2^(idx p))
    unfold F tailFactor
    dsimp only
    rw [← h]
    ring_nf
    exact le_rfl
  have htpos (i : ℕ) : 1 ≤ tailFactor i := by
    have h : (1 : ℚ) ≤ 2^i := one_le_pow₀ (by norm_num)
    unfold tailFactor
    apply (le_div_iff₀ (by linarith)).2
    linarith
  let k := T.sup idx + 1
  have hsub : T.image idx ⊆ Finset.range k := by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hp))
  calc
    (∏ p ∈ T, F p) ≤ ∏ p ∈ T, tailFactor (idx p) := by
      apply Finset.prod_le_prod _ hf
      intro p hp
      have he := hidx p hp
      have hh : 128 ≤ 2^(idx p+7) := by
        simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) (show 7 ≤ idx p+7 by omega))
      exact (F_pos (by omega)).le
    _ = ∏ j ∈ T.image idx, tailFactor j := by
      symm
      apply Finset.prod_image
      intro p hp q hq he
      have h1 := hidx p hp
      have h2 := hidx q hq
      rw [he] at h1
      omega
    _ ≤ ∏ j ∈ Finset.range k, tailFactor j := Finset.prod_le_prod_of_subset_of_one_le hsub
        (fun j _ => zero_le_one.trans (htpos j)) (fun j _ _ => htpos j)
    _ ≤ _ := (tail_range k).trans (by
      have h : (1 : ℚ) ≤ 2^k := one_le_pow₀ (by norm_num)
      have h' : (128 * (2 : ℚ)^k - 4) / (128 * 2^k) ≤ 1 := by
        apply (div_le_iff₀ (by positivity)).2
        linarith
      linarith)

theorem single_cap (S : Finset ℕ) (c : ℚ) (hc : 1 ≤ c)
    (hu : ∀ p ∈ S, ∀ q ∈ S, p = q) (hb : ∀ p ∈ S, F p ≤ c) :
    (∏ p ∈ S, F p) ≤ c := by
  rcases S.eq_empty_or_nonempty with h | ⟨p,hp⟩
  · simpa [h] using hc
  · have he : S = {p} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hp, fun q hq => hu q hq p hp⟩
    simpa [he] using hb p hp




private theorem split_cap (S : Finset ℕ) (P : ℕ → Prop) [DecidablePred P]
    (u v : ℚ) (hu : 0 ≤ u) (hn : ∀ p ∈ S, 0 ≤ F p)
    (h1 : (∏ p ∈ S.filter P, F p) ≤ u)
    (h2 : (∏ p ∈ S.filter (fun p => ¬ P p), F p) ≤ v) :
    (∏ p ∈ S, F p) ≤ u*v := by
  rw [← Finset.prod_filter_mul_prod_filter_not S P F]
  exact mul_le_mul h1 h2
    (Finset.prod_nonneg (fun p hp => hn p (Finset.mem_filter.mp hp).1)) hu

private theorem mersenne_cap (S : Finset ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ 3 < p ∧ ∃ j : ℕ, p+1=2^j) :
    (∏ p ∈ S, F p) ≤ (4/3)*((16/15)*(32/31)) := by
  classical
  have pos (p) (hp : p ∈ S) := (F_pos (show 3 ≤ p from (hs p hp).2.1.le)).le
  apply split_cap S (· = 7) _ _ (by norm_num) pos
  · apply single_cap _ _ (by norm_num)
    · intro p hp q hq
      exact (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm
    · intro p hp
      rw [(Finset.mem_filter.mp hp).2]
      norm_num [F]
  · apply split_cap _ (· = 31) _ _ (by norm_num)
        (fun p hp => pos p (Finset.mem_filter.mp hp).1)
    · apply single_cap _ _ (by norm_num)
      · intro p hp q hq
        exact (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm
      · intro p hp
        have he : p = 31 := (Finset.mem_filter.mp hp).2
        subst p
        norm_num [F]
    · apply tail_cap
      intro p hp
      obtain ⟨hp',hne31⟩ := Finset.mem_filter.mp hp
      obtain ⟨hS,hne7⟩ := Finset.mem_filter.mp hp'
      obtain ⟨hpr,hgt,j,hj⟩ := hs p hS
      have hj7 : 7 ≤ j := by
        by_contra! hj'
        have h15 : p ≠ 15 := fun h => (by decide : ¬ Nat.Prime 15) (h ▸ hpr)
        have h63 : p ≠ 63 := fun h => (by decide : ¬ Nat.Prime 63) (h ▸ hpr)
        interval_cases j <;> norm_num at hj <;> omega
      exact ⟨j-7, by simpa [Nat.sub_add_cancel hj7] using hj⟩


end OrdinaryMersenne

theorem mersenne_le (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime ∧ 3 < p ∧ ∃ j : ℕ, p+1=2^j) :
    (∏ p ∈ T, ((p:ℚ)+1)/(p-1)) ≤ (4/3)*(16/15)*(32/31) := by
  simpa only [OrdinaryMersenne.F, mul_assoc] using OrdinaryMersenne.mersenne_cap T hT

namespace ChargedCaps

private theorem first_order (T : Finset ℕ) (f : ℕ → ℚ)
    (hf : ∀ p ∈ T, 0 ≤ f p ∧ f p ≤ 1) :
    1 - ∑ p ∈ T, f p ≤ ∏ p ∈ T, (1 - f p) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    have hfT (i) (hi : i ∈ T) := hf i (Finset.mem_insert_of_mem hi)
    have hfp := hf p (Finset.mem_insert_self p T)
    have hsum : 0 ≤ ∑ i ∈ T, f i := Finset.sum_nonneg (fun i hi => (hfT i hi).1)
    rw [Finset.sum_insert hp, Finset.prod_insert hp]
    exact (show 1 - (f p + ∑ i ∈ T, f i) ≤
      (1 - f p) * (1 - ∑ i ∈ T, f i) by nlinarith [mul_nonneg hfp.1 hsum]).trans
      (mul_le_mul_of_nonneg_left (ih hfT) (sub_nonneg.mpr hfp.2))

private def mass (u : ℕ × ℕ) : ℚ := (1/2)^u.1 * (1/257)^u.2 / 257

private theorem rectangle (m n : ℕ) :
    ∑ u ∈ (Finset.range m) ×ˢ (Finset.range n), mass u ≤ 1/128 := by
  have h (x : ℚ) (k : ℕ) (hx : 0 ≤ x) (hx' : x < 1) :
      (∑ i ∈ Finset.range k, x^i) ≤ 1/(1-x) := by
    apply (le_div_iff₀ (sub_pos.mpr hx')).2
    rw [geom_sum_mul_neg]
    linarith [pow_nonneg hx k]
  have hm := h (1/2) m (by norm_num) (by norm_num)
  have hn := h (1/257) n (by norm_num) (by norm_num)
  have hp := mul_le_mul hm hn
    (Finset.sum_nonneg (fun i hi => pow_nonneg (by norm_num : (0:ℚ) ≤ 1/257) i))
    (by norm_num)
  have eq : (∑ u ∈ (Finset.range m) ×ˢ (Finset.range n), mass u) =
      ((∑ i ∈ Finset.range m, (1/2:ℚ)^i) * ∑ j ∈ Finset.range n, (1/257:ℚ)^j) / 257 := by
    rw [Finset.sum_product, Finset.sum_mul]
    simp only [Finset.mul_sum, mass, Finset.sum_div]
  rw [eq]
  norm_num at hp ⊢
  linarith

theorem charged_tail {q : ℕ} (hq : 257 ≤ q) (T : Finset ℕ)
    (hT : ∀ p ∈ T, ∃ i j : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ p+1 = 2^i*q^j) :
    (∏ p ∈ T, ((p:ℚ)+1)/((p:ℚ)-1)) ≤ 128/127 := by
  classical
  have hex (p) (hp : p ∈ T) : ∃ u : ℕ × ℕ, p+1 = 2^(u.1+1)*q^(u.2+1) := by
    obtain ⟨i,j,hi,hj,h⟩ := hT p hp
    exact ⟨(i-1,j-1), by simpa [Nat.sub_add_cancel hi,Nat.sub_add_cancel hj] using h⟩
  let idx (p : ℕ) := if hp : p ∈ T then (hex p hp).choose else (0,0)
  have hi (p) (hp : p ∈ T) : p+1 = 2^((idx p).1+1)*q^((idx p).2+1) := by
    simpa [idx,hp] using (hex p hp).choose_spec
  have hbig (p) (hp : p ∈ T) : 3 ≤ p := by
    have H := hi p hp
    rw [pow_succ, pow_succ] at H
    have h1 : 0 < 2^(idx p).1 := by positivity
    have h2 : 0 < q^(idx p).2 := pow_pos (by omega) _
    nlinarith [Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos h1 h2).ne']
  let f (p : ℕ) : ℚ := 2/((p:ℚ)+1)
  have hweight (p) (hp : p ∈ T) : f p ≤ mass (idx p) := by
    have hq' : (257:ℚ) ≤ q := by exact_mod_cast hq
    have he : (p:ℚ)+1 = 2^((idx p).1+1)*(q:ℚ)^((idx p).2+1) := by exact_mod_cast hi p hp
    have hpow : (257:ℚ)^((idx p).2+1) ≤ (q:ℚ)^((idx p).2+1) :=
      pow_le_pow_left₀ (by norm_num) hq' _
    unfold f
    rw [he]
    calc
      _ ≤ 2 / ((2:ℚ)^((idx p).1+1)*257^((idx p).2+1)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr)
      _ = mass (idx p) := by
        unfold mass
        simp only [pow_succ,one_div,inv_pow]
        field_simp
  let m := T.sup (fun p => (idx p).1) + 1
  let n := T.sup (fun p => (idx p).2) + 1
  have subset : T.image idx ⊆ (Finset.range m) ×ˢ (Finset.range n) := by
    intro u hu
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=fun p => (idx p).1) hp)),
       Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=fun p => (idx p).2) hp))⟩
  have hs : (∑ p ∈ T, f p) ≤ 1/128 := calc
    _ ≤ ∑ p ∈ T, mass (idx p) := Finset.sum_le_sum hweight
    _ = ∑ u ∈ T.image idx, mass u := by
      symm
      apply Finset.sum_image
      intro p hp r hr heq
      have h1 := hi p hp
      have h2 := hi r hr
      rw [heq] at h1
      omega
    _ ≤ ∑ u ∈ (Finset.range m) ×ˢ (Finset.range n), mass u :=
      Finset.sum_le_sum_of_subset_of_nonneg subset (fun u _ _ => by unfold mass; positivity)
    _ ≤ _ := rectangle m n
  have hlower := first_order T f (by
    intro p hp
    have h : (3:ℚ) ≤ p := by exact_mod_cast hbig p hp
    unfold f
    exact ⟨by positivity, (div_le_one (by linarith)).2 (by linarith)⟩)
  have hprod : 127/128 ≤ ∏ p ∈ T, (1-f p) := by linarith
  have hpos : 0 < ∏ p ∈ T, (1-f p) := (by norm_num : (0:ℚ) < 127/128).trans_le hprod
  calc
    _ = ∏ p ∈ T, (1-f p)⁻¹ := by
      apply Finset.prod_congr rfl
      intro p hp
      have h : (3:ℚ) ≤ p := by exact_mod_cast hbig p hp
      unfold f
      field_simp
      ring
    _ = _ := Finset.prod_inv_distrib ..
    _ ≤ _ := by
      rw [← one_div,div_le_iff₀ hpos]
      linarith

end ChargedCaps

private theorem large_core_contradiction {S : Finset ℕ} {q a e : ℕ}
    (hq : 257 ≤ q) (ha : 8 ≤ a) (he : 1 ≤ e) (hS : ∀ p ∈ S, p.Prime)
    (hbal : (1+2^a)*(1+q^e)*(∏ p ∈ S, (1+p)) = 2^(a+1)*q^e*(∏ p ∈ S, p))
    (hprod : (∏ p ∈ S, (((p:ℚ)+1)/p)) ≤
      (4/3) * ((4/3)*(16/15)*(32/31)) * (128/127)) : False := by
  have hx : (256 : ℚ) ≤ 2^a := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) ha)
  have hy : (257 : ℚ) ≤ (q:ℚ)^e := by
    have h := Nat.pow_le_pow_right (show 0 < q by omega) he
    rw [pow_one] at h
    exact_mod_cast hq.trans h
  have hxpos : 0 < (2:ℚ)^a := by positivity
  have hypos : 0 < (q:ℚ)^e := by linarith
  have hps : 0 < ∏ p ∈ S, (p:ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast (hS p hp).pos
  have h1 : (1 + (2:ℚ)^a) / 2^a ≤ 257/256 := by
    apply (div_le_iff₀ hxpos).2
    linarith
  have h2 : (1 + (q:ℚ)^e) / (q:ℚ)^e ≤ 258/257 := by
    apply (div_le_iff₀ hypos).2
    linarith
  have hnum : (1+(2:ℚ)^a)*(1+(q:ℚ)^e)*(∏ p ∈ S, ((p:ℚ)+1)) =
      (2:ℚ)^a * 2 * (q:ℚ)^e * (∏ p ∈ S, (p:ℚ)) := by
    have hh := congrArg (fun v : ℕ => (v:ℚ)) hbal
    push_cast at hh
    simpa only [add_comm (1 : ℚ), pow_succ] using hh
  have hnorm : (1+(2:ℚ)^a)/2^a * ((1+(q:ℚ)^e)/(q:ℚ)^e) *
        (∏ p ∈ S, (((p:ℚ)+1)/p)) = 2 := by
    rw [Finset.prod_div_distrib]
    field_simp
    nlinarith only [hnum]
  have hnonneg : 0 ≤ ∏ p ∈ S, (((p:ℚ)+1)/p) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hmax : (1+(2:ℚ)^a)/2^a * ((1+(q:ℚ)^e)/(q:ℚ)^e) *
        (∏ p ∈ S, (((p:ℚ)+1)/p)) ≤
        (257/256) * (258/257) * ((4/3) * ((4/3)*(16/15)*(32/31)) * (128/127)) := by
    exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (by norm_num)) hprod hnonneg (by norm_num)
  rw [hnorm] at hmax
  norm_num at hmax

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro q e k hq hlarge he _ _ _ _ _ _ _ _ _ _ _ _
  apply (Set.finite_empty (α := ℕ)).subset
  intro a h
  obtain ⟨ha5, ha8, _, _, _, _, S, _, _, hS, h3, hres, _, _, _, hbal⟩ := h
  obtain ⟨T, U, hT, hU, hcap⟩ := step_products hq hlarge hS h3 hres hbal
  have hUpos : 0 ≤ ∏ p ∈ U, ((p:ℚ)+1)/(p-1) := by
    apply Finset.prod_nonneg
    intro p hp
    obtain ⟨i, j, hi, hj, h⟩ := hU p hp
    have hpow := Nat.pow_le_pow_right (show 0 < q by omega) hj
    rw [pow_one] at hpow
    have ht : 1 ≤ 2^i := Nat.one_le_pow _ _ (by decide)
    have hN : 257 ≤ p+1 := by nlinarith [Nat.mul_le_mul_right (q^j) ht]
    have hp' : (2:ℚ) ≤ p := by exact_mod_cast (show 2 ≤ p by omega)
    exact div_nonneg (by positivity) (by linarith)
  have hcap' := hcap.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (mersenne_le T hT) (by norm_num))
    (ChargedCaps.charged_tail hlarge U hU) hUpos (by norm_num))
  exact False.elim (large_core_contradiction hlarge (by omega) (by omega)
    (fun p hp => (hS p hp).1) hbal hcap')
