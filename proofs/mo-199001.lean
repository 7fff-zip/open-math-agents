import OMAStatements.S_mo_199001
import Mathlib

namespace OMA.P199001

open Finset

open Finset

noncomputable def f : ℝ → ℝ := fun x => Real.exp (x - x ^ 2 / 2)

lemma f_smooth : ContDiff ℝ ⊤ f := by unfold f; fun_prop

lemma deriv_f : deriv f = fun x => (1 - x) * f x := by
  funext x
  have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
    exact ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by push_cast; ring)
  have h : HasDerivAt (fun x : ℝ => x - x ^ 2 / 2) (1 - x) x := (hasDerivAt_id' x).sub h2
  have := h.exp
  unfold f
  rw [this.deriv]
  ring

lemma iter_mul (g : ℝ → ℝ) (hg : ContDiff ℝ ⊤ g) (k : ℕ) :
    iteratedDeriv (k + 1) (fun x => (1 - x) * g x) =
      fun x => (1 - x) * iteratedDeriv (k + 1) g x - (k + 1) * iteratedDeriv k g x := by
  have hd : ∀ m : ℕ, Differentiable ℝ (iteratedDeriv m g) := fun m =>
    hg.differentiable_iteratedDeriv m (WithTop.coe_lt_top _)
  induction k with
  | zero =>
    funext x
    simp only [zero_add, iteratedDeriv_one, iteratedDeriv_zero, Nat.cast_zero]
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 1
    have h2 : HasDerivAt g (deriv g x) x := (hg.differentiable (by simp) x).hasDerivAt
    rw [show (fun x => (1 - x) * g x) = (fun x : ℝ => 1 - x) * g from rfl, (h1.mul h2).deriv]
    ring
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 1
    have h2 : HasDerivAt (iteratedDeriv (k + 1) g) (iteratedDeriv (k + 2) g x) x := by
      rw [show iteratedDeriv (k + 2) g = deriv (iteratedDeriv (k + 1) g) from iteratedDeriv_succ]
      exact (hd (k + 1) x).hasDerivAt
    have h3 : HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g x) x := by
      rw [show iteratedDeriv (k + 1) g = deriv (iteratedDeriv k g) from iteratedDeriv_succ]
      exact (hd k x).hasDerivAt
    have := (h1.mul h2).sub (h3.const_mul ((k : ℝ) + 1))
    rw [show (fun x => (1 - x) * iteratedDeriv (k + 1) g x - (k + 1) * iteratedDeriv k g x) =
      ((fun x : ℝ => 1 - x) * iteratedDeriv (k + 1) g - fun y => ((k : ℝ) + 1) * iteratedDeriv k g y) from rfl,
      this.deriv]
    push_cast
    ring

def A : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | (k + 2) => A (k + 1) - (k + 1) * A k

lemma f_rec (k : ℕ) :
    iteratedDeriv (k + 2) f 0 = iteratedDeriv (k + 1) f 0 - (k + 1) * iteratedDeriv k f 0 := by
  rw [iteratedDeriv_succ', deriv_f, iter_mul f f_smooth k]
  simp

lemma A_eq : ∀ k : ℕ, (A k : ℝ) = iteratedDeriv k f 0
  | 0 => by simp [A, f]
  | 1 => by simp [A, deriv_f, f]
  | (k + 2) => by
    rw [f_rec, ← A_eq k, ← A_eq (k + 1)]
    simp [A]



/-- pairwise disjoint family -/
def PD (F : Finset (Finset ℕ)) : Prop := ∀ e ∈ F, ∀ e' ∈ F, e ≠ e' → Disjoint e e'

instance (F : Finset (Finset ℕ)) : Decidable (PD F) := by unfold PD; infer_instance

def P (X : Finset ℕ) : Finset (Finset (Finset ℕ)) := ((X.powersetCard 2).powerset.filter PD)

def M (X : Finset ℕ) : ℤ := ∑ F ∈ P X, (-1 : ℤ) ^ F.card

lemma mem_P {X : Finset ℕ} {F : Finset (Finset ℕ)} :
    F ∈ P X ↔ (∀ e ∈ F, e ⊆ X ∧ e.card = 2) ∧ PD F := by
  simp only [P, mem_filter, mem_powerset, subset_iff, mem_powersetCard]

lemma P_decomp (p : ℕ) (T : Finset ℕ) (hp : p ∉ T) :
    P (insert p T) = P T ∪ T.biUnion (fun q => (P (T.erase q)).image (insert {p, q})) := by
  ext F
  simp only [mem_union, mem_biUnion, mem_image]
  constructor
  · intro hF
    rw [mem_P] at hF
    obtain ⟨hE, hD⟩ := hF
    by_cases h : ∃ e ∈ F, p ∈ e
    · right
      obtain ⟨e, heF, hpe⟩ := h
      obtain ⟨heX, hec⟩ := hE e heF
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hec
      -- e = {a, b} contains p
      have : ∃ q, q ∈ T ∧ ({a, b} : Finset ℕ) = {p, q} := by
        rcases mem_insert.mp hpe with h1 | h1
        · subst h1
          have hb := heX (show b ∈ ({p, b} : Finset ℕ) by simp)
          rcases mem_insert.mp hb with h2 | h2
          · exact absurd h2.symm hab
          · exact ⟨b, h2, rfl⟩
        · rw [mem_singleton] at h1
          subst h1
          have ha := heX (show a ∈ ({a, p} : Finset ℕ) by simp)
          rcases mem_insert.mp ha with h2 | h2
          · exact absurd h2 hab
          · exact ⟨a, h2, pair_comm _ _⟩
      obtain ⟨q, hqT, hpq⟩ := this
      refine ⟨q, hqT, F.erase {p, q}, ?_, ?_⟩
      · rw [mem_P]
        refine ⟨fun e' he' => ?_, fun e1 h1 e2 h2 hne => hD e1 (mem_of_mem_erase h1) e2
          (mem_of_mem_erase h2) hne⟩
        obtain ⟨hne, he'F⟩ := mem_erase.mp he'
        obtain ⟨he'X, he'c⟩ := hE e' he'F
        have hdis : Disjoint ({p, q} : Finset ℕ) e' := by
          rw [← hpq]
          exact hD _ heF _ he'F (by rw [hpq]; exact fun h => hne h.symm)
        refine ⟨fun x hx => ?_, he'c⟩
        have hxp : x ≠ p := fun h => disjoint_left.mp hdis (by simp [h]) hx
        have hxq : x ≠ q := fun h => disjoint_left.mp hdis (by simp [h]) hx
        have := he'X hx
        rcases mem_insert.mp this with h | h
        · exact absurd h hxp
        · exact mem_erase.mpr ⟨hxq, h⟩
      · rw [insert_erase]
        rw [← hpq]; exact heF
    · left
      push Not at h
      rw [mem_P]
      refine ⟨fun e he => ⟨fun x hx => ?_, (hE e he).2⟩, hD⟩
      have := (hE e he).1 hx
      rcases mem_insert.mp this with h' | h'
      · exact absurd (h' ▸ hx) (h e he)
      · exact h'
  · rintro (hF | ⟨q, hqT, F', hF', rfl⟩)
    · rw [mem_P] at hF ⊢
      exact ⟨fun e he => ⟨(hF.1 e he).1.trans (subset_insert _ _), (hF.1 e he).2⟩, hF.2⟩
    · rw [mem_P] at hF' ⊢
      have hpq : p ≠ q := fun h => hp (h ▸ hqT)
      have key : ∀ e ∈ F', Disjoint ({p, q} : Finset ℕ) e := by
        intro e he
        rw [disjoint_left]
        intro x hx hxe
        have := (hF'.1 e he).1 hxe
        rcases mem_insert.mp hx with h | h
        · subst h; exact hp (mem_of_mem_erase this)
        · rw [mem_singleton] at h; subst h; exact (mem_erase.mp this).1 rfl
      refine ⟨fun e he => ?_, ?_⟩
      · rcases mem_insert.mp he with h | h
        · subst h
          refine ⟨?_, card_pair hpq⟩
          intro x hx
          rcases mem_insert.mp hx with h | h
          · rw [h]; exact mem_insert_self _ _
          · rw [mem_singleton] at h; rw [h]; exact mem_insert_of_mem hqT
        · exact ⟨((hF'.1 e h).1.trans (erase_subset _ _)).trans (subset_insert _ _), (hF'.1 e h).2⟩
      · intro e1 h1 e2 h2 hne
        rcases mem_insert.mp h1 with h1 | h1 <;> rcases mem_insert.mp h2 with h2 | h2
        · exact absurd (h1.trans h2.symm) hne
        · subst h1; exact key e2 h2
        · subst h2; exact (key e1 h1).symm
        · exact hF'.2 e1 h1 e2 h2 hne

lemma M_rec (p : ℕ) (T : Finset ℕ) (hp : p ∉ T) :
    M (insert p T) = M T - ∑ q ∈ T, M (T.erase q) := by
  have hnotin : ∀ q ∈ T, ∀ F' ∈ P (T.erase q), ({p, q} : Finset ℕ) ∉ F' := by
    intro q hq F' hF' hmem
    rw [mem_P] at hF'
    have := (hF'.1 _ hmem).1 (mem_insert_self p {q})
    exact hp (mem_of_mem_erase this)
  rw [M, P_decomp p T hp, sum_union, sum_biUnion]
  · rw [M, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun q hq => ?_
    rw [sum_image, M, ← sum_neg_distrib]
    · refine sum_congr rfl fun F' hF' => ?_
      rw [card_insert_of_notMem (hnotin q hq F' hF'), pow_succ]
      ring
    · intro F1 h1 F2 h2 heq
      have := congrArg (fun F => F.erase ({p, q} : Finset ℕ)) heq
      rwa [erase_insert (hnotin q hq F1 h1), erase_insert (hnotin q hq F2 h2)] at this
  · intro q1 hq1 q2 hq2 hne
    rw [Function.onFun, disjoint_left]
    intro F hF1 hF2
    obtain ⟨F1, hF1', rfl⟩ := mem_image.mp hF1
    obtain ⟨F2, hF2', heq⟩ := mem_image.mp hF2
    have hm : ({p, q1} : Finset ℕ) ∈ insert {p, q2} F2 := by rw [heq]; exact mem_insert_self _ _
    rcases mem_insert.mp hm with h | h
    · apply hne
      have : q1 ∈ ({p, q2} : Finset ℕ) := h ▸ (by simp)
      rcases mem_insert.mp this with h' | h'
      · exact absurd (h' ▸ hq1) hp
      · exact mem_singleton.mp h'
    · rw [mem_P] at hF2'
      have := (hF2'.1 _ h).1 (mem_insert_self p {q1})
      exact hp (mem_of_mem_erase this)
  · rw [disjoint_left]
    intro F hF hF'
    obtain ⟨q, hq, hF2⟩ := mem_biUnion.mp hF'
    obtain ⟨F', hF'', rfl⟩ := mem_image.mp hF2
    rw [mem_P] at hF
    have := (hF.1 _ (mem_insert_self _ _)).1 (mem_insert_self p {q})
    exact hp this

lemma M_eq : ∀ n : ℕ, ∀ T : Finset ℕ, T.card = n → M T = A n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T hT
    rcases n with _ | m
    · rw [card_eq_zero] at hT
      subst hT
      decide
    · obtain ⟨p, hpT⟩ : T.Nonempty := card_pos.mp (by omega)
      have hT' : T = insert p (T.erase p) := (insert_erase hpT).symm
      have hc : (T.erase p).card = m := by rw [card_erase_of_mem hpT, hT]; rfl
      rw [hT', M_rec p _ (notMem_erase p T), ih m (by omega) _ hc]
      have : ∀ q ∈ T.erase p, M ((T.erase p).erase q) = A (m - 1) := by
        intro q hq
        apply ih (m - 1) (by omega)
        rw [card_erase_of_mem hq, hc]
      rw [sum_congr rfl this, sum_const, hc]
      rcases m with _ | m
      · simp [A]
      · simp [A]


open OMA.S_mo_199001

lemma prime_mem_of_dvd {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) {x : ℕ} (hx : x.Prime)
    (h : x ∣ ∏ p ∈ T, p) : x ∈ T := by
  obtain ⟨q, hq, hxq⟩ := (hx.prime.dvd_finsetProd_iff _).mp h
  rwa [(Nat.prime_dvd_prime_iff_eq hx (hT q hq)).mp hxq]

lemma sqf_aux (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (x : ℕ) (hx : x ∈ T) :
    ¬ x * x ∣ ∏ p ∈ T, p := by
  intro h
  rw [← mul_prod_erase T (fun p => p) hx] at h
  have h2 : x ∣ ∏ p ∈ T.erase x, p := Nat.dvd_of_mul_dvd_mul_left (hT x hx).pos h
  obtain ⟨q, hq, hxq⟩ := ((hT x hx).prime.dvd_finsetProd_iff _).mp h2
  have := (Nat.prime_dvd_prime_iff_eq (hT x hx) (hT q (mem_of_mem_erase hq))).mp hxq
  exact (mem_erase.mp hq).1 this.symm

lemma sqf (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) : Squarefree (∏ p ∈ T, p) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro x hx h
  exact sqf_aux T hT x (prime_mem_of_dvd hT hx (dvd_trans (dvd_mul_right x x) h)) h

def g (e : Finset ℕ) : ℕ := ∏ p ∈ e, p

lemma g_inj (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) {e1 e2 : Finset ℕ} (h1 : e1 ⊆ T)
    (h2 : e2 ⊆ T) (h : g e1 = g e2) : e1 = e2 := by
  have p1 : ∀ p ∈ e1, p.Prime := fun p hp => hT p (h1 hp)
  have p2 : ∀ p ∈ e2, p.Prime := fun p hp => hT p (h2 hp)
  rw [← Nat.primeFactors_prod p1, ← Nat.primeFactors_prod p2]
  unfold g at h
  rw [h]

lemma semi_eq (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    semiprimeDivisors (∏ p ∈ T, p) = (T.powersetCard 2).image g := by
  ext d
  simp only [semiprimeDivisors, mem_filter, Nat.mem_divisors, mem_image, mem_powersetCard]
  constructor
  · rintro ⟨⟨hd, hne⟩, hΩ⟩
    have hsd : Squarefree d := (sqf T hT).squarefree_of_dvd hd
    refine ⟨d.primeFactors, ⟨fun x hx => prime_mem_of_dvd hT (Nat.prime_of_mem_primeFactors hx)
      (dvd_trans (Nat.dvd_of_mem_primeFactors hx) hd), ?_⟩, Nat.prod_primeFactors_of_squarefree hsd⟩
    rw [Nat.primeFactors, List.toFinset_card_of_nodup hsd.nodup_primeFactorsList, hΩ]
  · rintro ⟨e, ⟨heT, hec⟩, rfl⟩
    refine ⟨⟨prod_dvd_prod_of_subset _ _ _ heT, ?_⟩, ?_⟩
    · rw [prod_ne_zero_iff]
      exact fun p hp => (hT p hp).ne_zero
    · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hec
      have ha := hT a (heT (by simp))
      have hb := hT b (heT (by simp))
      simp only [g, prod_pair hab]
      rw [(Nat.perm_primeFactorsList_mul ha.ne_zero hb.ne_zero).length_eq, List.length_append,
        Nat.primeFactorsList_prime ha, Nat.primeFactorsList_prime hb]
      rfl

lemma dvd_iff (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (F : Finset (Finset ℕ))
    (hF : F ⊆ T.powersetCard 2) : (∏ e ∈ F, g e) ∣ ∏ p ∈ T, p ↔ PD F := by
  constructor
  · intro h e he e' he' hne
    rw [disjoint_left]
    intro x hxe hxe'
    have hxT : x ∈ T := (mem_powersetCard.mp (hF he)).1 hxe
    apply sqf_aux T hT x hxT
    refine dvd_trans ?_ h
    rw [← mul_prod_erase F g he, ← mul_prod_erase (F.erase e) g (mem_erase.mpr ⟨hne.symm, he'⟩),
      ← mul_assoc]
    exact dvd_mul_of_dvd_left (mul_dvd_mul (dvd_prod_of_mem _ hxe) (dvd_prod_of_mem _ hxe')) _
  · intro h
    have hpd : (F : Set (Finset ℕ)).PairwiseDisjoint id := fun e he e' he' hne =>
      h e he e' he' hne
    have := prod_biUnion (f := fun p : ℕ => p) hpd
    simp only [id] at this
    unfold g
    rw [← this]
    apply prod_dvd_prod_of_subset
    intro x hx
    obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hx
    exact (mem_powersetCard.mp (hF he)).1 hxe

lemma coeff_eq (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) : coeff (∏ p ∈ T, p) = M T := by
  have hinj : ∀ F ∈ (T.powersetCard 2).powerset, Set.InjOn g ↑F := by
    intro F hF e1 h1 e2 h2 h
    exact g_inj T hT (mem_powersetCard.mp (mem_powerset.mp hF h1)).1
      (mem_powersetCard.mp (mem_powerset.mp hF h2)).1 h
  have himg : Set.InjOn (image g) ↑((T.powersetCard 2).powerset) := by
    intro F1 h1 F2 h2 h
    have key : ∀ F1 F2 : Finset (Finset ℕ), F1 ∈ (T.powersetCard 2).powerset →
        F2 ∈ (T.powersetCard 2).powerset → image g F1 = image g F2 → F1 ⊆ F2 := by
      intro F1 F2 h1 h2 h e he
      have : g e ∈ image g F2 := h ▸ mem_image_of_mem g he
      obtain ⟨e2, he2, hg⟩ := mem_image.mp this
      rwa [← g_inj T hT (mem_powersetCard.mp (mem_powerset.mp h2 he2)).1
        (mem_powersetCard.mp (mem_powerset.mp h1 he)).1 hg]
    exact Subset.antisymm (key F1 F2 h1 h2 h) (key F2 F1 h2 h1 h.symm)
  unfold coeff M P
  rw [semi_eq T hT, powerset_image, filter_image, sum_image]
  · have hfc : ((T.powersetCard 2).powerset.filter fun F => (∏ d ∈ image g F, d) ∣ ∏ p ∈ T, p) =
        (T.powersetCard 2).powerset.filter PD := by
      apply filter_congr
      intro F hF
      rw [prod_image (hinj F hF)]
      exact dvd_iff T hT F (mem_powerset.mp hF)
    rw [hfc]
    apply sum_congr rfl
    intro F hF
    rw [card_image_of_injOn (hinj F (mem_filter.mp hF).1)]
  · intro F1 h1 F2 h2 h
    exact himg (mem_filter.mp h1).1 (mem_filter.mp h2).1 h

end OMA.P199001

theorem OMA.solution : type_of% @OMA.S_mo_199001.main := by
  intro k _
  have hinj : Function.Injective (Nat.nth Nat.Prime) := Nat.nth_injective Nat.infinite_setOfPred_prime
  have hT : ∀ p ∈ (Finset.range k).image (Nat.nth Nat.Prime), p.Prime := by
    intro p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    exact Nat.prime_nth_prime i
  have hprim : OMA.S_mo_199001.primorialK k = ∏ p ∈ (Finset.range k).image (Nat.nth Nat.Prime), p := by
    rw [OMA.S_mo_199001.primorialK, Finset.prod_image (fun a _ b _ h => hinj h)]
  have hcard : ((Finset.range k).image (Nat.nth Nat.Prime)).card = k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  rw [hprim, OMA.P199001.coeff_eq _ hT, OMA.P199001.M_eq k _ hcard, OMA.P199001.A_eq]
  rfl
