import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R1_H3_R1
import Mathlib

/-!
# Repeating a progression-free set with period 4N

Step H2 of reduction R1.H2.R14.H2.R1.H3.R1 of Erdős 142 (reduction by @bennybuoy): if
S ⊆ [1, N] has no k-term progression of positive step and P = 4Nq, there is A ⊆ [0, P) with
|A| = q |S| such that exactly q^2 |S| pairs (x, d) in [0, P)^2 have x + t d mod P in A for all
t < k. An elementary counting argument.

Proof. A is the set of x < P with x mod 4N in S; x ↦ (x mod 4N, x / 4N) is a bijection of A
with S × [0, q). If x + t d mod P is in A for all t < k, the residues y_t = (x + t d) mod 4N
lie in S ⊆ [1, N]. Let d0 = d mod 4N. If d0 < 2N, then y_t + d0 < 4N, so y_(t+1) = y_t + d0
and the y_t form a progression in S of step d0, hence d0 = 0. If d0 ≥ 2N, then
y_t + d0 ≥ 4N (otherwise y_(t+1) > N), so y_(t+1) = y_t - (4N - d0) and the y_t read backwards
form a progression in S of positive step, which is impossible. So 4N divides d, and
(x, j) ↦ (x, 4N j) is a bijection of A × [0, q) with the pairs counted.
-/

namespace OMAPad

/-- If x, x + d, ..., x + (k-1) d all reduce modulo 4N into a set S ⊆ [1, N] that contains no
k-term progression of positive step, then 4N divides d. -/
theorem step_zero (N k : ℕ) (hN : 0 < N) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ t < k, a + t * d ∈ S) (x d : ℕ)
    (h : ∀ t < k, (x + t * d) % (4 * N) ∈ S) : d % (4 * N) = 0 := by
  have hb : ∀ t < k, 1 ≤ (x + t * d) % (4 * N) ∧ (x + t * d) % (4 * N) ≤ N :=
    fun t ht => Finset.mem_Icc.mp (hS (h t ht))
  have hstep : ∀ t, (x + (t + 1) * d) % (4 * N)
      = ((x + t * d) % (4 * N) + d % (4 * N)) % (4 * N) := by
    intro t
    rw [← Nat.add_mod]
    congr 1
    ring
  have hN4 : 0 < 4 * N := by omega
  have hdlt : d % (4 * N) < 4 * N := Nat.mod_lt _ hN4
  by_contra hd0
  by_cases hc : d % (4 * N) < 2 * N
  · have hcl : ∀ t, t < k → (x + t * d) % (4 * N) = x % (4 * N) + t * (d % (4 * N)) := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht
        have i1 := ih (by omega)
        have b1 := hb t (by omega)
        have e1 : ((x + t * d) % (4 * N) + d % (4 * N)) % (4 * N)
            = (x + t * d) % (4 * N) + d % (4 * N) := Nat.mod_eq_of_lt (by omega)
        rw [hstep t, e1, i1]
        ring
    exact hfree ⟨x % (4 * N), d % (4 * N), Nat.pos_of_ne_zero hd0, fun t ht => by
      rw [← hcl t ht]; exact h t ht⟩
  · obtain ⟨e, he⟩ : ∃ e, e = 4 * N - d % (4 * N) := ⟨_, rfl⟩
    have hcl : ∀ t, t < k → (x + t * d) % (4 * N) + t * e = x % (4 * N) := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht
        have i1 := ih (by omega)
        have b1 := hb t (by omega)
        have b2 := hb (t + 1) ht
        rw [hstep t] at b2 ⊢
        by_cases hlt : (x + t * d) % (4 * N) + d % (4 * N) < 4 * N
        · rw [Nat.mod_eq_of_lt hlt] at b2
          omega
        · have e1 : ((x + t * d) % (4 * N) + d % (4 * N)) % (4 * N)
              = (x + t * d) % (4 * N) + d % (4 * N) - 4 * N := by
            rw [Nat.mod_eq_sub_mod (by omega)]
            exact Nat.mod_eq_of_lt (by omega)
          rw [e1]
          have e2 : (t + 1) * e = t * e + e := by ring
          omega
    have hk0 : 0 < k := by
      by_contra hk0
      exact hfree ⟨0, 1, one_pos, fun t ht => by omega⟩
    have he0 : 0 < e := by omega
    refine hfree ⟨(x + (k - 1) * d) % (4 * N), e, he0, fun t ht => ?_⟩
    have c1 := hcl (k - 1) (by omega)
    have c2 := hcl (k - 1 - t) (by omega)
    have c3 : (k - 1) * e = (k - 1 - t) * e + t * e := by
      rw [← Nat.add_mul]; congr 1; omega
    have c4 : (x + (k - 1) * d) % (4 * N) + t * e = (x + (k - 1 - t) * d) % (4 * N) := by
      omega
    rw [c4]
    exact h _ (by omega)

/-- Repeating an AP-free S ⊆ [1, N] with period 4N inside [0, 4Nq): the resulting set has
q |S| elements and exactly q^2 |S| pairs (x, d) whose k-term progression modulo 4Nq stays in
it. -/
theorem pad (k N q : ℕ) (hN : 0 < N) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc 1 N)
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ t < k, a + t * d ∈ S) :
    ∃ A : Finset ℕ, A ⊆ Finset.range (4 * N * q) ∧ A.card = q * S.card ∧
      (((Finset.range (4 * N * q)).product (Finset.range (4 * N * q))).filter
        (fun p => ∀ t : Fin k, (p.1 + t.val * p.2) % (4 * N * q) ∈ A)).card
          = q ^ 2 * S.card := by
  have hM : 0 < 4 * N := by omega
  have hdvd : 4 * N ∣ 4 * N * q := Dvd.intro _ rfl
  have hSlt : ∀ s ∈ S, s < 4 * N := fun s hs => by
    have := Finset.mem_Icc.mp (hS hs); omega
  have hk0 : 0 < k := by
    by_contra hk0
    exact hfree ⟨0, 1, one_pos, fun t ht => by omega⟩
  obtain ⟨A, hA⟩ : ∃ A : Finset ℕ,
      A = (Finset.range (4 * N * q)).filter (fun x => x % (4 * N) ∈ S) := ⟨_, rfl⟩
  have hmemA : ∀ x, x ∈ A ↔ x < 4 * N * q ∧ x % (4 * N) ∈ S := by
    intro x
    rw [hA, Finset.mem_filter, Finset.mem_range]
  have hcardA : A.card = q * S.card := by
    rw [mul_comm, ← Finset.card_range q, ← Finset.card_product]
    symm
    apply Finset.card_bij (fun p _ => p.1 + 4 * N * p.2)
    · intro p hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
      have h2' := Finset.mem_range.mp h2
      have h1' := hSlt _ h1
      show p.1 + 4 * N * p.2 ∈ A
      rw [hmemA]
      refine ⟨?_, ?_⟩
      · calc p.1 + 4 * N * p.2 < 4 * N + 4 * N * p.2 := by omega
          _ = 4 * N * (p.2 + 1) := by ring
          _ ≤ 4 * N * q := Nat.mul_le_mul_left _ (by omega)
      · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1']; exact h1
    · intro p hp p' hp' heq
      have heq' : p.1 + 4 * N * p.2 = p'.1 + 4 * N * p'.2 := heq
      have h1 := hSlt _ (Finset.mem_product.mp hp).1
      have h1' := hSlt _ (Finset.mem_product.mp hp').1
      have m : (p.1 + 4 * N * p.2) % (4 * N) = (p'.1 + 4 * N * p'.2) % (4 * N) := by
        rw [heq']
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1,
        Nat.mod_eq_of_lt h1'] at m
      have m2 : 4 * N * p.2 = 4 * N * p'.2 := by omega
      exact Prod.ext m (Nat.eq_of_mul_eq_mul_left hM m2)
    · intro x hx
      obtain ⟨hx1, hx2⟩ := (hmemA x).mp hx
      exact ⟨(x % (4 * N), x / (4 * N)),
        Finset.mem_product.mpr ⟨hx2, Finset.mem_range.mpr (Nat.div_lt_of_lt_mul hx1)⟩,
        Nat.mod_add_div x (4 * N)⟩
  refine ⟨A, ?_, hcardA, ?_⟩
  · rw [hA]; exact Finset.filter_subset _ _
  have hq2 : q ^ 2 * S.card = (A ×ˢ Finset.range q).card := by
    rw [Finset.card_product, hcardA, Finset.card_range]; ring
  rw [hq2, Finset.product_eq_sprod]
  symm
  apply Finset.card_bij (fun p _ => (p.1, 4 * N * p.2))
  · intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    obtain ⟨hx1, hx2⟩ := (hmemA _).mp h1
    have h2' := Finset.mem_range.mp h2
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hx1, Finset.mem_range.mpr ?_⟩, ?_⟩
    · exact Nat.mul_lt_mul_of_pos_left h2' hM
    · intro t
      show (p.1 + t.val * (4 * N * p.2)) % (4 * N * q) ∈ A
      rw [hmemA]
      refine ⟨Nat.mod_lt _ (Nat.mul_pos hM (by omega)), ?_⟩
      have e1 : p.1 + t.val * (4 * N * p.2) = p.1 + 4 * N * (t.val * p.2) := by ring
      rw [Nat.mod_mod_of_dvd _ hdvd, e1, Nat.add_mul_mod_self_left]
      exact hx2
  · intro p hp p' hp' heq
    have heq' : (p.1, 4 * N * p.2) = (p'.1, 4 * N * p'.2) := heq
    have e1 := congrArg Prod.fst heq'
    have e2 := congrArg Prod.snd heq'
    exact Prod.ext e1 (Nat.eq_of_mul_eq_mul_left hM e2)
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp1
    have h1' := Finset.mem_range.mp h1
    have h2' := Finset.mem_range.mp h2
    have hall : ∀ t < k, (p.1 + t * p.2) % (4 * N) ∈ S := by
      intro t ht
      have h3 := ((hmemA _).mp (hp2 ⟨t, ht⟩)).2
      rwa [Nat.mod_mod_of_dvd _ hdvd] at h3
    have hz := step_zero N k hN S hS hfree p.1 p.2 hall
    have hxA : p.1 ∈ A := by
      have h3 := hall 0 hk0
      rw [hmemA]
      refine ⟨h1', ?_⟩
      simpa using h3
    refine ⟨(p.1, p.2 / (4 * N)), Finset.mem_product.mpr
      ⟨hxA, Finset.mem_range.mpr (Nat.div_lt_of_lt_mul h2')⟩, ?_⟩
    show (p.1, 4 * N * (p.2 / (4 * N))) = p
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hz)]

end OMAPad

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R1_H3_R1.H2 := by
  intro k N q _ hN _ S hS hfree
  exact OMAPad.pad k N q hN S hS hfree
