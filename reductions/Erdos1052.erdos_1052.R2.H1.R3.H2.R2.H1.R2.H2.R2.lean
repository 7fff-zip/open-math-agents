import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R2

/-!
# Short runs in the dyadic matching

For a simple odd prime q write f(q) for the odd part of q+1. Take every
row with 4 dividing q+1 and with f(q) equal to one or another simple prime.
The valuation budget makes edges to simple primes injective. With q and
f(q) above seven and 32 not dividing q+1, the multiplier is 4, 8 or 16.
Both ends of an internal edge are 1 modulo 3, forcing multiplier 8.
Thus the residue modulo 7 strictly increases along internal edges.
The count reduces to the high-valuation rows and the low edges which
leave the full row set. The two uniform bounds below remain open.
-/

-- Reduction Erdos1052.erdos_1052.R2.H1.R3.H2.R2.H1.R2.H2.R2 of step Erdos1052.erdos_1052.R2.H1.R3.H2.R2.H1.R2.H2
-- Credit: @Pixelstorm44

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R2_H2_R2

private theorem low_forms {q : ℕ} (h4 : 4 ∣ q+1) (h32 : ¬32 ∣ q+1) :
    q+1 = 4*ordCompl[2] (q+1) ∨ q+1 = 8*ordCompl[2] (q+1) ∨ q+1 = 16*ordCompl[2] (q+1) := by
  let k := (q+1).factorization 2
  have hlo : 2 ≤ k := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp h4
  have hhi : k < 5 := by
    by_contra! h
    exact h32 ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr h)
  have heq : q+1 = 2^k * ordCompl[2] (q+1) := (Nat.ordProj_mul_ordCompl_eq_self _ _).symm
  interval_cases k <;> norm_num at heq <;> tauto

private theorem residue_ne_zero {p l : ℕ} (hp : p.Prime) (hl : l.Prime)
    (h : l < p) : p % l ≠ 0 := by
  intro hz
  exact (Nat.ne_of_lt h) ((Nat.prime_dvd_prime_iff_eq hl hp).mp (Nat.dvd_of_mod_eq_zero hz))

/-- A partial injection whose internal edges raise a rank below seven has
at most seven times as many vertices as edges leaving its domain. -/
private theorem rank_count (L : Finset ℕ) (f : ℕ → ℕ) (inj : (L : Set ℕ).InjOn f)
    (step : ∀ q ∈ L, f q ∈ L → q%7 < f q%7) :
    L.card ≤ 7 * (L.filter (fun q => f q ∉ L)).card := by
  classical
  let E := L.filter (fun q => f q ∉ L)
  let S (i : ℕ) := L.filter (fun q => 7-i ≤ q%7)
  have bound (i : ℕ) (hi : i ≤ 7) : (S i).card ≤ i * E.card := by
    induction i with
    | zero =>
      have hz : S 0 = ∅ := by ext q; simp [S]; omega
      simp [hz]
    | succ i ih =>
      let T := S (i+1)
      have ha : (T.filter (fun q => f q ∈ L)).card ≤ (S i).card := by
        apply Finset.card_le_card_of_injOn f
        · intro q hq
          obtain ⟨ht, hf⟩ := Finset.mem_filter.mp hq
          obtain ⟨hl, hr⟩ := Finset.mem_filter.mp ht
          exact Finset.mem_filter.mpr ⟨hf, by have := step q hl hf; omega⟩
        · exact inj.mono (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      have hb : (T.filter (fun q => f q ∉ L)).card ≤ E.card := by
        apply Finset.card_le_card
        intro q hq
        obtain ⟨ht, hf⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1, hf⟩
      have hh := Finset.card_filter_add_card_filter_not (s := T) (fun q => f q ∈ L)
      have hi' := ih (by omega)
      change T.card ≤ (i+1)*E.card
      rw [Nat.add_mul, one_mul]
      omega
  simpa [S, E] using bound 7 (by decide)

private theorem match_inj {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {P : Finset ℕ} (hp : ∀ q ∈ P, q ∈ n.primeFactors ∧ q ≠ 2 ∧ n.factorization q = 1)
    {q s : ℕ} (hq : q ∈ P) (hs : s ∈ P) (hr : ordCompl[2] (q+1) ∈ P)
    (he : ordCompl[2] (q+1) = ordCompl[2] (s+1)) : q = s := by
  by_contra hne
  let r := ordCompl[2] (q+1)
  have hrp := hp r hr
  have hh := OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2.valuation_budget
    (P := {q,s}) hn (fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      have hxP : x ∈ P := hx.elim (fun e => e ▸ hq) (fun e => e ▸ hs)
      exact ⟨(hp x hxP).1, (hp x hxP).2.2⟩) hrp.2.1
  have rp := Nat.prime_of_mem_primeFactors hrp.1
  have hqv := rp.factorization_pos_of_dvd (by omega : q+1 ≠ 0)
    (show r ∣ q+1 from Nat.ordCompl_dvd _ _)
  have hsv := rp.factorization_pos_of_dvd (by omega : s+1 ≠ 0)
    (show r ∣ s+1 by change ordCompl[2] (q+1) ∣ s+1; rw [he]; exact Nat.ordCompl_dvd _ _)
  simp [hne, hrp.2.2] at hh
  omega

/-- Charge the internal low rows to the rows of large valuation and to the
low edges leaving the entire matching. The error 24 covers small primes. -/
theorem count_rows {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {P : Finset ℕ} (hp : ∀ q ∈ P, q ∈ n.primeFactors ∧ q ≠ 2 ∧ n.factorization q = 1) :
    let F := P.filter (fun q => 4 ∣ q+1 ∧ (ordCompl[2] (q+1) = 1 ∨ ordCompl[2] (q+1) ∈ P))
    let H := F.filter (fun q => 32 ∣ q+1)
    let T := F.filter (fun q => ¬32 ∣ q+1 ∧ ordCompl[2] (q+1) ∈ P ∧ ordCompl[2] (q+1) ∉ F)
    F.card ≤ 8*(H.card+24) + 7*T.card := by
  classical
  intro F H T
  let L := F.filter (fun q => 7 < q ∧ 7 < ordCompl[2] (q+1) ∧ ¬32 ∣ q+1)
  let J := F.filter (fun q => ordCompl[2] (q+1) ∈ P ∧ ordCompl[2] (q+1) < 8)
  have row (q) (h : q ∈ F) : q ∈ P ∧ 4 ∣ q+1 ∧ (ordCompl[2] (q+1) = 1 ∨ ordCompl[2] (q+1) ∈ P) :=
    Finset.mem_filter.mp h
  have target (q) (h : q ∈ L) : ordCompl[2] (q+1) ∈ P := by
    obtain ⟨hf, _, hs, _⟩ := Finset.mem_filter.mp h
    rcases (row q hf).2.2 with e | e
    · omega
    · exact e
  have inj : (L : Set ℕ).InjOn (fun q : ℕ => ordCompl[2] (q+1)) := by
    intro q hq s hs he
    exact match_inj hn hp (row q (Finset.mem_filter.mp hq).1).1
      (row s (Finset.mem_filter.mp hs).1).1 (target q hq) he
  have jcard : J.card ≤ 8 := by
    calc
      J.card ≤ (Finset.range 8).card := by
        apply Finset.card_le_card_of_injOn (fun q : ℕ => ordCompl[2] (q+1))
        · intro q hq
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hq).2.2
        · intro q hq s hs he
          exact match_inj hn hp (row q (Finset.mem_filter.mp hq).1).1
            (row s (Finset.mem_filter.mp hs).1).1 (Finset.mem_filter.mp hq).2.1 he
      _ = 8 := Finset.card_range _
  have cover : F \ L ⊆ H ∪ Finset.range 16 ∪ J := by
    intro q hq
    obtain ⟨hf, hl⟩ := Finset.mem_sdiff.mp hq
    by_cases high : 32 ∣ q+1
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hf, high⟩))
    by_cases small : q < 16
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_range.mpr small))
    have ht : ordCompl[2] (q+1) < 8 := by
      by_contra! h
      exact hl (Finset.mem_filter.mpr ⟨hf, by omega, by omega, high⟩)
    rcases (row q hf).2.2 with e | e
    · have hs := low_forms (row q hf).2.1 high
      rw [e] at hs
      omega
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf, e, ht⟩)
  have bad : (F \ L).card ≤ H.card + 24 := by
    have h₁ := Finset.card_le_card cover
    have h₂ := Finset.card_union_le (H ∪ Finset.range 16) J
    have h₃ := Finset.card_union_le H (Finset.range 16)
    rw [Finset.card_range] at h₃
    omega
  have primeP (q) (hq : q ∈ P) : q.Prime := Nat.prime_of_mem_primeFactors (hp q hq).1
  have forms (q) (hq : q ∈ L) := low_forms (row q (Finset.mem_filter.mp hq).1).2.1
    (Finset.mem_filter.mp hq).2.2.2
  have mod3 (q) (hq : q ∈ L) : q%3 = 1 := by
    obtain ⟨hf, hq7, hr7, _⟩ := Finset.mem_filter.mp hq
    have hq3 := residue_ne_zero (primeP q (row q hf).1) (by decide : Nat.Prime 3) (by omega)
    have hr3 := residue_ne_zero (primeP _ (target q hq)) (by decide : Nat.Prime 3) (by omega)
    rcases forms q hq with eq | eq | eq <;> omega
  have step (q) (hq : q ∈ L) (hr : ordCompl[2] (q+1) ∈ L) : q%7 < ordCompl[2] (q+1)%7 := by
    have hq3 := mod3 q hq
    have hr3 := mod3 _ hr
    have hr7 := residue_ne_zero (primeP _ (target q hq)) (by decide : Nat.Prime 7)
      (Finset.mem_filter.mp hq).2.2.1
    rcases forms q hq with eq | eq | eq <;> omega
  let E := L.filter (fun q => ordCompl[2] (q+1) ∉ L)
  have exits : E.card ≤ (F \ L).card + T.card := by
    have inside : (E.filter (fun q => ordCompl[2] (q+1) ∈ F)).card ≤ (F \ L).card := by
      apply Finset.card_le_card_of_injOn (fun q : ℕ => ordCompl[2] (q+1))
      · intro q hq
        obtain ⟨he, hf⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_sdiff.mpr ⟨hf, (Finset.mem_filter.mp he).2⟩
      · exact inj.mono (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
    have outside : (E.filter (fun q => ordCompl[2] (q+1) ∉ F)).card ≤ T.card := by
      apply Finset.card_le_card
      intro q hq
      obtain ⟨he, hf⟩ := Finset.mem_filter.mp hq
      have hl := (Finset.mem_filter.mp he).1
      obtain ⟨hF, _, _, h32⟩ := Finset.mem_filter.mp hl
      exact Finset.mem_filter.mpr ⟨hF, h32, target q hl, hf⟩
    have := Finset.card_filter_add_card_filter_not (s := E) (fun q => ordCompl[2] (q+1) ∈ F)
    omega
  have sizeL : L.card ≤ 7 * E.card := rank_count L (fun q : ℕ => ordCompl[2] (q+1)) inj step
  have := Finset.card_sdiff_add_card_eq_card (show L ⊆ F from Finset.filter_subset _ _)
  omega

/-- Uniformly bound the rows with at least five factors of two in the successor. -/
def H1 : Prop :=
  ∀ c : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)
    let R := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1)
    4 ≤ P.card → ∀ U : Finset ℕ, U ⊆ R → (∏ r ∈ U, r ^ n.factorization r) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty → (∀ r ∈ R \ U, A < r ^ n.factorization r) →
      let F := P.filter (fun q => 4 ∣ q+1 ∧ (ordCompl[2] (q+1) = 1 ∨ ordCompl[2] (q+1) ∈ P))
      (F.filter (fun q => 32 ∣ q+1)).card ≤ A

/-- Uniformly bound low-valuation edges from these rows to simple primes outside them. -/
def H2 : Prop :=
  ∀ c : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)
    let R := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1)
    4 ≤ P.card → ∀ U : Finset ℕ, U ⊆ R → (∏ r ∈ U, r ^ n.factorization r) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty → (∀ r ∈ R \ U, A < r ^ n.factorization r) →
      let F := P.filter (fun q => 4 ∣ q+1 ∧ (ordCompl[2] (q+1) = 1 ∨ ordCompl[2] (q+1) ∈ P))
      (F.filter (fun q => ¬32 ∣ q+1 ∧ ordCompl[2] (q+1) ∈ P ∧ ordCompl[2] (q+1) ∉ F)).card ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R2.H2 := by
  classical
  intro high terminal c
  obtain ⟨a, ha⟩ := high c
  obtain ⟨b, hb⟩ := terminal c
  refine ⟨8*(a+24)+7*b, ?_⟩
  intro n hn P R hcard U hsub hprod horder hne hlarge D hDP hD _
  have hp (q) (hq : q ∈ P) : q ∈ n.primeFactors ∧ q ≠ 2 ∧ n.factorization q = 1 :=
    Finset.mem_filter.mp hq
  have hac := ha n hn hcard U hsub hprod horder hne (fun r hr => by have := hlarge r hr; omega)
  have hbc := hb n hn hcard U hsub hprod horder hne (fun r hr => by have := hlarge r hr; omega)
  let F := P.filter (fun q => 4 ∣ q+1 ∧ (ordCompl[2] (q+1) = 1 ∨ ordCompl[2] (q+1) ∈ P))
  let M := P.filter (fun q => 4 ∣ q+1 ∧ ordCompl[2] (q+1) = 1)
  have disj : Disjoint M D := by
    apply Finset.disjoint_left.mpr
    intro q hm hd
    have hv : ordCompl[2] (q+1) = 1 := (Finset.mem_filter.mp hm).2.2
    have ht : ordCompl[2] (q+1) ∈ P := (hD q hd).2
    rw [hv] at ht
    exact Nat.not_prime_one (Nat.prime_of_mem_primeFactors (hp 1 ht).1)
  have sub : M ∪ D ⊆ F := by
    intro q hq
    rcases Finset.mem_union.mp hq with h | h
    · obtain ⟨hp, h4, he⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨hp, h4, Or.inl he⟩
    · exact Finset.mem_filter.mpr ⟨hDP h, (hD q h).1, Or.inr (hD q h).2⟩
  have hd := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint disj] at hd
  have bound := count_rows hn hp
  change (F.filter (fun q => 32 ∣ q+1)).card ≤ a at hac
  change (F.filter (fun q => ¬32 ∣ q+1 ∧ ordCompl[2] (q+1) ∈ P ∧ ordCompl[2] (q+1) ∉ F)).card ≤ b at hbc
  change F.card ≤ 8*((F.filter (fun q => 32 ∣ q+1)).card+24) +
    7*(F.filter (fun q => ¬32 ∣ q+1 ∧ ordCompl[2] (q+1) ∈ P ∧ ordCompl[2] (q+1) ∉ F)).card at bound
  change M.card + D.card ≤ _
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R2_H2_R2
