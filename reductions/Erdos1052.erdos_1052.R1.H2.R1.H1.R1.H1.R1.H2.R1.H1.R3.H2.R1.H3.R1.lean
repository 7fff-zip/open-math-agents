import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R3_H2_R1

/-!
# Three or more roots: close fourteen more residue classes of the exponent

This continues the parent reduction, which closed ten classes of `a`. The idea is the
same. Let `F = {7,17,67,83,331,661}`. A prime `r > 3` that divides `2^a+1` is a root,
so `r ∈ Q`. The closure runs `a+1` rounds, so the large prime factors of `r+1` are in
`Q`, and when `a ≥ 1` so are the large prime factors of `q+1` for each such `q`.
Here every new class gives a chain that ends at `7 ∈ F`, which contradicts
`Disjoint Q F`. When `2` has order `2t` modulo `r`, the prime `r` divides `2^a+1`
exactly for `a ≡ t (mod 2t)`.

Depth one, where `7 ∣ r+1`:

| class of `a` | `r` |
|---|---|
| `22 mod 44` | `2113` |
| `37 mod 74` | `1777` |
| `51 mod 102` | `307` |
| `69 mod 138` | `139` |
| `97 mod 194` | `1553` |
| `107 mod 214` | `643` |
| `131 mod 262` | `1049` |
| `192 mod 384` | `769` |

Depth two, a chain `r → q → 7` with `q ∣ r+1` and `7 ∣ q+1`:

| class of `a` | chain |
|---|---|
| `48 mod 96` | `193 → 97 → 7` |
| `59 mod 118` | `2833 → 13 → 7` |
| `57 mod 114` | `571 → 13 → 7` |
| `46 mod 92` | `277 → 139 → 7` |
| `83 mod 166` | `1163 → 97 → 7` |
| `81 mod 162` | `163 → 41 → 7` |

Together with the parent's ten classes, the closed set has density about `0.4166`
(the parent's ten alone have `0.3320`).

* `H1`, `H2`: the order facts, each a finite computation of `2^n mod r`.
* `H3`: the step itself, required only for `a` outside all twenty-four classes.

The bound `A` passes through unchanged. The balance-equation API is by adammcarter and
Dugongue. The root closure comes from the reduction by drdedge, and the ten parent
classes come from the parent reduction.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R3_H2_R1_H3_R1

open Finset Function

/-- Orders of 2 at eight primes `r` with `7 ∣ r+1`. -/
def H1 : Prop :=
  ∀ a : ℕ,
    (a % 44 = 22 → 2113 ∣ 2^a+1) ∧ (a % 74 = 37 → 1777 ∣ 2^a+1) ∧
    (a % 102 = 51 → 307 ∣ 2^a+1) ∧ (a % 138 = 69 → 139 ∣ 2^a+1) ∧
    (a % 194 = 97 → 1553 ∣ 2^a+1) ∧ (a % 214 = 107 → 643 ∣ 2^a+1) ∧
    (a % 262 = 131 → 1049 ∣ 2^a+1) ∧ (a % 384 = 192 → 769 ∣ 2^a+1)

/-- Orders of 2 at six primes `r` with a chain `r → q → 7`. -/
def H2 : Prop :=
  ∀ a : ℕ,
    (a % 96 = 48 → 193 ∣ 2^a+1) ∧ (a % 118 = 59 → 2833 ∣ 2^a+1) ∧
    (a % 114 = 57 → 571 ∣ 2^a+1) ∧ (a % 92 = 46 → 277 ∣ 2^a+1) ∧
    (a % 166 = 83 → 1163 ∣ 2^a+1) ∧ (a % 162 = 81 → 163 ∣ 2^a+1)

/-- The step, required only outside the twenty-four closed residue classes. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ a : ℕ,
    ¬ (a % 8 = 4 ∨ a % 12 = 6 ∨ a % 20 = 10 ∨ a % 30 = 15 ∨ a % 48 = 24 ∨
       a % 50 = 25 ∨ a % 66 = 33 ∨ a % 72 = 36 ∨ a % 82 = 41 ∨ a % 100 = 50) →
    ¬ (a % 44 = 22 ∨ a % 74 = 37 ∨ a % 102 = 51 ∨ a % 138 = 69 ∨ a % 194 = 97 ∨
       a % 214 = 107 ∨ a % 262 = 131 ∨ a % 384 = 192 ∨ a % 96 = 48 ∨ a % 118 = 59 ∨
       a % 114 = 57 ∨ a % 92 = 46 ∨ a % 166 = 83 ∨ a % 162 = 81) →
    let roots := (2^a+1).primeFactors.filter (3 < ·)
    3 ≤ roots.card →
    let Q := (fun s : Finset ℕ => s ∪ s.biUnion
      (fun p => (p+1).primeFactors.filter (3 < ·)))^[a+1] roots
    Disjoint Q {7,17,67,83,331,661} →
    (2^a+1)*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q, p) →
    a ≤ A

lemma sub_iterate (f : Finset ℕ → Finset ℕ) (hf : ∀ s, s ⊆ f s) :
    ∀ n s, s ⊆ f^[n] s := by
  intro n
  induction n with
  | zero => intro s; exact le_rfl
  | succ n ih =>
    intro s
    rw [Function.iterate_succ_apply']
    exact (ih s).trans (hf _)

/-- One closure round: if `p` is in round `n`, the large prime factors of `p+1` are in
round `n+1`. -/
lemma mem_succ {s₀ : Finset ℕ} {n p q : ℕ}
    (hp : p ∈ (fun s : Finset ℕ => s ∪ s.biUnion
      (fun p => (p+1).primeFactors.filter (3 < ·)))^[n] s₀)
    (hqp : q.Prime) (hq3 : 3 < q) (hqd : q ∣ p+1) :
    q ∈ (fun s : Finset ℕ => s ∪ s.biUnion
      (fun p => (p+1).primeFactors.filter (3 < ·)))^[n+1] s₀ := by
  rw [Function.iterate_succ_apply']
  apply Finset.mem_union_right
  rw [Finset.mem_biUnion]
  exact ⟨p, hp, Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hqp, hqd, by omega⟩, hq3⟩⟩

/-- A root lies in every round of the closure. -/
lemma mem_root {a r : ℕ} (hr : r.Prime) (hr3 : 3 < r) (hd : r ∣ 2^a+1) (n : ℕ) :
    r ∈ (fun s : Finset ℕ => s ∪ s.biUnion
      (fun p => (p+1).primeFactors.filter (3 < ·)))^[n]
      ((2^a+1).primeFactors.filter (3 < ·)) :=
  sub_iterate _ (fun s => Finset.subset_union_left) n _
    (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr, hd, by positivity⟩, hr3⟩)

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R3_H2_R1.H3 := by
  rintro h1 h2 ⟨A, h3⟩
  refine ⟨A, ?_⟩
  intro a hold roots hcard Q hdisj hbal
  by_cases hc : (a % 44 = 22 ∨ a % 74 = 37 ∨ a % 102 = 51 ∨ a % 138 = 69 ∨ a % 194 = 97 ∨
       a % 214 = 107 ∨ a % 262 = 131 ∨ a % 384 = 192 ∨ a % 96 = 48 ∨ a % 118 = 59 ∨
       a % 114 = 57 ∨ a % 92 = 46 ∨ a % 166 = 83 ∨ a % 162 = 81)
  · exfalso
    have h7 : (7 : ℕ) ∈ ({7,17,67,83,331,661} : Finset ℕ) := by simp
    -- depth one: `7 ∣ r+1`
    have d1 : ∀ r : ℕ, r.Prime → 3 < r → r ∣ 2^a+1 → 7 ∣ r+1 → False := by
      intro r hr hr3 hd h
      exact Finset.disjoint_left.mp hdisj
        (mem_succ (mem_root hr hr3 hd a) (by norm_num) (by norm_num) h) h7
    -- depth two: `q ∣ r+1` and `7 ∣ q+1`, needs `a ≥ 1`
    have d2 : ∀ r q : ℕ, 1 ≤ a → r.Prime → 3 < r → r ∣ 2^a+1 →
        q.Prime → 3 < q → q ∣ r+1 → 7 ∣ q+1 → False := by
      intro r q ha hr hr3 hd hq hq3 hqd h
      obtain ⟨n, rfl⟩ : ∃ n, a = n+1 := ⟨a-1, by omega⟩
      exact Finset.disjoint_left.mp hdisj
        (mem_succ (mem_succ (mem_root hr hr3 hd n) hq hq3 hqd) (by norm_num) (by norm_num) h) h7
    obtain ⟨c2113, c1777, c307, c139, c1553, c643, c1049, c769⟩ := h1 a
    obtain ⟨c193, c2833, c571, c277, c1163, c163⟩ := h2 a
    rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact d1 2113 (by norm_num) (by norm_num) (c2113 h) (by norm_num)
    · exact d1 1777 (by norm_num) (by norm_num) (c1777 h) (by norm_num)
    · exact d1 307 (by norm_num) (by norm_num) (c307 h) (by norm_num)
    · exact d1 139 (by norm_num) (by norm_num) (c139 h) (by norm_num)
    · exact d1 1553 (by norm_num) (by norm_num) (c1553 h) (by norm_num)
    · exact d1 643 (by norm_num) (by norm_num) (c643 h) (by norm_num)
    · exact d1 1049 (by norm_num) (by norm_num) (c1049 h) (by norm_num)
    · exact d1 769 (by norm_num) (by norm_num) (c769 h) (by norm_num)
    · exact d2 193 97 (by omega) (by norm_num) (by norm_num) (c193 h)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact d2 2833 13 (by omega) (by norm_num) (by norm_num) (c2833 h)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact d2 571 13 (by omega) (by norm_num) (by norm_num) (c571 h)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact d2 277 139 (by omega) (by norm_num) (by norm_num) (c277 h)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact d2 1163 97 (by omega) (by norm_num) (by norm_num) (c1163 h)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact d2 163 41 (by omega) (by norm_num) (by norm_num) (c163 h)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact h3 a hold hc hcard hdisj hbal

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R3_H2_R1_H3_R1
