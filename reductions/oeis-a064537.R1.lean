import OMAStatements.S_oeis_a064537

/-!
# Block swaps and an arithmetic stopping problem
At stage k follow the label at the left-block position k+d. Two ordinary
swaps change (k,d) to (k+2,d-3), preserving 3k+2d. At the boundary d=1
or 2, three swaps change it to (k+3,k+d-4). Thus the new scalar is 5z
when the old one was 3z+1, and 5z+3 when it was 3z+2. An offset of three
delivers the label to a fixed position.
-/
namespace OMA.R_oeis_a064537_R1
open OMA.S_oeis_a064537

lemma swap_involutive (k n : ℕ) : P k (P k n) = n := by
  unfold P
  split <;> split_ifs <;> omega

lemma row_injective (k : ℕ) : Function.Injective (B k) := by
  induction k with
  | zero => exact fun _ _ h => h
  | succ k ih =>
    intro x y h
    have he := ih h
    simpa only [swap_involutive] using congrArg (P (k+1)) he

lemma row_positive (k n : ℕ) (hn : 0 < n) : 0 < B k n := by
  induction k generalizing n with
  | zero => exact hn
  | succ k ih =>
    apply ih
    unfold P
    split_ifs <;> omega

lemma stabilized (k n : ℕ) (h : n ≤ k) : B k n = a n := by
  induction k with
  | zero => simp_all [a]
  | succ k ih =>
    by_cases hn : n ≤ k
    · rw [B, show P (k+1) n = n by simp [P,show ¬(k+1+1 ≤ n) by omega,show ¬(2*(k+1)+1 ≤ n) by omega]]
      exact ih hn
    · have : n=k+1 := by omega
      subst n
      rfl

lemma untouched (k n : ℕ) (h : 3*k < n) : B k n = n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [B, show P (k+1) n=n by
      unfold P; split_ifs <;> omega]
    exact ih (by omega)

/-- After t boundary tests, at most two of three residue classes survive at
each level. Every label outside the surviving classes is already in the range. -/
def H1 : Prop :=
  let f := fun n : ℕ => if n%3=1 then 5*(n/3) else 5*(n/3)+3
  ∀ t : ℕ, ∃ E : Finset ℕ, E ⊆ Finset.range (3^t) ∧ E.card = 2^t ∧
    (∀ n : ℕ, n%3^t ∈ E ↔ ∀ j < t, f^[j] n % 3 ≠ 0) ∧
    ∀ k d : ℕ, 4 ≤ k → 0 < d → d ≤ k → (3*k+2*d)%3^t ∉ E →
      ∃ i : ℕ, 0 < i ∧ a i = B (k-1) (k+d)

/-- Every positive scalar eventually reaches the stopping residue. -/
def H2 : Prop :=
  let f := fun n : ℕ => if n%3=1 then 5*(n/3) else 5*(n/3)+3
  ∀ n : ℕ, 0 < n → ∃ j : ℕ, f^[j] n % 3=0

set_option maxRecDepth 4096 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a064537.main := by
  intro lift stop
  refine ⟨fun n hn => row_positive n n hn, ?_, ?_⟩
  · intro i _ j _ he
    apply row_injective (max i j)
    rwa [stabilized _ _ (le_max_left i j), stabilized _ _ (le_max_right i j)]
  · intro n hn
    change 0 < n at hn
    change ∃ i : ℕ, 0 < i ∧ a i=n
    by_cases small : n ≤ 11
    · interval_cases n <;> first
        | contradiction
        | exact ⟨1,by decide,by decide⟩
        | exact ⟨11,by decide,by decide⟩
        | exact ⟨2,by decide,by decide⟩
        | exact ⟨5,by decide,by decide⟩
        | exact ⟨3,by decide,by decide⟩
        | exact ⟨6,by decide,by decide⟩
        | exact ⟨4,by decide,by decide⟩
        | exact ⟨21,by decide,by decide⟩
        | exact ⟨36,by decide,by decide⟩
        | exact ⟨15,by decide,by decide⟩
        | exact ⟨10,by decide,by decide⟩
    · let s := (n+2)/3
      let d := n-2*s-1
      have hs : 4 ≤ s := by dsimp [s]; omega
      have h1 : 3*(s-1) < n := by dsimp [s]; omega
      have h2 : n ≤ 3*s := by dsimp [s]; omega
      have hd : 0 < d := by dsimp [d]; omega
      have hdu : d ≤ s+1 := by dsimp [d]; omega
      let n₀ := 3*(s+1)+2*d
      obtain ⟨j,hj⟩ := stop n₀ (by dsimp [n₀]; omega)
      obtain ⟨E,_,_,hE,covered⟩ := lift (j+1)
      have hout : n₀%3^(j+1) ∉ E := fun h => (hE n₀).1 h j (by omega) hj
      obtain ⟨i,hi,eq⟩ := covered (s+1) d (by omega) hd hdu hout
      have hsuc : s-1+1=s := by omega
      have swap : P s (s+1+d)=n := by
        unfold P; dsimp [d]; split_ifs <;> omega
      have he : B s (s+1+d)=n := by
        calc B s (s+1+d) = B (s-1) (P s (s+1+d)) := by
                conv_lhs => rw [← hsuc]; unfold B
                simp only [hsuc]
             _ = n := by rw [swap,untouched _ _ h1]
      exact ⟨i,hi,eq.trans (by simpa using he)⟩

end OMA.R_oeis_a064537_R1
