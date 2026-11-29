import OMAStatements.S_oeis_a178375

namespace A178375

open OMA.S_oeis_a178375

structure Registers where
  l : ℕ
  lNext : ℕ
  p : ℕ
  pNext : ℕ
  pThird : ℕ

def registers (n : ℕ) : Registers :=
  ⟨lucas n, lucas (n + 1), perrin n, perrin (n + 1), perrin (n + 2)⟩

def advance (s : Registers) : Registers :=
  ⟨s.lNext, s.l + s.lNext, s.pNext, s.pThird, s.p + s.pNext⟩

lemma advance_registers (n : ℕ) : advance (registers n) = registers (n + 1) := by
  simp only [advance, registers, lucas, perrin, Nat.add_assoc]

def common (n : ℕ) := Nat.gcd (lucas n - 1) (perrin n)

def scan : ℕ → Registers → Bool
  | 0, s => decide (Nat.gcd (s.l - 1) s.p = 1231)
  | k + 1, s => decide (¬ 419 ∣ Nat.gcd (s.l - 1) s.p) && scan k (advance s)

lemma scan_spec (k n : ℕ) (h : scan k (registers n) = true) :
    (∀ i, n ≤ i → i < n + k → ¬ 419 ∣ common i) ∧ common (n + k) = 1231 := by
  induction k generalizing n with
  | zero =>
    constructor
    · intro i hlo hhi
      omega
    · exact of_decide_eq_true h
  | succ k ih =>
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq, advance_registers] at h
    obtain ⟨earlier, last⟩ := ih (n + 1) h.2
    constructor
    · intro i hlo hhi
      by_cases hi : i = n
      · subst i
        exact h.1
      · exact earlier i (by omega) (by omega)
    · rwa [show n + (k + 1) = n + 1 + k by omega]

set_option maxRecDepth 8192 in
lemma checked : scan 409 (registers 2) = true := by decide +kernel

lemma value_dvd (n : ℕ) : a n ∣ common n := by
  change (common n).primeFactors.sup id ⊔ 1 ∣ common n
  by_cases h : (common n).primeFactors.Nonempty
  · obtain ⟨p, hp, he⟩ := Finset.exists_mem_eq_sup _ h id
    have hprime := (Nat.mem_primeFactors.mp hp).1
    rw [he, id_eq, sup_eq_left.mpr hprime.one_le]
    exact Nat.dvd_of_mem_primeFactors hp
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

lemma value_at_prime (n : ℕ) (h : common n = 1231) : a n = 1231 := by
  change (common n).primeFactors.sup id ⊔ 1 = 1231
  rw [h, Nat.Prime.primeFactors (by norm_num : Nat.Prime 1231)]
  decide

end A178375

open OMA.S_oeis_a178375 A178375

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a178375.main) := by
  intro he
  have hp : 419 ∈ {p : ℕ | p.Prime} := by
    change Nat.Prime 419
    norm_num
  rw [← he] at hp
  obtain ⟨n, hr, hn⟩ := hp
  obtain ⟨early, last⟩ := scan_spec 409 2 checked
  have hlast : a 411 = 1231 := value_at_prime 411 last
  by_cases hlt : n < 411
  · exact early n hr.1 hlt (hn ▸ value_dvd n)
  · by_cases heq : n = 411
    · subst n
      omega
    · have := hr.2 411 (by decide) (by omega)
      omega
