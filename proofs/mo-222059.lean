import OMAStatements.S_mo_222059
import Mathlib

open OMA.S_mo_222059

namespace MO222059

def ns (l : List ℕ) : ℕ := l.foldr (· ^^^ ·) 0

lemma ns_nil : ns [] = 0 := rfl
lemma ns_cons (a : ℕ) (l : List ℕ) : ns (a :: l) = a ^^^ ns l := rfl

lemma ns_append (l₁ l₂ : List ℕ) : ns (l₁ ++ l₂) = ns l₁ ^^^ ns l₂ := by
  induction l₁ with
  | nil => simp [ns_nil]
  | cons a t ih => rw [List.cons_append, ns_cons, ns_cons, ih, Nat.xor_assoc]

lemma ns_split (l₁ l₂ : List ℕ) (a : ℕ) : ns (l₁ ++ a :: l₂) = a ^^^ (ns l₁ ^^^ ns l₂) := by
  rw [ns_append, ns_cons, ← Nat.xor_assoc, Nat.xor_comm (ns l₁) a, Nat.xor_assoc]

lemma ns_split2 (l₁ l₂ : List ℕ) (b c : ℕ) :
    ns (l₁ ++ b :: c :: l₂) = (b ^^^ c) ^^^ (ns l₁ ^^^ ns l₂) := by
  rw [ns_append, ns_cons, ns_cons, ← Nat.xor_assoc b, ← Nat.xor_assoc, Nat.xor_comm (ns l₁),
    Nat.xor_assoc]

lemma xor_le_add : ∀ b c : ℕ, b ^^^ c ≤ b + c := by
  intro b
  induction b using Nat.binaryRec with
  | zero => intro c; simp
  | bit x b ih =>
    intro c
    induction c using Nat.binaryRec with
    | zero => simp
    | bit y c _ =>
      rw [Nat.xor_bit, Nat.bit_val, Nat.bit_val, Nat.bit_val]
      have := ih c
      cases x <;> cases y <;> simp <;> omega

lemma ns_le_one (l : List ℕ) (h : ∀ x ∈ l, x ≤ 1) : ns l ≤ 1 := by
  induction l with
  | nil => simp [ns_nil]
  | cons a t ih =>
    rw [ns_cons]
    have ha := h a (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    interval_cases a <;> interval_cases (ns t) <;> decide

lemma nim_move (l : List ℕ) : ∀ a, a < ns l → ∃ l₁ l₂ h, l = l₁ ++ h :: l₂ ∧ a ^^^ ns l ^^^ h < h := by
  induction l with
  | nil => intro a ha; simp [ns_nil] at ha
  | cons h t ih =>
    intro a ha
    rw [ns_cons] at ha ⊢
    rcases Nat.lt_xor_cases ha with h1 | h1
    · refine ⟨[], t, h, by simp, ?_⟩
      rw [Nat.xor_comm h, ← Nat.xor_assoc, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      exact h1
    · obtain ⟨l₁, l₂, h', e, hlt⟩ := ih (a ^^^ h) h1
      refine ⟨h :: l₁, l₂, h', by simp [e], ?_⟩
      rw [← Nat.xor_assoc a h]; exact hlt

def LP (p : List ℕ) : Prop :=
  ((∀ h ∈ p, h ≤ 1) ∧ Odd (p.count 1)) ∨ ((∃ h ∈ p, 2 ≤ h) ∧ ns p = 0)

lemma move_sum {p q : List ℕ} (h : Move p q) : q.sum < p.sum := by
  obtain ⟨l₁, l₂, a, b, c, hbc, rfl, rfl⟩ := h
  simp [List.sum_append]; omega

/-- (ii): from a losing position every move leaves the set. -/
lemma lp_move {p q : List ℕ} (hp : LP p) (hm : Move p q) : ¬ LP q := by
  obtain ⟨l₁, l₂, a, b, c, hbc, rfl, rfl⟩ := hm
  rcases hp with ⟨hall, hodd⟩ | ⟨⟨h, hh, h2⟩, hx⟩
  · have ha : a ≤ 1 := hall a (by simp)
    have hb : b = 0 := by omega
    have hc : c = 0 := by omega
    have ha1 : a = 1 := by omega
    subst hb hc ha1
    rintro (⟨-, hodd'⟩ | ⟨⟨h, hh, h2⟩, -⟩)
    · simp [List.count_append, Nat.odd_iff] at hodd hodd'
      omega
    · simp only [List.mem_append, List.mem_cons] at hh
      rcases hh with hh | rfl | rfl | hh
      · have := hall h (by simp [hh]); omega
      · omega
      · omega
      · have := hall h (by simp [hh]); omega
  · have hxa : a = ns l₁ ^^^ ns l₂ := by
      rw [ns_split] at hx
      have := congrArg (· ^^^ (ns l₁ ^^^ ns l₂)) hx
      simpa [Nat.xor_assoc] using this
    have other : ∃ g ∈ l₁ ++ l₂, 2 ≤ g := by
      by_contra hno
      push_neg at hno
      have h1 : ns l₁ ≤ 1 := ns_le_one l₁ (fun x hx => by have := hno x (by simp [hx]); omega)
      have h2' : ns l₂ ≤ 1 := ns_le_one l₂ (fun x hx => by have := hno x (by simp [hx]); omega)
      have : a ≤ 1 := by
        rw [hxa]; interval_cases (ns l₁) <;> interval_cases (ns l₂) <;> decide
      simp only [List.mem_append, List.mem_cons] at hh
      rcases hh with hh | rfl | hh
      · have := hno h (by simp [hh]); omega
      · omega
      · have := hno h (by simp [hh]); omega
    obtain ⟨g, hg, g2⟩ := other
    rintro (⟨hall, -⟩ | ⟨-, hq⟩)
    · have := hall g (by simp only [List.mem_append, List.mem_cons] at hg ⊢; tauto)
      omega
    · rw [ns_split2, ← hxa] at hq
      have : b ^^^ c = a := by
        have := congrArg (· ^^^ a) hq
        simpa [Nat.xor_assoc] using this
      have := xor_le_add b c
      omega

/-- (iii): from a non-terminal position outside the set there is a move into it. -/
lemma lp_escape {p : List ℕ} (hp : ¬ LP p) (hne : ∃ h ∈ p, h ≠ 0) : ∃ q, Move p q ∧ LP q := by
  by_cases hall : ∀ h ∈ p, h ≤ 1
  · obtain ⟨h, hh, h0⟩ := hne
    have h1 : h = 1 := by have := hall h hh; omega
    subst h1
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hh
    refine ⟨l₁ ++ 0 :: 0 :: l₂, ⟨l₁, l₂, 1, 0, 0, by omega, rfl, rfl⟩, Or.inl ⟨?_, ?_⟩⟩
    · intro x hx
      simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with hx | rfl | rfl | hx
      · exact hall x (by simp [hx])
      · omega
      · omega
      · exact hall x (by simp [hx])
    · have hev : ¬ Odd ((l₁ ++ 1 :: l₂).count 1) := fun ho => hp (Or.inl ⟨hall, ho⟩)
      simp [List.count_append, Nat.odd_iff] at hev ⊢
      omega
  · push_neg at hall
    obtain ⟨h0, hh0, h02⟩ := hall
    have hX : ns p ≠ 0 := fun hz => hp (Or.inr ⟨⟨h0, hh0, by omega⟩, hz⟩)
    obtain ⟨l₁, l₂, h, rfl, hlt⟩ := nim_move p 0 (Nat.pos_of_ne_zero hX)
    rw [Nat.zero_xor] at hlt
    by_cases hoth : ∃ g ∈ l₁ ++ l₂, 2 ≤ g
    · obtain ⟨g, hg, g2⟩ := hoth
      refine ⟨l₁ ++ (ns (l₁ ++ h :: l₂) ^^^ h) :: 0 :: l₂,
        ⟨l₁, l₂, h, _, 0, by omega, rfl, rfl⟩, Or.inr ⟨⟨g, ?_, g2⟩, ?_⟩⟩
      · simp only [List.mem_append, List.mem_cons] at hg ⊢; tauto
      · rw [ns_split2, Nat.xor_zero, ns_split]
        generalize ns l₁ ^^^ ns l₂ = A
        rw [Nat.xor_comm h A, Nat.xor_assoc A h h, Nat.xor_self, Nat.xor_zero, Nat.xor_self]
    · push_neg at hoth
      have hh2 : 2 ≤ h := by
        simp only [List.mem_append, List.mem_cons] at hh0
        rcases hh0 with hh0 | rfl | hh0
        · have := hoth h0 (by simp [hh0]); omega
        · exact h02
        · have := hoth h0 (by simp [hh0]); omega
      have hrest : ∀ x ∈ l₁ ++ l₂, x ≤ 1 := fun x hx => by have := hoth x hx; omega
      by_cases hpar : Odd ((l₁ ++ l₂).count 1)
      · refine ⟨l₁ ++ 0 :: 0 :: l₂, ⟨l₁, l₂, h, 0, 0, by omega, rfl, rfl⟩, Or.inl ⟨?_, ?_⟩⟩
        · intro x hx
          simp only [List.mem_append, List.mem_cons] at hx
          rcases hx with hx | rfl | rfl | hx
          · exact hrest x (by simp [hx])
          · omega
          · omega
          · exact hrest x (by simp [hx])
        · simp [List.count_append, Nat.odd_iff] at hpar ⊢; omega
      · refine ⟨l₁ ++ 1 :: 0 :: l₂, ⟨l₁, l₂, h, 1, 0, by omega, rfl, rfl⟩, Or.inl ⟨?_, ?_⟩⟩
        · intro x hx
          simp only [List.mem_append, List.mem_cons] at hx
          rcases hx with hx | rfl | rfl | hx
          · exact hrest x (by simp [hx])
          · omega
          · omega
          · exact hrest x (by simp [hx])
        · simp [List.count_append, Nat.odd_iff] at hpar ⊢; omega

lemma terminal_of {p : List ℕ} (h : ∀ x ∈ p, x = 0) : ∀ q, ¬ Move p q := by
  rintro q ⟨l₁, l₂, a, b, c, hbc, rfl, rfl⟩
  have := h a (by simp); omega

lemma has_move {p : List ℕ} (hp : LP p) : ∃ q, Move p q := by
  have : ∃ a ∈ p, 1 ≤ a := by
    rcases hp with ⟨-, hodd⟩ | ⟨⟨h, hh, h2⟩, -⟩
    · have : 0 < p.count 1 := by rcases hodd with ⟨k, hk⟩; omega
      exact ⟨1, List.count_pos_iff.mp this, le_refl 1⟩
    · exact ⟨h, hh, by omega⟩
  obtain ⟨a, ha, ha1⟩ := this
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
  exact ⟨_, l₁, l₂, a, 0, 0, by omega, rfl, rfl⟩

lemma both (n : ℕ) : ∀ p : List ℕ, p.sum = n → (LP p → MisereLoss p) ∧ (¬ LP p → MisereWin p) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hpn
    constructor
    · intro hp
      refine MisereLoss.intro p (has_move hp) (fun q hq => ?_)
      exact (ih q.sum (hpn ▸ move_sum hq) q rfl).2 (lp_move hp hq)
    · intro hp
      by_cases hz : ∀ x ∈ p, x = 0
      · exact MisereWin.terminal p (terminal_of hz)
      · push_neg at hz
        obtain ⟨q, hq, hlq⟩ := lp_escape hp hz
        exact MisereWin.move p q hq ((ih q.sum (hpn ▸ move_sum hq) q rfl).1 hlq)

lemma excl (n : ℕ) : ∀ p : List ℕ, p.sum = n → MisereWin p → MisereLoss p → False := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hpn hw hl
    rcases hl with ⟨_, ⟨q0, hq0⟩, hall⟩
    rcases hw with ⟨_, hterm⟩ | ⟨_, q, hq, hlq⟩
    · exact hterm q0 hq0
    · exact ih q.sum (hpn ▸ move_sum hq) q rfl (hall q hq) hlq

end MO222059
open MO222059

theorem OMA.solution : type_of% @OMA.S_mo_222059.main := by
  intro p
  constructor
  · intro hl
    by_contra hn
    exact excl _ p rfl ((both _ p rfl).2 hn) hl
  · intro hp
    exact (both _ p rfl).1 hp
