import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2

-- Reduction of the normalized cyclic core to finite small cases and arbitrary sizes.
-- Credit: @oglesbyn

/-!
# Splitting off the nine-residue minimum-modulus problem

The nine-residue minimum is known by exhaustive search (Sitjar, 2026,
https://doi.org/10.5281/zenodo.24228247). This reduction isolates the finite
lower-bound problem so that a Lean certificate for it can be submitted as an
individual step. A unit difference allows an affine change of coordinates
that fixes the two search anchors at 0 and 1. A separate step handles sets
with no unit difference. The cases of two through four residues are proved
directly.
-/

namespace OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1

open Finset Arxiv.«2607.08366»

private theorem tripleCollision {N : ℕ} [NeZero N]
    (coverage : ∀ a b : Fin N, a.val ≠ 0 → b.val ≠ 0 → a.val ≠ b.val →
      ∃ i j : Fin 4, i.val + j.val ≤ 3 ∧ (i.val ≠ 1 ∨ j.val ≠ 1) ∧
        (i.val * a.val + j.val * b.val) % N = (a.val + b.val) % N)
    (A : Finset (ZMod N)) (hA : A.card = 3) (h0 : 0 ∈ A) :
    ¬ IsValidMod A := by
  intro hv
  have hcard : (A.erase 0).card = 2 := by
    rw [Finset.card_erase_of_mem h0, hA]
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp hcard
  have hae : a ∈ A.erase 0 := by simp [he]
  have hbe : b ∈ A.erase 0 := by simp [he]
  have ha := Finset.ne_of_mem_erase hae
  have hb := Finset.ne_of_mem_erase hbe
  have hset : A = {0, a, b} := by
    rw [← Finset.insert_erase h0, he]
  obtain ⟨i, j, hcount, hne, hsum⟩ :=
    coverage ⟨a.val, a.val_lt⟩ ⟨b.val, b.val_lt⟩
      (fun h => ha ((ZMod.val_eq_zero a).mp h))
      (fun h => hb ((ZMod.val_eq_zero b).mp h))
      (fun h => hab (ZMod.val_injective N h))
  have heq : (i.val : ZMod N) * a + (j.val : ZMod N) * b = a + b := by
    have hcast := (ZMod.natCast_eq_natCast_iff' _ _ N).mpr hsum
    simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] using hcast
  let m : ZMod N → ℕ :=
    fun u => if u = a then i.val else if u = b then j.val else 3 - (i.val + j.val)
  have h0not : (0 : ZMod N) ∉ ({a, b} : Finset (ZMod N)) := by
    simp [Ne.symm ha, Ne.symm hb]
  have hanot : a ∉ ({b} : Finset (ZMod N)) := by simp [hab]
  have hs : ∑ u ∈ A, m u = A.card := by
    rw [hA, hset, Finset.sum_insert h0not, Finset.sum_insert hanot, Finset.sum_singleton]
    simp [m, Ne.symm ha, Ne.symm hb, Ne.symm hab]
    omega
  have hw : ∑ u ∈ A, (m u : ZMod N) * u = ∑ u ∈ A, u := by
    rw [hset]
    simp only [Finset.sum_insert h0not, Finset.sum_insert hanot, Finset.sum_singleton]
    simpa [m, Ne.symm ha, Ne.symm hb, Ne.symm hab] using heq
  have hai : i.val = 1 := by simpa [m] using hv m hs hw a (Finset.mem_of_mem_erase hae)
  have hbj : j.val = 1 := by simpa [m, Ne.symm hab] using hv m hs hw b (Finset.mem_of_mem_erase hbe)
  exact hne.elim (fun h => h hai) (fun h => h hbj)

private theorem no_three_below_six {N : ℕ} (hlo : 4 ≤ N) (hhi : N < 6)
    (A : Finset (ZMod N)) (hA : A.card = 3) (h0 : 0 ∈ A) :
    ¬ IsValidMod A := by
  have hN : N = 4 ∨ N = 5 := by omega
  rcases hN with rfl | rfl
  · apply tripleCollision _ A hA h0
    decide +kernel
  · apply tripleCollision _ A hA h0
    decide +kernel

private theorem fourCollision {N : ℕ} [NeZero N]
    (coverage : ∀ a b c : Fin N,
      a.val ≠ 0 → b.val ≠ 0 → c.val ≠ 0 →
      a.val ≠ b.val → a.val ≠ c.val → b.val ≠ c.val →
      ∃ i j k : Fin 5, i.val + j.val + k.val ≤ 4 ∧
        (i.val ≠ 1 ∨ j.val ≠ 1 ∨ k.val ≠ 1) ∧
        (i.val * a.val + j.val * b.val + k.val * c.val) % N =
          (a.val + b.val + c.val) % N)
    (A : Finset (ZMod N)) (hA : A.card = 4) (h0 : 0 ∈ A) :
    ¬ IsValidMod A := by
  intro hv
  have hcard : (A.erase 0).card = 3 := by
    rw [Finset.card_erase_of_mem h0, hA]
  obtain ⟨a, b, c, hab, hac, hbc, he⟩ := Finset.card_eq_three.mp hcard
  have hae : a ∈ A.erase 0 := by simp [he]
  have hbe : b ∈ A.erase 0 := by simp [he]
  have hce : c ∈ A.erase 0 := by simp [he]
  have ha := Finset.ne_of_mem_erase hae
  have hb := Finset.ne_of_mem_erase hbe
  have hc := Finset.ne_of_mem_erase hce
  have hset : A = {0, a, b, c} := by
    rw [← Finset.insert_erase h0, he]
  obtain ⟨i, j, k, hcount, hne, hsum⟩ :=
    coverage ⟨a.val, a.val_lt⟩ ⟨b.val, b.val_lt⟩ ⟨c.val, c.val_lt⟩
      (fun h => ha ((ZMod.val_eq_zero a).mp h))
      (fun h => hb ((ZMod.val_eq_zero b).mp h))
      (fun h => hc ((ZMod.val_eq_zero c).mp h))
      (fun h => hab (ZMod.val_injective N h))
      (fun h => hac (ZMod.val_injective N h))
      (fun h => hbc (ZMod.val_injective N h))
  have heq : (i.val : ZMod N) * a + (j.val : ZMod N) * b + (k.val : ZMod N) * c =
      a + b + c := by
    have hcast := (ZMod.natCast_eq_natCast_iff' _ _ N).mpr hsum
    simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] using hcast
  let m : ZMod N → ℕ :=
    fun u => if u = a then i.val else if u = b then j.val else
      if u = c then k.val else 4 - (i.val + j.val + k.val)
  have h0not : (0 : ZMod N) ∉ ({a, b, c} : Finset (ZMod N)) := by
    simp [Ne.symm ha, Ne.symm hb, Ne.symm hc]
  have hanot : a ∉ ({b, c} : Finset (ZMod N)) := by simp [hab, hac]
  have hbnot : b ∉ ({c} : Finset (ZMod N)) := by simp [hbc]
  have hs : ∑ u ∈ A, m u = A.card := by
    rw [hA, hset, Finset.sum_insert h0not, Finset.sum_insert hanot,
      Finset.sum_insert hbnot, Finset.sum_singleton]
    simp [m, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hab, Ne.symm hac, Ne.symm hbc]
    omega
  have hw : ∑ u ∈ A, (m u : ZMod N) * u = ∑ u ∈ A, u := by
    rw [hset]
    simp only [Finset.sum_insert h0not, Finset.sum_insert hanot,
      Finset.sum_insert hbnot, Finset.sum_singleton]
    simpa [m, Ne.symm ha, Ne.symm hb, Ne.symm hc, Ne.symm hab, Ne.symm hac, Ne.symm hbc,
      add_assoc] using heq
  have hai : i.val = 1 := by simpa [m] using hv m hs hw a (Finset.mem_of_mem_erase hae)
  have hbj : j.val = 1 := by simpa [m, Ne.symm hab] using hv m hs hw b (Finset.mem_of_mem_erase hbe)
  have hck : k.val = 1 := by
    simpa [m, Ne.symm hac, Ne.symm hbc] using hv m hs hw c (Finset.mem_of_mem_erase hce)
  rcases hne with h | h | h
  · exact h hai
  · exact h hbj
  · exact h hck

set_option maxRecDepth 10000 in
set_option maxHeartbeats 12000000 in
private theorem no_four_below_twelve {N : ℕ} (hlo : 8 ≤ N) (hhi : N < 12)
    (A : Finset (ZMod N)) (hA : A.card = 4) (h0 : 0 ∈ A) :
    ¬ IsValidMod A := by
  have hN : N = 8 ∨ N = 9 ∨ N = 10 ∨ N = 11 := by omega
  rcases hN with rfl | rfl | rfl | rfl <;>
    apply fourCollision _ A hA h0 <;> decide +kernel

private theorem normalizeUnitPair {N : ℕ} (A : Finset (ZMod N))
    (a b : ZMod N) (ha : a ∈ A) (hb : b ∈ A) (h : IsUnit (b - a))
    (hv : IsValidMod A) :
    ∃ B : Finset (ZMod N), B.card = A.card ∧ 0 ∈ B ∧ 1 ∈ B ∧ IsValidMod B := by
  obtain ⟨u, hu⟩ := h
  let C := A.image (fun x => x - a)
  let f : ZMod N → ZMod N := fun x => (↑u⁻¹ : ZMod N) * x
  let g : ZMod N →+ ZMod N := AddMonoidHom.mulLeft (↑u : ZMod N)
  let B := C.image f
  have hinjf : Function.Injective f := (Units.mulLeft u⁻¹).injective
  have hinjg : Function.Injective g := (Units.mulLeft u).injective
  have hcard : B.card = A.card := by
    change (C.image f).card = A.card
    rw [Finset.card_image_of_injective _ hinjf]
    exact Finset.card_image_of_injective _ sub_left_injective
  have h0C : 0 ∈ C := Finset.mem_image.mpr ⟨a, ha, sub_self a⟩
  have huC : (↑u : ZMod N) ∈ C := Finset.mem_image.mpr ⟨b, hb, hu.symm⟩
  have h0B : 0 ∈ B := Finset.mem_image.mpr ⟨0, h0C, by simp [f]⟩
  have h1B : 1 ∈ B := Finset.mem_image.mpr ⟨↑u, huC, Units.inv_mul u⟩
  have hBC : B.image g = C := by
    change (C.image f).image (g : ZMod N → ZMod N) = C
    rw [Finset.image_image]
    have hcomp : (g : ZMod N → ZMod N) ∘ f = id := by
      funext x
      change (↑u : ZMod N) * ((↑u⁻¹ : ZMod N) * x) = x
      rw [← mul_assoc, Units.mul_inv, one_mul]
    rw [hcomp]
    simp
  have hC : IsValidMod C := OMA.R_Arxiv_2607_08366_min_modulus_R2.valid_translate A a hv
  have hBg : IsValidMod (B.image g) := by
    rw [hBC]
    exact hC
  exact ⟨B, hcard, h0B, h1B,
    OMA.R_Arxiv_2607_08366_min_modulus_R2.valid_of_image g hinjg B hBg⟩

/-- The nine-residue search for sets normalized to contain 0 and 1. -/
def H1 : Prop :=
  ∀ N : ℕ, 256 ≤ N → N < 504 → ∀ A : Finset (ZMod N), A.card = 9 →
    (0 : ZMod N) ∈ A → (1 : ZMod N) ∈ A → ¬ IsValidMod A

/-- The nine-residue search when every difference is a nonunit. -/
def H2 : Prop :=
  ∀ N : ℕ, 256 ≤ N → N < 504 → ∀ A : Finset (ZMod N), A.card = 9 →
    (0 : ZMod N) ∈ A → AddSubgroup.closure (A : Set (ZMod N)) = ⊤ →
      (∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b - a)) → ¬ IsValidMod A

/-- A finite range of the lower-bound problem below size nine. -/
def H3 : Prop :=
  ∀ n N : ℕ, 5 ≤ n → n ≤ 8 → 2 ^ (n - 1) ≤ N → N < minModulus n →
    ∀ A : Finset (ZMod N), A.card = n → (0 : ZMod N) ∈ A →
      AddSubgroup.closure (A : Set (ZMod N)) = ⊤ → ¬ IsValidMod A

/-- The normalized lower-bound problem at all remaining sizes. -/
def H4 : Prop :=
  ∀ n N : ℕ, 10 ≤ n → 2 ^ (n - 1) ≤ N → N < minModulus n →
    ∀ A : Finset (ZMod N), A.card = n → (0 : ZMod N) ∈ A →
      AddSubgroup.closure (A : Set (ZMod N)) = ⊤ → ¬ IsValidMod A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_2607_08366_min_modulus_R2.H2 := by
  intro h1 h2 h3 h4 n N hmin hlo hhi A hA h0 hgenerate
  by_cases ht : 10 ≤ n
  · exact h4 n N ht hlo hhi A hA h0 hgenerate
  by_cases h9 : n = 9
  · rw [h9] at hlo hhi hA
    change 256 ≤ N at hlo
    change N < 504 at hhi
    by_cases hp : ∃ a ∈ A, ∃ b ∈ A, IsUnit (b - a)
    · intro hv
      obtain ⟨a, ha, b, hb, hu⟩ := hp
      obtain ⟨B, hcard, hb0, hb1, hB⟩ := normalizeUnitPair A a b ha hb hu hv
      exact h1 N hlo hhi B (hcard.trans hA) hb0 hb1 hB
    · exact h2 N hlo hhi A hA h0 hgenerate
        (fun a ha b hb hu => hp ⟨a, ha, b, hb, hu⟩)
  by_cases hfive : 5 ≤ n
  · exact h3 n N hfive (by omega) hlo hhi A hA h0 hgenerate
  have hn : n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases hn with hn | hn | hn
  · rw [hn] at hlo hhi
    change 2 ≤ N at hlo
    change N < 2 at hhi
    omega
  · rw [hn] at hlo hhi hA
    change 4 ≤ N at hlo
    change N < 6 at hhi
    exact no_three_below_six hlo hhi A hA h0
  · rw [hn] at hlo hhi hA
    change 8 ≤ N at hlo
    change N < 12 at hhi
    exact no_four_below_twelve hlo hhi A hA h0

end OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1
