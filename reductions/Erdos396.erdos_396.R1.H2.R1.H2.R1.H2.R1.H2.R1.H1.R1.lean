import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! A fixed-cutoff sieve on a dyadic block for the eighteen linear forms of Erdős 396. -/

-- Reduction Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1 of step Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @Pixelstorm44

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

open Finset
open scoped Classical

private lemma sift_bound (block : Finset ℕ) (bad : ℕ → Finset ℕ) (W : ℕ)
    (hW : 0 < W) (hlen : block.card = W)
    (single : ∀ i < 18, 4 * (bad i).card ≤ 3 * W)
    (mix : ∀ i < 18,
      let prev := block.filter (fun u => ∀ j < i, u ∉ bad j)
      8 * W * (prev ∩ bad i).card ≤ (8 * (bad i).card + W) * prev.card) :
    W ≤ 8 ^ 18 * (block.filter (fun u => ∀ j < 18, u ∉ bad j)).card := by
  let S := fun (i : ℕ) => block.filter (fun u => ∀ j < i, u ∉ bad j)
  have shrink (i : ℕ) (hi : i < 18) : (S i).card ≤ 8 * (S (i+1)).card := by
    have hmix : 8 * W * (S i ∩ bad i).card ≤ (8 * (bad i).card + W) * (S i).card :=
      mix i hi
    have hsingle := single i hi
    have hcoeff : 8 * (bad i).card + W ≤ 7 * W := by omega
    have hh := hmix.trans (Nat.mul_le_mul_right (S i).card hcoeff)
    have hc : 8 * (S i ∩ bad i).card ≤ 7 * (S i).card := by
      refine Nat.le_of_mul_le_mul_left ?_ hW
      calc
        W * (8 * (S i ∩ bad i).card) = 8 * W * (S i ∩ bad i).card := by ring
        _ ≤ 7 * W * (S i).card := hh
        _ = W * (7 * (S i).card) := by ring
    have hdiff : S (i+1) = S i \ bad i := by
      ext u
      simp only [S, mem_filter, mem_sdiff]
      constructor
      · rintro ⟨hu, hall⟩
        exact ⟨⟨hu, fun j hj => hall j (by omega)⟩, hall i (by omega)⟩
      · rintro ⟨⟨hu, hall⟩, hlast⟩
        exact ⟨hu, fun j hj => by
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
          · exact hall j h
          · exact hlast⟩
    have hpart := card_sdiff_add_card_inter (S i) (bad i)
    rw [← hdiff] at hpart
    omega
  have inductiveBound (i : ℕ) (hi : i ≤ 18) : W ≤ 8 ^ i * (S i).card := by
    induction i with
    | zero => simp [S, hlen]
    | succ i ih =>
      have h := (ih (by omega)).trans (Nat.mul_le_mul_left (8 ^ i) (shrink i (by omega)))
      simpa only [pow_succ, Nat.mul_assoc] using h
  have heq : S 18 = block.filter (fun u => ∀ j < 18, u ∉ bad j) := by
    ext u
    simp only [S, mem_filter]
  rw [← heq]
  exact inductiveBound 18 (by omega)

private lemma budget {D B W K s : ℕ} (hD : 0 < D) (hK : 0 < K)
    (hB : 288 * D ≤ B) (hs : B ≤ s) (hW : W = K * s) :
    D * (36 * (2 * W / B + K + 1)) < W := by
  have hd := Nat.div_mul_le_self (2 * W) B
  have hd' := (Nat.mul_le_mul_left (2 * W / B) hB).trans hd
  have h1 : 144 * D * (2 * W / B) ≤ W := by
    nlinarith only [hd']
  have h2 : 288 * D * K ≤ W := by
    rw [hW]
    calc
      _ = K * (288 * D) := by ring
      _ ≤ K * B := Nat.mul_le_mul_left K hB
      _ ≤ _ := Nat.mul_le_mul_left K hs
  have h3 : D ≤ D * K := by simpa using Nat.mul_le_mul_left D hK
  nlinarith only [h1, h2, h3, hD]

-- In the upper half of the prefix, K² bounds every form and is at most 2n.
-- A prime above K is detected by its complementary divisor k ≤ K.
def H1 : Prop :=
  ∀ B : ℕ, 60 ≤ B →
  let M := 2431 * Nat.factorial 18
  let A := M * B.factorial
  ∃ s₀ : ℕ, ∀ s ≥ s₀,
    let K := 2 * A * s
    let W := K * s
    let block := Ico W (2 * W)
    let bad := fun (i : ℕ) => block.filter (fun u =>
      ∃ k ≤ K, ∃ p : ℕ, p.Prime ∧ K < p ∧
        M / (i + 1) * (B.factorial * (u + 1)) - 1 = p * k)
    ∀ i < 18, 4 * (bad i).card ≤ 3 * W

-- A one-sided bound for the excess frequency of a bad offset among earlier
-- survivors. The permitted error in conditional probability is 1/8.
def H2 : Prop :=
  ∃ B : ℕ, 288 * 8 ^ 18 ≤ B ∧
  let M := 2431 * Nat.factorial 18
  let A := M * B.factorial
  ∀ s₀ : ℕ, ∃ s ≥ s₀,
    let K := 2 * A * s
    let W := K * s
    let block := Ico W (2 * W)
    let bad := fun (i : ℕ) => block.filter (fun u =>
      ∃ k ≤ K, ∃ p : ℕ, p.Prime ∧ K < p ∧
        M / (i + 1) * (B.factorial * (u + 1)) - 1 = p * k)
    let survivors := fun (i : ℕ) => block.filter (fun u => ∀ j < i, u ∉ bad j)
    ∀ i < 18, 8 * W * (survivors i ∩ bad i).card ≤
      (8 * (bad i).card + W) * (survivors i).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2
  obtain ⟨B, hB, hscales⟩ := h2
  have h60 : 60 ≤ B := le_trans (by decide : 60 ≤ 288 * 8 ^ 18) hB
  let M := 2431 * Nat.factorial 18
  let A := M * B.factorial
  obtain ⟨s₀, hs₀⟩ := h1 B h60
  obtain ⟨s, hs, hm⟩ := hscales (max s₀ B)
  let K := 2 * A * s
  let W := K * s
  let block := Ico W (2 * W)
  let bad := fun (i : ℕ) => block.filter (fun u =>
    ∃ k ≤ K, ∃ p : ℕ, p.Prime ∧ K < p ∧
      M / (i + 1) * (B.factorial * (u + 1)) - 1 = p * k)
  have hBs : B ≤ s := (le_max_right _ _).trans hs
  have hsingle := hs₀ s ((le_max_left _ _).trans hs)
  have hM : 0 < M := Nat.mul_pos (by decide) (Nat.factorial_pos _)
  have hA : 0 < A := Nat.mul_pos hM (Nat.factorial_pos _)
  have hBpos : 0 < B := lt_of_lt_of_le (by decide : 0 < 60) h60
  have hspos := hBpos.trans_le hBs
  have hK : 0 < K := Nat.mul_pos (Nat.mul_pos (by decide) hA) hspos
  have hW : 0 < W := Nat.mul_pos hK hspos
  have hlen : block.card = W := by simp [block, two_mul]
  have count := sift_bound block bad W hW hlen hsingle hm
  have sq : A * (2 * W) = K ^ 2 := by dsimp only [W, K]; ring
  have root : Nat.sqrt (A * (2 * W)) = K := by rw [sq, Nat.sqrt_eq']
  have hb := budget (D := 8 ^ 18) (by decide) hK (B := B) hB hBs (W := W) rfl
  have hcount : 36 * (2 * W / B + K + 1) <
      (block.filter (fun u => ∀ j < 18, u ∉ bad j)).card := by
    exact Nat.lt_of_mul_lt_mul_left (hb.trans_le count)
  refine ⟨B, h60, 2 * W, ?_⟩
  change 36 * (2 * W / B + Nat.sqrt (A * (2 * W)) + 1) < _
  rw [root]
  apply lt_of_lt_of_le hcount (card_le_card ?_)
  intro u hu
  simp only [mem_filter] at hu
  obtain ⟨huB, huGood⟩ := hu
  obtain ⟨hlo, hhi⟩ := mem_Ico.mp huB
  refine mem_filter.mpr ⟨mem_range.mpr hhi, ?_⟩
  dsimp only
  intro i hi p hp _ hd
  let q := M / (i + 1) * (B.factorial * (u + 1)) - 1
  change p ∣ q at hd
  have hq : q ≤ K ^ 2 := by
    calc
      q ≤ M / (i + 1) * (B.factorial * (u + 1)) := Nat.sub_le _ _
      _ ≤ M * (B.factorial * (u + 1)) := Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
      _ = A * (u + 1) := by dsimp only [A]; ring
      _ ≤ A * (2 * W) := Nat.mul_le_mul_left _ hhi
      _ = _ := sq
  have hpK : p ≤ K := by
    by_contra! hlarge
    obtain ⟨k, hk⟩ := hd
    have hkK : k ≤ K := by
      by_contra! hbig
      have : K * K < p * k := Nat.mul_lt_mul_of_lt_of_lt hlarge hbig
      rw [← hk] at this
      exact (not_lt_of_ge hq) (by simpa only [pow_two] using this)
    exact huGood i (mem_range.mp hi) (mem_filter.mpr ⟨huB, k, hkK, p, hp, hlarge, hk⟩)
  change p ^ 2 ≤ (M * (B.factorial * (u + 1)) - 1) + (M * (B.factorial * (u + 1)) - 1)
  have hn : A * W ≤ M * (B.factorial * (u + 1)) - 1 := by
    have hh := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le hlo) hA
    simpa only [A, Nat.mul_assoc] using Nat.le_sub_one_of_lt hh
  calc
    p ^ 2 ≤ K ^ 2 := Nat.pow_le_pow_left hpK _
    _ = A * W + A * W := by rw [← sq]; ring
    _ ≤ _ := Nat.add_le_add hn hn

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
