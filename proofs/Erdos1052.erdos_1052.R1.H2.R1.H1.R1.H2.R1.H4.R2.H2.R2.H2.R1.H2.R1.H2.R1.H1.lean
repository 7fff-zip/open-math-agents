import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H2_R1_H2_R1

/-!
# Successor-prime trichotomy `1663 ∣ n ∨ 2131 ∣ n ∨ (3301 ∣ n ∧ 3361 ∣ n)` for repeated prime `41`

In the `p = 41` unitary-perfect branch with `padicValNat 2 n % 4 = 2`, `64 ≤ padicValNat 2 n`,
`n.factorization 41 % 32 = 0`, and `13, 127, 163, 1303 ∣ n`:
1. The base simple odd prime set `P0 = {3, 5, 7, 13, 127, 163, 1303}` lies in `P`, locking
   `{3, 5, 7, 163}` and excluding every other odd prime `≤ 1303` by subset-abundancy and
   locked-divisor checks.
2. Assuming `¬ 1663 ∣ n`, `¬ 2131 ∣ n`, and `¬ (3301 ∣ n ∧ 3361 ∣ n)`, we apply `path_bound`
   on `Q = P \ P0` with a 22-entry rational weight table refined up to `800,000`.
3. Every root `r ∈ L` of `Q` has `r + 1 = 2 ^ (i + 1) * 41 ^ j * 13 ^ u * 127 ^ v * 1303 ^ w`
   with `u, v, w ∈ {0, 1}`. `(2, 41)`-smooth roots are bounded on a box up to `20,000,000`
   plus geometric remainder, while `unique` at `13, 127, 1303` allows at most one root per
   odd simple factor, forcing total abundancy `< 2` in both cases (`¬ 3301 ∣ n` and
   `3301 ∣ n ∧ ¬ 3361 ∣ n`), contradicting `prod_eq_two_mul`.
-/

namespace Branch41H1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one prime_dvd_prime_pow five_dvd_two_pow_add_one
   one_add_le_B B_step B_anti two_mul_le exists_child path_bound)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private lemma nat_eq_of_beq {a b : ℕ} (h : Nat.beq a b = true) : a = b := by
  rwa [Nat.beq_eq] at h

private lemma nat_beq_false_of_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  rw [Bool.eq_false_iff]
  intro e
  exact h (nat_eq_of_beq e)

private def witnessPrimes : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 73, 79, 89, 97, 103, 107, 109, 131, 137, 139, 151, 163, 167, 181, 191, 193, 199, 211, 227, 241, 263, 277, 379, 383, 397, 421, 449, 563, 653, 673, 709, 1231]
private def badSuccDivs : List ℕ := [3, 5, 7, 11, 17, 19, 23, 31, 37, 43, 47, 53, 67, 79, 97, 163]
private def refinedList : List ℕ := [3301, 3361, 8191, 8527, 16381, 17053, 26407, 41983, 52813, 53791, 83311, 107581, 131071, 135511, 136447, 166783, 215161, 262111, 270763, 271021, 272863, 343303]

set_option maxRecDepth 8000 in
private theorem witness_bounds : ∀ d ∈ witnessPrimes, 1 < d ∧ d < 1304 := by decide +kernel

private def elig (p : ℕ) : Bool :=
  Nat.ble 1304 p && !(Nat.beq (p % 2) 0) && !(Nat.beq p 1663) && !(Nat.beq p 2131) &&
    witnessPrimes.all (fun d => !(Nat.beq (p % d) 0)) &&
    badSuccDivs.all (fun r => !(Nat.beq ((p + 1) % r) 0))

private def weight (p : ℕ) : ℚ :=
  cond (Nat.beq p 3301) (660401651 / 660162500) (
  cond (Nat.beq p 3361) (672401681 / 672200000) (
  cond (Nat.beq p 8191) (51200128 / 51190625) (
  cond (Nat.beq p 8527) (213200533 / 213162500) (
  cond (Nat.beq p 16381) (3276408191 / 3276200000) (
  cond (Nat.beq p 17053) (3410808527 / 3410600000) (
  cond (Nat.beq p 26407) (1320403301 / 1320325000) (
  cond (Nat.beq p 41983) (131200328 / 131196875) (
  cond (Nat.beq p 52813) (10562826407 / 10562600000) (
  cond (Nat.beq p 53791) (672401681 / 672378125) (
  cond (Nat.beq p 83311) (2082805207 / 2082775000) (
  cond (Nat.beq p 107581) (21516453791 / 21516100000) (
  cond (Nat.beq p 131071) (409601024 / 409596875) (
  cond (Nat.beq p 135511) (6775616939 / 6775525000) (
  cond (Nat.beq p 136447) (426401066 / 426396875) (
  cond (Nat.beq p 166783) (521201303 / 521196875) (
  cond (Nat.beq p 215161) (43032507581 / 43032200000) (
  cond (Nat.beq p 262111) (131056 / 131055) (
  cond (Nat.beq p 270763) (27076467691 / 27076300000) (
  cond (Nat.beq p 271021) (54204535511 / 54204200000) (
  cond (Nat.beq p 272863) (3410808527 / 3410787500) (
  cond (Nat.beq p 343303) (17165242913 / 17165150000) (
  (((p : ℚ) + 1) / ((p : ℚ) - 1))))))))))))))))))))))))

private theorem weight_unrefined {p : ℕ} (h : p ∉ refinedList) :
    weight p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have f : ∀ c, c ∈ refinedList → Nat.beq p c = false := fun c hc =>
    nat_beq_false_of_ne (fun e => h (e ▸ hc))
  dsimp [refinedList] at f
  unfold weight
  simp [f]

private theorem weight_gt_400k {p : ℕ} (h : 400000 < p) :
    weight p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  apply weight_unrefined
  intro hm
  simp only [refinedList, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private def checkWeight (c : ℕ) : Bool :=
  decide ((1 + 1 / (c : ℚ) ≤ weight c) ∧
    weight c ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) ∧
    (1 + 1 / (c : ℚ)) * ((800002 : ℚ) / 800000) ≤ weight c)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3200000 in
private theorem refined_weights_all : refinedList.all checkWeight = true := by decide +kernel

private theorem refined_weights_ok : ∀ c ∈ refinedList,
    (1 + 1 / (c : ℚ) ≤ weight c) ∧
    weight c ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) ∧
    (1 + 1 / (c : ℚ)) * ((800002 : ℚ) / 800000) ≤ weight c := by
  have hall := List.all_eq_true.mp refined_weights_all
  intro c hc
  exact of_decide_eq_true (hall c hc)

private def checkSuccs (c : ℕ) : Bool :=
  (List.range (800000 / (2 * c))).all fun k =>
    let p := 2 * (k + 1) * c - 1
    !(elig p) || decide ((1 + 1 / (c : ℚ)) * weight p ≤ weight c)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem refined_edges_all : refinedList.all checkSuccs = true := by decide +kernel

private theorem refined_edges_ok : ∀ c ∈ refinedList, checkSuccs c = true :=
  List.all_eq_true.mp refined_edges_all

private theorem weight_bounds {p : ℕ} (hp : 1304 ≤ p) :
    1 + 1 / (p : ℚ) ≤ weight p ∧ weight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  by_cases hm : p ∈ refinedList
  · have H := refined_weights_ok p hm
    exact ⟨H.1, H.2.1⟩
  · rw [weight_unrefined hm]
    exact ⟨one_add_le_B (by omega), le_rfl⟩

private theorem weight_step {c p : ℕ} (cp : c.Prime) (cb : 1304 ≤ c)
    (pp : p.Prime) (pb : 1304 ≤ p) (ep : elig p = true) (div : c ∣ p + 1) :
    (1 + 1 / (c : ℚ)) * weight p ≤ weight c := by
  have le := two_mul_le cp (by omega) pp (by omega) div
  by_cases hc : c ∈ refinedList
  · by_cases hp : 800000 < p
    · rw [weight_gt_400k (by omega)]
      have hab := B_anti (a := 800001) (b := p) (by norm_num) (by omega)
      have tab := (refined_weights_ok c hc).2.2
      norm_num at hab
      rw [show (800002 : ℚ) / 800000 = 400001 / 400000 by norm_num] at tab
      exact (mul_le_mul_of_nonneg_left hab (by positivity)).trans tab
    · have oddc := cp.odd_of_ne_two (by omega)
      have oddp := pp.odd_of_ne_two (by omega)
      obtain ⟨m, hm⟩ := div
      have meven : Even m := by
        by_contra hmo
        rw [Nat.not_even_iff_odd] at hmo
        have hodd_rhs : Odd (c * m) := oddc.mul hmo
        rw [← hm] at hodd_rhs
        obtain ⟨u, hu⟩ := oddp
        obtain ⟨v, hv⟩ := hodd_rhs
        omega
      obtain ⟨t, rfl⟩ := meven
      have htpos : 1 ≤ t := by
        by_contra ht0
        have ht0' : t = 0 := by omega
        subst ht0'
        omega
      let k := t - 1
      have h1 : p + 1 = 2 * (k + 1) * c := by
        dsimp [k]
        rw [Nat.sub_add_cancel htpos, hm]
        ring
      have hk_eq : p = 2 * (k + 1) * c - 1 := by omega
      have hp1_le : p + 1 ≤ 800000 := by
        obtain ⟨u, hu⟩ := oddp
        omega
      have hk_lt : k < 800000 / (2 * c) := by
        have hle_div : k + 1 ≤ 800000 / (2 * c) := by
          have hmul : (k + 1) * (2 * c) ≤ 800000 := by linarith
          have hdiv := Nat.div_le_div_right (c := 2 * c) hmul
          rwa [Nat.mul_div_cancel _ (by omega : 0 < 2 * c)] at hdiv
        omega
      have hinst := (List.all_eq_true.mp (refined_edges_ok c hc)) k (List.mem_range.mpr hk_lt)
      dsimp only at hinst
      rw [← hk_eq, ep] at hinst
      exact of_decide_eq_true hinst
  · rw [weight_unrefined hc]
    exact (mul_le_mul_of_nonneg_left (weight_bounds pb).2 (by positivity)).trans
      (B_step (by omega) le)

set_option maxHeartbeats 800000 in
private theorem geometric_sum {x : ℚ} (hx : 0 ≤ x) (hlt : x < 1) (n : ℕ) :
    ∀ (s : Finset ℕ) (a : ℕ), s.card = n → (∀ i ∈ s, a ≤ i) → ∑ i ∈ s, x ^ i ≤ x ^ a / (1 - x) := by
  induction n with
  | zero =>
    intro s a h _
    rw [Finset.card_eq_zero.mp h]
    simpa using div_nonneg (pow_nonneg hx a) (by linarith : 0 ≤ 1 - x)
  | succ n ih =>
    intro s a h ha
    have ne : s.Nonempty := Finset.card_pos.mp (by omega)
    let m := s.min' ne
    have hm := s.min'_mem ne
    have ham : a ≤ m := ha m hm
    have rest := ih (s.erase m) (m + 1) (by rw [Finset.card_erase_of_mem hm, h]; rfl) (by
      intro i hi
      have hl : m ≤ i := s.min'_le _ (Finset.mem_of_mem_erase hi)
      have hne := Finset.ne_of_mem_erase hi
      omega)
    rw [← Finset.add_sum_erase _ _ hm]
    calc
      _ ≤ x ^ m + x ^ (m + 1) / (1 - x) := add_le_add le_rfl rest
      _ = x ^ m / (1 - x) := by rw [pow_succ]; field_simp [ne_of_gt (sub_pos.mpr hlt)]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_of_le_one hx hlt.le ham) (by linarith)

private theorem prod_bound_by_sum {ι : Type*} (F : Finset ι) (x : ι → ℚ)
    (hx : ∀ i ∈ F, 0 ≤ x i) {C : ℚ} (hC : ∑ i ∈ F, x i ≤ C) (hlt : C < 1) :
    ∏ i ∈ F, (1 + x i) ≤ 1 / (1 - C) := by
  classical
  have main : ∀ G : Finset ι, G ⊆ F → (1 - ∑ i ∈ G, x i) * (∏ i ∈ G, (1 + x i)) ≤ 1 := by
    intro G
    induction G using Finset.induction_on with
    | empty => simp
    | @insert t G ht ih =>
      intro hg
      have g : G ⊆ F := (Finset.subset_insert _ _).trans hg
      have v := hx t (hg (Finset.mem_insert_self ..))
      have s : 0 ≤ ∑ i ∈ G, x i := Finset.sum_nonneg fun i hi => hx i (g hi)
      have pos : 0 ≤ ∏ i ∈ G, (1 + x i) := Finset.prod_nonneg fun i hi => by have := hx i (g hi); linarith
      have step : (1 - (x t + ∑ i ∈ G, x i)) * (1 + x t) ≤ 1 - ∑ i ∈ G, x i := by
        nlinarith [mul_nonneg v s, sq_nonneg (x t)]
      rw [Finset.sum_insert ht, Finset.prod_insert ht, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right step pos).trans (ih g)
  have pos : 0 ≤ ∏ i ∈ F, (1 + x i) := Finset.prod_nonneg fun i hi => by have := hx i hi; linarith
  apply (le_div_iff₀ (by linarith : 0 < 1 - C)).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (by linarith) pos).trans (main F (Finset.Subset.refl F))

private theorem pair_sum_2_41 (F : Finset (ℕ × ℕ)) :
    ∑ a ∈ F, (1 : ℚ) / (2 ^ (a.1 + 1) * 41 ^ a.2 : ℕ) ≤ 41 / 40 := by
  have sub : F ⊆ F.image Prod.fst ×ˢ F.image Prod.snd :=
    fun t ht => mem_product.mpr ⟨mem_image_of_mem _ ht, mem_image_of_mem _ ht⟩
  have hx := geometric_sum (x := 1 / 2) (by norm_num) (by norm_num)
    (F.image Prod.fst).card (F.image Prod.fst) 0 rfl (fun _ _ => Nat.zero_le _)
  have hy := geometric_sum (x := 1 / 41) (by norm_num) (by norm_num)
    (F.image Prod.snd).card (F.image Prod.snd) 0 rfl (fun _ _ => Nat.zero_le _)
  simp only [pow_zero] at hx hy
  have eq (t : ℕ × ℕ) : (1 : ℚ) / (2 ^ (t.1 + 1) * 41 ^ t.2 : ℕ) =
      (1 / 2) * ((1 / 2 : ℚ) ^ t.1 * (1 / 41 : ℚ) ^ t.2) := by
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ, div_pow, one_pow]
    ring
  simp_rw [eq]
  rw [← Finset.mul_sum]
  have hprod : ∑ t ∈ F, (1 / 2 : ℚ) ^ t.1 * (1 / 41 : ℚ) ^ t.2 ≤
      (∑ i ∈ F.image Prod.fst, (1 / 2 : ℚ) ^ i) * (∑ j ∈ F.image Prod.snd, (1 / 41 : ℚ) ^ j) := by
    calc
      _ ≤ ∑ t ∈ F.image Prod.fst ×ˢ F.image Prod.snd, (1 / 2 : ℚ) ^ t.1 * (1 / 41 : ℚ) ^ t.2 :=
        sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
      _ = _ := by rw [Finset.sum_mul_sum, Finset.sum_product]
  have hmul := hprod.trans (mul_le_mul hx hy
    (sum_nonneg fun _ _ => by positivity) (by norm_num))
  linarith

private def smCell (v : ℕ × ℕ) : ℕ := 2 ^ (v.1 + 1) * 41 ^ v.2

private def exps (a K m : ℕ) : List ℕ :=
  (List.range 26).takeWhile fun i => Nat.ble (m * a ^ i) K

private def smCells : Finset (ℕ × ℕ) :=
  ((exps 2 20000000 2).flatMap fun i =>
    (exps 41 20000000 (2 ^ (i + 1))).map fun j => (i, j)).toFinset

private def smCap (ban3361 : Bool) (v : ℕ × ℕ) : ℚ :=
  let p := smCell v - 1
  if elig p && (!ban3361 || !(Nat.beq p 3361)) then max 1 (weight p) else 1

private def smDelta (U : Finset (ℕ × ℕ)) : ℚ :=
  3 * ((41 / 40 : ℚ) - ∑ v ∈ U, (1 : ℚ) / smCell v)

private def nsCells (m : ℕ) : List ℕ :=
  (((List.range 20).flatMap fun i =>
    (List.range 4).map fun j => 2 ^ (i + 1) * 41 ^ j * m).filter
      (fun x => Nat.ble x 800000)).map (· - 1)

private def u13A : ℚ := 213200533 / 213162500
private def u127A : ℚ := 2082805207 / 2082775000
private def u1303A : ℚ := 6775616939 / 6775525000
private def u1303B : ℚ := 521201303 / 521196875

private def leadQ : ℚ :=
  (1 + (1 : ℚ) / 2 ^ 30) * (1 + (1 : ℚ) / 41 ^ 8) *
    ((4 / 3 : ℚ) * (6 / 5) * (8 / 7) * (14 / 13) * (128 / 127) * (164 / 163) * (1304 / 1303))

private abbrev uBaseProp : Prop :=
  (800002 : ℚ) / 800000 ≤ u13A ∧ (800002 : ℚ) / 800000 ≤ u127A ∧
  (800002 : ℚ) / 800000 ≤ u1303A ∧ (800002 : ℚ) / 800000 ≤ u1303B

private def checkCell13 (r : ℕ) : Bool :=
  !(elig r) || Nat.beq r 3301 || decide (weight r ≤ u13A)

private def checkCell127 (r : ℕ) : Bool :=
  !(elig r) || decide (weight r ≤ u127A)

private def checkCell1303 (r : ℕ) : Bool :=
  !(elig r) || decide (weight r ≤ u1303A ∧ weight r ≤ u1303B)

private def nsCertBool : Bool :=
  decide uBaseProp &&
  ([13, 13 * 127, 13 * 1303, 13 * 127 * 1303] : List ℕ).all (fun m => (nsCells m).all checkCell13) &&
  ([127, 127 * 1303] : List ℕ).all (fun m => (nsCells m).all checkCell127) &&
  (nsCells 1303).all checkCell1303

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem cert_ns_raw : nsCertBool = true := by decide +kernel

private theorem cert_ns_bounds :
    uBaseProp ∧
    (∀ m ∈ ([13, 13 * 127, 13 * 1303, 13 * 127 * 1303] : List ℕ),
      ∀ r ∈ nsCells m, elig r = true → r ≠ 3301 → weight r ≤ u13A) ∧
    (∀ m ∈ ([127, 127 * 1303] : List ℕ),
      ∀ r ∈ nsCells m, elig r = true → weight r ≤ u127A) ∧
    (∀ r ∈ nsCells 1303, elig r = true → weight r ≤ u1303A ∧ weight r ≤ u1303B) := by
  have h0123 := Bool.and_eq_true_iff.mp cert_ns_raw
  have h012 := Bool.and_eq_true_iff.mp h0123.1
  have h01 := Bool.and_eq_true_iff.mp h012.1
  refine ⟨of_decide_eq_true h01.1, ?_, ?_, ?_⟩
  · intro m hm r hr hel hne
    have hall := (List.all_eq_true.mp ((List.all_eq_true.mp h01.2) m hm)) r hr
    unfold checkCell13 at hall
    rw [hel] at hall
    cases hb : Nat.beq r 3301
    · rw [hb] at hall
      exact of_decide_eq_true hall
    · exact (hne (nat_eq_of_beq hb)).elim
  · intro m hm r hr hel
    have hall := (List.all_eq_true.mp ((List.all_eq_true.mp h012.2) m hm)) r hr
    unfold checkCell127 at hall
    rw [hel] at hall
    exact of_decide_eq_true hall
  · intro r hr hel
    have hall := (List.all_eq_true.mp h0123.2) r hr
    unfold checkCell1303 at hall
    rw [hel] at hall
    exact of_decide_eq_true hall

private abbrev caseAProp : Prop :=
  smDelta smCells < 1 ∧
    leadQ * (∏ v ∈ smCells, smCap false v) * (u13A * u127A * u1303A) < 2 * (1 - smDelta smCells)

private abbrev caseBProp : Prop :=
  smDelta smCells < 1 ∧
    leadQ * (∏ v ∈ smCells, smCap true v) * (weight 3301 * u1303B) < 2 * (1 - smDelta smCells)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem cert_case_A : decide caseAProp = true := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem cert_case_B : decide caseBProp = true := by decide +kernel

private theorem two_mul_form {p m : ℕ} (hp : Odd p) (hm : 0 < m)
    (h : ∀ d : ℕ, d.Prime → d ∣ (p + 1) / m → d = 2 ∨ d = 41)
    (hdvd : m ∣ p + 1) (hm_odd : Odd m) :
    ∃ i j : ℕ, p + 1 = 2 ^ (i + 1) * 41 ^ j * m := by
  classical
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : q ≠ 0 := by intro z; subst z; simp at hq
  have hqm : q = (p + 1) / m := by rw [hq, Nat.mul_div_cancel_left _ hm]
  let s : Finset ℕ := {2, 41}
  let f := q.factorization
  have sub : q.primeFactors ⊆ s := by
    intro d hd
    obtain ⟨dp, dd, _⟩ := Nat.mem_primeFactors.mp hd
    rw [hqm] at dd
    simpa [s] using h d dp dd
  have eq : (∏ d ∈ q.primeFactors, d ^ f d) = ∏ d ∈ s, d ^ f d := by
    apply Finset.prod_subset sub
    intro d _ hnd
    have zero : f d = 0 := by
      by_contra hh
      exact hnd (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hh)
    simp [zero]
  have hd2 : 2 ∣ q := by
    have h2p : 2 ∣ p + 1 := by obtain ⟨u, hu⟩ := hp; exact ⟨u + 1, by omega⟩
    rw [hq] at h2p
    exact (Nat.Prime.dvd_mul Nat.prime_two).mp h2p |>.resolve_left hm_odd.not_two_dvd_nat
  have pos : 1 ≤ f 2 := (Nat.prime_two.pow_dvd_iff_le_factorization hq0).mp (by simpa using hd2)
  refine ⟨f 2 - 1, f 41, ?_⟩
  have eq2 := (Nat.prod_primeFactors_pow_factorization hq0).trans eq
  dsimp only [s] at eq2
  rw [Finset.prod_insert (by simp), Finset.prod_singleton] at eq2
  rw [hq, eq2, Nat.sub_add_cancel pos]
  ring

private theorem mem_nsCells {p m : ℕ} (hm : 1 ≤ m) (hle : p ≤ 800000)
    (hform : ∃ i j : ℕ, p + 1 = 2 ^ (i + 1) * 41 ^ j * m) :
    p ∈ nsCells m := by
  obtain ⟨i, j, heq⟩ := hform
  have heven : 2 ∣ 2 ^ (i + 1) * 41 ^ j * m := by
    rw [pow_succ']
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 2 _) _) _
  have hle_exact : 2 ^ (i + 1) * 41 ^ j * m ≤ 800000 := by
    obtain ⟨u, hu⟩ := heven; omega
  have hi_20 : i < 20 := by
    by_contra! hge
    have hpow : 2 ^ 20 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hge
    have h1 : 1 ≤ 41 ^ j := Nat.one_le_pow j 41 (by norm_num)
    have h2 : 2 * 2 ^ i ≤ 2 ^ (i + 1) * 41 ^ j * m := by
      calc 2 * 2 ^ i = 2 ^ (i + 1) * 1 * 1 := by rw [pow_succ']; ring
        _ ≤ 2 ^ (i + 1) * 41 ^ j * m := Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) hm
    have hpow2 : 2 * 2 ^ 20 ≤ 2 * 2 ^ i := Nat.mul_le_mul_left 2 hpow
    have hnum : 2097152 ≤ 2 * 2 ^ 20 := by norm_num
    omega
  have hj_4 : j < 4 := by
    by_contra! hge
    have hpow : 41 ^ 4 ≤ 41 ^ j := Nat.pow_le_pow_right (by norm_num) hge
    have h1 : 2 ≤ 2 ^ (i + 1) := by
      rw [pow_succ']
      have := Nat.one_le_two_pow (n := i)
      omega
    have h2 : 2 * 41 ^ 4 * 1 ≤ 2 ^ (i + 1) * 41 ^ j * m :=
      Nat.mul_le_mul (Nat.mul_le_mul h1 hpow) hm
    norm_num at h2
    omega
  unfold nsCells
  rw [List.mem_map]
  refine ⟨2 ^ (i + 1) * 41 ^ j * m, ?_, by omega⟩
  rw [List.mem_filter]
  refine ⟨?_, Nat.ble_eq.mpr hle_exact⟩
  rw [List.mem_flatMap]
  refine ⟨i, List.mem_range.mpr hi_20, ?_⟩
  rw [List.mem_map]
  exact ⟨j, List.mem_range.mpr hj_4, rfl⟩

private theorem smooth_bound (ban3361 : Bool) (L_sm : Finset ℕ)
    (hL : ∀ r ∈ L_sm, elig r = true ∧ 1304 ≤ r ∧ (ban3361 = true → r ≠ 3361) ∧
      ∃ v : ℕ × ℕ, r + 1 = smCell v)
    (hd : smDelta smCells < 1) :
    ∏ r ∈ L_sm, weight r ≤ (∏ v ∈ smCells, smCap ban3361 v) / (1 - smDelta smCells) := by
  classical
  let U := smCells
  have ex : ∀ r, ∃ v : ℕ × ℕ, r ∈ L_sm → r + 1 = smCell v := by
    intro r
    by_cases hr : r ∈ L_sm
    · obtain ⟨v, fv⟩ := (hL r hr).2.2.2
      exact ⟨v, fun _ => fv⟩
    · exact ⟨(0, 0), fun h => (hr h).elim⟩
  choose g form using ex
  let F := L_sm.image g
  let w := fun v => weight (smCell v - 1)
  have eqp {r} (hr : r ∈ L_sm) : smCell (g r) - 1 = r := by have := form r hr; omega
  have bij : (∏ v ∈ F, w v) = ∏ r ∈ L_sm, weight r := by
    dsimp only [F]
    rw [prod_image (by
      intro p hp q hq eq
      have f := form p hp
      rw [eq, ← form q hq] at f
      omega)]
    exact prod_congr rfl (fun r hr => by simp [w, eqp hr])
  let A := F.filter (· ∈ U)
  let B := F.filter (· ∉ U)
  have sub (v) (hv : v ∈ A) := (mem_filter.mp hv).2
  have cap_lo (v : ℕ × ℕ) : 1 ≤ smCap ban3361 v := by
    simp only [smCap]; split <;> [exact le_max_left ..; exact le_rfl]
  have nonneg_w (v) (hv : v ∈ F) : 1 ≤ w v := by
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hv
    simp only [w, eqp hr]
    have hb := (hL r hr).2.1
    exact (le_add_of_nonneg_right (by positivity : (0 : ℚ) ≤ 1 / r)).trans (weight_bounds hb).1
  have i1 : (∏ v ∈ A, w v) ≤ ∏ v ∈ U, smCap ban3361 v := by
    apply (prod_le_prod (s := A) (fun v hv => zero_le_one.trans (nonneg_w v (mem_filter.mp hv).1))
      (fun v hv => ?_)).trans
    · exact prod_le_prod_of_subset_of_one_le sub
        (fun v hv => zero_le_one.trans (cap_lo v)) (fun v _ _ => cap_lo v)
    · obtain ⟨r, hr, rfl⟩ := mem_image.mp (mem_filter.mp hv).1
      obtain ⟨el, _, hban, _⟩ := hL r hr
      have hcond : (elig r && (!ban3361 || !(Nat.beq r 3361))) = true := by
        cases ban3361
        · simp [el]
        · have hne := hban rfl
          have hbeq : Nat.beq r 3361 = false := nat_beq_false_of_ne hne
          simp [el, hbeq]
      simp only [w, smCap, eqp hr, hcond, ↓reduceIte]
      exact le_max_right ..
  have dis : Disjoint B U := disjoint_left.mpr (fun _ h e => (mem_filter.mp h).2 e)
  have costs := pair_sum_2_41 (B ∪ U)
  change ∑ v ∈ B ∪ U, (1 : ℚ) / smCell v ≤ 41 / 40 at costs
  rw [sum_union dis] at costs
  have outside (v) (hv : v ∈ B) : w v - 1 ≤ 3 * ((1 : ℚ) / smCell v) := by
    obtain ⟨r, hr, rfl⟩ := mem_image.mp (mem_filter.mp hv).1
    have hb := (hL r hr).2.1
    have rq : (1304 : ℚ) ≤ r := by exact_mod_cast hb
    have b : ((r : ℚ) + 1) / ((r : ℚ) - 1) ≤ 1 + 3 / ((r : ℚ) + 1) := by
      field_simp [(show (0 : ℚ) < r - 1 by linarith), (show (0 : ℚ) < r + 1 by linarith)]
      nlinarith
    have eqc : (smCell (g r) : ℚ) = (r : ℚ) + 1 := by exact_mod_cast (form r hr).symm
    simp only [w, eqp hr]
    rw [eqc, mul_one_div]
    linarith [(weight_bounds hb).2]
  have mx : ∑ v ∈ B, (w v - 1) ≤ smDelta U := by
    have h := sum_le_sum (s := B) outside
    rw [← mul_sum] at h
    unfold smDelta
    linarith
  have i2 := prod_bound_by_sum B (fun v => w v - 1)
    (fun v hv => sub_nonneg.mpr (nonneg_w v (mem_filter.mp hv).1)) mx hd
  simp only [add_sub_cancel] at i2
  rw [← bij, ← prod_filter_mul_prod_filter_not F (· ∈ U) w]
  change (∏ v ∈ A, w v) * (∏ v ∈ B, w v) ≤ _
  simpa only [mul_one_div] using mul_le_mul i1 i2
    (prod_nonneg fun v hv => zero_le_one.trans (nonneg_w v (mem_filter.mp hv).1))
    (prod_nonneg fun v _ => zero_le_one.trans (cap_lo v))

private theorem subset_abundancy_kill {a e : ℕ} {P S : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ q ∈ P, (q + 1) = 2 ^ (a + 1) * 41 ^ e * ∏ q ∈ P, q)
    (hS : S ⊆ P)
    (hab : 2 * ∏ q ∈ S, q ≤ ∏ q ∈ S, (q + 1)) : False := by
  rw [← Finset.prod_sdiff (f := fun q => q + 1) hS,
      ← Finset.prod_sdiff (f := fun q => q) hS] at E
  have hrem_pos : 0 < ∏ q ∈ P \ S, q :=
    Finset.prod_pos fun q hq => (hP q (Finset.mem_sdiff.mp hq).1).1.pos
  have hrem_le : ∏ q ∈ P \ S, q ≤ ∏ q ∈ P \ S, (q + 1) :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun q _ => Nat.le_succ q)
  have hS_pos : 0 < 2 * ∏ q ∈ S, q :=
    Nat.mul_pos (by norm_num) (Finset.prod_pos fun q hq => (hP q (hS hq)).1.pos)
  have hprod_le : (2 * ∏ q ∈ S, q) * ∏ q ∈ P \ S, q ≤
      (∏ q ∈ S, (q + 1)) * ∏ q ∈ P \ S, (q + 1) := Nat.mul_le_mul hab hrem_le
  have hker_lt : 2 ^ a * 41 ^ e < (2 ^ a + 1) * (1 + 41 ^ e) := by
    have h2pos : 0 < 2 ^ a := by positivity
    have h41pos : 0 < 41 ^ e := by positivity
    nlinarith
  have hpos_rhs : 0 < (2 * ∏ q ∈ S, q) * ∏ q ∈ P \ S, q := Nat.mul_pos hS_pos hrem_pos
  have hlt : (2 ^ a * 41 ^ e) * ((2 * ∏ q ∈ S, q) * ∏ q ∈ P \ S, q) <
      ((2 ^ a + 1) * (1 + 41 ^ e)) * ((∏ q ∈ S, (q + 1)) * ∏ q ∈ P \ S, (q + 1)) :=
    (Nat.mul_lt_mul_of_pos_right hker_lt hpos_rhs).trans_le (Nat.mul_le_mul_left _ hprod_le)
  have hEq : ((2 ^ a + 1) * (1 + 41 ^ e)) * ((∏ q ∈ S, (q + 1)) * ∏ q ∈ P \ S, (q + 1)) =
      (2 ^ a * 41 ^ e) * ((2 * ∏ q ∈ S, q) * ∏ q ∈ P \ S, q) := by
    calc ((2 ^ a + 1) * (1 + 41 ^ e)) * ((∏ q ∈ S, (q + 1)) * ∏ q ∈ P \ S, (q + 1))
        = (2 ^ a + 1) * (1 + 41 ^ e) * ((∏ q ∈ P \ S, (q + 1)) * ∏ q ∈ S, (q + 1)) := by ring
      _ = 2 ^ (a + 1) * 41 ^ e * ((∏ q ∈ P \ S, q) * ∏ q ∈ S, q) := E
      _ = (2 ^ a * 41 ^ e) * ((2 * ∏ q ∈ S, q) * ∏ q ∈ P \ S, q) := by rw [pow_succ]; ring
  omega

private theorem exclude_le_1285 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ q ∈ P, (q + 1) = 2 ^ (a + 1) * 41 ^ e * ∏ q ∈ P, q)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m13 : 13 ∈ P)
    (m127 : 127 ∈ P) (m163 : 163 ∈ P) (m1303 : 1303 ∈ P) :
    ∀ q ∈ P, q ≤ 1285 → q ∈ ({3, 5, 7, 13, 127, 163, 1303} : Finset ℕ) := by
  intro q hq hqb
  by_contra hnot
  let L : List ℕ := q :: [3, 5, 7, 13, 127, 163, 1303]
  have hnd : L.Nodup := by
    dsimp [L]
    rw [List.nodup_cons]
    refine ⟨?_, by simp⟩
    intro hmem
    apply hnot
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  refine subset_abundancy_kill hP E (S := L.toFinset) ?_ ?_
  · intro x hx
    rw [List.mem_toFinset] at hx
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · rw [List.prod_toFinset (fun x => x) hnd, List.prod_toFinset (fun x => x + 1) hnd]
    simp only [L, List.map_cons, List.prod_cons, List.map_nil, List.prod_nil]
    norm_num
    omega

private theorem root_mult_form {r : ℕ} (hr_odd : Odd r)
    (hsupp : ∀ d : ℕ, d.Prime → d ∣ r + 1 → d ∈ ({2, 41, 13, 127, 1303} : Finset ℕ))
    (hsq13 : ¬ 13 ^ 2 ∣ r + 1) (hsq127 : ¬ 127 ^ 2 ∣ r + 1) (hsq1303 : ¬ 1303 ^ 2 ∣ r + 1) :
    let m := (if 13 ∣ r + 1 then 13 else 1) *
             (if 127 ∣ r + 1 then 127 else 1) *
             (if 1303 ∣ r + 1 then 1303 else 1)
    ∃ i j : ℕ, r + 1 = 2 ^ (i + 1) * 41 ^ j * m := by
  intro m
  have hm_pos : 0 < m := by dsimp [m]; split_ifs <;> norm_num
  have hm_odd : Odd m := Nat.odd_iff.mpr (by dsimp [m]; split_ifs <;> norm_num)
  have hm_dvd : m ∣ r + 1 := by
    have d1 : (if 13 ∣ r + 1 then 13 else 1) ∣ r + 1 := by split_ifs with h <;> [exact h; exact one_dvd _]
    have d2 : (if 127 ∣ r + 1 then 127 else 1) ∣ r + 1 := by split_ifs with h <;> [exact h; exact one_dvd _]
    have d3 : (if 1303 ∣ r + 1 then 1303 else 1) ∣ r + 1 := by split_ifs with h <;> [exact h; exact one_dvd _]
    have c12 : Nat.Coprime (if 13 ∣ r + 1 then 13 else 1) (if 127 ∣ r + 1 then 127 else 1) := by
      split_ifs
      · exact (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num)
      · exact Nat.coprime_one_right _
      · exact Nat.coprime_one_left _
      · exact Nat.coprime_one_left _
    have c12_3 : Nat.Coprime ((if 13 ∣ r + 1 then 13 else 1) * (if 127 ∣ r + 1 then 127 else 1))
        (if 1303 ∣ r + 1 then 1303 else 1) := by
      refine Nat.Coprime.mul_left ?_ ?_
      · split_ifs
        · exact (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num)
        · exact Nat.coprime_one_right _
        · exact Nat.coprime_one_left _
        · exact Nat.coprime_one_left _
      · split_ifs
        · exact (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num)
        · exact Nat.coprime_one_right _
        · exact Nat.coprime_one_left _
        · exact Nat.coprime_one_left _
    exact c12_3.mul_dvd_of_dvd_of_dvd (c12.mul_dvd_of_dvd_of_dvd d1 d2) d3
  refine two_mul_form hr_odd hm_pos ?_ hm_dvd hm_odd
  intro d hd hdq
  obtain ⟨q, hq⟩ := hm_dvd
  have hqm : (r + 1) / m = q := by rw [hq, Nat.mul_div_cancel_left _ hm_pos]
  rw [hqm] at hdq
  have hdr : d ∣ r + 1 := hdq.trans ⟨m, by rw [hq, mul_comm]⟩
  have hmem := hsupp d hd hdr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exfalso
    have h13m : 13 ∣ m := by
      dsimp [m]; rw [if_pos hdr]
      exact dvd_mul_of_dvd_left (dvd_mul_right 13 _) _
    exact hsq13 (by rw [hq, pow_two]; exact Nat.mul_dvd_mul h13m hdq)
  · exfalso
    have h127m : 127 ∣ m := by
      dsimp [m]; rw [if_pos hdr]
      exact dvd_mul_of_dvd_left (dvd_mul_left 127 _) _
    exact hsq127 (by rw [hq, pow_two]; exact Nat.mul_dvd_mul h127m hdq)
  · exfalso
    have h1303m : 1303 ∣ m := by
      dsimp [m]; rw [if_pos hdr]
      exact dvd_mul_left 1303 _
    exact hsq1303 (by rw [hq, pow_two]; exact Nat.mul_dvd_mul h1303m hdq)

private theorem abundance_from_balance {a e : ℕ} {P L : Finset ℕ}
    (ha30 : 30 ≤ a) (he8 : 8 ≤ e)
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ a + 1) * (1 + 41 ^ e) * ∏ q ∈ P, (q + 1) = 2 ^ (a + 1) * 41 ^ e * ∏ q ∈ P, q)
    (hP0_sub : ({3, 5, 7, 13, 127, 163, 1303} : Finset ℕ) ⊆ P)
    (pbound : (∏ q ∈ P \ ({3, 5, 7, 13, 127, 163, 1303} : Finset ℕ), (1 + 1 / (q : ℚ))) ≤
      ∏ r ∈ L, weight r) :
    (2 : ℚ) ≤ leadQ * ∏ r ∈ L, weight r := by
  let P0 : Finset ℕ := {3, 5, 7, 13, 127, 163, 1303}
  let Q := P \ P0
  have eqQ : ((2 : ℚ) ^ a + 1) * (1 + (41 : ℚ) ^ e) * (∏ q ∈ P, ((q : ℚ) + 1)) =
      2 * (2 : ℚ) ^ a * (41 : ℚ) ^ e * (∏ q ∈ P, (q : ℚ)) := by
    have hcast : (((2 ^ a + 1) * (1 + 41 ^ e) * ∏ q ∈ P, (q + 1) : ℕ) : ℚ) =
        ((2 ^ (a + 1) * 41 ^ e * ∏ q ∈ P, q : ℕ) : ℚ) := by exact_mod_cast E
    push_cast [pow_succ] at hcast
    linarith
  have hdiv : (2 : ℚ) = (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (41 : ℚ) ^ e) *
      ∏ q ∈ P, (1 + 1 / (q : ℚ)) := by
    have hprod_eq : (∏ q ∈ P, (1 + 1 / (q : ℚ))) =
        (∏ q ∈ P, ((q : ℚ) + 1)) / (∏ q ∈ P, (q : ℚ)) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun q hq => ?_
      have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (hP q hq).1.ne_zero
      rw [one_add_div hq0, add_comm]
    rw [hprod_eq]
    have h20 : (2 : ℚ) ^ a ≠ 0 := by positivity
    have h410 : (41 : ℚ) ^ e ≠ 0 := by positivity
    have hp0 : (∏ q ∈ P, (q : ℚ)) ≠ 0 :=
      ne_of_gt (Finset.prod_pos fun q hq => by exact_mod_cast (hP q hq).1.pos)
    field_simp [h20, h410, hp0]
    linarith
  have hsplit : (∏ q ∈ P, (1 + 1 / (q : ℚ))) =
      (∏ q ∈ P0, (1 + 1 / (q : ℚ))) * (∏ q ∈ Q, (1 + 1 / (q : ℚ))) := by
    rw [← Finset.prod_sdiff hP0_sub, mul_comm]
  have hP0_val : (∏ q ∈ P0, (1 + 1 / (q : ℚ))) =
      (4 / 3 : ℚ) * (6 / 5) * (8 / 7) * (14 / 13) * (128 / 127) * (164 / 163) * (1304 / 1303) := by
    dsimp [P0]
    rw [Finset.prod_insert (by simp), Finset.prod_insert (by simp),
        Finset.prod_insert (by simp), Finset.prod_insert (by simp),
        Finset.prod_insert (by simp), Finset.prod_insert (by simp),
        Finset.prod_singleton]
    norm_num
  have hp2_pos : (0 : ℚ) < (2 : ℚ) ^ 30 := pow_pos (by norm_num) 30
  have hp41_pos : (0 : ℚ) < (41 : ℚ) ^ 8 := pow_pos (by norm_num) 8
  have hc2_nn : 0 ≤ 1 + 1 / (2 : ℚ) ^ 30 := add_nonneg zero_le_one (div_nonneg zero_le_one hp2_pos.le)
  have hc41_nn : 0 ≤ 1 + 1 / (41 : ℚ) ^ 8 := add_nonneg zero_le_one (div_nonneg zero_le_one hp41_pos.le)
  have ha_le : 1 + 1 / (2 : ℚ) ^ a ≤ 1 + 1 / (2 : ℚ) ^ 30 := by
    have hpow : (2 : ℚ) ^ 30 ≤ (2 : ℚ) ^ a := pow_le_pow_right₀ (by norm_num) ha30
    exact add_le_add_right (div_le_div_of_nonneg_left zero_le_one hp2_pos hpow) 1
  have he_le : 1 + 1 / (41 : ℚ) ^ e ≤ 1 + 1 / (41 : ℚ) ^ 8 := by
    have hpow : (41 : ℚ) ^ 8 ≤ (41 : ℚ) ^ e := pow_le_pow_right₀ (by norm_num) he8
    exact add_le_add_right (div_le_div_of_nonneg_left zero_le_one hp41_pos hpow) 1
  have hQ_nn : 0 ≤ ∏ q ∈ Q, (1 + 1 / (q : ℚ)) := Finset.prod_nonneg fun _ _ => by positivity
  have hlead_pos : 0 ≤ leadQ := by
    unfold leadQ
    exact mul_nonneg (mul_nonneg hc2_nn hc41_nn) (by norm_num)
  calc (2 : ℚ)
      = (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (41 : ℚ) ^ e) *
          ((∏ q ∈ P0, (1 + 1 / (q : ℚ))) * (∏ q ∈ Q, (1 + 1 / (q : ℚ)))) := hdiv.trans (by rw [hsplit])
    _ = ((1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (41 : ℚ) ^ e) * (∏ q ∈ P0, (1 + 1 / (q : ℚ)))) *
          (∏ q ∈ Q, (1 + 1 / (q : ℚ))) := by ring
    _ ≤ leadQ * (∏ r ∈ L, weight r) := by
          have h1 : (1 + 1 / (2 : ℚ) ^ a) * (1 + 1 / (41 : ℚ) ^ e) * (∏ q ∈ P0, (1 + 1 / (q : ℚ))) ≤ leadQ := by
            unfold leadQ
            rw [← hP0_val]
            exact mul_le_mul (mul_le_mul ha_le he_le (by positivity) hc2_nn)
              le_rfl (Finset.prod_nonneg fun _ _ => by positivity)
              (mul_nonneg hc2_nn hc41_nn)
          exact mul_le_mul h1 pbound hQ_nn hlead_pos


private theorem pr3 : Nat.Prime 3 := by norm_num
private theorem pr5 : Nat.Prime 5 := by norm_num
private theorem pr7 : Nat.Prime 7 := by norm_num
private theorem pr11 : Nat.Prime 11 := by norm_num
private theorem pr13 : Nat.Prime 13 := by norm_num
private theorem pr17 : Nat.Prime 17 := by norm_num
private theorem pr19 : Nat.Prime 19 := by norm_num
private theorem pr23 : Nat.Prime 23 := by norm_num
private theorem pr31 : Nat.Prime 31 := by norm_num
private theorem pr37 : Nat.Prime 37 := by norm_num
private theorem pr41 : Nat.Prime 41 := by norm_num
private theorem pr43 : Nat.Prime 43 := by norm_num
private theorem pr47 : Nat.Prime 47 := by norm_num
private theorem pr53 : Nat.Prime 53 := by norm_num
private theorem pr67 : Nat.Prime 67 := by norm_num
private theorem pr79 : Nat.Prime 79 := by norm_num
private theorem pr97 : Nat.Prime 97 := by norm_num
private theorem pr127 : Nat.Prime 127 := by norm_num
private theorem pr163 : Nat.Prime 163 := by norm_num
private theorem pr1303 : Nat.Prime 1303 := by norm_num
private theorem pr3301 : Nat.Prime 3301 := by norm_num

private theorem np1287 : ¬ Nat.Prime 1287 := by norm_num
private theorem np1293 : ¬ Nat.Prime 1293 := by norm_num
private theorem np1295 : ¬ Nat.Prime 1295 := by norm_num
private theorem np1299 : ¬ Nat.Prime 1299 := by norm_num

private theorem dvd13_3302 : 13 ∣ 3301 + 1 := ⟨254, rfl⟩
private theorem dvd127_3302 : 127 ∣ 3301 + 1 := ⟨26, rfl⟩

private theorem hlead_nonneg : 0 ≤ leadQ := by
  unfold leadQ
  exact mul_nonneg (mul_nonneg
    (add_nonneg zero_le_one (div_nonneg zero_le_one (pow_nonneg (by norm_num) 30)))
    (add_nonneg zero_le_one (div_nonneg zero_le_one (pow_nonneg (by norm_num) 8)))) (by norm_num)

private theorem w3301_ge_1 : 1 ≤ weight 3301 :=
  (le_add_of_nonneg_right (by positivity)).trans (weight_bounds (p := 3301) (by omega)).1

private theorem one_le_base : (1 : ℚ) ≤ 800002 / 800000 := by norm_num

private theorem big_step_bound {r : ℕ} (h : 800000 < r) :
    weight r ≤ (800002 : ℚ) / 800000 := by
  rw [weight_gt_400k (by omega)]
  exact (B_anti (a := 800001) (b := r) (by norm_num) (by omega)).trans (by norm_num)

private theorem mid_gap {q : ℕ} (qp : q.Prime) (hq2 : q ≠ 2) (hgt : 1285 < q) (hne1303 : q ≠ 1303)
    (no3 : ¬ 3 ∣ q + 1) (no5 : ¬ 5 ∣ q + 1) (no11 : ¬ 11 ∣ q + 1) (no17 : ¬ 17 ∣ q + 1) :
    1304 ≤ q := by
  by_contra hlt
  obtain ⟨k, hk⟩ := qp.odd_of_ne_two hq2
  have hcases : q = 1287 ∨ q = 1289 ∨ q = 1291 ∨ q = 1293 ∨ q = 1295 ∨ q = 1297 ∨ q = 1299 ∨ q = 1301 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact np1287 qp
  · exact no5 ⟨258, rfl⟩
  · exact no17 ⟨76, rfl⟩
  · exact np1293 qp
  · exact np1295 qp
  · exact no11 ⟨118, rfl⟩
  · exact np1299 qp
  · exact no3 ⟨434, rfl⟩

private theorem badSucc_cases {q : ℕ}
    (no3 : ¬ 3 ∣ q + 1) (no5 : ¬ 5 ∣ q + 1) (no7 : ¬ 7 ∣ q + 1) (no163 : ¬ 163 ∣ q + 1)
    (nosmall : ∀ r : ℕ, r.Prime → 11 ≤ r → r ≤ 97 → r ≠ 13 → r ≠ 41 → ¬ r ∣ q + 1) :
    ∀ r ∈ badSuccDivs, Nat.beq ((q + 1) % r) 0 = false := by
  intro r hr
  apply nat_beq_false_of_ne
  intro hmod
  have hdvd : r ∣ q + 1 := Nat.dvd_of_mod_eq_zero hmod
  simp only [badSuccDivs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact no3 hdvd
  · exact no5 hdvd
  · exact no7 hdvd
  · exact nosmall 11 pr11 (by omega) (by omega) (by omega) (by omega) hdvd
  · exact nosmall 17 pr17 (by omega) (by omega) (by omega) (by omega) hdvd
  · exact nosmall 19 pr19 (by omega) (by omega) (by omega) (by omega) hdvd
  · exact nosmall 23 pr23 (by omega) (by omega) (by omega) (by omega) hdvd
  · exact nosmall 31 pr31 (by omega) (by omega) (by omega) (by omega) hdvd
  · exact nosmall 37 pr37 (by omega) (by omega) (by omega) (by omega) hdvd
  · exact nosmall 43 pr43 (by omega) (by omega) (by omega) (by omega) hdvd
  · exact nosmall 47 pr47 (by omega) (by omega) (by omega) (by omega) hdvd
  · exact nosmall 53 pr53 (by omega) (by omega) (by omega) (by omega) hdvd
  · exact nosmall 67 pr67 (by omega) (by omega) (by omega) (by omega) hdvd
  · exact nosmall 79 pr79 (by omega) (by omega) (by omega) (by omega) hdvd
  · exact nosmall 97 pr97 (by omega) (by omega) (by omega) (by omega) hdvd
  · exact no163 hdvd

private theorem close_case_B (P L : Finset ℕ)
    (htwo : (2 : ℚ) ≤ leadQ * ∏ r ∈ L, weight r)
    (hLP : L ⊆ P)
    (hL_props : ∀ r ∈ L, r.Prime ∧ 1304 ≤ r ∧ elig r = true ∧
      (∀ d : ℕ, d.Prime → d ∣ r + 1 → d ∈ ({2, 41, 13, 127, 1303} : Finset ℕ)) ∧
      ¬ 13 ^ 2 ∣ r + 1 ∧ ¬ 127 ^ 2 ∣ r + 1 ∧ ¬ 1303 ^ 2 ∣ r + 1)
    (m3301 : 3301 ∈ P)
    (hL_ne3361 : ∀ r ∈ L, r ≠ 3361)
    (u13 : ∀ p ∈ P, ∀ q ∈ P, 13 ∣ p + 1 → 13 ∣ q + 1 → p = q)
    (u127 : ∀ p ∈ P, ∀ q ∈ P, 127 ∣ p + 1 → 127 ∣ q + 1 → p = q)
    (u1303 : ∀ p ∈ P, ∀ q ∈ P, 1303 ∣ p + 1 → 1303 ∣ q + 1 → p = q) : False := by
  classical
  let isNS (r : ℕ) : Prop := 13 ∣ r + 1 ∨ 127 ∣ r + 1 ∨ 1303 ∣ r + 1
  let L_ns := L.filter isNS
  let L_sm := L.filter (fun r => ¬ isNS r)
  have hL_part : (∏ r ∈ L, weight r) = (∏ r ∈ L_sm, weight r) * (∏ r ∈ L_ns, weight r) := by
    rw [mul_comm, Finset.prod_filter_mul_prod_filter_not]
  have w_ge_1 {r : ℕ} (hr : r ∈ L) : 1 ≤ weight r :=
    (le_add_of_nonneg_right (by positivity : (0 : ℚ) ≤ 1 / r)).trans (weight_bounds (hL_props r hr).2.1).1
  have hcB : caseBProp := of_decide_eq_true cert_case_B
  have hsm := smooth_bound true L_sm (fun r hr => by
    obtain ⟨hrL, hnot⟩ := Finset.mem_filter.mp hr
    obtain ⟨rp, rb, rel, hsupp, hsq13, hsq127, hsq1303⟩ := hL_props r hrL
    have hn13 : ¬ 13 ∣ r + 1 := fun h => hnot (Or.inl h)
    have hn127 : ¬ 127 ∣ r + 1 := fun h => hnot (Or.inr (Or.inl h))
    have hn1303 : ¬ 1303 ∣ r + 1 := fun h => hnot (Or.inr (Or.inr h))
    have hform := root_mult_form (rp.odd_of_ne_two (by omega)) hsupp hsq13 hsq127 hsq1303
    simp only [hn13, hn127, hn1303, ↓reduceIte, mul_one] at hform
    obtain ⟨i, j, hij⟩ := hform
    exact ⟨rel, rb, fun _ => hL_ne3361 r hrL, ⟨(i, j), hij⟩⟩) hcB.1
  have hns_cert := cert_ns_bounds
  let L_ns' := L_ns.erase 3301
  have hpeel1 : (∏ r ∈ L_ns, weight r) ≤ weight 3301 * (∏ r ∈ L_ns', weight r) := by
    by_cases hm3301 : 3301 ∈ L_ns
    · rw [← Finset.mul_prod_erase L_ns weight hm3301]
    · dsimp only [L_ns']
      rw [Finset.erase_eq_of_notMem hm3301]
      exact le_mul_of_one_le_left
        (Finset.prod_nonneg fun r hr => zero_le_one.trans (w_ge_1 (Finset.mem_filter.mp hr).1))
        w3301_ge_1
  have hpeel2 : (∏ r ∈ L_ns', weight r) ≤ u1303B := by
    by_cases hne : L_ns'.Nonempty
    · obtain ⟨r, hr⟩ := hne
      have hr_ne3301 : r ≠ 3301 := Finset.ne_of_mem_erase hr
      have hr_ns : r ∈ L_ns := Finset.mem_of_mem_erase hr
      have hrL : r ∈ L := (Finset.mem_filter.mp hr_ns).1
      have hrP : r ∈ P := hLP hrL
      have hn13 : ¬ 13 ∣ r + 1 := fun hd => hr_ne3301 (u13 r hrP 3301 m3301 hd dvd13_3302)
      have hn127 : ¬ 127 ∣ r + 1 := fun hd => hr_ne3301 (u127 r hrP 3301 m3301 hd dvd127_3302)
      have h1303_r : 1303 ∣ r + 1 := by
        rcases (Finset.mem_filter.mp hr_ns).2 with h | h | h
        · exact (hn13 h).elim
        · exact (hn127 h).elim
        · exact h
      have hsing : L_ns' = {r} := by
        ext s
        simp only [Finset.mem_singleton]
        refine ⟨fun hs_mem => ?_, fun eq => eq ▸ hr⟩
        have hs_ne3301 : s ≠ 3301 := Finset.ne_of_mem_erase hs_mem
        have hs_ns : s ∈ L_ns := Finset.mem_of_mem_erase hs_mem
        have hsP : s ∈ P := hLP (Finset.mem_filter.mp hs_ns).1
        have hsn13 : ¬ 13 ∣ s + 1 := fun hd => hs_ne3301 (u13 s hsP 3301 m3301 hd dvd13_3302)
        have hsn127 : ¬ 127 ∣ s + 1 := fun hd => hs_ne3301 (u127 s hsP 3301 m3301 hd dvd127_3302)
        have hs1303 : 1303 ∣ s + 1 := by
          rcases (Finset.mem_filter.mp hs_ns).2 with h | h | h
          · exact (hsn13 h).elim
          · exact (hsn127 h).elim
          · exact h
        exact u1303 s hsP r hrP hs1303 h1303_r
      rw [hsing, Finset.prod_singleton]
      obtain ⟨rp, _, rel, hsupp, hsq13, hsq127, hsq1303⟩ := hL_props r hrL
      by_cases hbig : 800000 < r
      · exact (big_step_bound hbig).trans hns_cert.1.2.2.2
      · have hform := root_mult_form (rp.odd_of_ne_two (by omega)) hsupp hsq13 hsq127 hsq1303
        simp only [hn13, hn127, h1303_r, ↓reduceIte, one_mul] at hform
        exact (hns_cert.2.2.2 r (mem_nsCells (by omega) (by omega) hform) rel).2
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty]
      exact one_le_base.trans hns_cert.1.2.2.2
  have hns_tot : ∏ r ∈ L_ns, weight r ≤ weight 3301 * u1303B :=
    hpeel1.trans (mul_le_mul_of_nonneg_left hpeel2 (zero_le_one.trans w3301_ge_1))
  have hL_tot : ∏ r ∈ L, weight r ≤
      ((∏ v ∈ smCells, smCap true v) / (1 - smDelta smCells)) * (weight 3301 * u1303B) := by
    rw [hL_part]
    exact mul_le_mul hsm hns_tot
      (Finset.prod_nonneg fun r hr => zero_le_one.trans (w_ge_1 (Finset.mem_filter.mp hr).1))
      (div_nonneg (Finset.prod_nonneg fun v _ => by simp only [smCap]; split <;> positivity)
        (by linarith [hcB.1]))
  have hlt2 : leadQ * ∏ r ∈ L, weight r < 2 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hL_tot hlead_nonneg)
    have hrew : leadQ * (((∏ v ∈ smCells, smCap true v) / (1 - smDelta smCells)) *
        (weight 3301 * u1303B)) =
        (leadQ * (∏ v ∈ smCells, smCap true v) * (weight 3301 * u1303B)) /
          (1 - smDelta smCells) := by ring
    rw [hrew]
    exact (div_lt_iff₀ (by linarith [hcB.1])).mpr hcB.2
  linarith

private theorem close_case_A (P L : Finset ℕ)
    (htwo : (2 : ℚ) ≤ leadQ * ∏ r ∈ L, weight r)
    (hLP : L ⊆ P)
    (hL_props : ∀ r ∈ L, r.Prime ∧ 1304 ≤ r ∧ elig r = true ∧
      (∀ d : ℕ, d.Prime → d ∣ r + 1 → d ∈ ({2, 41, 13, 127, 1303} : Finset ℕ)) ∧
      ¬ 13 ^ 2 ∣ r + 1 ∧ ¬ 127 ^ 2 ∣ r + 1 ∧ ¬ 1303 ^ 2 ∣ r + 1)
    (hL_ne3301 : ∀ r ∈ L, r ≠ 3301)
    (u13 : ∀ p ∈ P, ∀ q ∈ P, 13 ∣ p + 1 → 13 ∣ q + 1 → p = q)
    (u127 : ∀ p ∈ P, ∀ q ∈ P, 127 ∣ p + 1 → 127 ∣ q + 1 → p = q)
    (u1303 : ∀ p ∈ P, ∀ q ∈ P, 1303 ∣ p + 1 → 1303 ∣ q + 1 → p = q) : False := by
  classical
  let isNS (r : ℕ) : Prop := 13 ∣ r + 1 ∨ 127 ∣ r + 1 ∨ 1303 ∣ r + 1
  let L_ns := L.filter isNS
  let L_sm := L.filter (fun r => ¬ isNS r)
  have hL_part : (∏ r ∈ L, weight r) = (∏ r ∈ L_sm, weight r) * (∏ r ∈ L_ns, weight r) := by
    rw [mul_comm, Finset.prod_filter_mul_prod_filter_not]
  have w_ge_1 {r : ℕ} (hr : r ∈ L) : 1 ≤ weight r :=
    (le_add_of_nonneg_right (by positivity : (0 : ℚ) ≤ 1 / r)).trans (weight_bounds (hL_props r hr).2.1).1
  have hcA : caseAProp := of_decide_eq_true cert_case_A
  have hsm := smooth_bound false L_sm (fun r hr => by
    obtain ⟨hrL, hnot⟩ := Finset.mem_filter.mp hr
    obtain ⟨rp, rb, rel, hsupp, hsq13, hsq127, hsq1303⟩ := hL_props r hrL
    have hn13 : ¬ 13 ∣ r + 1 := fun h => hnot (Or.inl h)
    have hn127 : ¬ 127 ∣ r + 1 := fun h => hnot (Or.inr (Or.inl h))
    have hn1303 : ¬ 1303 ∣ r + 1 := fun h => hnot (Or.inr (Or.inr h))
    have hform := root_mult_form (rp.odd_of_ne_two (by omega)) hsupp hsq13 hsq127 hsq1303
    simp only [hn13, hn127, hn1303, ↓reduceIte, mul_one] at hform
    obtain ⟨i, j, hij⟩ := hform
    exact ⟨rel, rb, fun h => Bool.noConfusion h, ⟨(i, j), hij⟩⟩) hcA.1
  have hns_cert := cert_ns_bounds
  have hb13 : ∀ r ∈ L, 13 ∣ r + 1 → weight r ≤ u13A := by
    intro r hr hd13
    obtain ⟨rp, _, rel, hsupp, hsq13, hsq127, hsq1303⟩ := hL_props r hr
    by_cases hbig : 800000 < r
    · exact (big_step_bound hbig).trans hns_cert.1.1
    · have hform := root_mult_form (rp.odd_of_ne_two (by omega)) hsupp hsq13 hsq127 hsq1303
      rw [if_pos hd13] at hform
      set m := 13 * (if 127 ∣ r + 1 then 127 else 1) * (if 1303 ∣ r + 1 then 1303 else 1)
      have hm_mem : m ∈ ([13, 13 * 127, 13 * 1303, 13 * 127 * 1303] : List ℕ) := by
        dsimp [m]; split_ifs <;> simp
      have hm1 : 1 ≤ m := by dsimp [m]; split_ifs <;> omega
      exact hns_cert.2.1 m hm_mem r (mem_nsCells hm1 (by omega) hform) rel (hL_ne3301 r hr)
  have hb127 : ∀ r ∈ L, ¬ 13 ∣ r + 1 → 127 ∣ r + 1 → weight r ≤ u127A := by
    intro r hr hn13 hd127
    obtain ⟨rp, _, rel, hsupp, hsq13, hsq127, hsq1303⟩ := hL_props r hr
    by_cases hbig : 800000 < r
    · exact (big_step_bound hbig).trans hns_cert.1.2.1
    · have hform := root_mult_form (rp.odd_of_ne_two (by omega)) hsupp hsq13 hsq127 hsq1303
      rw [if_neg hn13, if_pos hd127, one_mul] at hform
      set m := 127 * (if 1303 ∣ r + 1 then 1303 else 1)
      have hm_mem : m ∈ ([127, 127 * 1303] : List ℕ) := by dsimp [m]; split_ifs <;> simp
      have hm1 : 1 ≤ m := by dsimp [m]; split_ifs <;> omega
      exact hns_cert.2.2.1 m hm_mem r (mem_nsCells hm1 (by omega) hform) rel
  have hb1303 : ∀ r ∈ L, ¬ 13 ∣ r + 1 → ¬ 127 ∣ r + 1 → 1303 ∣ r + 1 → weight r ≤ u1303A := by
    intro r hr hn13 hn127 hd1303
    obtain ⟨rp, _, rel, hsupp, hsq13, hsq127, hsq1303⟩ := hL_props r hr
    by_cases hbig : 800000 < r
    · exact (big_step_bound hbig).trans hns_cert.1.2.2.1
    · have hform := root_mult_form (rp.odd_of_ne_two (by omega)) hsupp hsq13 hsq127 hsq1303
      simp only [hn13, hn127, hd1303, ↓reduceIte, one_mul] at hform
      exact (hns_cert.2.2.2 r (mem_nsCells (by omega) (by omega) hform) rel).1
  let S1 := L_ns.filter (fun r => 13 ∣ r + 1)
  let R1 := L_ns.filter (fun r => ¬ 13 ∣ r + 1)
  let S2 := R1.filter (fun r => 127 ∣ r + 1)
  let S3 := R1.filter (fun r => ¬ 127 ∣ r + 1)
  have hp1 : (∏ r ∈ L_ns, weight r) = (∏ r ∈ S1, weight r) * (∏ r ∈ R1, weight r) := by
    rw [Finset.prod_filter_mul_prod_filter_not]
  have hp2 : (∏ r ∈ R1, weight r) = (∏ r ∈ S2, weight r) * (∏ r ∈ S3, weight r) := by
    rw [Finset.prod_filter_mul_prod_filter_not]
  have hS1_le : ∏ r ∈ S1, weight r ≤ u13A := by
    by_cases hne : S1.Nonempty
    · obtain ⟨r, hr⟩ := hne
      have hsing : S1 = {r} := by
        ext s; simp only [Finset.mem_singleton]
        refine ⟨fun hs_m => ?_, fun eq => eq ▸ hr⟩
        exact u13 s (hLP (Finset.mem_filter.mp (Finset.mem_filter.mp hs_m).1).1)
          r (hLP (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1)
          (Finset.mem_filter.mp hs_m).2 (Finset.mem_filter.mp hr).2
      rw [hsing, Finset.prod_singleton]
      exact hb13 r (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1 (Finset.mem_filter.mp hr).2
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty]
      exact one_le_base.trans hns_cert.1.1
  have hS2_le : ∏ r ∈ S2, weight r ≤ u127A := by
    by_cases hne : S2.Nonempty
    · obtain ⟨r, hr⟩ := hne
      have hsing : S2 = {r} := by
        ext s; simp only [Finset.mem_singleton]
        refine ⟨fun hs_m => ?_, fun eq => eq ▸ hr⟩
        exact u127 s (hLP (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hs_m).1).1).1)
          r (hLP (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1)
          (Finset.mem_filter.mp hs_m).2 (Finset.mem_filter.mp hr).2
      rw [hsing, Finset.prod_singleton]
      have hrR1 := (Finset.mem_filter.mp hr).1
      exact hb127 r (Finset.mem_filter.mp (Finset.mem_filter.mp hrR1).1).1
        (Finset.mem_filter.mp hrR1).2 (Finset.mem_filter.mp hr).2
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty]
      exact one_le_base.trans hns_cert.1.2.1
  have hS3_le : ∏ r ∈ S3, weight r ≤ u1303A := by
    have hS3_1303 : ∀ s ∈ S3, 1303 ∣ s + 1 := by
      intro s hs_m
      have hsR1 := (Finset.mem_filter.mp hs_m).1
      rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hsR1).1).2 with h | h | h
      · exact ((Finset.mem_filter.mp hsR1).2 h).elim
      · exact ((Finset.mem_filter.mp hs_m).2 h).elim
      · exact h
    by_cases hne : S3.Nonempty
    · obtain ⟨r, hr⟩ := hne
      have hsing : S3 = {r} := by
        ext s; simp only [Finset.mem_singleton]
        refine ⟨fun hs_m => ?_, fun eq => eq ▸ hr⟩
        exact u1303 s (hLP (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hs_m).1).1).1)
          r (hLP (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1)
          (hS3_1303 s hs_m) (hS3_1303 r hr)
      rw [hsing, Finset.prod_singleton]
      have hrR1 := (Finset.mem_filter.mp hr).1
      exact hb1303 r (Finset.mem_filter.mp (Finset.mem_filter.mp hrR1).1).1
        (Finset.mem_filter.mp hrR1).2 (Finset.mem_filter.mp hr).2 (hS3_1303 r hr)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty]
      exact one_le_base.trans hns_cert.1.2.2.1
  have hns_tot : ∏ r ∈ L_ns, weight r ≤ u13A * u127A * u1303A := by
    rw [hp1, hp2, mul_assoc]
    refine mul_le_mul hS1_le (mul_le_mul hS2_le hS3_le ?_ (by unfold u127A; positivity)) ?_
      (by unfold u13A; positivity)
    · exact Finset.prod_nonneg fun r hr => zero_le_one.trans
        (w_ge_1 (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1)
    · exact mul_nonneg
        (Finset.prod_nonneg fun r hr => zero_le_one.trans
          (w_ge_1 (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1))
        (Finset.prod_nonneg fun r hr => zero_le_one.trans
          (w_ge_1 (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1))
  have hL_tot : ∏ r ∈ L, weight r ≤
      ((∏ v ∈ smCells, smCap false v) / (1 - smDelta smCells)) * (u13A * u127A * u1303A) := by
    rw [hL_part]
    exact mul_le_mul hsm hns_tot
      (Finset.prod_nonneg fun r hr => zero_le_one.trans (w_ge_1 (Finset.mem_filter.mp hr).1))
      (div_nonneg (Finset.prod_nonneg fun v _ => by simp only [smCap]; split <;> positivity)
        (by linarith [hcA.1]))
  have hlt2 : leadQ * ∏ r ∈ L, weight r < 2 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hL_tot hlead_nonneg)
    have hrew : leadQ * (((∏ v ∈ smCells, smCap false v) / (1 - smDelta smCells)) *
        (u13A * u127A * u1303A)) =
        (leadQ * (∏ v ∈ smCells, smCap false v) * (u13A * u127A * u1303A)) /
          (1 - smDelta smCells) := by ring
    rw [hrew]
    exact (div_lt_iff₀ (by linarith [hcA.1])).mpr hcA.2
  linarith

private lemma nat_ne_of_beq {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b :=
  fun e => by rw [e, Nat.beq_refl] at h; exact Bool.noConfusion h

private theorem ne41_2 : (41 : ℕ) ≠ 2 := nat_ne_of_beq rfl
private theorem nmem41 {p : ℕ} (h : Nat.beq p 41 = false) : ¬ p ∈ ({41} : Finset ℕ) := by
  rw [Finset.mem_singleton]
  exact nat_ne_of_beq h

set_option maxHeartbeats 800000 in
theorem main_proof :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro n hn hs ha hm he h13 h127 h163 h1303 _
  by_contra hgoal
  have h1663 : ¬ 1663 ∣ n := fun h => hgoal (Or.inl h)
  have h2131 : ¬ 2131 ∣ n := fun h => hgoal (Or.inr (Or.inl h))
  have h33 : ¬ 3301 ∣ n ∨ ¬ 3361 ∣ n := by
    by_cases h : 3301 ∣ n
    · exact Or.inr (fun h' => hgoal (Or.inr (Or.inr ⟨h, h'⟩)))
    · exact Or.inl h
  have nz : n ≠ 0 := hn.2.ne'
  obtain ⟨h41n, hsimp⟩ := simple_of_unique_repeated nz hs
  obtain ⟨hP, E⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨pr41, h41n, nz⟩) ne41_2 hsimp
  rw [Nat.factorization_def n Nat.prime_two] at E
  have five_dvd : 5 ∣ 2 ^ padicValNat 2 n + 1 := five_dvd_two_pow_add_one ha
  have he2 : 2 ≤ n.factorization 41 :=
    (pr41.pow_dvd_iff_le_factorization nz).mp ((hs 41).mpr rfl).2.2
  generalize padicValNat 2 n = a at E hm five_dvd
  generalize n.factorization 41 = e at E he he2
  have he8 : 8 ≤ e := by clear * - he2 he; omega
  have ha30 : 30 ≤ a := by clear * - hm; omega
  clear ha hm he he2 h41n hsimp hgoal
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({41} : Finset ℕ))
  have memP {p : ℕ} (hp : p.Prime) (ht : p ≠ 2) (hz : p ≠ 41) (d : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ht, Nat.mem_primeFactors.mpr ⟨hp, d, nz⟩⟩,
      by simp only [Finset.mem_singleton]; exact hz⟩
  obtain ⟨child, seed, unique, lock, _, _, _, _⟩ := facts hP
    (prime_dvd_prime_pow (e := e) pr41) E
  have m5 : 5 ∈ P := seed 5 pr5 (nat_ne_of_beq rfl) (nmem41 rfl) five_dvd
  have m3 : 3 ∈ P := child 3 pr3 (nat_ne_of_beq rfl) (nmem41 rfl) 5 m5 ⟨2, rfl⟩
  have m13 : 13 ∈ P := memP pr13 (nat_ne_of_beq rfl) (nat_ne_of_beq rfl) h13
  have m7 : 7 ∈ P := child 7 pr7 (nat_ne_of_beq rfl) (nmem41 rfl) 13 m13 ⟨2, rfl⟩
  have m127 : 127 ∈ P := memP pr127 (nat_ne_of_beq rfl) (nat_ne_of_beq rfl) h127
  have m163 : 163 ∈ P := memP pr163 (nat_ne_of_beq rfl) (nat_ne_of_beq rfl) h163
  have m1303 : 1303 ∈ P := memP pr1303 (nat_ne_of_beq rfl) (nat_ne_of_beq rfl) h1303
  let P0 : Finset ℕ := {3, 5, 7, 13, 127, 163, 1303}
  have hP0_sub : P0 ⊆ P := by
    intro q hq
    simp only [P0, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hexcl := exclude_le_1285 hP E m3 m5 m7 m13 m127 m163 m1303
  let Q := P \ P0
  have hQ_props : ∀ q ∈ Q, q.Prime ∧ 1304 ≤ q ∧ elig q = true := by
    intro q hq
    obtain ⟨hqP, hq0⟩ := Finset.mem_sdiff.mp hq
    have qp := (hP q hqP).1
    have qn : q ∣ n := (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hqP).1)).2.1
    have qgt1285 : 1285 < q := by
      by_contra hle; exact hq0 (hexcl q hqP (by clear * - hle; omega))
    have no3 : ¬ 3 ∣ q + 1 := fun hd => by
      have eq := unique 3 pr3 (nat_ne_of_beq rfl) (nmem41 rfl) q hqP 5 m5 hd ⟨2, rfl⟩
      subst eq; exact hq0 (by decide)
    have no5 : ¬ 5 ∣ q + 1 :=
      lock 5 pr5 (nat_ne_of_beq rfl) (nmem41 rfl) five_dvd q hqP
    have no7 : ¬ 7 ∣ q + 1 := fun hd => by
      have eq := unique 7 pr7 (nat_ne_of_beq rfl) (nmem41 rfl) q hqP 13 m13 hd ⟨2, rfl⟩
      subst eq; exact hq0 (by decide)
    have no163 : ¬ 163 ∣ q + 1 := fun hd => by
      have eq := unique 163 pr163 (nat_ne_of_beq rfl) (nmem41 rfl) q hqP 1303 m1303 hd ⟨8, rfl⟩
      subst eq; exact hq0 (by decide)
    have nosmall : ∀ r : ℕ, r.Prime → 11 ≤ r → r ≤ 97 → r ≠ 13 → r ≠ 41 → ¬ r ∣ q + 1 := by
      intro r hr r11 r97 r13 r41 hd
      have hrP := child r hr (by clear * - r11; omega) (by simp only [Finset.mem_singleton]; exact r41) q hqP hd
      have hr0 := hexcl r hrP (by clear * - r97; omega)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr0
      clear * - hr0 r11 r97 r13
      omega
    have hne1303 : q ≠ 1303 := fun eq => hq0 (by subst eq; decide)
    have qge1304 : 1304 ≤ q := mid_gap qp (hP q hqP).2 qgt1285 hne1303 no3 no5
      (nosmall 11 pr11 (by decide) (by decide) (nat_ne_of_beq rfl) (nat_ne_of_beq rfl))
      (nosmall 17 pr17 (by decide) (by decide) (nat_ne_of_beq rfl) (nat_ne_of_beq rfl))
    refine ⟨qp, qge1304, ?_⟩
    simp only [elig, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Nat.ble_eq]
    refine ⟨⟨⟨⟨⟨qge1304, ?_⟩, ?_⟩, ?_⟩, ?_⟩, badSucc_cases no3 no5 no7 no163 nosmall⟩
    · exact nat_beq_false_of_ne (by obtain ⟨u, hu⟩ := qp.odd_of_ne_two (hP q hqP).2; clear * - hu; omega)
    · exact nat_beq_false_of_ne (fun eq => h1663 (eq ▸ qn))
    · exact nat_beq_false_of_ne (fun eq => h2131 (eq ▸ qn))
    · intro d hd
      apply nat_beq_false_of_ne
      intro hmod
      have hd_bounds := witness_bounds d hd
      have hdvd := (Nat.dvd_prime qp).mp (Nat.dvd_of_mod_eq_zero hmod)
      clear * - hd_bounds hdvd qge1304
      omega
  let N : Finset ℕ := {41} ∪ P0
  obtain ⟨g, hg⟩ := exists_child N
  let L := Q.filter (fun r => g r ∉ Q)
  have geQ {p} (hp : p ∈ Q) (hn1 : g p ≠ 1) : g p ∈ Q := by
    obtain ⟨hgp, hg2, hgN⟩ := (hg p).2.2.1 hn1
    have h41 : g p ≠ 41 := fun eq => hgN (by rw [eq]; exact Finset.mem_union_left _ (Finset.mem_singleton_self 41))
    have hpP : g p ∈ P := child (g p) hgp hg2 (by simp only [Finset.mem_singleton]; exact h41) p (Finset.mem_sdiff.mp hp).1 (hg p).1
    exact Finset.mem_sdiff.mpr ⟨hpP, fun h0 => hgN (Finset.mem_union_right _ h0)⟩
  have pbound := path_bound g weight Q.card Q rfl
    (fun p hp => by have h := (hQ_props p hp).2.1; clear * - h; omega)
    (by
      intro p hp hgp
      have h1 := (hQ_props _ hgp).2.1
      have h2 := (hQ_props p hp).2.1
      have le := two_mul_le (hQ_props _ hgp).1 (by clear * - h1; omega)
        (hQ_props p hp).1 (by clear * - h2; omega) (hg p).1
      clear * - h1 le
      omega)
    (by
      intro p hp q hq hgQ eq
      have cprime := (hQ_props _ hgQ).1
      obtain ⟨_, h2, hN⟩ := (hg p).2.2.1 cprime.ne_one
      have h41 : ¬ g p ∈ ({41} : Finset ℕ) := fun m => hN (Finset.mem_union_left _ m)
      exact unique (g p) cprime h2 h41 p (Finset.mem_sdiff.mp hp).1 q (Finset.mem_sdiff.mp hq).1
        (hg p).1 (eq.symm ▸ (hg q).1))
    (fun p hp => (weight_bounds (hQ_props p hp).2.1).1)
    (fun p hp hgp => weight_step (hQ_props _ hgp).1 (hQ_props _ hgp).2.1
      (hQ_props p hp).1 (hQ_props p hp).2.1 (hQ_props p hp).2.2 (hg p).1)
  have hLP : L ⊆ P := fun r hr => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hr).1).1
  have hL_props : ∀ r ∈ L, r.Prime ∧ 1304 ≤ r ∧ elig r = true ∧
      (∀ d : ℕ, d.Prime → d ∣ r + 1 → d ∈ ({2, 41, 13, 127, 1303} : Finset ℕ)) ∧
      ¬ 13 ^ 2 ∣ r + 1 ∧ ¬ 127 ^ 2 ∣ r + 1 ∧ ¬ 1303 ^ 2 ∣ r + 1 := by
    intro r hr
    obtain ⟨hrQ, hnotQ⟩ := Finset.mem_filter.mp hr
    obtain ⟨rp, rb, rel⟩ := hQ_props r hrQ
    have hg1 : g r = 1 := by by_contra hne; exact hnotQ (geQ hrQ hne)
    have hrP : r ∈ P := (Finset.mem_sdiff.mp hrQ).1
    have hdvd_rhs : r + 1 ∣ 2 ^ (a + 1) * 41 ^ e * ∏ q ∈ P, q := by
      have hd1 : r + 1 ∣ ∏ q ∈ P, (q + 1) := Finset.dvd_prod_of_mem (fun q => q + 1) hrP
      exact (hd1.trans (dvd_mul_left _ _)).trans ⟨1, by rw [E, mul_one]⟩
    have hP_dvd_n : (∏ q ∈ P, q) ∣ n := by
      have hsub_pf : P ⊆ n.primeFactors :=
        (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
      exact (Finset.prod_dvd_prod_of_subset P n.primeFactors id hsub_pf).trans
        (Nat.prod_primeFactors_dvd n)
    have nosq : ∀ s : ℕ, s.Prime → s ≠ 2 → s ≠ 41 → ¬ s ^ 2 ∣ r + 1 := by
      intro s hs_pr hs2 hs41 hsq
      have hsq_rhs := hsq.trans hdvd_rhs
      have hcop2 : (s ^ 2).Coprime (2 ^ (a + 1)) :=
        ((Nat.coprime_primes hs_pr Nat.prime_two).mpr hs2).pow_left 2 |>.pow_right _
      have hcop41 : (s ^ 2).Coprime (41 ^ e) :=
        ((Nat.coprime_primes hs_pr pr41).mpr hs41).pow_left 2 |>.pow_right _
      have hsq_P : s ^ 2 ∣ ∏ q ∈ P, q :=
        hcop41.dvd_of_dvd_mul_left (hcop2.dvd_of_dvd_mul_left (by rw [mul_assoc] at hsq_rhs; exact hsq_rhs))
      exact hs41 ((hs s).mp ⟨hs_pr, hs2, hsq_P.trans hP_dvd_n⟩)
    refine ⟨rp, rb, rel, ?_,
      nosq 13 pr13 (nat_ne_of_beq rfl) (nat_ne_of_beq rfl),
      nosq 127 pr127 (nat_ne_of_beq rfl) (nat_ne_of_beq rfl),
      nosq 1303 pr1303 (nat_ne_of_beq rfl) (nat_ne_of_beq rfl)⟩
    intro d hd hdr
    by_cases hd2 : d = 2
    · subst hd2; simp only [Finset.mem_insert, true_or]
    · have hN := (hg r).2.1 hg1 d hd hd2 hdr
      simp only [elig, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at rel
      have hbad := rel.2
      have hnot_bad : ∀ b ∈ badSuccDivs, d ≠ b := by
        intro b hb hdb
        subst hdb
        have hf := Bool.eq_false_iff.mp (hbad d hb)
        rw [Nat.mod_eq_zero_of_dvd hdr] at hf
        exact hf rfl
      have hn3 := hnot_bad 3 (by decide)
      have hn5 := hnot_bad 5 (by decide)
      have hn7 := hnot_bad 7 (by decide)
      have hn163 := hnot_bad 163 (by decide)
      simp only [N, P0, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hN ⊢
      clear * - hN hn3 hn5 hn7 hn163
      omega
  have htwo := abundance_from_balance ha30 he8 hP E hP0_sub pbound
  have u13 : ∀ p ∈ P, ∀ q ∈ P, 13 ∣ p + 1 → 13 ∣ q + 1 → p = q :=
    fun p hp q hq dp dq => unique 13 pr13 (nat_ne_of_beq rfl) (nmem41 rfl) p hp q hq dp dq
  have u127 : ∀ p ∈ P, ∀ q ∈ P, 127 ∣ p + 1 → 127 ∣ q + 1 → p = q :=
    fun p hp q hq dp dq => unique 127 pr127 (nat_ne_of_beq rfl) (nmem41 rfl) p hp q hq dp dq
  have u1303 : ∀ p ∈ P, ∀ q ∈ P, 1303 ∣ p + 1 → 1303 ∣ q + 1 → p = q :=
    fun p hp q hq dp dq => unique 1303 pr1303 (nat_ne_of_beq rfl) (nmem41 rfl) p hp q hq dp dq
  by_cases h3301 : 3301 ∣ n
  · have hno3361 : ¬ 3361 ∣ n := h33.resolve_left (not_not.mpr h3301)
    exact close_case_B P L htwo hLP hL_props
      (memP pr3301 (nat_ne_of_beq rfl) (nat_ne_of_beq rfl) h3301)
      (fun r hr eq => hno3361 (eq ▸ (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp (hLP hr)).1)).2.1))
      u13 u127 u1303
  · exact close_case_A P L htwo hLP hL_props
      (fun r hr eq => h3301 (eq ▸ (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp (hLP hr)).1)).2.1))
      u13 u127 u1303

end Branch41H1

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H2_R1_H2_R1.H1 :=
  Branch41H1.main_proof
