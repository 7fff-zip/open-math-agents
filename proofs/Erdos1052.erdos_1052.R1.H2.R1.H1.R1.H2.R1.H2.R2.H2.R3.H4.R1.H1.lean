import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R3_H4_R1

/-!
Removing the five forced simple primes gives a balance equation with coefficients
512 and 725. The odd part of each successive `q + 1` consumes a sublist of the
available prime factors. A reciprocal sum bounds the least remaining prime.

The finite check uses trial divisors. Every prime passes these tests, including
a prime that is itself one of the trial divisors.
-/

private inductive Cut : List ℕ → ℕ → List ℕ → Prop
  | nil : Cut [] 1 []
  | keep {ps d rs} (p : ℕ) : Cut ps d rs → Cut (p :: ps) d (p :: rs)
  | take {ps d rs} (p : ℕ) : Cut ps d rs → Cut (p :: ps) (p * d) rs

private def parts : List ℕ → List (ℕ × List ℕ)
  | [] => [(1, [])]
  | p :: ps =>
    let xs := parts ps
    xs.map (fun x => (x.1, p :: x.2)) ++ xs.map (fun x => (p * x.1, x.2))

private def trial : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 71, 79,
   83, 101, 103, 109, 127, 131, 137, 149, 163, 173, 181, 191, 233, 263, 317,
   331, 367, 421, 467, 557, 673, 881, 967, 991, 1019, 2543, 2647]

private def closed : ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, ps, b, last =>
    let a := 5 * ps.prod
    let hi := 1 + (2 * ps.length + 4) * a / (a - b - 1)
    decide (b ≤ 2 ^ 128 ∧ b + 1 < a) &&
      (parts ps).all fun x =>
        (List.range ((hi + 1) / x.1).log2).all fun i =>
          let t := 2 ^ (i + 1)
          let q := t * x.1 - 1
          if last < q ∧ b / (a - b) < q ∧ q % 3 = 1 ∧
              q ≠ 29 ∧ q ≠ 79 ∧ q ≠ 157 ∧ q ≠ 313 ∧
              trial.all (fun p => decide (p = q ∨ ¬p ∣ q)) = true
          then closed fuel (q :: x.2) (t * b) q else true

set_option maxHeartbeats 0 in
private theorem root_closed : closed 21 [5, 29] 512 5 = true := by
  decide +kernel

private theorem Cut.mem {ps d rs} (h : Cut ps d rs) : (d, rs) ∈ parts ps := by
  induction h with
  | nil => simp [parts]
  | keep p h ih =>
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_, ih, rfl⟩)
  | take p h ih =>
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_, ih, rfl⟩)

private theorem Cut.product {ps d rs} (h : Cut ps d rs) : ps.prod = d * rs.prod := by
  induction h <;> simp_all [mul_left_comm, mul_assoc]

private theorem Cut.sub {ps d rs} (h : Cut ps d rs) : ∀ p ∈ rs, p ∈ ps := by
  induction h <;> simp_all

private theorem split_dvd (ps : List ℕ) (hp : ∀ p ∈ ps, Nat.Prime p)
    (d : ℕ) (hd : d ∣ ps.prod) : ∃ rs, Cut ps d rs := by
  induction ps generalizing d with
  | nil =>
    have : d = 1 := Nat.dvd_one.mp hd
    subst d
    exact ⟨[], .nil⟩
  | cons p ps ih =>
    have hprime := hp p (by simp)
    have hrest : ∀ r ∈ ps, Nat.Prime r := fun r hr => hp r (by simp [hr])
    change d ∣ p * ps.prod at hd
    by_cases h : p ∣ d
    · obtain ⟨k, rfl⟩ := h
      obtain ⟨rs, hc⟩ := ih hrest k ((Nat.mul_dvd_mul_iff_left hprime.pos).mp hd)
      exact ⟨rs, .take p hc⟩
    · obtain ⟨rs, hc⟩ := ih hrest d
        (((hprime.coprime_iff_not_dvd.mpr h).symm).dvd_of_dvd_mul_left hd)
      exact ⟨p :: rs, .keep p hc⟩

private def up (qs : List ℕ) := (qs.map (· + 1)).prod

private inductive Trail : List ℕ → List ℕ → Prop
  | nil (ps) : Trail ps []
  | step {ps rs qs : List ℕ} {q d : ℕ} (i : ℕ)
      (cut : Cut ps d rs) (eqn : q + 1 = 2 ^ (i + 1) * d)
      (sorted : ∀ r ∈ qs, q < r) (tail : Trail (q :: rs) qs) : Trail ps (q :: qs)

private theorem buildTrail {m : ℕ} (qs ps : List ℕ)
    (hs : qs.Pairwise (· < ·)) (hqs : ∀ q ∈ qs, Nat.Prime q ∧ q ≠ 2)
    (hp : ∀ p ∈ ps, Nat.Prime p)
    (D : up qs ∣ 2 ^ m * ps.prod * qs.prod) : Trail ps qs := by
  induction qs generalizing ps with
  | nil => exact .nil _
  | cons q qs ih =>
    obtain ⟨hlt, hs'⟩ := List.pairwise_cons.mp hs
    have hq := hqs q (by simp)
    have hr : ∀ r ∈ qs, Nat.Prime r ∧ r ≠ 2 := fun r h => hqs r (by simp [h])
    obtain ⟨k, d, ho, eqn⟩ :=
      Nat.exists_eq_pow_mul_and_not_dvd (by omega : q + 1 ≠ 0) 2 (by decide)
    have hd : 0 < d := by
      by_contra! hh
      simp [Nat.eq_zero_of_le_zero hh] at eqn
    have evenq := hq.1.eq_two_or_odd.resolve_left hq.2
    cases k with
    | zero => simp at eqn; omega
    | succ i =>
      have ht : 2 ≤ 2 ^ (i + 1) := by
        rw [pow_succ]
        have := Nat.two_pow_pos i
        omega
      have hsmall : d < q := by
        have := Nat.mul_le_mul_right d ht
        have := hq.1.two_le
        omega
      change (q + 1) * up qs ∣ 2 ^ m * ps.prod * (q * qs.prod) at D
      have dd : d ∣ 2 ^ m * ps.prod * (q * qs.prod) :=
        (show d ∣ q + 1 by rw [eqn]; exact dvd_mul_left _ _).trans
          ((dvd_mul_right _ _).trans D)
      have hc (r : ℕ) (rp : Nat.Prime r) (le : q ≤ r) : d.Coprime r :=
        (rp.coprime_iff_not_dvd.mpr (fun hh => by
          have := Nat.le_of_dvd hd hh
          omega)).symm
      have hco : d.Coprime (q * qs.prod) := Nat.coprime_mul_iff_right.mpr
        ⟨hc q hq.1 le_rfl, Nat.coprime_list_prod_right_iff.mpr
          (fun r h => hc r (hr r h).1 (hlt r h).le)⟩
      have htwo := ((Nat.prime_two.coprime_iff_not_dvd.mpr ho).symm).pow_right m
      obtain ⟨rs, cut⟩ := split_dvd ps hp d
        (htwo.dvd_of_dvd_mul_left (hco.dvd_of_dvd_mul_right dd))
      apply Trail.step i cut eqn hlt
      apply ih (q :: rs) hs' hr
        (by simpa using And.intro hq.1 (fun r h => hp r (cut.sub r h)))
      have DD : d * (2 ^ (i + 1) * up qs) ∣ d * (2 ^ m * (q * rs.prod) * qs.prod) := by
        simpa only [eqn, cut.product, mul_assoc, mul_left_comm, mul_comm] using D
      exact (dvd_mul_left _ _).trans ((Nat.mul_dvd_mul_iff_left hd).mp DD)

private def cost (q : ℕ) : ℚ := 1 / max 1 ((q : ℚ) - 1)

private def weight (s p : ℕ) : ℚ := min (2 / ((s : ℚ) - 1)) (cost p)

private def total (f : ℕ → ℚ) (xs : List ℕ) := (xs.map f).sum

private theorem total_nonneg {f : ℕ → ℚ} (hf : ∀ p, 0 ≤ f p) (xs : List ℕ) :
    0 ≤ total f xs := by
  induction xs with
  | nil => simp [total]
  | cons p ps ih => exact add_nonneg (hf p) ih

private theorem cut_cost {ps d rs} (h : Cut ps d rs) {f : ℕ → ℚ}
    (hf : ∀ p, 0 ≤ f p) :
    total f rs ≤ total f ps ∧
    (1 < d → ∃ p ≤ d, f p + total f rs ≤ total f ps) := by
  induction h with
  | nil => exact ⟨le_rfl, by omega⟩
  | keep p h ih =>
    change f p + _ ≤ f p + _ ∧ _
    refine ⟨add_le_add_right ih.1 _, fun hd => ?_⟩
    obtain ⟨r, hr, hw⟩ := ih.2 hd
    exact ⟨r, hr, by
      simpa [total, add_left_comm, add_assoc, add_comm] using add_le_add_right hw (f p)⟩
  | @take ps d rs p h ih =>
    change total f rs ≤ f p + total f ps ∧ _
    refine ⟨by linarith [hf p, ih.1], fun hd => ⟨p, ?_, add_le_add_right ih.1 _⟩⟩
    have hd' : d ≠ 0 := by rintro rfl; simp at hd
    exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hd')

private theorem cost_eq {q : ℕ} (h : 2 ≤ q) : cost q = 1 / ((q : ℚ) - 1) := by
  have h' : (2 : ℚ) ≤ q := by exact_mod_cast h
  simp [cost, max_eq_right (by linarith : (1 : ℚ) ≤ q - 1)]

private theorem trail_cost {ps qs} (tr : Trail ps qs) (s M : ℕ)
    (hs : 3 ≤ s) (hm : 3 ≤ M) (low : ∀ r ∈ qs, s ≤ r)
    (pureLow : ∀ r ∈ qs, ∀ j : ℕ, r + 1 = 2 ^ j → M ≤ r) :
    total cost qs ≤ total (weight s) ps + 4 / ((M : ℚ) - 1) := by
  have hs' : (3 : ℚ) ≤ s := by exact_mod_cast hs
  have wp (p : ℕ) : 0 ≤ weight s p := by
    unfold weight cost
    apply le_min
    · exact div_nonneg (by norm_num) (by linarith)
    · exact div_nonneg (by norm_num) (le_trans zero_le_one (le_max_left _ _))
  induction tr generalizing M with
  | nil =>
    have hm' : (3 : ℚ) ≤ M := by exact_mod_cast hm
    exact add_nonneg (total_nonneg wp _) (div_nonneg (by norm_num) (by linarith))
  | @step ps rs qs q d i cut eqn sorted tail ih =>
    have hsq := low q (by simp)
    have q2 : 2 ≤ q := by omega
    have hsq' : (s : ℚ) ≤ q := by exact_mod_cast hsq
    have hqpos : 0 < (q : ℚ) - 1 := by linarith
    have low' : ∀ r ∈ qs, s ≤ r := fun r h => low r (by simp [h])
    have wm : weight s q ≤ cost q := min_le_right _ _
    obtain ⟨hrem, hused⟩ := cut_cost cut wp
    change cost q + total cost qs ≤ _
    by_cases hd : d = 1
    · subst d
      rw [mul_one] at eqn
      have hMq := pureLow q (by simp) _ eqn
      have hMq' : (M : ℚ) ≤ q := by exact_mod_cast hMq
      have hm' : (3 : ℚ) ≤ M := by exact_mod_cast hm
      have next (r : ℕ) (hr : r ∈ qs) (j : ℕ) (ej : r + 1 = 2 ^ j) : 2 * q + 1 ≤ r := by
        have powlt : (2 : ℕ) ^ (i + 1) < 2 ^ j := by
          have := sorted r hr
          omega
        have hij := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp powlt
        have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (show i + 1 + 1 ≤ j by omega)
        rw [pow_succ, ← eqn, ← ej] at hle
        omega
      have H := ih (2 * q + 1) (by omega) low' next
      change total cost qs ≤ weight s q + total (weight s) rs + _ at H
      push_cast at H
      have hbound : 4 / ((2 : ℚ) * q + 1 - 1) ≤ 2 / ((q : ℚ) - 1) := by
        rw [div_le_div_iff₀ (by linarith) hqpos]
        linarith
      have hbound' : 4 / ((q : ℚ) - 1) ≤ 4 / ((M : ℚ) - 1) := by
        rw [div_le_div_iff₀ hqpos (by linarith)]
        linarith
      rw [cost_eq q2] at wm ⊢
      simp only [div_eq_mul_inv] at *
      linarith
    · have hd0 : 0 < d := by
        by_contra! hh
        simp [Nat.eq_zero_of_le_zero hh] at eqn
      obtain ⟨p, hp, hw⟩ := hused (by omega)
      have ht := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ i + 1 by omega)
      have hpq : 2 * p ≤ q + 1 := by
        have := Nat.mul_le_mul (show 2 ≤ 2 ^ (i + 1) by simpa using ht) hp
        omega
      have hpq' : 2 * (p : ℚ) ≤ q + 1 := by exact_mod_cast hpq
      have twice : 2 / ((q : ℚ) - 1) ≤ weight s p := by
        apply le_min
        · rw [div_le_div_iff₀ hqpos (by linarith)]
          linarith
        · unfold cost
          have hpos : (0 : ℚ) < max 1 ((p : ℚ) - 1) :=
            lt_of_lt_of_le zero_lt_one (le_max_left _ _)
          rw [div_le_div_iff₀ hqpos hpos]
          rcases le_total (1 : ℚ) ((p : ℚ) - 1) with h | h
          · rw [max_eq_right h]; linarith
          · rw [max_eq_left h]; linarith
      have H := ih M hm low' (fun r h => pureLow r (by simp [h]))
      change total cost qs ≤ weight s q + total (weight s) rs + _ at H
      rw [cost_eq q2] at wm ⊢
      simp only [div_eq_mul_inv] at *
      linarith

private theorem up_pos (xs : List ℕ) : 0 < up xs := by
  induction xs with
  | nil => decide
  | cons x xs ih => exact Nat.mul_pos (by omega : 0 < x + 1) ih

private theorem prod_le_up (xs : List ℕ) : xs.prod ≤ up xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => exact Nat.mul_le_mul (Nat.le_succ _) ih

private theorem deficit (xs : List ℕ) (low : ∀ x ∈ xs, 2 ≤ x) :
    (up xs : ℚ) - xs.prod ≤ total cost xs * up xs := by
  induction xs with
  | nil => norm_num [up, total]
  | cons x xs ih =>
    have hx := low x (by simp)
    have hx' : (2 : ℚ) ≤ x := by exact_mod_cast hx
    have H := ih fun r h => low r (by simp [h])
    have V : (xs.prod : ℚ) ≤ up xs := by exact_mod_cast prod_le_up xs
    have W : 1 ≤ cost x * ((x : ℚ) + 1) := by
      rw [cost_eq hx, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      linarith
    change (↑((x + 1) * up xs) : ℚ) - ↑(x * xs.prod) ≤
      (cost x + total cost xs) * ↑((x + 1) * up xs)
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    nlinarith only [V, mul_le_mul_of_nonneg_left H (by linarith : 0 ≤ (x : ℚ) + 1),
      mul_le_mul_of_nonneg_right W (by positivity : (0 : ℚ) ≤ up xs)]

private theorem weight_bound (ps : List ℕ) (s : ℕ) :
    total (weight s) ps ≤ ps.length * (2 / ((s : ℚ) - 1)) := by
  induction ps with
  | nil => simp [total]
  | cons p ps ih =>
    change weight s p + total (weight s) ps ≤ ↑(ps.length + 1) * _
    push_cast
    linarith [show weight s p ≤ 2 / ((s : ℚ) - 1) from min_le_left _ _]

private theorem hi_bound {ps qs : List ℕ} {s M a b : ℕ}
    (tr : Trail ps qs) (hs : 3 ≤ s) (hqs : ∀ r ∈ qs, s ≤ r)
    (hM : 0 < M) (hb : b ≤ M) (ha : b + 1 < a)
    (E : (M + 1) * b * up qs = M * a * qs.prod) :
    (s - 1) * (a - b - 1) ≤ (2 * ps.length + 4) * a := by
  have H := trail_cost tr s s hs hs hqs (fun r hr _ _ => hqs r hr)
  have W := weight_bound ps s
  have hs' : (3 : ℚ) ≤ s := by exact_mod_cast hs
  have he : ((M : ℚ) + 1) * b * up qs = M * (a : ℚ) * qs.prod := by exact_mod_cast E
  have hb' : (b : ℚ) ≤ M := by exact_mod_cast hb
  have hM' : (0 : ℚ) < M := by exact_mod_cast hM
  have hu : (0 : ℚ) < up qs := by exact_mod_cast up_pos qs
  have he' : (a : ℚ) * qs.prod ≤ ((b : ℚ) + 1) * up qs := by
    apply le_of_mul_le_mul_left (a := (M : ℚ)) _ hM'
    nlinarith only [he, mul_le_mul_of_nonneg_right hb' hu.le]
  have D := deficit qs (fun r h => by have := hqs r h; omega)
  have gap : (a : ℚ) - b - 1 ≤ a * total cost qs := by
    apply le_of_mul_le_mul_right (a := (up qs : ℚ)) _ hu
    nlinarith only [he', mul_le_mul_of_nonneg_left D (by positivity : (0 : ℚ) ≤ a)]
  have bound : total cost qs ≤ (2 * (ps.length : ℚ) + 4) / ((s : ℚ) - 1) := by
    simp only [div_eq_mul_inv] at H W ⊢
    nlinarith only [H, W]
  have mult := (le_div_iff₀ (by linarith : 0 < (s : ℚ) - 1)).mp bound
  have goal : ((s : ℚ) - 1) * ((a : ℚ) - b - 1) ≤ (2 * (ps.length : ℚ) + 4) * a := by
    nlinarith only [mul_le_mul_of_nonneg_right gap (by linarith : 0 ≤ (s : ℚ) - 1),
      mul_le_mul_of_nonneg_left mult (by positivity : (0 : ℚ) ≤ a)]
  have c1 : 1 ≤ s := by omega
  have c2 : b ≤ a := by omega
  have c3 : 1 ≤ a - b := by omega
  exact_mod_cast (show (↑(s - 1) : ℚ) * ↑(a - b - 1) ≤ (2 * (ps.length : ℚ) + 4) * a by
    simpa only [Nat.cast_sub c1, Nat.cast_sub c2, Nat.cast_sub c3, Nat.cast_one] using goal)

private theorem balance_lt {M a b : ℕ} {xs : List ℕ} (hb : 0 < b)
    (E : (M + 1) * b * up xs = M * a * xs.prod) : b < a := by
  by_contra! hn
  have h := Nat.mul_le_mul (Nat.mul_le_mul_left M hn) (prod_le_up xs)
  have pos := Nat.mul_pos hb (up_pos xs)
  nlinarith only [E, h, pos]

private def Good (q : ℕ) : Prop :=
  q % 3 = 1 ∧ q ≠ 29 ∧ q ≠ 79 ∧ q ≠ 157 ∧ q ≠ 313 ∧ q.Prime

private theorem passes_trial {q : ℕ} (hq : q.Prime) :
    trial.all (fun p => decide (p = q ∨ ¬p ∣ q)) = true := by
  have h : 1 ∉ trial := by decide
  apply List.all_eq_true.mpr
  intro p hp
  apply decide_eq_true
  by_cases he : p = q
  · exact Or.inl he
  · exact Or.inr fun hd => ((Nat.dvd_prime hq).mp hd).elim (fun e => h (e ▸ hp)) he

private theorem exclude (fuel : ℕ) {ps qs : List ℕ} {M b last : ℕ}
    (C : closed fuel ps b last = true) (tr : Trail ps qs)
    (hg : ∀ q ∈ qs, Good q) (hl : ∀ q ∈ qs, last < q)
    (hbase : 5 ≤ last) (hm : 2 ^ 128 ≤ M) (hb : 0 < b)
    (E : (M + 1) * b * up qs = M * (5 * ps.prod) * qs.prod) : False := by
  induction fuel generalizing ps qs b last with
  | zero => contradiction
  | succ f ih =>
    let a := 5 * ps.prod
    let hi := 1 + (2 * ps.length + 4) * a / (a - b - 1)
    rw [closed, Bool.and_eq_true] at C
    obtain ⟨hbm, ha⟩ : b ≤ 2 ^ 128 ∧ b + 1 < a := of_decide_eq_true C.1
    have hM : 0 < M := lt_of_lt_of_le (by decide) hm
    cases tr with
    | nil =>
      change (M + 1) * b * 1 = M * a * 1 at E
      have hh := Nat.mul_le_mul_left M (show b + 2 ≤ a by omega)
      nlinarith only [E, hh, hbm.trans hm, hM]
    | @step _ rs tail q d i cut eqn sorted next =>
      have hq := hl q (by simp)
      have q3 : 3 ≤ q := by omega
      have low : ∀ r ∈ q :: tail, q ≤ r := by
        simpa using fun r h => (sorted r h).le
      have bound := hi_bound (Trail.step i cut eqn sorted next) q3 low hM (hbm.trans hm) ha E
      have gap : 0 < a - b - 1 := by omega
      have qhi : q ≤ hi := by
        have := (Nat.le_div_iff_mul_le gap).mpr bound
        dsimp [hi]
        omega
      have hd : 0 < d := by
        by_contra! hh
        simp [Nat.eq_zero_of_le_zero hh] at eqn
      have idx : i ∈ List.range (((hi + 1) / d).log2) := by
        apply List.mem_range.mpr
        have hp := (Nat.le_div_iff_mul_le hd).mpr (show 2 ^ (i + 1) * d ≤ hi + 1 by omega)
        exact (Nat.le_log2 (by
          intro e
          rw [e] at hp
          have := Nat.two_pow_pos (i + 1)
          omega)).mpr hp
      change (M + 1) * b * ((q + 1) * up tail) = M * a * (q * tail.prod) at E
      have E' : (M + 1) * (b * (q + 1)) * up tail = M * (a * q) * tail.prod := by
        simpa only [mul_assoc] using E
      have lower := balance_lt (Nat.mul_pos hb (Nat.succ_pos q)) E'
      have sum : a - b + b = a := Nat.sub_add_cancel (by omega)
      have lo : b / (a - b) < q := by
        apply (Nat.div_lt_iff_lt_mul (by omega : 0 < a - b)).mpr
        nlinarith only [lower, congrArg (fun x : ℕ => x * q) sum]
      have step1 := List.all_eq_true.mp C.2 (d, rs) cut.mem
      have step2 := List.all_eq_true.mp step1 i idx
      obtain ⟨h3, h29, h79, h157, h313, prime⟩ := hg q (by simp)
      have eqsub : 2 ^ (i + 1) * d - 1 = q := by omega
      change (if last < 2 ^ (i + 1) * d - 1 ∧ _ then _ else _) = true at step2
      simp only [eqsub] at step2
      rw [if_pos ⟨hq, lo, h3, h29, h79, h157, h313, passes_trial prime⟩] at step2
      apply ih step2 next (fun r h => hg r (by simp [h])) sorted (by omega)
        (Nat.mul_pos (Nat.two_pow_pos _) hb)
      change (M + 1) * (2 ^ (i + 1) * b) * up tail = M * (5 * (q * rs.prod)) * tail.prod
      apply Nat.eq_of_mul_eq_mul_left hd
      dsimp [a] at E'
      rw [cut.product] at E'
      rw [eqn] at E'
      simpa only [mul_assoc, mul_comm, mul_left_comm] using E'

private def fixed : Finset ℕ := {3, 29, 79, 157, 313}

private theorem impossible {m : ℕ} {P : Finset ℕ}
    (hm : 128 ≤ m) (hm4 : m % 4 = 2)
    (hP : ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2) (h5 : 5 ∉ P) (hF : fixed ⊆ P)
    (owner : ∀ p ∈ P, 3 ∣ p + 1 → p = 29)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * (∏ p ∈ P, (p + 1)) =
      2 ^ (m + 1) * 5 ^ 4 * (∏ p ∈ P, p)) : False := by
  let Q := P \ fixed
  let xs := Q.sort
  have splitUp := Finset.prod_sdiff (f := fun p : ℕ => p + 1) hF
  have splitV := Finset.prod_sdiff (f := fun p : ℕ => p) hF
  have u : up xs = ∏ p ∈ Q, (p + 1) := by
    simpa only [up, xs, Finset.sort_toFinset] using
      (List.prod_toFinset (fun p : ℕ => p + 1) (Q.sort_nodup (· ≤ ·))).symm
  have v : xs.prod = ∏ p ∈ Q, p := by
    simpa [xs] using (List.prod_toFinset id (Q.sort_nodup (· ≤ ·))).symm
  rw [← splitUp, ← splitV, pow_succ 2 m] at E
  change (2 ^ m + 1) * (1 + 5 ^ 4) * ((∏ p ∈ Q, (p + 1)) * (∏ p ∈ fixed, (p + 1))) =
    2 ^ m * 2 * 5 ^ 4 * ((∏ p ∈ Q, p) * (∏ p ∈ fixed, p)) at E
  rw [← u, ← v] at E
  have fU : (∏ p ∈ fixed, (p + 1)) = 476275200 := by decide
  have fV : (∏ p ∈ fixed, p) = 337746093 := by decide
  rw [fU, fV] at E
  have bal : (2 ^ m + 1) * 512 * up xs = 2 ^ m * (5 * [5, 29].prod) * xs.prod := by
    change (2 ^ m + 1) * 512 * up xs = 2 ^ m * 725 * xs.prod
    nlinarith only [E]
  have source : 5 ∣ 2 ^ m + 1 := by
    obtain ⟨k, hk⟩ : ∃ k, m = 2 * (2 * k + 1) := ⟨m / 4, by omega⟩
    rw [hk, pow_mul]
    change 2 ^ 2 + 1 ∣ (2 ^ 2) ^ (2 * k + 1) + 1
    simpa only [one_pow] using
      (show Odd (2 * k + 1) from ⟨_, rfl⟩).nat_add_dvd_pow_add_pow (x := 2 ^ 2) (y := 1)
  obtain ⟨k, hk⟩ := source
  have D : up xs ∣ 2 ^ m * [5, 29].prod * xs.prod := by
    refine ⟨k * 512, ?_⟩
    rw [hk] at bal
    nlinarith only [bal]
  have mem {p : ℕ} (hp : p ∈ xs) : p ∈ P ∧ p ∉ fixed :=
    Finset.mem_sdiff.mp (show p ∈ Q by simpa only [xs, Finset.mem_sort] using hp)
  have primes (p : ℕ) (hp : p ∈ xs) := hP p (mem hp).1
  have excluded (p : ℕ) (hp : p ∈ xs) :
      p ≠ 3 ∧ p ≠ 29 ∧ p ≠ 79 ∧ p ≠ 157 ∧ p ≠ 313 := by
    simpa only [fixed, Finset.mem_insert, Finset.mem_singleton, not_or] using (mem hp).2
  have good (p : ℕ) (hp : p ∈ xs) : Good p := by
    obtain ⟨hn3, h29, h79, h157, h313⟩ := excluded p hp
    have prime := (primes p hp).1
    refine ⟨?_, h29, h79, h157, h313, prime⟩
    have h1 : ¬3 ∣ p := fun hd =>
      ((Nat.dvd_prime prime).mp hd).elim (by decide) (Ne.symm hn3)
    have h2 : ¬3 ∣ p + 1 := fun hd => h29 (owner p (mem hp).1 hd)
    omega
  have low (p : ℕ) (hp : p ∈ xs) : 5 < p := by
    have pp := primes p hp
    have pn := (excluded p hp).1
    have pf : p ≠ 5 := fun e => h5 (e ▸ (mem hp).1)
    have p4 : p ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ pp.1)
    have := pp.1.two_le
    omega
  exact exclude 21 root_closed
    (buildTrail xs [5, 29] Q.sortedLT_sort.pairwise primes
      (by
        simpa only [List.mem_cons, List.mem_nil_iff, or_false] using
          (show ∀ p : ℕ, p = 5 ∨ p = 29 → p.Prime by rintro p (rfl | rfl) <;> decide))
      D)
    good low (by decide) (Nat.pow_le_pow_right (by decide) hm) (by decide) bal

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK54)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R3_H4_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n h single he a hm hm4 _ _ _ h29 _ h3 h79 h157 h313
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ))
  obtain ⟨hP, h5, E⟩ := setup h single
  rw [he] at E
  have mem (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩,
       by simpa using hp5⟩
  have w29 := mem 29 (by norm_num) (by decide) (by decide) h29
  have sub : fixed ⊆ P := by
    simp only [fixed, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨mem 3 (by norm_num) (by decide) (by decide) h3, w29,
      mem 79 (by norm_num) (by decide) (by decide) h79,
      mem 157 (by norm_num) (by decide) (by decide) h157,
      mem 313 (by norm_num) (by decide) (by decide) h313⟩
  obtain ⟨_, _, unique, _⟩ := facts hP hK54 E
  exact (impossible hm hm4 hP h5 sub (fun p hp hd =>
    unique 3 (by decide) (by decide) (by decide) p hp 29 w29 hd (by decide)) E).elim
