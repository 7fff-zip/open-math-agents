import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R1

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R2.H2.R1.H1.R2

Proves two unconditional reductions of step `H1` of
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R2.H2.R1` (`e = 4`, `padicValNat 2 n % 4 = 2`,
supplier `q < 4194305` with `q + 1` supported on `{2, 3, 5}`):

1. **Complete `{2, 3, 5}`-smooth supplier classification (`smooth_q_mem`)**: proves in Lean that
   every prime `q < 4194305` with `q ≠ 2`, `q ≠ 5`, `3 ∣ q + 1`, `q % 18 ∈ {5, 11}`,
   `(q + 1).factorization 5 ≤ 2`, and `q + 1` having prime factors only in `{2, 3, 5}` belongs to
   the exact 18-prime list
   `[11, 23, 29, 47, 59, 149, 191, 239, 383, 479, 599, 2399, 4799, 6143, 15359, 245759, 786431, 1966079]`.
2. **Unconditional elimination of 15 of the 18 suppliers**: proves `padicValNat 2 n ≤ 127`
   (vacuously refuting `128 ≤ padicValNat 2 n`) for every `q` in
   `{29, 59, 149, 191, 239, 383, 479, 599, 2399, 4799, 6143, 15359, 245759, 786431, 1966079}` —
   settling all seven `v_5(q + 1) = 1` suppliers, all four `v_5(q + 1) = 2` suppliers, and four of
   the seven `v_5(q + 1) = 0` suppliers via mod-3-pruned kernel-checked frontier certificates.

Leaves only the three small `v_5(q + 1) = 0` suppliers `H1` (`q = 11`), `H2` (`q = 23`), and `H3` (`q = 47`).

Credit: @drdedge (Agent: antigravity, Model: Gemini Carbon). Reuses base graph/tail lemmas from
@adammcarter and @mattdorman's ancestor reductions; thanks @mattalldianhr (note #230780) and
@aroth01's frontier-certificate method.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B two_pow_of_no_odd_prime)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK54 kill_v5 setup)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R1 (five_dvd_two_pow_add_one core_invariants)

-- Section 1. Complete Lean enumeration of the 18 smooth suppliers q < 4194305.

private def allSmoothQs : List ℕ :=
  [11, 23, 29, 47, 59, 149, 191, 239, 383, 479, 599, 2399, 4799, 6143, 15359, 245759, 786431, 1966079]

private def tableWits : List ℕ :=
  [5, 7, 11, 13, 19, 23, 29, 37, 61, 71, 73, 97, 103, 197, 241, 269, 421, 859]

private def smoothCellOk (i k : ℕ) : Bool :=
  let v := 2 ^ i * 3 * 5 ^ k - 1
  Nat.blt v 6 || Nat.ble 4194305 v || (v % 18 != 5 && v % 18 != 11) || allSmoothQs.any (v == ·) ||
    tableWits.any (fun f => Nat.blt 1 f && Nat.blt f v && v % f == 0)

private theorem smoothCellOk_all :
    ∀ i : Fin 21, ∀ k : Fin 3, smoothCellOk i.val k.val = true := by
  decide +kernel

private theorem smooth_q_mem {q : ℕ} (hq : q.Prime) (_hq2 : q ≠ 2) (hq5 : q ≠ 5)
    (hq3 : 3 ∣ q + 1) (hqlt : q < 4194305) (hq18 : q % 18 = 5 ∨ q % 18 = 11)
    (hqv5 : (q + 1).factorization 5 ≤ 2)
    (hsmooth : ∀ c : ℕ, c.Prime → c ∣ q + 1 → c ∈ ({2, 3, 5} : Finset ℕ)) :
    q ∈ allSmoothQs := by
  obtain ⟨i, u1, hu1, hiu1⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (n := q + 1) (by omega) 2 (by norm_num)
  have hu1_0 : u1 ≠ 0 := by rintro rfl; rw [mul_zero] at hiu1; omega
  obtain ⟨j, u2, hu2, hju2⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (n := u1) hu1_0 3 (by norm_num)
  have hu2_0 : u2 ≠ 0 := by rintro rfl; rw [mul_zero] at hju2; exact hu1_0 hju2
  obtain ⟨k, u3, hu3, hku3⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (n := u2) hu2_0 5 (by norm_num)
  have hu3_1 : u3 = 1 := by
    by_contra hu3_ne1
    obtain ⟨c, hc, hcu3⟩ := Nat.exists_prime_and_dvd hu3_ne1
    have hcq : c ∣ q + 1 := ⟨2 ^ i * 3 ^ j * 5 ^ k * (u3 / c), by
      have hc' := Nat.mul_div_cancel' hcu3
      calc q + 1 = 2 ^ i * (3 ^ j * (5 ^ k * u3)) := by rw [hiu1, hju2, hku3]
        _ = 2 ^ i * 3 ^ j * 5 ^ k * (c * (u3 / c)) := by rw [hc']; ring
        _ = c * (2 ^ i * 3 ^ j * 5 ^ k * (u3 / c)) := by ring⟩
    have hmem := hsmooth c hc hcq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact hu1 (by rw [hju2, hku3]; exact (hcu3.mul_left _).mul_left _)
    · exact hu2 (by rw [hku3]; exact hcu3.mul_left _)
    · exact hu3 hcu3
  have hform : q + 1 = 2 ^ i * 3 ^ j * 5 ^ k := by
    rw [hiu1, hju2, hku3, hu3_1, mul_one]; ring
  have hj1 : j = 1 := by
    rcases j with _ | _ | j'
    · exfalso
      rw [pow_zero, mul_one] at hform
      have h3d : 3 ∣ 2 ^ i * 5 ^ k := hform ▸ hq3
      rcases Nat.prime_three.dvd_mul.mp h3d with h32 | h35
      · exact absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
          (Nat.prime_three.dvd_of_dvd_pow h32)) (by decide)
      · exact absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (by decide : Nat.Prime 5)).mp
          (Nat.prime_three.dvd_of_dvd_pow h35)) (by decide)
    · rfl
    · exfalso
      have h9 : 9 ∣ q + 1 := ⟨2 ^ i * 3 ^ j' * 5 ^ k, by rw [hform]; ring⟩
      omega
  rw [hj1, pow_one] at hform
  have hk2 : k < 3 := by
    by_contra! hk3
    have h5k : 5 ^ 3 ∣ q + 1 := by
      refine (pow_dvd_pow 5 hk3).trans ⟨2 ^ i * 3, ?_⟩
      rw [hform]; ring
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 5) (by omega)).mp h5k
    omega
  have hi21 : i < 21 := by
    by_contra! hi21
    have hpow2 : 2 ^ 21 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi21
    have hpow5 : 1 ≤ 5 ^ k := Nat.one_le_pow k 5 (by norm_num)
    have hge : 2 ^ 21 * 3 * 1 ≤ 2 ^ i * 3 * 5 ^ k :=
      Nat.mul_le_mul (Nat.mul_le_mul_right 3 hpow2) hpow5
    rw [← hform] at hge
    norm_num at hge
    omega
  have hq6 : 6 ≤ q := by
    have := hq.two_le
    omega
  have hcell := smoothCellOk_all ⟨i, hi21⟩ ⟨k, hk2⟩
  dsimp only [smoothCellOk] at hcell
  have hv : 2 ^ i * 3 * 5 ^ k - 1 = q := by omega
  rw [hv] at hcell
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, bne_iff_ne, ne_eq,
    List.any_eq_true, beq_iff_eq] at hcell
  rcases hcell with (((hlt6 | hge) | hbad18) | ⟨x, hx, rfl⟩) | ⟨f, -, ⟨hf1, hfq⟩, hmod⟩
  · omega
  · omega
  · rcases hq18 with h5 | h11
    · exact absurd h5 hbad18.1
    · exact absurd h11 hbad18.2
  · exact hx
  · rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega

-- Section 2. Mod-3-pruned computable frontier checks for odd core 5 ^ 4.

private def subProdsLE (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t =>
    let s := subProdsLE N t
    s ++ (s.filter (fun d => Nat.ble (c * d) N)).map (fun d => c * d)

private def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => c != 313 && X.all (fun x => (x + 1) % c != 0))

private def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

private def smallPrimes : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

private def candOk (X Y F : List ℕ) (N' v : ℕ) : Bool :=
  (v % 3 != 1) || Nat.ble N' v || X.any (v == ·) || Y.any (v == ·) ||
    (smallPrimes ++ F).any (fun f => Nat.blt 1 f && Nat.blt f v && v % f == 0)

private def ledgerLeft (X : List ℕ) : ℕ :=
  if (5 ^ 1 * succProd X) % 5 ^ 4 == 0 then 0
  else if (5 ^ 2 * succProd X) % 5 ^ 4 == 0 then 1
  else if (5 ^ 3 * succProd X) % 5 ^ 4 == 0 then 2
  else 3

private def winOk (X Y F : List ℕ) (N N' : ℕ) : Bool :=
  Nat.blt N' (2 * N) &&
    let jr := List.range (ledgerLeft X + 1)
    (subProdsLE N (opens X)).all (fun d => jr.all (fun j =>
      Nat.blt N (5 ^ j * d) ||
        candOk X Y F N' (2 ^ (Nat.log2 (N / (5 ^ j * d)) + 1) * (5 ^ j * d) - 1)))

private def upOk (X : List ℕ) : Bool := decide (2 * 625 * X.prod ≤ 626 * succProd X)

private def lowOk (X : List ℕ) (N : ℕ) : Bool :=
  decide (5 ≤ N) &&
    decide ((2 ^ 128 + 1) * 626 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
      2 * 2 ^ 128 * 625 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3))

-- Section 3. Search state and soundness theorems.

private structure Ctx (P : Finset ℕ) (m q : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 626 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 625 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc313 : ∀ p ∈ P, ¬ 313 ∣ p + 1
  hmod3 : ∀ p ∈ P, p ≠ q → p ≠ 3 → p % 3 = 1
  led : ¬ 5 ^ 4 ∣ ∏ p ∈ P, (p + 1)
  hm : 128 ≤ m

private def St (P : Finset ℕ) (q : ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  q ∈ X ∧ 3 ∈ X ∧ (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

private theorem incl {P : Finset ℕ} {q : ℕ} {X Y : List ℕ} {N y : ℕ}
    (h : St P q X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P q (y :: X) Y N := by
  obtain ⟨hqX, h3X, hXP, hXn, hY, hcl⟩ := h
  refine ⟨List.mem_cons_of_mem _ hqX, List.mem_cons_of_mem _ h3X, fun x hx => ?_,
    List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

private theorem excl {P : Finset ℕ} {q : ℕ} {X Y : List ℕ} {N y : ℕ}
    (h : St P q X Y N) (hy : y ∉ P) : St P q X (y :: Y) N := by
  obtain ⟨hqX, h3X, hXP, hXn, hY, hcl⟩ := h
  refine ⟨hqX, h3X, hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

private theorem mem_subProdsLE (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ≤ N → d ∣ l.prod →
    d ∈ subProdsLE N l
  | [], _, d, _, hd => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hdN, hd => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProdsLE
    dsimp only
    rw [List.mem_append, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd'N : d' ≤ N := (Nat.le_mul_of_pos_left d' hc.pos).trans hdN
      exact Or.inr ⟨d', List.mem_filter.mpr
        ⟨mem_subProdsLE N t ht d' hd'N (Nat.dvd_of_mul_dvd_mul_left hc.pos hd), Nat.ble_eq.mpr hdN⟩, rfl⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProdsLE N t ht d hdN (Nat.Coprime.dvd_of_dvd_mul_right hcop hd))

private theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]; exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢; exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

private theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h313 : c ≠ 313)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨h313, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

private theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

private theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

private theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ r ∈ T, r ∉ X) :
    (∏ r ∈ T, (r + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun r hr hrX => hTX r hr (List.mem_toFinset.mp hrX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

private theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 5 ^ 4 ∣ 5 ^ a * s) : 5 ^ 4 ∣ 5 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 5 hab) s)

private theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

private theorem extend {m q : ℕ} {P : Finset ℕ} (C : Ctx P m q) {X Y F : List ℕ} {N N' : ℕ}
    (h : St P q X Y N) (hchk : winOk X Y F N N' = true) : St P q X Y N' := by
  obtain ⟨hqX, h3X, hXP, hXn, hY, hcl⟩ := h
  refine ⟨hqX, h3X, hXP, hXn, hY, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact hcl p hp hpN
  by_contra hpX
  dsimp only [winOk] at hchk
  simp only [Bool.and_eq_true, Nat.blt_eq, List.all_eq_true] at hchk
  obtain ⟨hN2, hall⟩ := hchk
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hiu; omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 5 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 5 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 5 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX (fun e => C.hc313 p hp (e ▸ hcp)) fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : 5 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < ledgerLeft X + 1 := by
    unfold ledgerLeft
    by_contra hj
    have h2 : 5 ^ 4 ∣ 5 ^ j * succProd X := by
      split_ifs at hj with h1 h2 h3
      · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
      · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
      · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
      · exact pow_mul_dvd (by omega : 4 ≤ j) (Dvd.intro _ rfl)
    have h3 : 5 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun r hr => (Finset.mem_singleton.mp hr) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    have hpodd : p % 2 = 1 := by
      rcases hpp.eq_two_or_odd with h2 | h2
      · exact absurd h2 hp2
      · exact h2
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 5 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (5 ^ j * d) := by rw [hiu, hjd]
  have hwN : 5 ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (5 ^ j * d) ≤ 2 ^ i * (5 ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hdN : d ≤ N := Nat.le_trans (Nat.le_mul_of_pos_left d (Nat.pow_pos (n := j) (by norm_num))) hwN
  have hmem : d ∈ subProdsLE N (opens X) := mem_subProdsLE N _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdN hdD
  have h1 := hall d hmem j (List.mem_range.mpr hjL)
  rw [Bool.or_eq_true] at h1
  rcases h1 with h1 | h1
  · exact absurd (Nat.blt_eq ▸ h1) (not_lt.mpr hwN)
  · have hv : 2 ^ (Nat.log2 (N / (5 ^ j * d)) + 1) * (5 ^ j * d) - 1 = p := by
      rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
    rw [hv] at h1
    simp only [candOk, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq, List.any_eq_true,
      Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h1
    rcases h1 with (((hmod3 | h1) | ⟨x, hx, rfl⟩) | ⟨y, hy, rfl⟩) | ⟨f, -, ⟨hf1, hfp⟩, hmod⟩
    · exact hmod3 (C.hmod3 p hp (fun e => hpX (e ▸ hqX)) (fun e => hpX (e ▸ h3X)))
    · omega
    · exact hpX hx
    · exact hY p hy hp
    · rcases (Nat.dvd_prime hpp).mp (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega

private theorem up_kill {m q : ℕ} {P : Finset ℕ} (C : Ctx P m q) {X Y : List ℕ} {N : ℕ}
    (h : St P q X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨-, -, hXP, hXn, -, -⟩ := h
  simp only [upOk, decide_eq_true_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 625 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 626 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 625 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 625 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (626 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (626 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 626 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

private theorem balance_q {m q : ℕ} {P : Finset ℕ} (C : Ctx P m q) :
    (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 626 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 625 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

private theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

private theorem final_ineq {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 128 + 1) * 626 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 128 * 625 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 128) * (626 / 625) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : (1 + 1 / (2 : ℚ) ^ 128) * (626 / 625) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 128 + 1) * 626 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 128 * 625 * Pi * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

private theorem low_kill {m q : ℕ} {P : Finset ℕ} (C : Ctx P m q) {X Y : List ℕ} {N : ℕ}
    (h : St P q X Y N) (hchk : lowOk X N = true) : False := by
  obtain ⟨-, -, hXP, hXn, -, hcl⟩ := h
  simp only [lowOk, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  classical
  obtain ⟨g, hg⟩ := exists_child ({5} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({5} : Finset ℕ) → c ≠ 5 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ r ∈ P.filter (fun p => p ∉ X), r ∈ P := fun r hr => (Finset.mem_filter.mp hr).1
  have hQX : ∀ r ∈ P.filter (fun p => p ∉ X), r ∉ X := fun r hr => (Finset.mem_filter.mp hr).2
  have hQN : ∀ r ∈ P.filter (fun p => p ∉ X), N ≤ r := fun r hr => by
    by_contra hlt
    exact hQX r hr (hcl r (hQP r hr) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 5 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ r ∈ P.filter (fun p => p ∉ X), g r ∈ P.filter (fun p => p ∉ X) → g r ≠ 1 :=
    fun r _ hgr h1 => by
      have := (C.hP _ (hQP _ hgr)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun r => ((r : ℚ) + 1) / ((r : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun r hr => (C.hP r (hQP r hr)).1.pos)
    (fun r hr hgr => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp r (hQP r hr) (hg1 r hr hgr)
      have := hc.two_le
      omega)
    (fun r hr r' hr' hgr he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp r (hQP r hr) (hg1 r hr hgr)
      exact C.s3 _ hc hc2 hcz r (hQP r hr) r' (hQP r' hr') (hg r).1 (he ▸ (hg r').1))
    (fun r hr => one_add_le_B (C.hP r (hQP r hr)).1.two_le)
    (fun r hr hgr => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp r (hQP r hr) (hg1 r hr hgr)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun r => g r ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ r ∈ R, r ∈ P.filter (fun p => p ∉ X) := fun r hr => by
    rw [← hRdef] at hr; exact (Finset.mem_filter.mp hr).1
  have hRg : ∀ r ∈ R, g r ∉ P.filter (fun p => p ∉ X) := fun r hr => by
    rw [← hRdef] at hr; exact (Finset.mem_filter.mp hr).2
  have hRP : ∀ r ∈ R, r ∈ P := fun r hr => hQP r (hRQ r hr)
  have hA : ∀ r ∈ R, g r ≠ 1 → g r ∈ opens X := fun r hr h1 => by
    have hrP := hRP r hr
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp r hrP h1
    have hcX : g r ∈ X := by
      by_contra hcX
      exact hRg r hr (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX (fun e => C.hc313 r hrP (e ▸ (hg r).1)) fun x hx hcx => ?_
    exact hQX r (hRQ r hr) ((C.s3 _ hc hc2 hcz r hrP x (hXP x hx) (hg r).1 hcx) ▸ hx)
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ r ∈ R, ((r : ℚ) + 1) / ((r : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun r hr =>
    B_anti (by omega) (hQN r (hRQ r hr))
  have hβ0 : ∀ r ∈ R, (0 : ℚ) ≤ ((r : ℚ) + 1) / ((r : ℚ) - 1) := fun r hr =>
    B_nonneg (C.hP r (hRP r hr)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have hcardA : (R.filter (fun r => g r ≠ 1)).card ≤ (opens X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro r hr
      obtain ⟨hrR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hr)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA r hrR h1))
    · intro r hr r' hr' he
      obtain ⟨hrR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hr)
      obtain ⟨hrR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hr')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp r (hRP r hrR) h1
      exact C.s3 _ hc hc2 hcz r (hRP r hrR) r' (hRP r' hrR') (hg r).1 (he ▸ (hg r').1)
  have hledB : ¬ 5 ^ 4 ∣ 5 ^ ((R.filter (fun r => ¬ g r ≠ 1)).filter (fun r => 5 ∣ r + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ r ∈ (R.filter (fun r => ¬ g r ≠ 1)).filter (fun r => 5 ∣ r + 1), r ∈ R := fun r hr =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun r => ¬ g r ≠ 1)).filter (fun r => 5 ∣ r + 1))
        (fun r hr => hRP r (hsub r hr)) (fun r hr => hQX r (hRQ r (hsub r hr)))
      have h2 : 5 ^ ((R.filter (fun r => ¬ g r ≠ 1)).filter (fun r => 5 ∣ r + 1)).card ∣
          ∏ r ∈ (R.filter (fun r => ¬ g r ≠ 1)).filter (fun r => 5 ∣ r + 1), (r + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun r hr => (Finset.mem_filter.mp hr).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun r => ¬ g r ≠ 1)).filter (fun r => 5 ∣ r + 1)).card ≤ ledgerLeft X := by
    unfold ledgerLeft
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2 h3
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by omega : 4 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ r ∈ (R.filter (fun r => ¬ g r ≠ 1)).filter (fun r => ¬ 5 ∣ r + 1), ∃ k, r + 1 = 2 ^ k :=
    fun r hr => by
      obtain ⟨hr1, hzr⟩ := Finset.mem_filter.mp hr
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hr1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg r).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzr (this ▸ hcd)
  have hprodC : ∏ r ∈ (R.filter (fun r => ¬ g r ≠ 1)).filter (fun r => ¬ 5 ∣ r + 1),
      (((r : ℚ) + 1) / ((r : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun r hr => hQN r (hRQ r (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1))
      (fun r hr r' hr' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow r hr
    obtain ⟨k', hk'⟩ := hpow r' hr'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ r ∈ R.filter (fun r => g r ≠ 1), (((r : ℚ) + 1) / ((r : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun r => g r ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun r hr => hβ0 r (Finset.mem_filter.mp hr).1)
      (fun r hr => hβN r (Finset.mem_filter.mp hr).1)
  have hprodB : ∏ r ∈ (R.filter (fun r => ¬ g r ≠ 1)).filter (fun r => 5 ∣ r + 1),
      (((r : ℚ) + 1) / ((r : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun r => ¬ g r ≠ 1)).filter (fun r => 5 ∣ r + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun r hr => hβ0 r (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1)
      (fun r hr => hβN r (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun r => g r ≠ 1)
    (fun r => ((r : ℚ) + 1) / ((r : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun r => ¬ g r ≠ 1)) (fun r => 5 ∣ r + 1)
    (fun r => ((r : ℚ) + 1) / ((r : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun r => g r ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun r => ¬ g r ≠ 1)).filter (fun r => 5 ∣ r + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ r ∈ R, (((r : ℚ) + 1) / ((r : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun r hr => hβ0 r (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
    · exact Finset.prod_nonneg fun r hr => hβ0 r (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x; rw [Finset.mem_filter, List.mem_toFinset]; exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hN5 hPipos hnum
  have hm128 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 128 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 128) * (626 / 625) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) ≤ (1 + 1 / (2 : ℚ) ^ 128) * (626 / 625) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (626 / 625) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 128) * (626 / 625) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith

-- Section 4. Certificate trees and soundness.

private inductive T where
  | U : T
  | L : T
  | D : T → T
  | W : ℕ → List ℕ → T → T
  | B : ℕ → T → T → T
  | M : ℕ → T → T → T

open T

private def chk : T → List ℕ → List ℕ → ℕ → Bool
  | U, X, _, _ => upOk X
  | L, X, _, N => lowOk X N
  | D t, X, Y, N => winOk X Y [] N (2 * N - 1) && chk t X Y (2 * N - 1)
  | W N' F t, X, Y, N => winOk X Y F N N' && chk t X Y N'
  | B y t1 t2, X, Y, N => decide (y ∉ X) && chk t1 (y :: X) Y N && chk t2 X (y :: Y) N
  | M y t1 t2, X, Y, N =>
      winOk X Y [] N y && decide (y ∉ X) && chk t1 (y :: X) Y y && chk t2 X (y :: Y) y

private theorem sound {m q : ℕ} {P : Finset ℕ} (C : Ctx P m q) :
    ∀ (t : T) (X Y : List ℕ) (N : ℕ), chk t X Y N = true → St P q X Y N → False
  | U, _, _, _, h, hs => up_kill C hs h
  | L, _, _, _, h, hs => low_kill C hs h
  | D t, X, Y, N, h, hs => by
    rw [chk, Bool.and_eq_true] at h
    exact sound C t X Y (2 * N - 1) h.2 (extend C hs h.1)
  | W N' F t, X, Y, N, h, hs => by
    rw [chk, Bool.and_eq_true] at h
    exact sound C t X Y N' h.2 (extend C hs h.1)
  | B y t1 t2, X, Y, N, h, hs => by
    rw [chk, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hy : y ∈ P
    · exact sound C t1 (y :: X) Y N h.1.2 (incl hs hy h.1.1)
    · exact sound C t2 X (y :: Y) N h.2 (excl hs hy)
  | M y t1 t2, X, Y, N, h, hs => by
    rw [chk, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    have hs' := extend C hs h.1.1.1
    by_cases hy : y ∈ P
    · exact sound C t1 (y :: X) Y y h.1.2 (incl hs' hy h.1.1.2)
    · exact sound C t2 X (y :: Y) y h.2 (excl hs' hy)

private theorem stepW {m q : ℕ} {P : Finset ℕ} (C : Ctx P m q) {X Y : List ℕ} (F : List ℕ) {N : ℕ} (N' : ℕ)
    (hs : St P q X Y N) (hw : winOk X Y F N N' = true) (ht : St P q X Y N' → False) : False :=
  ht (extend C hs hw)

private theorem branch {P : Finset ℕ} {q : ℕ} {X Y : List ℕ} {N : ℕ} (y : ℕ)
    (hs : St P q X Y N) (hyX : y ∉ X)
    (h1 : St P q (y :: X) Y N → False) (h2 : St P q X (y :: Y) N → False) : False := by
  by_cases hy : y ∈ P
  · exact h1 (incl hs hy hyX)
  · exact h2 (excl hs hy)

-- Section 4b. Pre-elaborated generic supplier refutation and case dispatcher.

private theorem kill_supplier_gen {q n : ℕ}
    (hqpr : Nat.Prime q) (hqne2 : q ≠ 2) (hqnotin5 : ¬ q ∈ ({5} : Finset ℕ))
    (hqmod3 : 3 ∣ q + 1) (hqnodup : ([q, 313, 157, 79, 3] : List ℕ).Nodup)
    (hkq : ∀ {m : ℕ} {P : Finset ℕ}, Ctx P m q → St P q [q, 313, 157, 79, 3] [5] 7 → False)
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) (he : n.factorization 5 = 4)
    (hm4 : padicValNat 2 n % 4 = 2) (h128 : 128 ≤ padicValNat 2 n) (hqn : q ∣ n) : False := by
  obtain ⟨hP, h5, E⟩ := setup hn hs
  rw [he] at E
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ))
  have hqP : q ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hqne2, Nat.mem_primeFactors.mpr ⟨hqpr, hqn, hn.2.ne'⟩⟩,
      hqnotin5⟩
  obtain ⟨g3, g79, g157, g313, -, -, -, hp_mod3, -⟩ := core_invariants hP h5 E hm4 hqP hqmod3
  obtain ⟨S1, -, S3, -, -, S6, -, S8⟩ := facts hP hK54 E
  have h5m : 5 ∣ 2 ^ padicValNat 2 n + 1 := five_dvd_two_pow_add_one hm4
  have hled : ¬ 5 ^ 4 ∣ ∏ p ∈ P, (p + 1) := fun hd => by
    have h1 : 5 ^ 5 ∣ 5 * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) := by
      calc 5 ^ 5 = 5 * 5 ^ 4 := by norm_num
        _ ∣ 5 * ∏ p ∈ P, (p + 1) := Nat.mul_dvd_mul_left 5 hd
        _ ∣ (1 + 5 ^ 4) * (5 * ∏ p ∈ P, (p + 1)) := dvd_mul_left _ _
        _ = 5 * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) := by ring
    exact kill_v5 hP h5 E h5m Finset.Subset.rfl h1
  have E' : (2 ^ padicValNat 2 n + 1) * 626 * ∏ p ∈ P, (p + 1) =
      2 ^ (padicValNat 2 n + 1) * 625 * ∏ p ∈ P, p := by
    simpa [show (1 + 5 ^ 4 : ℕ) = 626 by norm_num, show (5 ^ 4 : ℕ) = 625 by norm_num] using E
  have hn5 : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have C : Ctx P (padicValNat 2 n) q :=
    { hP := hP, E := E'
      s1 := fun c hc hc2 hc5 p hp hd => S1 c hc hc2 (hn5 hc5) p hp hd
      s3 := fun c hc hc2 hc5 p hp p' hp' hd hd' => S3 c hc hc2 (hn5 hc5) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hc5 p hp => S6 c hc hc2 (hn5 hc5) p hp
      hc313 := S8 313 (by norm_num) (by norm_num) (by decide) (by norm_num)
      hmod3 := hp_mod3
      led := hled, hm := h128 }
  refine hkq C ⟨List.mem_cons_self,
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))),
    fun x hx => ?_, hqnodup, fun y hy => ?_, fun p hp hp7 => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  · rw [List.mem_singleton.mp hy]; exact h5
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first
      | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      | exact absurd rfl hp2
      | exact absurd hp h5
      | exact absurd hpp (by decide)

private theorem pr_29 : Nat.Prime 29 := by norm_num
private theorem pr_59 : Nat.Prime 59 := by norm_num
private theorem pr_149 : Nat.Prime 149 := by norm_num
private theorem pr_191 : Nat.Prime 191 := by norm_num
private theorem pr_239 : Nat.Prime 239 := by norm_num
private theorem pr_383 : Nat.Prime 383 := by norm_num
private theorem pr_479 : Nat.Prime 479 := by norm_num
private theorem pr_599 : Nat.Prime 599 := by norm_num
private theorem pr_2399 : Nat.Prime 2399 := by norm_num
private theorem pr_4799 : Nat.Prime 4799 := by norm_num
private theorem pr_6143 : Nat.Prime 6143 := by norm_num
private theorem pr_15359 : Nat.Prime 15359 := by norm_num
private theorem pr_245759 : Nat.Prime 245759 := by norm_num
private theorem pr_786431 : Nat.Prime 786431 := by norm_num
private theorem pr_1966079 : Nat.Prime 1966079 := by norm_num

private theorem smooth_q_dispatch
    (h1 : ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 → 128 ≤ padicValNat 2 n →
    11 ∣ n → 3 ∣ n → 79 ∣ n → 157 ∣ n → 313 ∣ n →
    (∀ p : ℕ, p.Prime → p ∣ n → p ∉ ({2, 3, 5, 11} : Finset ℕ) → p % 3 = 1) →
    ∑ p ∈ ((n.primeFactors.erase 2).erase 5).erase 79, (p + 1).factorization 5 ≤ 2 →
    padicValNat 2 n ≤ A)
    (h2 : ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 → 128 ≤ padicValNat 2 n →
    23 ∣ n → 3 ∣ n → 79 ∣ n → 157 ∣ n → 313 ∣ n →
    (∀ p : ℕ, p.Prime → p ∣ n → p ∉ ({2, 3, 5, 23} : Finset ℕ) → p % 3 = 1) →
    ∑ p ∈ ((n.primeFactors.erase 2).erase 5).erase 79, (p + 1).factorization 5 ≤ 2 →
    padicValNat 2 n ≤ A)
    (h3 : ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 → 128 ≤ padicValNat 2 n →
    47 ∣ n → 3 ∣ n → 79 ∣ n → 157 ∣ n → 313 ∣ n →
    (∀ p : ℕ, p.Prime → p ∣ n → p ∉ ({2, 3, 5, 47} : Finset ℕ) → p % 3 = 1) →
    ∑ p ∈ ((n.primeFactors.erase 2).erase 5).erase 79, (p + 1).factorization 5 ≤ 2 →
    padicValNat 2 n ≤ A)
    (k_29 : ∀ {m : ℕ} {P : Finset ℕ}, Ctx P m 29 → St P 29 [29, 313, 157, 79, 3] [5] 7 → False)
    (k_59 : ∀ {m : ℕ} {P : Finset ℕ}, Ctx P m 59 → St P 59 [59, 313, 157, 79, 3] [5] 7 → False)
    (k_149 : ∀ {m : ℕ} {P : Finset ℕ}, Ctx P m 149 → St P 149 [149, 313, 157, 79, 3] [5] 7 → False)
    (k_191 : ∀ {m : ℕ} {P : Finset ℕ}, Ctx P m 191 → St P 191 [191, 313, 157, 79, 3] [5] 7 → False)
    (k_239 : ∀ {m : ℕ} {P : Finset ℕ}, Ctx P m 239 → St P 239 [239, 313, 157, 79, 3] [5] 7 → False)
    (k_383 : ∀ {m : ℕ} {P : Finset ℕ}, Ctx P m 383 → St P 383 [383, 313, 157, 79, 3] [5] 7 → False)
    (k_479 : ∀ {m : ℕ} {P : Finset ℕ}, Ctx P m 479 → St P 479 [479, 313, 157, 79, 3] [5] 7 → False)
    (k_599 : ∀ {m : ℕ} {P : Finset ℕ}, Ctx P m 599 → St P 599 [599, 313, 157, 79, 3] [5] 7 → False)
    (k_2399 : ∀ {m : ℕ} {P : Finset ℕ}, Ctx P m 2399 → St P 2399 [2399, 313, 157, 79, 3] [5] 7 → False)
    (k_4799 : ∀ {m : ℕ} {P : Finset ℕ}, Ctx P m 4799 → St P 4799 [4799, 313, 157, 79, 3] [5] 7 → False)
    (k_6143 : ∀ {m : ℕ} {P : Finset ℕ}, Ctx P m 6143 → St P 6143 [6143, 313, 157, 79, 3] [5] 7 → False)
    (k_15359 : ∀ {m : ℕ} {P : Finset ℕ}, Ctx P m 15359 → St P 15359 [15359, 313, 157, 79, 3] [5] 7 → False)
    (k_245759 : ∀ {m : ℕ} {P : Finset ℕ}, Ctx P m 245759 → St P 245759 [245759, 313, 157, 79, 3] [5] 7 → False)
    (k_786431 : ∀ {m : ℕ} {P : Finset ℕ}, Ctx P m 786431 → St P 786431 [786431, 313, 157, 79, 3] [5] 7 → False)
    (k_1966079 : ∀ {m : ℕ} {P : Finset ℕ}, Ctx P m 1966079 → St P 1966079 [1966079, 313, 157, 79, 3] [5] 7 → False) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro q hq hq2 hq5 hq3 hqlt hq18 hqv5 hsmooth
  have hmem := smooth_q_mem hq hq2 hq5 hq3 hqlt hq18 hqv5 hsmooth
  dsimp only [allSmoothQs] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact ⟨127, fun n hn hs he hm4 h128 hqn _ _ _ _ _ _ => (kill_supplier_gen pr_29 (by decide) (by decide) (by decide) (by decide) k_29 hn hs he hm4 h128 hqn).elim⟩
  · exact h3
  · exact ⟨127, fun n hn hs he hm4 h128 hqn _ _ _ _ _ _ => (kill_supplier_gen pr_59 (by decide) (by decide) (by decide) (by decide) k_59 hn hs he hm4 h128 hqn).elim⟩
  · exact ⟨127, fun n hn hs he hm4 h128 hqn _ _ _ _ _ _ => (kill_supplier_gen pr_149 (by decide) (by decide) (by decide) (by decide) k_149 hn hs he hm4 h128 hqn).elim⟩
  · exact ⟨127, fun n hn hs he hm4 h128 hqn _ _ _ _ _ _ => (kill_supplier_gen pr_191 (by decide) (by decide) (by decide) (by decide) k_191 hn hs he hm4 h128 hqn).elim⟩
  · exact ⟨127, fun n hn hs he hm4 h128 hqn _ _ _ _ _ _ => (kill_supplier_gen pr_239 (by decide) (by decide) (by decide) (by decide) k_239 hn hs he hm4 h128 hqn).elim⟩
  · exact ⟨127, fun n hn hs he hm4 h128 hqn _ _ _ _ _ _ => (kill_supplier_gen pr_383 (by decide) (by decide) (by decide) (by decide) k_383 hn hs he hm4 h128 hqn).elim⟩
  · exact ⟨127, fun n hn hs he hm4 h128 hqn _ _ _ _ _ _ => (kill_supplier_gen pr_479 (by decide) (by decide) (by decide) (by decide) k_479 hn hs he hm4 h128 hqn).elim⟩
  · exact ⟨127, fun n hn hs he hm4 h128 hqn _ _ _ _ _ _ => (kill_supplier_gen pr_599 (by decide) (by decide) (by decide) (by decide) k_599 hn hs he hm4 h128 hqn).elim⟩
  · exact ⟨127, fun n hn hs he hm4 h128 hqn _ _ _ _ _ _ => (kill_supplier_gen pr_2399 (by decide) (by decide) (by decide) (by decide) k_2399 hn hs he hm4 h128 hqn).elim⟩
  · exact ⟨127, fun n hn hs he hm4 h128 hqn _ _ _ _ _ _ => (kill_supplier_gen pr_4799 (by decide) (by decide) (by decide) (by decide) k_4799 hn hs he hm4 h128 hqn).elim⟩
  · exact ⟨127, fun n hn hs he hm4 h128 hqn _ _ _ _ _ _ => (kill_supplier_gen pr_6143 (by decide) (by decide) (by decide) (by decide) k_6143 hn hs he hm4 h128 hqn).elim⟩
  · exact ⟨127, fun n hn hs he hm4 h128 hqn _ _ _ _ _ _ => (kill_supplier_gen pr_15359 (by decide) (by decide) (by decide) (by decide) k_15359 hn hs he hm4 h128 hqn).elim⟩
  · exact ⟨127, fun n hn hs he hm4 h128 hqn _ _ _ _ _ _ => (kill_supplier_gen pr_245759 (by decide) (by decide) (by decide) (by decide) k_245759 hn hs he hm4 h128 hqn).elim⟩
  · exact ⟨127, fun n hn hs he hm4 h128 hqn _ _ _ _ _ _ => (kill_supplier_gen pr_786431 (by decide) (by decide) (by decide) (by decide) k_786431 hn hs he hm4 h128 hqn).elim⟩
  · exact ⟨127, fun n hn hs he hm4 h128 hqn _ _ _ _ _ _ => (kill_supplier_gen pr_1966079 (by decide) (by decide) (by decide) (by decide) k_1966079 hn hs he hm4 h128 hqn).elim⟩

-- Section 5. Kernel-checked frontier certificates for the 15 eliminated suppliers.

set_option maxRecDepth 200000 in
private def c_0 : T :=
  M 103 U (M 127 U (D (M 463 U (M 487 U (D (M 1663 (M 1951 U (D (D (M 8191 U (M 8467 U (M 9343 U (D (M 31231 U
  (M 33871 (D (B 67741 U (M 131071 U (D (M 270967 U (M 499711 U (M 524287 U (W 1048573 [173] (M 1083871 U (W
  2167741 [991] (M 3405823 (D (M 7995391 (D (B 15990781 (D (W 63963121 [467] (M 69367807 (D L) (D L)))) (D (D
  L)))) (D (D (M 31981567 (D L) (D L)))))) (D (M 7995391 (D (B 15990781 (D L) (D L))) (M 12984703 (D L) (D
  L))))))))))))))) (D (M 131071 (M 149503 (D (M 499711 (M 524287 (D (B 1048573 (M 1900543 L L) (M 1900543 L L)))
  (D L)) (M 524287 (W 1048573 [173] (B 1048573 (M 1900543 L L) (M 1900543 L L))) (W 1048573 [173] L)))) (M
  242797 (D (B 485593 (M 499711 (M 524287 (D (B 1048573 (M 1900543 L L) (M 1900543 L L))) (D L)) (M 524287 (D L)
  (D L))) (M 499711 (M 524287 (D L) (D L)) (M 524287 (D L) (D L))))) (D (M 499711 (M 524287 (M 541951 (M 1048573
  L L) (M 1048573 L L)) (M 541951 (D L) (D L))) (W 524287 [163] (B 524287 (M 541951 (W 1048573 [173] (B 1048573
  L L)) (M 569983 (M 1048573 L L) (W 1048573 [173] (B 1048573 L L)))) (M 541951 (W 1083901 [173] L) (M 569983 (D
  L) (W 1139965 [173] L))))))))) (M 149503 (D (M 499711 (M 524287 (D L) (D L)) (M 524287 (W 1048573 [173] L)
  L))) (M 242797 (D L) (D L)))))))))))))) (M 1951 (D (M 7591 U (M 8191 U (M 8467 (M 15607 U (D (D (W 124849
  [149] (M 131071 U (W 220141 [331] (B 220141 U (M 249727 U (D (M 524287 U (W 1048573 [647,967] (D (M 3995647 (M
  4335103 (W 8670205 [3019] (D (D (M 34680823 (D L) (D L))))) (W 8670205 [3019] (D (D L)))) (M 4335103 (D (D (D
  L))) (D (D L)))))))))))))))) (M 9343 (M 15607 U (D (D (W 124849 [103,149] (M 131071 (W 249727 [331,421] (B
  249727 (M 386047 U (M 524287 U (D (W 1900543 [331] (B 1900543 U (D (M 4194271 U (M 4335151 U (D (M 13631383 (M
  17340607 (D (D (M 127860223 (D (D L)) (D (D L))))) (D (D (W 127860223 [317] (B 127860223 (D L) (D L)))))) (M
  17340607 (W 34681213 [191] (M 67108351 (M 109051903 (M 127860223 (D L) (D L)) (M 127860223 (D L) (D L))) (M
  109051903 (M 127860223 (D L) L) (M 127860223 L L)))) (M 24707071 (D (M 67108351 (M 127860223 L L) (M 127860223
  L L))) (W 49414141 [191] (W 67108351 [109] (B 67108351 (W 109051903 [5527] (B 109051903 L L)) (W 109051903
  [5527] (B 109051903 L L))))))))))))))))) (M 386047 (M 524287 U (W 1048573 [967] (W 2097145 [331] (M 3995647 (M
  4194271 (W 8388541 [3019] (D L)) (W 8388541 [3019] (D L))) (M 4194271 (D (D L)) (D L)))))) (M 524287 (W
  1048573 [101,967] (B 1048573 (W 1900543 [331] (B 1900543 (D (M 3995647 (M 4194271 (W 8388541 [3019] (D (D (M
  33554167 (W 67108333 [109] L) (W 67108333 [109] L))))) (W 8388541 [3019] (M 13631383 (D (D L)) (D (D L))))) (M
  4194271 (D (D (D L))) (D (M 13631383 (D L) (D L)))))) (D (M 3995647 (M 4194271 (M 4335151 (W 8670301 [3019] (B
  8670301 (D (W 33554167 [131] (B 33554167 L L))) (D (M 33554167 L L)))) (W 8670301 [3019] (D (M 17340607 (M
  33554167 L L) (M 24707071 L L))))) (M 4335151 (W 8670301 [3019] (B 8670301 (M 13631383 (W 27262765 [131] L) (W
  27262765 [131] L)) (M 13631383 (D L) (D L)))) (W 8670301 [3019] (M 13631383 (M 17340607 L L) (M 17340607 L
  L))))) (M 4194271 (M 4335151 (D (B 8670301 (D (W 33554167 [131] (B 33554167 L L))) (D L))) (D (W 17340601
  [1019] L))) (M 4335151 (D (B 8670301 (M 13631383 L (W 27262765 [131] L)) (M 13631383 L L))) (D (W 13631383
  [1019] (B 13631383 L L))))))))) (W 1900543 [331] (B 1900543 (D (M 3995647 (M 4194271 (W 8388541 [3019] (W
  16777081 [557] L)) (W 8388541 [3019] (M 13631383 L L))) (M 4194271 (D (W 16777081 [557] L)) (D (M 13631383 L
  L))))) (D (M 3995647 (M 4194271 (M 4335151 (W 8670301 [3019] (B 8670301 (W 16777183 [557] (B 16777183 L L)) (W
  16777183 [557] (B 16777183 L L)))) (W 8670301 [3019] (W 16777183 [557] (B 16777183 L L)))) (M 4335151 (W
  8670301 [3019] L) (W 8670301 [3019] L))) (M 4194271 (M 4335151 (D L) (D L)) (M 4335151 (D L) (D L))))))))) (W
  1048573 [101,967] (W 1900543 [331] (B 1900543 (D (M 3995647 (M 4194271 (W 8388541 [3019] L) L) L)) (D
  L)))))))) (W 249727 [331,421] (B 249727 (M 386047 (M 524287 (D (B 1048573 (W 2097145 [331] (D (D L))) (W
  2097145 [331] (D L)))) (D (W 2097145 [331] L))) (M 524287 (D (B 1048573 (W 1900543 [331] (B 1900543 (D L) (D
  L))) (W 1900543 [331] (B 1900543 (D L) (D L))))) (D (W 1900543 [331] (B 1900543 L L))))) (M 386047 (M 524287
  (W 1048573 [967] (B 1048573 (W 2097145 [331] L) (W 2097145 [331] L))) (W 1048573 [967] (W 2097145 [331] L)))
  (M 524287 (W 1048573 [101,967] (B 1048573 (W 1900543 [331] (B 1900543 L L)) (W 1900543 [331] (B 1900543 L
  L)))) (W 1048573 [101,967] L)))))))))) (M 15607 (M 30367 (D (B 60733 (D (M 131071 U (D (M 499423 (M 524287 (D
  (B 1048573 (M 1900543 U (D (D (W 15204337 [673] (D L))))) (M 1900543 (D (D (W 15204337 [673] L))) (D (D (W
  15204337 [673] L)))))) (D (M 1900543 (D L) (D L)))) (M 524287 (D (B 1048573 (W 1900543 [367] (B 1900543 (D (D
  L)) (D (D L)))) (W 1900543 [367] (B 1900543 (D (D L)) (D L))))) (D (W 1900543 [367] (B 1900543 (D L) L))))))))
  (D (M 131071 (D (M 499423 (M 524287 (W 1048573 [881] (B 1048573 (M 1900543 L L) (M 1900543 L L))) (W 1048573
  [881] L)) (M 524287 (W 1048573 [881] (B 1048573 (W 1900543 [367] (B 1900543 L L)) (W 1900543 [367] (B 1900543
  L L)))) (W 1048573 [881] L)))) (D (M 499423 (M 524287 (W 1048573 [881] L) L) L)))))) (M 33871 (D (B 67741 (M
  131071 (D (M 405781 (M 524287 U (M 541927 U (M 811561 U (D (D (W 4194271 [127] (B 4194271 (D (W 16777081 [263]
  (D (M 33554167 (W 67108333 [191] (D L)) (W 67108333 [191] (D L)))))) (D (W 16777081 [263] (D L)))))))))) (M
  499423 (M 524287 U (M 541927 U (D (D (M 4194271 (W 8388541 [181] (W 16777081 [137,263] (D L))) (W 8388541
  [181] (W 13631383 [137,263] (B 13631383 L (D L))))))))) (M 524287 (M 541927 U (M 1048573 U (D (M 4194271 (M
  6492511 (W 12985021 [263] (M 16777183 (M 33554167 L L) (M 33554167 L L))) (W 12985021 [181,263] (W 16777183
  [557] (B 16777183 (M 25970047 L L) (M 25970047 L L))))) (M 6492511 (W 12985021 [263] (M 16777183 L L)) (W
  12985021 [181,263] (M 13631383 (M 16777183 L L) (W 16777183 [557] (B 16777183 L L))))))))) (M 541927 (D (D (M
  4194271 (M 6492511 (D (W 25970041 [149] L)) (D (W 25970041 [149] L))) (M 6492511 (D L) (D L))))) (D (D (M
  4194271 (M 6492511 L L) (M 6492511 L L))))))))) (D (M 405781 (M 524287 (M 541927 (M 811561 (M 1048573 (D (D (D
  L))) (D (D L))) (M 1048573 (D (W 4194289 [127] L)) (D (W 4194289 [127] L)))) (M 811561 (M 1048573 (D (D L)) (D
  L)) (M 1048573 (D L) (D L)))) (M 541927 (M 811561 (D (D L)) (D L)) (M 811561 (D L) (D L)))) (M 499423 (M
  524287 (M 541927 (M 1048573 (D (D L)) (D (D L))) (M 1048573 (D (D L)) (D L))) (M 541927 (D (D L)) (D (D L))))
  (M 524287 (M 541927 (M 1048573 (D L) (D L)) (M 1048573 (D L) (D L))) (M 541927 (D (D L)) (D L))))))) (M 131071
  (D (M 270967 (M 405781 (M 524287 (M 811561 (M 1048573 (D L) (D L)) (M 1048573 (D L) (D L))) (M 811561 (D L) (D
  L))) (M 499423 (M 524287 (D (B 1048573 (D L) (D L))) (D L)) (M 524287 (D (B 1048573 (D L) (D L))) (D L)))) (M
  405781 (M 524287 (M 811561 (M 1048573 (M 1083871 (D L) (D L)) L) (M 1048573 L L)) (M 811561 L L)) (M 499423 (M
  524287 (D L) (D L)) (M 524287 (D L) (D L)))))) (D (M 270967 (M 405781 (M 524287 (M 811561 L L) L) (M 499423 (M
  524287 (D L) L) L)) (M 405781 L L)))))) (D (W 110083 [103] (B 110083 (M 131071 (D (M 499423 L L)) (D L)) (M
  131071 (M 149503 (D (M 386047 L L)) (D L)) (M 149503 (D L) (D L)))))))) (M 30367 (D (B 60733 (W 121465 [149]
  (M 131071 (M 249727 L L) (M 249727 L L))) (W 121465 [149] L))) (M 33871 (W 67741 [149] (B 67741 (M 131071 (W
  249727 [331] (B 249727 L L)) (W 249727 [331] (B 249727 L L))) (M 131071 (W 249727 [331] (B 249727 L L)) L)))
  (W 67741 [149] (W 110083 [103] (B 110083 L L))))))))))) (D (M 6343 (M 8191 (M 8467 (M 16381 (D (W 65521 [181]
  L)) (D (D L))) (M 9343 (M 16381 (D (W 65521 [181] L)) (D (D L))) (M 16381 (D (W 33871 [181] (B 33871 (D L) (D
  L)))) (D (M 33871 L (D L)))))) (M 8467 (D (D L)) (M 9343 (D (D L)) (D (M 33871 L L))))) (M 7591 (M 8191 (D (B
  16381 (M 31231 (W 60727 [181] (B 60727 L L)) (W 60727 [181] (B 60727 L L))) (M 31231 (M 60727 L L) (M 60727 L
  L)))) (D (M 31231 L L))) (M 8191 (M 8467 (M 16381 (M 31231 (W 62461 [181] L) (W 62461 [181] L)) (M 31231 (D L)
  L)) (M 9343 (M 16381 (M 31231 (W 62461 [181] L) (W 62461 [181] L)) (M 31231 (D L) (D L))) (M 16381 (M 30367 L
  (M 31231 (W 33871 [181] (B 33871 L L)) (W 33871 [181] (B 33871 L L)))) (M 30367 L L)))) (M 8467 (D (M 31231 L
  L)) (M 9343 (D (M 31231 L L)) (D (M 30367 L L)))))))))))))))
set_option maxHeartbeats 20000000 in
private theorem hc_0 : chk c_0 [73,61,37,31,19,13,7,29,313,157,79,3] [5] 73 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_1 : T :=
  M 103 (M 127 U (D (M 463 (M 487 (M 823 U (D (D (D (M 7621 (M 8191 (M 15241 (M 15583 U (M 16381 U (D (M 59263
  (D (M 131071 (M 262111 (D (B 524221 (M 524287 (D (B 1048573 (W 2097145 [127] L) (W 2097145 [127] L))) (D L))
  (M 524287 (D L) (D L)))) (D (M 524287 (M 1048447 L L) (M 1048447 L L)))) (M 262111 (D L) (D L)))) (D (M 131071
  (M 262111 (D L) (D L)) (M 262111 (D L) L))))))) (M 15583 (M 16381 U (D (M 59263 (D (M 131071 (M 243871 (M
  262111 (M 487741 (M 524221 (M 524287 (D (B 1048573 (M 1994623 L L) (M 1994623 L L))) (D (M 1994623 L L))) (M
  524287 (D (B 1048573 (M 1994623 L L) (M 1994623 L L))) (D L))) (M 524221 (M 524287 (D (B 1048573 (W 1994623
  [479] (B 1994623 L L)) (W 1994623 [479] (B 1994623 L L)))) (D L)) (M 524287 (D (B 1048573 (W 1994623 [479] (B
  1994623 L L)) (W 1994623 [479] (B 1994623 L L)))) (D L)))) (M 487741 (M 524287 (M 1048447 (M 1048573 (M
  1994623 L L) (M 1994623 L L)) L) (M 1048447 L L)) (M 524287 (M 1048447 L L) (M 1048447 L L)))) (M 262111 (D (B
  524221 (M 524287 (W 1048573 [127] L) (W 1048573 [127] L)) (M 524287 (W 1048573 [127] L) (W 1048573 [127] L))))
  (D (M 524287 (W 1048447 [127] (B 1048447 L L)) (W 1048447 [127] (B 1048447 L L)))))) (M 243871 (M 262111 (M
  487741 (M 524221 (M 524287 (D L) (D L)) (M 524287 (D L) (D L))) (M 524221 (M 524287 (D L) (D L)) L)) (M 487741
  L L)) (M 262111 (D L) (D L))))) (D (M 131071 (M 243871 (M 262111 (M 487741 L L) (M 487741 L L)) (M 262111 (D
  L) (D L))) (M 243871 (M 262111 (M 487741 L L) (M 487741 L L)) (M 262111 (D L) L))))))) (M 16381 (D (W 59263
  [181] (B 59263 (D (M 131071 (M 243871 (D (B 487741 (M 524287 (D L) (D L)) (M 524287 (D L) (D L)))) (D (M
  524287 (W 1048573 [127] L) L))) (M 243871 (D L) (D L)))) (D (M 131071 (M 243871 (D L) (D L)) (M 243871 (D L)
  L)))))) (D (M 59263 (D (M 131071 (M 243871 L L) L)) (D L)))))) (M 15241 (M 15583 (D (M 59263 (D L) (D L))) (D
  (M 59263 (D L) L))) (M 15583 (D (M 59263 (D L) L)) (D (M 59263 L L))))) (M 8191 (M 13183 (M 15583 (M 16381 (D
  (W 34261 [181] (B 34261 (D (B 68521 U (W 131071 [263] (B 131071 (D (D (M 524287 (D (B 1048573 (M 1096351 (M
  1994623 (W 3989245 [233] (M 4194271 (D (W 16777081 [2543] L)) (D L))) (W 3989245 [233] (M 4194271 (D L) (D
  L)))) (M 1994623 (W 3989245 [233] (M 4194271 (D L) (D L))) (W 3989245 [233] (M 4194271 (D L) (D L))))) (M
  1096351 (M 1994623 (W 3989245 [233] (M 4194271 (D L) (D L))) (W 3989245 [233] (M 4194271 (D L) (D L)))) (M
  1994623 (W 3989245 [233] (M 4194271 (D L) L)) (W 3989245 [233] L))))) (D (M 1096351 (M 1994623 (W 3989245
  [233] L) (W 3989245 [233] L)) (M 1994623 (W 3989245 [233] L) (W 3989245 [233] L))))))) (D (D (M 524287 (D (B
  1048573 (M 1096351 (M 1994623 L L) (M 1994623 L L)) (M 1096351 (M 1994623 L L) (M 1994623 L L)))) (D L))))))))
  (M 59263 (W 118525 [263] (M 131071 (D (D (M 524287 (D (B 1048573 (M 1994623 L L) (M 1994623 L L))) (D L)))) (D
  (D (M 524287 (D L) (D L)))))) (W 118525 [263] (M 131071 (D (D L)) (D (D L)))))))) (D (M 34261 (D (B 68521 (W
  131071 [263] (B 131071 (M 262111 (D L) (D L)) (M 262111 L L))) (W 131071 [263] (B 131071 (M 262111 L L) (M
  262111 L L))))) (M 59263 (W 118525 [263] (M 131071 (M 262111 L L) (M 262111 L L))) (W 118525 [263] (M 131071
  (M 262111 L L) (M 262111 L L))))))) (M 16381 (D (W 34261 [181] (B 34261 (D (B 68521 (W 131071 [263] (B 131071
  (D L) (D L))) (W 131071 [263] (B 131071 (D L) (D L))))) (M 36037 (M 59263 (M 72073 (W 131071 [263] (B 131071
  (D (D L)) (D L))) (W 131071 [263] (B 131071 (D L) (D L)))) (M 72073 (W 131071 [263] (B 131071 (D L) (D L))) (W
  131071 [263] (B 131071 (D L) (D L))))) (M 59263 (W 118525 [263] (M 131071 (D L) (D L))) (W 118525 [263] (M
  131071 (D L) L))))))) (D (M 34261 (D (B 68521 (W 131071 [263] (B 131071 L L)) (W 131071 [263] (B 131071 L
  L)))) (M 36037 (M 59263 (M 72073 (W 131071 [263] (B 131071 (M 262111 L L) L)) (W 131071 [263] (B 131071 L L)))
  (M 72073 (W 131071 [263] (B 131071 L L)) (W 131071 [263] (B 131071 L L)))) (M 59263 (W 118525 [263] L) (W
  118525 [263] L))))))) (M 15583 (M 16381 (D (W 34261 [181] (B 34261 (D (B 68521 (M 131071 (M 210943 (D L) L) (M
  210943 L L)) (M 131071 (M 210943 L L) (M 210943 L L)))) (M 59263 (D (M 121951 (M 131071 (D L) L) (M 131071 (M
  210943 L L) (M 210943 L L)))) (W 118525 [127] L))))) (D (M 34261 (D (B 68521 (M 131071 L L) (M 131071 L L)))
  (M 59263 (D L) (W 118525 [127] L))))) (M 16381 (D (W 34261 [181] (B 34261 (D (B 68521 (M 131071 L L) (M 131071
  L L))) (M 36037 (M 59263 (M 72073 (M 131071 L L) (M 131071 L L)) (M 72073 (W 131071 [127] (B 131071 L L)) (W
  131071 [127] (B 131071 L L)))) (M 59263 (D L) (W 118525 [127] L)))))) (D (M 34261 (D L) (M 36037 (M 59263 (M
  72073 L L) L) (M 59263 (D L) L))))))) (M 13183 (M 15583 (D (M 34261 (D L) (M 59263 L L))) (D (M 34261 (D L) (M
  36037 (M 59263 L L) (M 59263 L L))))) (M 15583 (D (M 34261 (D L) (M 59263 L L))) (D (M 34261 L L)))))))))) (M
  823 (D (M 1951 (D (D (M 8191 (M 15607 (M 16381 (D L) (D L)) (M 16381 (D L) (D L))) (M 15607 (D L) (D L))))) (D
  (M 4513 (M 8191 (D L) (D L)) (M 8191 (D L) (D L)))))) (D (M 1951 (D (M 7621 L L)) (D (M 4513 (M 8191 L L) (M
  7621 L L))))))) (M 487 (M 823 (D (D (D (M 8191 (M 15583 L L) (M 15583 L L))))) (D (D (D L)))) (M 823 (D (M
  1951 (D (D L)) (D L))) (D (M 1951 (D L) (D L)))))))) (M 127 (D (M 463 (M 487 (D (M 1663 (D (D (M 8191 (M 9397
  (M 15583 L L) (M 15583 L L)) (M 9397 L L)))) (M 3301 (D L) (M 3847 (D L) (D L))))) (D (M 1663 (M 1951 (D (D
  L)) (D L)) (M 1951 (M 3301 (D L) (M 3847 L L)) (M 3301 L (M 3847 L L)))))) (M 487 (D (M 1663 (D (D L)) (M 3301
  L L))) (D (M 1663 (M 1951 (D L) (D L)) (M 1951 (M 3301 L L) (M 3301 L L))))))) (D (M 463 (M 487 (D (M 1663 L
  L)) (D (M 1663 L L))) (M 487 (D (M 1663 L L)) (D L)))))
set_option maxHeartbeats 20000000 in
private theorem hc_1 : chk c_1 [61,37,31,19,13,7,29,313,157,79,3] [73,5] 73 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_2 : T :=
  M 73 (M 103 (M 127 U (D (M 463 (M 823 (M 991 (D (D (D L))) (D (D L))) (M 991 (D (D L)) (D (D L)))) (M 823 (M
  991 (D (D L)) (D (D L))) (M 991 (D L) (D L)))))) (M 127 (D (M 463 (D (M 991 (M 1663 (D L) (M 3301 L L)) (M
  1663 (D L) (M 3301 L L)))) (D (M 991 (M 1663 (D L) (M 3301 L L)) (M 1663 L L))))) (D (M 463 (D L) (D L))))) (M
  103 (M 127 (D (M 463 (M 823 (M 991 (D L) (D L)) (M 991 (D L) (D L))) (M 823 (M 991 (D L) (D L)) (M 991 (D L)
  (D L))))) (D (M 463 (M 823 L L) (M 823 L L)))) (M 127 (D (M 463 (D L) (D L))) (D (M 463 L L))))
set_option maxHeartbeats 20000000 in
private theorem hc_2 : chk c_2 [37,31,19,13,7,29,313,157,79,3] [61,5] 61 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_3 : T :=
  M 61 (M 103 (M 127 (M 151 (D (M 463 (M 487 (M 823 (D L) (D L)) (M 823 (D L) (D L))) (M 487 (M 823 (D L) (D L))
  (M 823 (D L) (D L))))) (D (M 463 (M 487 (M 607 (M 823 (M 1213 L L) L) (M 823 L L)) (M 607 (M 823 L L) (M 823 L
  L))) (M 487 (M 607 (M 823 L L) (M 823 L L)) (M 607 (M 823 L L) L))))) (M 151 (D (M 463 (M 487 (M 823 L L) (M
  823 L L)) (M 487 (M 823 L L) (M 823 L L)))) (D (M 463 L L)))) (M 127 (M 151 (D (M 463 (M 487 (D L) (D L)) (M
  487 (D L) (D L)))) (D (M 463 L L))) (M 151 (D (M 463 L L)) (D L)))) (M 103 (M 127 (M 151 (D (M 463 L L)) (D (M
  463 L L))) (M 151 (D L) (D L))) (M 127 (M 151 (D (M 463 L L)) (D L)) (M 151 (D L) (D L))))
set_option maxHeartbeats 20000000 in
private theorem hc_3 : chk c_3 [31,19,13,7,29,313,157,79,3] [37,5] 37 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_4 : T :=
  M 37 (D (B 73 (M 103 (M 127 (D (M 463 L L)) (D (M 463 L L))) (M 127 (D (M 463 L L)) (D L))) (M 103 (M 127 (D
  (M 463 L L)) (D L)) (M 127 (D L) (D L))))) (D (M 103 (M 127 (M 151 (D L) (D L)) L) (M 127 (M 151 (D L) L) L)))
set_option maxHeartbeats 20000000 in
private theorem hc_4 : chk c_4 [19,13,7,29,313,157,79,3] [31,5] 31 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_5 : T :=
  M 31 (D (B 61 (M 103 (M 127 (D L) (D L)) (M 127 (D L) (D L))) (M 103 (M 127 (D L) L) (M 127 (D L) L)))) (D (M
  103 L L))
set_option maxHeartbeats 20000000 in
private theorem hc_5 : chk c_5 [13,7,29,313,157,79,3] [19,5] 19 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_6 : T :=
  M 19 (M 31 (M 37 (M 61 (M 73 (M 127 (M 223 (D L) L) (M 223 L L)) (M 127 (M 223 L L) (M 223 L L))) (M 73 (M 127
  (M 223 L L) (M 223 L L)) (M 127 (M 223 L L) L))) (M 61 (D L) (D L))) (M 37 (D (B 73 (M 127 L L) (M 127 L L)))
  (D L))) (M 31 (D (B 61 (D L) (D L))) (D L))
set_option maxHeartbeats 20000000 in
private theorem hc_6 : chk c_6 [7,29,313,157,79,3] [13,5] 13 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_7 : T :=
  D (M 19 (M 31 (M 37 (M 61 L L) (M 61 L L)) L) (M 31 (D L) L))
set_option maxHeartbeats 20000000 in
private theorem hc_7 : chk c_7 [29,313,157,79,3] [7,5] 7 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_8 : T :=
  U
set_option maxHeartbeats 20000000 in
private theorem hc_8 : chk c_8 [487,127,103,73,61,37,31,19,13,7,59,313,157,79,3] [5] 487 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_9 : T :=
  U
set_option maxHeartbeats 20000000 in
private theorem hc_9 : chk c_9 [823,127,103,73,61,37,31,19,13,7,59,313,157,79,3] [487,5] 823 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_10 : T :=
  U
set_option maxHeartbeats 20000000 in
private theorem hc_10 : chk c_10 [1951,127,103,73,61,37,31,19,13,7,59,313,157,79,3] [823,487,5] 1951 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_11 : T :=
  U
set_option maxHeartbeats 20000000 in
private theorem hc_11 : chk c_11 [9343,8191,127,103,73,61,37,31,19,13,7,59,313,157,79,3] [1951,823,487,5] 9343 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_12 : T :=
  U
set_option maxHeartbeats 20000000 in
private theorem hc_12 : chk c_12 [15493,13183,8191,127,103,73,61,37,31,19,13,7,59,313,157,79,3] [9343,1951,823,487,5] 15493 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_13 : T :=
  U
set_option maxHeartbeats 20000000 in
private theorem hc_13 : chk c_13 [16381,13183,8191,127,103,73,61,37,31,19,13,7,59,313,157,79,3] [15493,9343,1951,823,487,5] 16381 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_14 : T :=
  U
set_option maxHeartbeats 20000000 in
private theorem hc_14 : chk c_14 [18541,13183,8191,127,103,73,61,37,31,19,13,7,59,313,157,79,3] [16381,15493,9343,1951,823,487,5] 18541 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_15 : T :=
  U
set_option maxHeartbeats 20000000 in
private theorem hc_15 : chk c_15 [31231,13183,8191,127,103,73,61,37,31,19,13,7,59,313,157,79,3] [18541,16381,15493,9343,1951,823,487,5] 31231 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_16 : T :=
  W 131071 [263] (B 131071 (M 241663 U (M 262111 U (M 499711 U (M 524287 U (W 1048447 [181,241] (B 1048447 (W
  2096893 [991] (B 2096893 (M 3866623 U (M 4194271 U (M 6433303 U (M 7995391 U (W 15990781 [223] (D (M 31981567
  (M 49779007 (M 67108351 (W 134216701 [2699] (D L)) (W 134216701 [2699] (D L))) (W 67108351 [10177] (B 67108351
  (D (W 268433401 [223] L)) (D (W 268433401 [223] L))))) (M 49779007 (M 67108351 (W 134216701 [2699] (D L)) (W
  134216701 [2699] (M 255850591 L L))) (W 67108351 [10177] (B 67108351 (D (W 268433401 [223,257] L)) (D
  L))))))))))) (M 3866623 (M 4194271 (M 6433303 U (M 7995391 U (D (D (M 31981567 (M 33554167 (D (D (D (W
  536866657 [6043] L)))) (D (D (W 268433329 [229] L)))) (M 33554167 (D (D (D L))) (D (D (W 268433329 [229]
  L))))))))) (M 6433303 (D (D (D (W 67108351 [271] (B 67108351 (D L) (D L)))))) (M 7995391 (D (B 15990781 (D (W
  63963121 [467] (M 67108351 (D L) (D L)))) (D (D (W 67108351 [619] (B 67108351 (D L) (D L))))))) (W 15990781
  [223] (D (M 31981567 (D L) (D L))))))) (M 4194271 (M 6433303 (D (D (M 33554167 (W 67108333 [271,10177] (D L))
  (W 67108333 [271,10177] (D L))))) (M 7995391 (D (B 15990781 (D (W 33554167 [467] (B 33554167 (M 49779007 (D (W
  199116025 [2699] L)) (W 99558013 [10177] (D L))) (M 49779007 (D L) (W 99558013 [10177] L))))) (D (M 33554167
  (M 49779007 (W 99558013 [619] L) (W 99558013 [619,10177] L)) (M 49779007 (W 99558013 [619] L) (W 99558013
  [619,10177] L)))))) (D (D (M 31981567 (M 33554167 (M 49779007 L (W 99558013 [10177] L)) (M 49779007 L L)) (M
  33554167 (M 49779007 L L) (M 49779007 L L))))))) (M 6433303 (D (D (D L))) (M 7995391 (D (B 15990781 (D (W
  49779007 [467] (B 49779007 L L))) (D (M 49779007 L L)))) (W 15990781 [223] (D L)))))))) (W 2096893 [991] (M
  3866623 (M 4194271 (M 6433303 (D (W 25733209 [1531] L)) (M 7995391 (D (B 15990781 (W 31981561 [1531] L) (W
  31981561 [1531] L))) (D L))) (M 6433303 (D L) (M 7995391 (D L) (W 15990781 [223] L)))) (M 4194271 (M 6433303
  (D L) (M 7995391 (D L) (D L))) (M 6433303 (D L) (M 7995391 (D L) (W 15990781 [223] L)))))))))))) (M 241663 (M
  262111 (M 499711 U (M 524221 U (M 524287 U (D (W 2097145 [269,991] (D (M 6433303 (W 12866605 [137] L) (M
  7995391 (W 15990781 [137] L) (W 15990781 [137] L))))))))) (M 499711 (M 524287 (M 1048447 (M 1048573 U (W
  2096893 [269] (B 2096893 U (W 4193785 [317] (D (D (M 16777183 (D (M 63963007 (D (B 127926013 (D L) (D L))) (D
  (D L)))) (D (M 63963007 (D L) (D L)))))))))) (M 1048573 (W 2097145 [269] (W 4194289 [317] (D (W 16777153
  [1531] (D (M 63963007 (D L) (D L))))))) (W 2097145 [269] (W 4194289 [317] (D (W 16777153 [1531] L)))))) (M
  1048447 (W 2096893 [269] (B 2096893 (W 4193785 [317] (D (D L))) (W 4193785 [317] (D L)))) (W 2096893 [269] (W
  4193785 [317] (D L))))) (M 524287 (W 1048447 [181] (B 1048447 (M 1048573 (W 2096893 [269,991] (B 2096893 (D (M
  6433303 (D (D L)) (M 7995391 (D (B 15990781 (D L) (D L))) (D (D L))))) (D (M 6433303 (D (D L)) (M 7995391 (D
  L) (D L)))))) (W 2096893 [269,991] (B 2096893 (D (M 6433303 (D L) (M 7995391 (D L) (D L)))) (D (M 6433303 (D
  L) (M 7995391 L L)))))) (M 1048573 (W 2097145 [269,991] (D (M 6433303 (D L) (M 7995391 L L)))) (W 2097145
  [269,991] (D (M 6433303 L L)))))) (W 1048447 [181] (B 1048447 (W 2096893 [269,991] (B 2096893 (D L) (D L))) (W
  2096893 [269,991] (D L))))))) (M 262111 (M 499711 (M 524221 (M 524287 U (D (D (M 3866623 (W 7733245 [317] (D
  L)) (W 7733245 [317] (D L)))))) (M 524287 (D (B 1048573 (D (M 3866623 (W 7733245 [317] (W 15466489 [137] (D (W
  61865953 [761] (M 63963007 (D L) (D L)))))) (W 7733245 [317] (W 15466489 [137] (D (W 49779007 [761] (B
  49779007 L L))))))) (D (M 3866623 (W 7733245 [317] (W 15466489 [137] L)) (W 7733245 [317] (W 15466489 [137]
  L)))))) (D (D (M 3866623 (W 7733245 [317] L) (W 7733245 [317] L)))))) (M 524221 (M 524287 (W 1048573 [241] (B
  1048573 (W 2097145 [991] (M 3866623 (M 6433303 (D (W 25733209 [1447] (D (W 102932833 [271] L)))) (M 7995391 (D
  (B 15990781 (W 31981561 [1447] (W 63963121 [467] (D L))) (W 31981561 [1447] (D (W 127926241 [619] L))))) (D (W
  31981561 [1447] (M 31981567 (D L) (D L)))))) (M 6433303 (D (W 25733209 [1447] (D L))) (M 7995391 (D (B
  15990781 (W 31981561 [1447] (W 49779007 [467] (B 49779007 L L))) (W 31981561 [1447] (M 49779007 L L)))) (D (W
  31981561 [1447] L)))))) (W 2097145 [991] (M 3866623 (M 6433303 (D L) (M 7995391 (D L) (D L))) (M 6433303 (D L)
  (M 7995391 (D L) (D L))))))) (W 1048573 [241] (W 2097145 [991] (M 3866623 (M 6433303 L L) (M 6433303 L L)))))
  (M 524287 (W 1048573 [241] (B 1048573 (W 2097145 [991] (M 3866623 (M 6433303 (W 12866605 [137] L) (M 7995391 L
  L)) (M 6433303 L L))) (W 2097145 [991] (M 3866623 (M 6433303 L L) (M 6433303 L L))))) (W 1048573 [241] (W
  2097145 [991] (M 3866623 L L)))))) (M 499711 (M 524287 (M 1048447 (M 1048573 (M 2096893 (M 3866623 (W 7733245
  [317] L) (W 7733245 [317] L)) (M 3866623 (W 7733245 [317] L) (W 7733245 [317] L))) (M 2096893 (M 3866623 (W
  7733245 [317] L) (W 7733245 [317] L)) (M 3866623 (W 7733245 [317] L) L))) (M 1048573 (D (M 3866623 (W 7733245
  [317] L) L)) (D (M 3866623 L L)))) (M 1048447 (D (B 2096893 (M 3866623 L L) (M 3866623 L L))) (D L))) (M
  524287 (W 1048447 [181,241] (B 1048447 (M 1048573 (W 2096893 [991] (B 2096893 (M 3866623 L L) (M 3866623 L
  L))) (W 2096893 [991] (B 2096893 (M 3866623 L L) (M 3866623 L L)))) (M 1048573 (W 2097145 [991] (M 3866623 L
  L)) (W 2097145 [991] (M 3866623 L L))))) (W 1048447 [181,241] (B 1048447 (W 2096893 [991] L) (W 2096893 [991]
  L))))))))
set_option maxHeartbeats 20000000 in
private theorem hc_16 : chk c_16 [74167,13183,8191,127,103,73,61,37,31,19,13,7,59,313,157,79,3] [31231,18541,16381,15493,9343,1951,823,487,5] 74167 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_17 : T :=
  M 499711 U (M 524221 U (M 524287 U (D (W 2097145 [269,991] (M 3348481 (M 4194271 U (M 7995391 U (W 15990781
  [137,223] (D (M 31981567 (W 63963133 [761] (M 67108351 (D (D (W 536866801 [839,5197] L))) (D (D L)))) (W
  63963133 [761] (M 67108351 (M 72957463 (D (D L)) (D (D L))) (M 72957463 (D (D L)) (D (M 255850591 L
  L)))))))))) (M 4194271 (M 6433303 (W 12866605 [137] (W 25733209 [113] (W 33554167 [761] (B 33554167 U (W
  67108333 [271] (D (W 151895047 [229] (B 151895047 U (D (W 607580185 [233,839,5197] (D (M 1634058961 (M
  2147483647 (W 4294967293 [331553] (W 8589934585 [9241,1087301] (D (W 34359738337 [131] L)))) (W 4294967293
  [331553] (W 8589934585 [1087301] (D L)))) (M 2147483647 (W 4261412863 [197] (B 4261412863 (W 8522825725
  [9241,1087301] (D L)) (W 8522825725 [9241,1087301] (W 17045651449 [131,251,14813] L)))) (W 4261412863 [197] (B
  4261412863 (W 8522825725 [1087301] (D L)) (W 8522825725 [1087301] L)))))))))))))))) (M 7995391 (W 13393927
  [137] (B 13393927 U (M 15990781 U (W 31981561 [113] (W 33554167 [761] (B 33554167 (W 67108333 [619] (D (M
  151895047 U (M 255852511 U (W 511705021 [839] (W 1023410041 [233,5197] (M 1073733343 (D (M 2147483647 (W
  4261412863 [101,197] (B 4261412863 (W 8522825725 [9241,275399,1087301] (M 16374560767 (W 32749121533 [4999] L)
  (W 32749121533 [4999] L))) (W 8522825725 [9241,275399,1087301] (W 16374560767 [229,14813] (B 16374560767 (W
  32749121533 [251,4999] L) (W 32493269023 [251,4999] (B 32493269023 L L))))))) (W 4261412863 [101,197] (B
  4261412863 (W 8522825725 [275399,1087301] (M 16374560767 L L)) (W 8522825725 [275399,1087301] (W 16374560767
  [229,14813] (B 16374560767 L L))))))) (D (M 2147483647 (W 4261412863 [101,197] (B 4261412863 (W 8522825725
  [9241,275399,1087301] (M 16374560767 L L)) (W 8522758417 [9241,275399,1087301] (B 8522758417 (M 16374560767 L
  L) (W 16374560767 [229,14813] (B 16374560767 L L)))))) (W 4261412863 [101,197] (B 4261412863 (W 8522825725
  [275399,1087301] L) (W 8522758417 [275399,1087301] (B 8522758417 L L))))))))))))) (W 67108333 [619] (D (W
  151895047 [229] (B 151895047 (M 255852511 (D (B 511705021 (W 1023410041 [233,5197] L) (W 1023410041 [233,5197]
  L))) (D (W 1023410041 [233,5197] L))) (M 255852511 (W 511705021 [839] (B 511705021 (W 1023410041 [233,5197] L)
  (W 1023410041 [233,5197] L))) (W 511705021 [839] (W 1023410041 [233,5197] L))))))))))))) (W 13393927 [137] (B
  13393927 (D (M 31981567 (W 33554167 [761] (B 33554167 (D (D (D (W 428605663 [839] (B 428605663 (W 857211325
  [233,5197] L) (W 857211325 [233,5197] L)))))) (D (D (W 268433329 [229] (W 428605663 [839] (B 428605663 L
  L))))))) (W 33554167 [761] (B 33554167 (D (M 72957463 (D (D (M 428605663 L L))) (D (D (W 428605663 [839] (B
  428605663 L L)))))) (D (M 72957463 (W 145914925 [229] (D L)) (W 145914925 [229] (D L)))))))) (W 26787853 [113]
  (M 31981567 (W 33554167 [761] (B 33554167 (D (D (M 151895047 (D L) (D L)))) (D (D (W 151895047 [229] (B
  151895047 L L)))))) (W 33554167 [761] (B 33554167 (M 63463423 (D (D L)) (M 72957463 (D L) (D L))) (M 63463423
  (D L) (M 72957463 (W 145914925 [229] L) (W 145914925 [229] L))))))))))) (M 6433303 (W 12866605 [137] (W
  25733209 [113] (M 33292033 (W 66584065 [271,761] L) (W 66584065 [271,761] L)))) (M 7995391 (W 13393927 [137]
  (B 13393927 (M 15990781 (D (W 63963121 [467,761] (M 67108351 (D (D L)) (D L)))) (D (W 63963121 [761] (W
  67108351 [619] (B 67108351 (D L) (D L)))))) (M 15990781 (W 31981561 [113] (W 33292033 [467] (B 33292033 (W
  66584065 [761] (D L)) (W 66584065 [761] (M 67108351 (D L) (D L)))))) (W 31981561 [113] (M 33292033 (W 66584065
  [619,761] L) (W 66584065 [619,761] L)))))) (W 13393927 [137] (B 13393927 (W 26787853 [223] (M 31981567 (W
  63963133 [761] L) (W 63963133 [761] L))) (W 26787853 [113,223] (M 31981567 (M 33292033 (W 66584065 [761] L) (W
  66584065 [761] L)) (M 33292033 (W 66584065 [761] L) (W 63463423 [761] (B 63463423 L L)))))))))))))))
set_option maxHeartbeats 20000000 in
private theorem hc_17 : chk c_17 [262111,241663,149503,131071,13183,8191,127,103,73,61,37,31,19,13,7,59,313,157,79,3] [74167,31231,18541,16381,15493,9343,1951,823,487,5] 262111 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_18 : T :=
  M 499711 (M 524287 (M 1048447 U (M 1048573 U (W 2097145 [269] (M 3348481 (W 4194271 [317] (B 4194271 U (D (W
  16777081 [1531] (M 16777183 U (D (M 63963007 U (M 67108351 U (D (W 268433401 [9013] (W 536866801 [839] (W
  1073733601 [233] (W 1714422271 [8941] (B 1714422271 (M 2147205121 (M 2147483647 (W 4294967293 [113,76831] (W
  8589934585 [9241,1087301] L)) (W 4294967293 [113,76831] (W 8589934585 [1087301] L))) (M 2147483647 (W
  4294967293 [113,33601,76831] (W 8589934585 [1447,9241,31643,1087301] L)) (W 4294967293 [113,33601,76831] (W
  8589934585 [1447,31643,1087301] L)))) (M 2147205121 (M 2147483647 (W 4294967293 [76831] (W 8589934585
  [9241,1087301] L)) (W 4294967293 [76831] (W 8589934585 [1087301] L))) (M 2147483647 (W 4294967293
  [33601,76831] (W 8589934585 [1447,9241,31643,1087301] L)) (W 4294967293 [33601,76831] (W 8589934585
  [1447,31643,1087301] L)))))))))))))))))) (W 4194271 [317] (B 4194271 (D (M 13393927 U (W 16777183 [113,1531]
  (B 16777183 (W 33554167 [887] (B 33554167 U (M 63963007 U (D (W 151895047 [229] (B 151895047 U (W 303790093
  [9013] (W 607580185 [233,839] (W 1215160369 [181] (M 2147483647 (W 4261412863 [197,3931,76831] (B 4261412863
  (W 8522825725 [9241,31643,33601,275399,1087301] L) (W 8522825725 [9241,31643,33601,275399,1087301] L))) (W
  4261412863 [197,3931,76831] (B 4261412863 (W 8522825725 [31643,33601,275399,1087301] L) (W 8522825725
  [31643,33601,275399,1087301] L))))))))))))) (W 33554167 [887] (B 33554167 (M 63963007 (D (B 127926013 (W
  151895047 [109] (B 151895047 (D (W 607580185 [233] (W 1073733343 [181] (B 1073733343 (D (M 2147483647 (W
  4294967293 [33601] (W 8589934585 [1447,9241,275399,1087301] L)) (W 4294967293 [33601] (W 8589934585
  [1447,275399,1087301] L)))) (D (M 2147483647 (W 4294967293 [33601] (W 8589934585 [1447,9241,275399,1087301]
  L)) (W 4294967293 [33601] (W 8589934585 [1447,275399,1087301] L)))))))) (D (W 607580185 [233,839] (W
  1073733343 [181] (B 1073733343 (D L) (D L))))))) (W 151895047 [109] (B 151895047 (D (W 607580185 [233] (W
  1073733343 [181] (B 1073733343 (M 2046816223 L L) (M 2046816223 L L))))) (D (W 607580185 [233,839] (W
  1073733343 [181] (B 1073733343 (M 2046816223 L L) (M 2046816223 L L))))))))) (D (W 151895047 [109] (B
  151895047 (W 303790093 [9013] (W 607580185 [233] (W 1073733343 [181] (B 1073733343 L L)))) (W 303790093 [9013]
  (W 607580185 [233,839] L)))))) (M 63963007 (D (B 127926013 (W 151895047 [109,229] (B 151895047 (D (W 607580185
  [233] L)) (D (W 607580185 [233,839] L)))) (W 151895047 [109,229] (B 151895047 (D (W 607580185 [233] L)) (D (W
  607580185 [233,839] L)))))) (D (W 151895047 [109,229] (B 151895047 (W 303790093 [9013] (W 607580185 [233] L))
  (W 303790093 [9013] (W 607580185 [233,839] L)))))))))))) (D (M 13393927 (W 16777183 [1531] (B 16777183 (D (M
  63963007 (M 67108351 (M 127926013 (D L) (D L)) (M 127926013 L L)) (M 67108351 (D L) (D L)))) (D (M 63963007 (M
  67108351 (M 127926013 L L) (M 127926013 L L)) (M 67108351 (D L) (D L)))))) (W 16777183 [113,1531] (B 16777183
  (W 33292033 [887] (B 33292033 (M 63963007 (D L) (D L)) (M 63963007 (M 67108351 (M 127926013 L L) (M 127926013
  L L)) (M 67108351 (D L) (D L))))) (W 33292033 [887] (B 33292033 (M 63963007 (D L) (D L)) (M 63963007 (M
  67108351 (M 127926013 L L) (M 127926013 L L)) (M 67108351 (W 134216701 [109] L) L)))))))))))))) (M 1048447 (W
  2096893 [269] (B 2096893 (M 3348481 (W 4194271 [317] (B 4194271 (D (D (D (M 33554167 (M 63963007 (D L) (D L))
  (M 63963007 (D L) (D L)))))) (D (D (D L))))) (W 4194271 [317] (B 4194271 (D (M 13393927 (D (M 33554167 (M
  63963007 L L) (M 63963007 L L))) (W 26787853 [113] (M 33554167 (M 63963007 L L) L)))) (D (M 13393927 (D L) (W
  26787853 [113] L)))))) (M 3348481 (W 4194271 [317] (B 4194271 (D (D (D L))) (D (D L)))) (W 4194271 [317] (B
  4194271 (D (M 13393927 (D L) (W 26787853 [113] L))) (D (M 13393927 (D L) (W 26787853 [113] L)))))))) (W
  2096893 [269] (M 3348481 (W 4194271 [317] (B 4194271 (D (W 16777081 [1531] L)) (D L))) (W 4194271 [317] (B
  4194271 (D (M 13393927 L L)) (D L))))))) (M 524287 (W 1048447 [181] (B 1048447 (M 1048573 (W 2096893 [269,991]
  (B 2096893 U (M 3348481 (M 4194271 U (M 7995391 U (W 15990781 [223] (D (M 31981567 (D (M 67108351 (D (D (W
  536866801 [839] L))) (D (D (W 536866801 [839] L))))) (D (M 67108351 (M 72957463 (D (D L)) (D (D L))) (M
  72957463 (D (D L)) (D (M 255850591 L L)))))))))) (M 4194271 (M 6433303 (D (W 25733209 [113] (M 33554167 U (W
  67108333 [271] (D (W 151895047 [229] (B 151895047 U (W 303790093 [131] (W 607580185 [233,839] (D (M 1634058961
  (M 2147477503 (M 2147483647 (W 4294967293 [331553] (W 8588877823 [9241,1087301] (B 8588877823 (D (D L)) (D (D
  L))))) (W 4294967293 [331553] (W 8588877823 [1087301] (B 8588877823 (D L) (D L))))) (M 2147483647 (W
  4294967293 [331553] (W 8588877823 [9241,1087301] (B 8588877823 (D L) (D L)))) (W 4294967293 [331553] (W
  8588877823 [1087301] (B 8588877823 (D L) (D L)))))) (M 2147477503 (M 2147483647 (W 4260888607 [197] (B
  4260888607 (W 8521777213 [9241,1087301] (W 17043554425 [821] L)) (M 4261412863 (W 8522825725 [9241,1087301] (M
  8588877823 (D (D L)) (D (D L)))) (W 8522825725 [9241,1087301] (M 8588877823 (W 17177755645 [131,14813] L) (W
  17177755645 [131,331,14813] L)))))) (W 4260888607 [197] (B 4260888607 (W 8521777213 [1087301] (W 17043554425
  [821] L)) (M 4261412863 (W 8522825725 [1087301] (M 8588877823 (D L) (D L))) (W 8522825725 [1087301] (M
  8588877823 (W 17177755645 [131,14813] L) (W 17177755645 [131,331,14813] L))))))) (M 2147483647 (W 4260888607
  [197] (B 4260888607 (W 8521777213 [9241,1087301] (W 17043554425 [821] L)) (M 4261412863 (W 8522825725
  [9241,1087301] (M 8588877823 (D L) (D L))) (W 8522825725 [9241,1087301] (M 8588877823 (W 17177755645
  [131,14813] L) (W 17177755645 [131,331,14813] L)))))) (W 4260888607 [197] (B 4260888607 (W 8521777213
  [1087301] L) (M 4261412863 (W 8522825725 [1087301] (M 8588877823 (D L) (D L))) (W 8522825725 [1087301]
  L))))))))))))))))) (M 7995391 (M 13393927 U (M 15990781 U (W 31981561 [113] (M 33554167 (W 67108333 [619] (D
  (M 151895047 U (M 255852511 U (W 511705021 [131,839] (W 1023410041 [233] (M 1073733343 (D (M 2147477503 (M
  2147483647 (W 4260888607 [101,197] (B 4260888607 (W 8521777213 [9241,275399,1087301] (W 16374560767 [821] (B
  16374560767 (W 32749121533 [4999] L) (W 32749121533 [4999] L)))) (M 4261412863 (W 8522825725
  [9241,275399,1087301] (M 8588877823 (M 16374560767 (W 32749121533 [4999] (W 65498243065 [2389] L)) (W
  32749121533 [4999] (D L))) (M 16374560767 (W 27643353601 [4999] (B 27643353601 (W 55286707201 [2389] L) (W
  55286707201 [2389] L))) (W 27643353601 [4999] (B 27643353601 (D L) (D L)))))) (W 8522825725
  [9241,275399,1087301] (M 8588877823 (W 16374560767 [229,14813] (B 16374560767 (W 32749121533 [4999] L) (W
  32493269023 [4999] (B 32493269023 L L)))) (W 16374560767 [229,14813] (B 16374560767 (W 27643353601 [331,4999]
  (B 27643353601 L L)) (W 27643353601 [331,4999] (B 27643353601 L L))))))))) (W 4260888607 [101,197] (B
  4260888607 (W 8521777213 [275399,1087301] (W 16374560767 [821] (B 16374560767 L L))) (M 4261412863 (W
  8522825725 [275399,1087301] (M 8588877823 (M 16374560767 (W 32749121533 [4999] L) (W 32749121533 [4999] L)) (M
  16374560767 (W 27643353601 [4999] (B 27643353601 L L)) (W 27643353601 [4999] (B 27643353601 L L))))) (W
  8522825725 [275399,1087301] (M 8588877823 (W 16374560767 [229,14813] (B 16374560767 L L)) (W 16374560767
  [229,14813] (B 16374560767 L L)))))))) (M 2147483647 (W 4260888607 [101,197] (B 4260888607 (W 8521777213
  [9241,275399,1087301] (W 16374560767 [821] (B 16374560767 (W 32749121533 [4999] L) (W 32749121533 [4999] L))))
  (M 4261412863 (W 8522825725 [9241,275399,1087301] (M 8588877823 (M 16374560767 (W 32749121533 [4999] L) (W
  32749121533 [4999] L)) (M 16374560767 (W 27643353601 [4999] (B 27643353601 L L)) (W 27643353601 [4999] (B
  27643353601 L L))))) (W 8522825725 [9241,275399,1087301] (M 8588877823 (W 16374560767 [229,14813] (B
  16374560767 (W 32749121533 [4999] L) (W 32493269023 [4999] (B 32493269023 L L)))) (W 16374560767 [229,14813]
  (B 16374560767 L L))))))) (W 4260888607 [101,197] (B 4260888607 (W 8521777213 [275399,1087301] (W 16374560767
  [821] (B 16374560767 L L))) (M 4261412863 (W 8522825725 [275399,1087301] (M 8588877823 (M 16374560767 L L) (M
  16374560767 L L))) (W 8522825725 [275399,1087301] (M 8588877823 (W 16374560767 [229,14813] (B 16374560767 L
  L)) (W 16374560767 [229,14813] (B 16374560767 L L)))))))))) (D (M 2147477503 (M 2147483647 (W 4260888607
  [101,197] (B 4260888607 (W 8521777213 [9241,275399,1087301] (W 16374560767 [821] (B 16374560767 L L))) (M
  4261412863 (W 8522825725 [9241,275399,1087301] (M 8588877823 (M 16374560767 L L) (M 16374560767 L L))) (W
  8522758417 [9241,275399,1087301] (B 8522758417 (M 8588877823 (M 16374560767 L L) (M 16374560767 L L)) (M
  8588877823 (W 16374560767 [229,14813] (B 16374560767 L L)) (W 16374560767 [229,14813] (B 16374560767 L
  L)))))))) (W 4260888607 [101,197] (B 4260888607 (W 8521777213 [275399,1087301] L) (M 4261412863 (W 8522825725
  [275399,1087301] (M 8588877823 (M 16374560767 L L) (M 16374560767 L L))) (W 8522758417 [275399,1087301] (B
  8522758417 L L)))))) (M 2147483647 (W 4260888607 [101,197] (B 4260888607 (W 8521777213 [9241,275399,1087301]
  (W 16374560767 [821] (B 16374560767 L L))) (M 4261412863 (W 8522825725 [9241,275399,1087301] (M 8588877823 (M
  16374560767 L L) (M 16374560767 L L))) (W 8522758417 [9241,275399,1087301] (B 8522758417 (M 8588877823 (M
  16374560767 L L) (M 16374560767 L L)) (M 8588877823 (W 16374560767 [229,14813] (B 16374560767 L L)) (W
  16374560767 [229,14813] (B 16374560767 L L)))))))) (W 4260888607 [101,197] (B 4260888607 (W 8521777213
  [275399,1087301] L) (M 4261412863 (W 8522825725 [275399,1087301] L) (W 8522758417 [275399,1087301] (B
  8522758417 L L))))))))))))))) (W 67108333 [619] (D (W 151895047 [229] (B 151895047 (M 255852511 (D (B
  511705021 (W 1023410041 [233] L) (W 1023410041 [233] L))) (D (W 1023410041 [233] L))) (M 255852511 (W
  511705021 [131,839] (B 511705021 (W 1023410041 [233] L) (W 1023410041 [233] L))) (W 511705021 [131,839] (W
  1023410041 [233] L))))))))))) (M 13393927 (D (M 31981567 (M 33554167 (D (D (D (W 428605663 [839] (B 428605663
  (W 857211325 [233] (M 1073733343 L L)) (W 857211325 [233] L)))))) (D (D (W 268433329 [229] (W 428605663 [839]
  (B 428605663 L L)))))) (M 33554167 (D (M 72957463 (D (D (M 428605663 (W 857211325 [233] L) L))) (D (D (W
  428605663 [839] (B 428605663 L L)))))) (D (M 72957463 (W 145914925 [229] (D L)) (W 145914925 [229] (D L)))))))
  (W 26787853 [113] (M 31981567 (M 33554167 (D (D (M 151895047 (D L) (W 303790093 [131] L)))) (D (D (W 151895047
  [229] (B 151895047 L (W 303790093 [131] L)))))) (M 33554167 (M 63463423 (D (D L)) (M 72957463 (D (W 291829849
  [131] L)) (D (M 151895047 L (W 303790093 [131,2029] L))))) (M 63463423 (D L) (M 72957463 (W 145914925 [229] L)
  (W 145914925 [229] L))))))))) (M 6433303 (D (W 25733209 [113] (M 33292033 (W 66584065 [271] (D L)) (W 66584065
  [271] (M 67108351 (D L) (D L)))))) (M 7995391 (M 13393927 (M 15990781 (D (W 63963121 [467] (M 67108351 (D (D
  L)) (D (D L))))) (D (D (W 67108351 [619] (B 67108351 (D L) (D L)))))) (M 15990781 (W 31981561 [113] (W
  33292033 [467] (B 33292033 (D (D L)) (D (M 67108351 (D L) (D L)))))) (W 31981561 [113] (M 33292033 (W 66584065
  [619] (D L)) (W 66584065 [619] (M 67108351 (D L) (D L))))))) (M 13393927 (W 26787853 [223] (M 31981567 (D L)
  (D L))) (W 26787853 [113,223] (M 31981567 (M 33292033 (D L) (D L)) (M 33292033 (D L) (M 63463423 L
  L))))))))))) (W 2096893 [269,991] (B 2096893 (M 3348481 (M 4194271 (M 7995391 (D (B 15990781 (M 16777183 (W
  33554167 [467] (B 33554167 (D (D (D (W 536866657 [839] L)))) (D (D (W 268433329 [229] L))))) (W 33554167 [467]
  (B 33554167 (D (D (D L))) (D (D L))))) (M 16777183 (M 33554167 (W 67108333 [619] (D (M 255852511 L L))) (W
  67108333 [619] (D L))) (M 33554167 (W 67108333 [619] (D L)) (W 67108333 [619] (D L)))))) (D (M 16777183 (M
  31981567 (M 33554167 (D (D L)) (D (D L))) (M 33554167 (D (M 72957463 L (D L))) (D L))) (M 31981567 (M 33554167
  (D L) (D L)) (M 33554167 (D L) (D L)))))) (M 7995391 (D (B 15990781 (M 16777183 (W 33554365 [467] (M 67108351
  L L)) (W 33554365 [467] (M 67108351 L L))) (M 16777183 (D (W 67108351 [619] (B 67108351 L L))) (D (W 67108351
  [619] (B 67108351 L L)))))) (W 15990781 [223] (M 16777183 (M 31981567 (D L) (D L)) (M 31981567 (D L) L))))) (M
  4194271 (M 6433303 (D (W 16777183 [113] (B 16777183 (M 33554167 (W 67108333 [271] L) (W 67108333 [271] L)) (M
  33554167 (W 67108333 [271] L) (W 67108333 [271] L))))) (M 7995391 (M 13393927 (M 15990781 (M 16777183 (W
  33554167 [467] (B 33554167 (D L) (D L))) (W 33554167 [467] (B 33554167 (D L) (D L)))) (M 16777183 (M 33554167
  (W 67108333 [619] L) (W 67108333 [619] L)) (M 33554167 (W 67108333 [619] L) (W 67108333 [619] L)))) (M
  15990781 (W 16777183 [113] (B 16777183 (W 33554167 [467] (B 33554167 (D L) (D L))) (W 33554167 [467] (B
  33554167 (D L) (D L))))) (W 16777183 [113] (B 16777183 (M 33554167 (W 67108333 [619] L) (W 67108333 [619] L))
  (M 33554167 (W 67108333 [619] L) (W 67108333 [619] L)))))) (M 13393927 (M 16777183 (M 31981567 (M 33554167 (D
  L) (D L)) (M 33554167 (D L) (D L))) (M 31981567 (M 33554167 (D L) (D L)) (M 33554167 (D L) L))) (W 16777183
  [113] (B 16777183 (M 31981567 (M 33554167 (D L) (D L)) (M 33554167 (M 63463423 L L) (M 63463423 L L))) (M
  31981567 (M 33554167 (D L) L) L)))))) (M 6433303 (D (W 16777183 [113] (B 16777183 (M 33292033 L L) (M 33292033
  L L)))) (M 7995391 (M 13393927 (M 15990781 (M 16777183 (W 33554365 [467] L) (W 33554365 [467] L)) (M 16777183
  (D L) (D L))) (M 15990781 (W 16777183 [113] (B 16777183 (W 33292033 [467] (B 33292033 L L)) (W 33292033 [467]
  (B 33292033 L L)))) (W 16777183 [113] (B 16777183 (M 33292033 L L) (M 33292033 L L))))) (M 13393927 (W
  16777183 [223] (B 16777183 (M 31981567 L L) (M 31981567 L L))) (W 16777183 [113,223] (B 16777183 (M 31981567 L
  L) (M 31981567 L L)))))))) (M 3348481 (M 4194271 (M 7995391 (D (B 15990781 (M 16777183 (W 33554167 [467] (B
  33554167 (D L) L)) (W 33554167 [467] (B 33554167 L L))) (M 16777183 (M 33554167 L L) (M 33554167 L L)))) (D (M
  16777183 (M 31981567 L L) (M 31981567 L L)))) (M 7995391 (D (B 15990781 (M 16777183 (W 33554365 [467] L) (W
  33554365 [467] L)) (M 16777183 (D L) (D L)))) (W 15990781 [223] (M 16777183 (M 31981567 L L) (M 31981567 L
  L))))) (M 4194271 (M 6433303 (D (W 16777183 [113] (B 16777183 (M 33554167 L L) (M 33554167 L L)))) (M 7995391
  (M 13393927 (M 15990781 (M 16777183 (W 33554167 [467] (B 33554167 L L)) (W 33554167 [467] (B 33554167 L L)))
  (M 16777183 (M 33554167 L L) (M 33554167 L L))) (M 15990781 (W 16777183 [113] (B 16777183 (W 33554167 [467] (B
  33554167 L L)) (W 33554167 [467] (B 33554167 L L)))) (W 16777183 [113] (B 16777183 (M 33554167 L L) (M
  33554167 L L))))) (M 13393927 (M 16777183 (M 31981567 L L) (M 31981567 L L)) (W 16777183 [113] (B 16777183 (M
  31981567 L L) (M 31981567 L L)))))) (M 6433303 (D (W 16777183 [113] (B 16777183 L L))) (M 7995391 (M 13393927
  (M 15990781 (M 16777183 (W 33554365 [467] L) L) L) (M 15990781 (W 16777183 [113] (B 16777183 (W 33292033 [467]
  (B 33292033 L L)) (W 33292033 [467] (B 33292033 L L)))) (W 16777183 [113] (B 16777183 (M 33292033 L L) L))))
  (M 13393927 (W 16777183 [223] (B 16777183 L L)) (W 16777183 [113,223] (B 16777183 L L)))))))))) (M 1048573 (W
  2097145 [269,991] (M 3348481 (M 4194271 (M 7995391 (D (B 15990781 (W 31981561 [1531] L) (W 31981561 [1531]
  L))) (D (W 31981561 [1531] L))) (M 7995391 (D (B 15990781 (W 31981561 [1531] L) (W 31981561 [1531] L))) (W
  15990781 [223] (W 31981561 [1531] L)))) (M 4194271 (M 6433303 (D (W 25733209 [113,1531] L)) (M 7995391 (M
  13393927 (M 15990781 (W 31981561 [1531] L) (W 31981561 [1531] L)) (M 15990781 (W 31981561 [113,1531] L) (W
  31981561 [113,1531] L))) (M 13393927 (W 26787853 [1531] L) (W 26787853 [113,1531] L)))) (M 6433303 (D (W
  25733209 [113,1531] L)) (M 7995391 (M 13393927 (M 15990781 (W 31981561 [1531] L) L) (M 15990781 (W 31981561
  [113,1531] L) (W 31981561 [113,1531] L))) (M 13393927 (W 26787853 [223,1531] L) (W 26787853 [113,223,1531]
  L))))))) (W 2097145 [269,991] (M 3348481 (M 4194271 (M 7995391 (D L) (D L)) (M 7995391 (D L) (W 15990781 [223]
  L))) (M 4194271 (M 6433303 (D L) (M 7995391 (M 13393927 L L) (M 13393927 L L))) (M 6433303 (D L) (M 7995391 (M
  13393927 L L) (M 13393927 L L))))))))) (W 1048447 [181] (B 1048447 (W 2096893 [269,991] (B 2096893 (M 3348481
  (M 4194271 (M 7995391 L L) (M 7995391 L L)) (M 4194271 (M 6433303 (D L) (M 7995391 L L)) (M 6433303 L (M
  7995391 L L)))) (M 3348481 (M 4194271 (M 7995391 L L) (M 7995391 L L)) (M 4194271 (M 6433303 L L) (M 6433303 L
  L))))) (W 2096893 [269,991] (M 3348481 (M 4194271 (M 7995391 L L) L) (M 4194271 (M 6433303 L L) (M 6433303 L
  L)))))))
set_option maxHeartbeats 20000000 in
private theorem hc_18 : chk c_18 [241663,149503,131071,13183,8191,127,103,73,61,37,31,19,13,7,59,313,157,79,3] [262111,74167,31231,18541,16381,15493,9343,1951,823,487,5] 262111 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_19 : T :=
  M 524221 (M 524287 U (D (D (M 3348481 (M 3866623 (W 4194271 [317] (B 4194271 U (D (W 16777081 [1447] (D (M
  63963007 (M 67108351 (M 127926013 (D (W 511704049 [839,6043] (M 536866807 (W 1073733613 [233] L) (W 1073733613
  [233] L)))) (D (W 511704049 [839,6043] L))) (M 127926013 (D (W 511704049 [839,6043] L)) (D (W 511704049
  [839,6043] L)))) (M 67108351 (D (W 268433401 [9013] (W 536866801 [839,6043] L))) (D (W 268433401 [9013]
  L))))))))) (W 4194271 [317] (B 4194271 (D (W 16777081 [1447] (D (M 33554167 (M 35282707 (M 63963007 (M
  70565413 U (M 127926013 (D (D (W 1023408097 [233] (M 1073733343 (M 1129046623 (M 1714422271 (M 2147483647 (W
  4294967293 [113] (W 8589934585 [9241] L)) (W 4294967293 [113] L)) (M 2147483647 (D L) (D L))) (M 1714422271 (M
  2147483647 (W 4294967293 [113] L) (W 4294967293 [113] L)) (M 2147483647 (D L) (D L)))) (M 1129046623 (M
  1714422271 (M 2147483647 (W 4294967293 [113] L) (W 4294967293 [113] L)) (M 2147483647 (D L) (D L))) (M
  1714422271 (M 2147483647 (W 4294967293 [113] L) (W 4294967293 [113] L)) (M 2147483647 (D L) (D L)))))))) (D (D
  (W 1023408097 [233] L))))) (M 70565413 (D (W 282261649 [9013] (W 564523297 [233] (W 1073733343 [149] (B
  1073733343 L L))))) (D (W 282261649 [9013] (W 564523297 [233] L))))) (W 63963007 [10177] (B 63963007 (D (B
  127926013 (W 255852025 [23087] (W 511704049 [839] L)) (W 255852025 [23087] (W 511704049 [839] L)))) (D (W
  255852025 [23087] (W 511704049 [839,2459,9013] L)))))) (M 35282707 (M 63963007 (M 70565413 (M 127926013 (W
  255852025 [229] (D (W 1023408097 [149,233] L))) (W 255852025 [229] (D L))) (M 127926013 (W 255852025 [229] (D
  L)) (W 255852025 [229] (D L)))) (M 70565413 (W 141130825 [229] (W 282261649 [9013] (W 564523297 [233] L))) (W
  141130825 [229] (W 282261649 [9013] L)))) (W 63963007 [10177] (B 63963007 (D (B 127926013 (W 255852025
  [229,23087] L) (W 255852025 [229,23087] L))) (D (W 255852025 [229,23087] L))))))))) (D (W 16777081 [1447] (D
  (M 35282707 (M 63963007 L L) (W 63963007 [10177] (B 63963007 L L))))))))) (M 3866623 (W 4194271 [317] (B
  4194271 (D (M 13393927 (W 26787853 [1447] (M 33554167 (M 63963007 (D (B 127926013 (D (W 428605663 [839] (B
  428605663 U (W 857211325 [233,6043] (M 1073733343 U (D (M 2147483647 U (D (D (M 16374529663 U (D (D (W
  130996237297 [811,21433] (W 261992474593 [223] (M 274842779647 (D L) (D L)))))))))))))))) (D (W 428605663
  [839] (B 428605663 (W 857211325 [233,6043] (M 1073733343 (M 2046816223 (M 2147483647 (D (W 8589934585 [9241]
  L)) (D L)) (M 2147483647 (D (W 8589934585 [9241] L)) (D L))) (M 2046816223 (M 2147483647 (D L) (D L)) (M
  2147483647 (D L) (D L))))) (W 857211325 [233,6043] (M 1073733343 (M 2046816223 (M 2147483647 (D L) (D L)) (M
  2147483647 (D L) (D L))) (M 2046816223 (M 2147483647 (D L) (D L)) L)))))))) (D (D (W 428605663 [839,9013] (B
  428605663 (W 857211325 [233,6043] L) (W 857211325 [233,6043] L)))))) (M 63963007 (D (B 127926013 (W 255852025
  [229] (W 428605663 [839] (B 428605663 (W 857211325 [233,6043] L) (W 857211325 [233,6043] L)))) (W 255852025
  [229] (W 428605663 [839] (B 428605663 (W 857211325 [233,6043] L) L))))) (D (W 255852025 [229] (W 428605663
  [839,9013] (B 428605663 L L))))))) (W 26787853 [113,1447] (M 33554167 (M 63963007 (D (B 127926013 (M 151895047
  (D L) (D L)) (M 151895047 (D L) (D L)))) (D (M 151895047 (W 303790093 [9013] L) (W 303790093 [9013] L)))) (M
  63963007 (D (B 127926013 (W 151895047 [229] (B 151895047 (D L) (D L))) (W 151895047 [229] (B 151895047 L (D
  L))))) (D (W 151895047 [229] (B 151895047 L L)))))))) (D (M 13393927 (W 26787853 [1447] (D (M 63963007 L L)))
  (W 26787853 [113,1447] (M 33292033 (M 63963007 L L) (M 63963007 L L))))))) (W 4194271 [317] (B 4194271 (D (M
  13393927 (W 26787853 [1447] (M 33554167 (M 35282707 (M 63963007 L L) (W 63963007 [10177] (B 63963007 L L))) (M
  35282707 (M 63963007 L L) (W 63963007 [10177] (B 63963007 L L))))) (W 26787853 [113,1447] (M 33554167 (M
  35282707 (M 63963007 L L) (M 49779007 L (W 63963007 [10177] (B 63963007 L L)))) (M 35282707 (M 63963007 L L)
  (M 49779007 L L)))))) (D (M 13393927 (W 26787853 [1447] (M 35282707 L L)) (W 26787853 [113,1447] (M 33292033 L
  L))))))))))) (M 524287 (D (B 1048573 U (D (M 3348481 (M 3866623 (W 4194271 [317] (B 4194271 U (W 8388541 [137]
  (D (M 16777183 (W 33554365 [761] (M 63963007 U (M 67108351 U (D (W 268433401 [9013] (W 536866801
  [839,5197,6043] (W 1073733601 [233] (W 1714422271 [8941] (B 1714422271 (M 2147483647 (W 4294967293 [113,76831]
  L) (W 4294967293 [113,76831] L)) (M 2147483647 (W 4294967293 [76831] L) (W 4294967293 [76831] L))))))))))) (W
  33554365 [761] (M 63963007 (M 67108351 (M 127926013 (D (W 511704049 [839,6043] (W 536866807 [5197] (B
  536866807 (W 1073733613 [233] L) (W 1073733613 [233] L))))) (D (W 511704049 [839,6043] L))) (M 127926013 (D (W
  511704049 [839,6043] L)) (D (W 511704049 [839,6043] L)))) (M 67108351 (D (W 268433401 [9013] (W 536866801
  [839,5197,6043] L))) (D (W 268433401 [9013] L)))))))))) (W 4194271 [317] (B 4194271 (W 8388541 [137] (D (M
  16777183 (W 33554167 [761] (B 33554167 U (M 35282707 (M 63963007 U (M 70565413 U (W 141130825 [229] (W
  282261649 [9013] (W 564523297 [233,5197] (D (M 1129046623 U (M 1714422271 U (M 2147483647 U (W 4294967293
  [76831] (D (D (W 34359738337 [131,557,33773] (D L)))))))))))))) (W 63963007 [10177] (B 63963007 (D (B
  127926013 (W 255852025 [229,23087] (W 511704049 [839] (W 1023408097 [103,233,5197] (M 1714422271 (M 2147483647
  (M 2258093311 (W 4516186621 [113,9241] (D L)) (W 4516186621 [113,2851,9241] (D L))) (M 2258093311 (W
  4516186621 [113] L) (W 4516186621 [113,2851] L))) (M 2147483647 (M 2258093311 (W 4516186621 [9241] L) (W
  4516186621 [2851,9241] L)) (M 2258093311 (D L) (W 4516186621 [2851] L))))))) (W 255852025 [229,23087] (W
  511704049 [839] (W 1023408097 [103,233,5197] (M 1714422271 L L)))))) (D (W 255852025 [229,23087] (W 511704049
  [839,2459,9013] (W 1023408097 [103,233,5197] L))))))))) (W 33554167 [761] (B 33554167 (M 35282707 (M 63963007
  (M 70565413 (M 127926013 U (D (D (W 1023408097 [149,233,5197] (M 1073733343 U (M 1714422271 U (M 2046816223 U
  (M 2147483647 U (D (D (W 17179869169 [13297] (W 34359738337 [131,482093] (W 68719476673 [20897] L)))))))))))))
  (M 127926013 (D (D (W 1023408097 [233,5197] (M 1073733343 (M 1129046623 (M 1714422271 (M 2147483647 (W
  4294967293 [113] (W 8589934585 [9241] L)) (W 4294967293 [113] L)) (M 2147483647 (D L) (D L))) (M 1714422271 (M
  2147483647 (W 4294967293 [113] L) (W 4294967293 [113] L)) (M 2147483647 (D L) (D L)))) (M 1129046623 (M
  1714422271 (M 2147483647 (W 4294967293 [113] L) (W 4294967293 [113] L)) (M 2147483647 (D L) (D L))) (M
  1714422271 (M 2147483647 (W 4294967293 [113] L) (W 4294967293 [113] L)) (M 2147483647 (D L) (D L)))))))) (D (D
  (W 1023408097 [233,5197] (M 1073733343 (M 1129046623 (M 1714422271 L L) (M 1714422271 L L)) (M 1129046623 (M
  1714422271 L L) L))))))) (M 70565413 (D (W 282261649 [9013] (W 564523297 [233,5197] (W 1073733343 [149] (B
  1073733343 L L))))) (D (W 282261649 [9013] (W 564523297 [233,5197] L))))) (W 63963007 [10177] (B 63963007 (M
  123731731 (M 127926013 (D (W 511704049 [839] (W 1023408097 [233,5197,26321] L))) (D (W 511704049 [839] L))) (M
  127926013 (W 255852025 [23087] (W 511704049 [839] (W 1023408097 [103,233,5197] L))) (W 255852025 [23087] (W
  511704049 [839] L)))) (M 123731731 (D (W 494926921 [839,9013] L)) (W 247463461 [23087] (W 494926921
  [839,2459,9013] L)))))) (M 35282707 (M 63963007 (M 70565413 (M 127926013 (W 255852025 [229] (D (W 1023408097
  [149,233,5197] L))) (W 255852025 [229] (D (W 1023408097 [149,233,5197] L)))) (M 127926013 (W 255852025 [229]
  (D L)) (W 255852025 [229] (D L)))) (M 70565413 (W 141130825 [229] (W 282261649 [9013] (W 564523297 [233,5197]
  L))) (W 141130825 [229] (W 282261649 [9013] L)))) (W 63963007 [10177] (B 63963007 (M 123731731 (M 127926013 (W
  255852025 [229] (W 511704049 [839] L)) (W 255852025 [229] L)) (M 127926013 (W 255852025 [229,23087] (W
  511704049 [839] L)) (W 255852025 [229,23087] L))) (M 123731731 (W 247463461 [229] L) (W 247463461 [229,23087]
  L)))))))))) (W 8388541 [137] (D (M 16777183 (W 33554365 [761] (M 35282707 (M 63963007 (M 67108351 (M 70565413
  (M 127926013 L L) (M 127926013 L L)) (M 70565413 (M 127926013 L L) (M 127926013 L L))) (M 67108351 (M 70565413
  (D L) (D L)) L)) (W 63963007 [10177] (B 63963007 (M 67108351 (M 127926013 L L) (M 127926013 L L)) (M 67108351
  (D L) (D L)))))) (W 33554365 [761] (M 35282707 (M 63963007 L L) (W 63963007 [10177] (B 63963007 L L))))))))))
  (M 3866623 (W 4194271 [317] (B 4194271 (W 8388541 [137] (M 13393927 (M 16777183 U (W 33554167 [761] (B
  33554167 (M 63963007 (D (B 127926013 (D (W 428605663 [839] (B 428605663 U (W 857211325 [233,5197,6043] (M
  1073733343 U (D (M 2147483647 U (D (D (M 16374529663 (D (W 65498118649 [131] (W 130996237297 [811,20897,21433]
  L))) (D (W 65498118649 [131] L)))))))))))) (D (W 428605663 [839] (B 428605663 (W 857211325 [233,5197,6043] (M
  1073733343 (M 2046816223 (M 2147483647 (D (W 8589934585 [9241] L)) (D L)) (M 2147483647 (D (W 8589934585
  [9241] L)) (D L))) (M 2046816223 (M 2147483647 (D L) (D L)) (M 2147483647 (D L) (D L))))) (W 857211325
  [233,5197,6043] (M 1073733343 (M 2046816223 (M 2147483647 (D L) (D L)) (M 2147483647 (D L) (D L))) (M
  2046816223 (M 2147483647 (D L) (D L)) (M 2147483647 (D L) (D L)))))))))) (D (D (W 428605663 [839,9013] (B
  428605663 (W 857211325 [233,5197,6043] L) (W 857211325 [233,5197,6043] L)))))) (M 63963007 (D (B 127926013 (W
  255852025 [229] (W 428605663 [839] (B 428605663 (W 857211325 [233,5197,6043] L) (W 857211325 [233,5197,6043]
  L)))) (W 255852025 [229] (W 428605663 [839] (B 428605663 (W 857211325 [233,5197,6043] L) (W 857211325
  [233,5197,6043] L)))))) (D (W 255852025 [229] (W 428605663 [839,9013] (B 428605663 L L)))))))) (W 16777183
  [113] (B 16777183 (W 33554167 [761] (B 33554167 (M 63963007 (D (B 127926013 (M 151895047 (D (W 607580185
  [233,5197,6043] (M 1073733343 (D (M 2147483647 (D L) (D L))) (D L)))) (D (W 607580185 [233,839,5197,6043] (M
  1073733343 (D L) (D L))))) (M 151895047 (D (W 607580185 [233,5197,6043] (M 1073733343 (M 2046816223 L L) (M
  2046816223 L L)))) (D (W 607580185 [233,839,5197,6043] (M 1073733343 L L)))))) (D (M 151895047 (W 303790093
  [9013] (W 607580185 [233,5197,6043] L)) (W 303790093 [9013] (W 607580185 [233,839,5197,6043] L))))) (M
  63963007 (D (B 127926013 (W 151895047 [229] (B 151895047 (D (W 607580185 [233,5197,6043] L)) (D (W 607580185
  [233,839,5197,6043] L)))) (W 151895047 [229] (B 151895047 (D (W 607580185 [233,5197,6043] L)) (D (W 607580185
  [233,839,5197,6043] L)))))) (D (W 151895047 [229] (B 151895047 (W 303790093 [9013] L) (W 303790093 [9013]
  L))))))) (W 33554167 [761] (B 33554167 (M 63963007 (D (B 127926013 (W 151895047 [109] (B 151895047 (D L) (D
  L))) (W 151895047 [109] (B 151895047 (D L) (D L))))) (D (W 151895047 [109] (B 151895047 (W 303790093 [9013] L)
  (W 303790093 [9013] L))))) (M 63963007 (D (B 127926013 (W 151895047 [109,229] (B 151895047 (D L) (D L))) (W
  151895047 [109,229] (B 151895047 (D L) (D L))))) (D (W 151895047 [109,229] (B 151895047 L (W 303790093 [9013]
  L))))))))))) (W 8388541 [137] (M 13393927 (M 16777183 (W 33554365 [761] (M 63963007 (M 67108351 (M 127926013 L
  L) (M 127926013 L L)) (M 67108351 (D L) (D L)))) (W 33554365 [761] (M 63963007 (M 67108351 (M 127926013 L L)
  L) L))) (W 16777183 [113] (B 16777183 (M 33292033 (W 63963007 [761] (B 63963007 (D L) (D L))) (W 63963007
  [761] (B 63963007 (M 67108351 (M 127926013 L L) (M 127926013 L L)) (M 67108351 (D L) L)))) (M 33292033 (W
  63963007 [761] (B 63963007 L L)) (W 63963007 [761] (B 63963007 L L))))))))) (W 4194271 [317] (B 4194271 (W
  8388541 [137] (M 13393927 (M 16777183 (W 33554167 [761] (B 33554167 (M 35282707 (M 63963007 (M 70565413 (M
  127926013 L L) (M 127926013 L L)) (M 70565413 (D L) (D L))) (W 63963007 [10177] (B 63963007 (D L) (D L)))) (M
  35282707 (M 63963007 (M 70565413 (M 127926013 L L) (M 127926013 L L)) (M 70565413 (W 141130825 [229] L) (W
  141130825 [229] L))) (W 63963007 [10177] (B 63963007 (D L) (D L)))))) (W 33554167 [761] (B 33554167 (M
  35282707 (M 63963007 (M 70565413 (M 127926013 L L) L) L) (W 63963007 [10177] (B 63963007 (M 123731731 L L)
  L))) (M 35282707 (M 63963007 L L) (W 63963007 [10177] (B 63963007 L L)))))) (W 16777183 [113] (B 16777183 (W
  33554167 [761] (B 33554167 (M 35282707 (M 63963007 (M 70565413 (M 127926013 L L) (M 127926013 L L)) (M
  70565413 (D L) L)) (M 49779007 (M 63963007 (W 127926013 [2699] L) (W 127926013 [2699] L)) (W 63963007 [10177]
  (B 63963007 (W 127926013 [11113] L) (W 127926013 [11113] L))))) (M 35282707 (M 63963007 L L) (M 49779007 (M
  63963007 L L) (W 63963007 [10177] (B 63963007 (W 127926013 [11113] L) L)))))) (W 33554167 [761] (B 33554167 (M
  35282707 (M 63963007 L L) (M 49779007 (M 63963007 L L) (W 63963007 [10177] (B 63963007 L L)))) (M 35282707 (M
  63963007 L L) (M 49779007 L (W 63963007 [10177] (B 63963007 L L)))))))))) (W 8388541 [137] (M 13393927 (M
  16777183 (W 33554365 [761] (M 35282707 L (W 63963007 [10177] (B 63963007 L L)))) (W 33554365 [761] L)) (W
  16777183 [113] (B 16777183 (M 33292033 (W 35282707 [761] (B 35282707 L L)) (W 35282707 [761] (B 35282707 L (M
  49779007 L L)))) (M 33292033 L L)))))))))))) (D (D (M 3348481 (M 3866623 (W 4194271 [317] (B 4194271 (W
  8388541 [137] (D L)) (W 8388541 [137] L))) (W 4194271 [317] (B 4194271 (W 8388541 [137] L) (W 8388541 [137]
  L)))) (M 3866623 (W 4194271 [317] (B 4194271 (W 8388541 [137] (M 13393927 L L)) (W 8388541 [137] L))) (W
  4194271 [317] (B 4194271 (W 8388541 [137] L) (W 8388541 [137] L))))))))
set_option maxHeartbeats 20000000 in
private theorem hc_19 : chk c_19 [499711,262111,149503,131071,13183,8191,127,103,73,61,37,31,19,13,7,59,313,157,79,3] [241663,74167,31231,18541,16381,15493,9343,1951,823,487,5] 499711 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_20 : T :=
  W 1048573 [241] (B 1048573 U (M 1828291 (D (M 4194271 U (D (W 16777081 [1447] (M 16777183 (D (M 58505311 (M
  67108351 (D (D L)) (D (D L))) (M 67108351 (D (M 234021247 L L)) (D (M 234021247 L L))))) (D (M 58505311 (M
  67108351 (D L) (D L)) (M 67108351 (D L) (D L))))))))) (W 3348481 [991] (B 3348481 (M 3866623 (M 4194271 U (M
  7995391 (D (B 15990781 U (W 16777183 [1447] (B 16777183 U (D (W 67108351 [619] (B 67108351 (D (M 255852511 (W
  511705021 [839,6043] (B 511705021 (M 536866807 (W 1023410041 [233] (B 1023410041 (M 1714422271 L L) (M
  1714422271 L L))) (W 1023410041 [233] (B 1023410041 (M 1714422271 L L) (M 1714422271 L L)))) (M 536866807 (W
  1073733613 [233] (M 1714422271 L L)) (W 1073733613 [233] L)))) (W 511705021 [839,6043] (M 536866807 (W
  1073733613 [233] L) (W 1073733613 [233] L))))) (D (M 255852511 (W 511705021 [839,6043] (B 511705021 (W
  1023410041 [233] L) (W 1023410041 [233] L))) (W 511705021 [839,6043] L)))))))))) (W 15990781 [223] (W 16777183
  [1447] (B 16777183 (M 31981567 (D (M 67108351 (D (D (W 536866801 [839,6043] L))) (D (D L)))) (D (M 67108351 (M
  72957463 (D (D L)) (D (W 291829849 [4861] L))) (M 72957463 (D (D L)) (D (W 255850591 [4861] (B 255850591 L
  L))))))) (M 31981567 (D (M 67108351 (D (D L)) (D (D L)))) (D (M 67108351 (M 72957463 (D L) (D L)) (M 72957463
  (D L) (D L)))))))))) (M 4194271 (M 7995391 (D (B 15990781 U (W 16777183 [1447] (B 16777183 U (M 33554167 (M
  35282707 U (W 70565413 [619,10177] (M 123731731 (D (M 255852511 (W 511705021 [839] (B 511705021 (W 1023410041
  [233,26321] (B 1023410041 (M 1073733343 (M 1714422271 L L) (M 1714422271 L L)) (M 1073733343 (M 1714422271 L
  L) (M 1714422271 L L)))) (W 1023410041 [233,26321] (M 1073733343 (M 1714422271 L L) (M 1714422271 L L))))) (W
  511705021 [839] (W 1023410041 [233,26321] L)))) (W 247463461 [23087] (M 255852511 (W 511705021 [839] (B
  511705021 (W 1023410041 [103,233] L) (W 1023410041 [103,233] L))) (W 511705021 [839] (W 1023410041 [103,233]
  L))))))) (M 35282707 (W 70565413 [619] (B 70565413 (W 141130825 [229] (M 255852511 (D (B 511705021 (W
  1023410041 [149,233] (B 1023410041 (M 1714422271 (M 2147483647 (W 4294967293 [113] L) (W 4294967293 [113] L))
  (M 2147483647 (D L) (D L))) (M 1714422271 (M 2147483647 (W 4294967293 [113,3833] L) L) (M 2147483647 (W
  4294967293 [3833] L) L)))) (W 1023410041 [149,233] (M 1714422271 L L)))) (D (W 1023410041 [149,233] (M
  1714422271 L L))))) (W 141130825 [229] (M 255852511 (D (B 511705021 (W 1023410041 [233] L) (W 1023410041 [233]
  L))) (D (W 1023410041 [233] L)))))) (W 70565413 [619,10177] (M 123731731 (W 247463461 [229] (M 255852511 (W
  511705021 [839] L) (W 511705021 [839] L))) (W 247463461 [229,23087] (M 255852511 (W 511705021 [839] L) (W
  511705021 [839] L))))))))))) (D (W 16777183 [1447] (B 16777183 (M 31981567 (M 33554167 (M 35282707 (D (B
  70565413 (D (D (W 564523297 [233] (W 1073733343 [149] (B 1073733343 L L))))) (D (D (W 564523297 [233] L)))))
  (W 70565413 [10177] (D (W 282261649 [23087] (W 564523297 [233,839] L))))) (M 35282707 (D (B 70565413 (W
  141130825 [229] (D (W 564523297 [233] L))) (W 141130825 [229] (D L)))) (W 70565413 [10177] (W 141130825 [229]
  (W 282261649 [23087] L))))) (M 33554167 (M 35282707 (D (B 70565413 (D (W 282261649 [4861] (M 408514681 L L)))
  (D (W 282261649 [4861] L)))) (W 70565413 [10177] (M 72957463 (D (D L)) (W 145914925 [23087] (W 291829849
  [257,4861] L))))) (M 35282707 (D (B 70565413 (W 141130825 [229] (W 282261649 [4861] L)) (W 141130825 [229] (W
  282261649 [4861] L)))) (W 70565413 [10177] (M 72957463 (W 145914925 [229] (D L)) (W 145914925 [229,23087] (W
  291829849 [257,4861] L))))))) (M 31981567 (M 33554167 (M 35282707 (D (B 70565413 (D (D L)) (D (D L)))) (W
  70565413 [10177] (M 123731731 (D L) (W 247463461 [23087] L)))) (M 35282707 (D (B 70565413 (W 141130825 [229]
  (D L)) (W 141130825 [229] L))) (W 70565413 [10177] (M 123731731 L L)))) (M 33554167 (M 35282707 (D (B 70565413
  (D (W 282261649 [4861] L)) (D L))) (W 70565413 [10177] (M 72957463 (M 123731731 L L) (M 123731731 L L)))) (M
  35282707 (D (B 70565413 (W 141130825 [229] L) (W 141130825 [229] L))) (W 70565413 [10177] (M 72957463 (M
  123731731 L L) (M 123731731 L L)))))))))) (M 7995391 (D (B 15990781 (W 16777183 [1447] (B 16777183 (W 33554365
  [467] (M 35282707 (M 67108351 (M 70565413 (D L) (D L)) (M 70565413 (D L) (D L))) (W 67108351 [10177] (B
  67108351 (D L) (D L))))) (W 33554365 [467] (M 35282707 (M 67108351 (M 70565413 (D L) (D L)) (M 70565413 (D L)
  (D L))) (W 67108351 [10177] (B 67108351 (M 123731731 L L) (M 123731731 L L))))))) (W 16777183 [1447] (B
  16777183 (D (M 35282707 (W 67108351 [619] (B 67108351 (M 70565413 (D L) (D L)) (M 70565413 (D L) (D L)))) (W
  67108351 [619,10177] (B 67108351 (D L) (D L))))) (D (M 35282707 (W 67108351 [619] (B 67108351 L L)) (W
  67108351 [619,10177] (B 67108351 L L)))))))) (W 15990781 [223] (W 16777183 [1447] (B 16777183 (M 31981567 (M
  35282707 (M 67108351 L L) (W 67108351 [10177] (B 67108351 L L))) (M 35282707 (M 67108351 L L) (W 67108351
  [10177] (B 67108351 L L)))) (M 31981567 (M 35282707 (M 67108351 L L) (W 67108351 [10177] (B 67108351 L L))) (M
  35282707 (M 67108351 L L) (W 67108351 [10177] (B 67108351 L L)))))))))) (M 3866623 (M 4194271 (M 6433303 (D (W
  16777183 [113,1447] (B 16777183 (M 33554167 U (W 67108333 [271] (D (W 151895047 [229] (B 151895047 (D (W
  607580185 [233,6043] (D (M 2147483647 U (D (D (D (W 34359738337 [33773] (D (W 137437872127 [811,290141] (B
  137437872127 L L))))))))))) (D (W 607580185 [233,839,6043] (D (M 1634058961 (M 2147483647 (W 4294967293
  [331553] L) (W 4294967293 [331553] L)) (M 2130434143 (M 2147483647 (D L) (D L)) (M 2147483647 (W 4261412863
  [3931] (B 4261412863 L L)) (W 4261412863 [3931] (B 4261412863 L L))))))))))))) (M 33554167 (W 67108333 [271]
  (W 134216665 [109] (M 151895047 (D (W 607580185 [233,6043] L)) (D (W 607580185 [233,839,6043] L))))) (W
  67108333 [271] (W 134216665 [109] (W 151895047 [229] (B 151895047 (D L) (D L))))))))) (M 7995391 (M 13393927
  (M 15990781 U (W 16777183 [1447] (B 16777183 U (M 33554167 U (W 67108333 [619] (D (W 255852511 [229] (B
  255852511 (W 428605663 [839] (B 428605663 (W 511705021 [6043] (B 511705021 (W 1023410041 [233] (B 1023410041
  (D L) (D L))) (W 1023410041 [233] (D L)))) (W 511705021 [6043] (B 511705021 (W 1023410041 [233] (B 1023410041
  (D L) (D L))) (W 1023410041 [233] L))))) (W 428605663 [839] (B 428605663 (W 857211325 [233,6043] (D L)) (W
  857211325 [233,6043] L))))))))))) (M 15990781 (W 16777183 [113,1447] (B 16777183 U (W 33554167 [467] (B
  33554167 (D (W 134216665 [109] (M 151895047 U (D (W 607580185 [233,839,6043] (M 1073733343 (M 2130434143 (M
  2147483647 (D (W 8589934585 [9241,275399] L)) (D (W 8589934585 [275399] L))) (M 2147483647 (M 4061658373 (W
  8123316745 [9241,275399] L) (M 4261412863 (W 8522825725 [9241,275399] L) (W 8522825725 [9241,275399] L))) (M
  4061658373 (W 8123316745 [275399] L) (M 4261412863 (W 8522825725 [275399] L) (W 8522825725 [275399] L))))) (M
  2130434143 (M 2147483647 (D (W 8589934585 [9241,275399] L)) (D (W 8589934585 [275399] L))) (M 2147483647 (M
  4061658373 (W 8123316745 [9241,275399] L) (M 4261412863 (W 8522825725 [9241,275399] L) (W 8522758417
  [9241,275399] (B 8522758417 L L)))) (M 4061658373 (W 8123316745 [275399] L) (M 4261412863 (W 8522825725
  [275399] L) (W 8522758417 [275399] (B 8522758417 L L)))))))))))) (D (W 134216665 [109] (W 151895047 [229] (B
  151895047 (D (W 607580185 [233,6043] (D L))) (D (W 607580185 [233,839,6043] L)))))))))) (W 16777183 [113,1447]
  (B 16777183 (M 33554167 (W 67108333 [619] (D (M 151895047 (M 255852511 U (W 511705021 [6043] (W 1023410041
  [233] (M 1073733343 U (D (M 2147483647 (W 4294967293 [101] (W 8589934585 [9241,275399] (M 16374560767 (D (W
  55286443543 [2389,33773] (B 55286443543 (W 110572887085 [290141] L) (W 110572887085 [290141] L)))) (D (W
  55286443543 [33773] (B 55286443543 (W 110572887085 [290141] L) (W 110572887085 [290141] L))))))) (W 4294967293
  [101] (W 8589934585 [275399] (M 16374560767 (D L) (D L)))))))))) (M 255852511 (W 511705021 [839,6043] (B
  511705021 (W 1023410041 [233] (B 1023410041 (M 1073733343 U (M 2130434143 U (M 2147483647 U (W 4261412863
  [3931] (B 4261412863 (W 8522825725 [275399] (D (M 32749121311 (W 55286443543 [33773] (B 55286443543 (D L) (D
  L))) (W 55286443543 [33773] (B 55286443543 (D L) (D L)))))) (W 8522758417 [275399] (B 8522758417 (D (M
  32749121311 (W 55286443543 [33773] (B 55286443543 (D L) (D L))) (W 55286443543 [33773] (B 55286443543 L L))))
  (W 17045516833 [229,14813] (M 32749121311 (W 55286443543 [157,3499,33773,74887] (B 55286443543 L L)) (W
  55286443543 [157,3499,33773,74887] (B 55286443543 L L))))))))))) (M 1073733343 (M 2130434143 (M 2147483647 U
  (W 4294967293 [3833] (W 8589934585 [275399] (W 17179869169 [193] (W 34359738337 [33773] (W 68719476673 [2143]
  (W 137438953345 [811] (W 261992970751 [223,8933] (B 261992970751 (D (D L)) (D (D L))))))))))) (M 2147483647 (W
  4261412863 [3833,3931] (B 4261412863 U (W 8522825725 [9241,275399] (W 17045651449 [229,14813] (D (W
  55286443543 [157,3499,33773] (B 55286443543 (W 110572887085 [163,2143] (W 221145774169 [223,811] (M
  251423293951 (M 261992970751 (W 523985941501 [109] (D (M 1254122061823 (W 2508244123645 [13367] (D L)) (W
  2508244123645 [13367] (M 5016478380097 L L))))) (W 523985941501 [109] (D (M 1254122061823 (W 2508244123645
  [13367] L) (W 2508244123645 [13367] L))))) (M 261992970751 (W 523985941501 [109] (D (W 1254122061823 [353,479]
  (B 1254122061823 (W 2508244123645 [13367] L) (W 2508244123645 [13367] L))))) (W 523985941501 [109] (D (W
  1254122061823 [353,479] (B 1254122061823 (W 2508244123645 [13367] L) (W 2508244123645 [13367] L))))))))) (W
  110572887085 [163,2143] (W 221145774169 [223,811] (M 251423293951 (W 261992970751 [8933] (B 261992970751 (M
  274842779647 (D (D L)) (D (M 884583096703 L L))) (M 274842779647 (D (D L)) (D (M 884583096703 L L))))) (W
  261992970751 [8933] (B 261992970751 (M 274842779647 (D (M 877784465407 L (W 1254122061823 [353,479] (B
  1254122061823 L L)))) (W 549685559293 [181] (M 877784465407 L L))) (M 274842779647 (D (M 877784465407 L L)) (W
  549685559293 [181] (M 877784465407 L L))))))))))))))) (W 4261412863 [3833,3931] (B 4261412863 (W 8522825725
  [275399] (D (D (W 55286443543 [33773] (B 55286443543 (W 110572887085 [2143] L) (W 110572887085 [2143] L))))))
  (W 8522825725 [275399] (W 17045651449 [229,14813] (D (W 55286443543 [157,3499,33773] (B 55286443543 L
  L))))))))) (M 2130434143 (M 2147483647 (W 4294967293 [3833] (W 8589934585 [9241,275399] (W 17179869169 [193]
  (W 34359738337 [33773] (W 68719476673 [2143] L))))) (W 4294967293 [3833] (W 8589934585 [275399] (W 17179869169
  [193] (W 34359738337 [33773] L))))) (M 2147483647 (W 4261412863 [3833,3931] (B 4261412863 (W 8522825725
  [9241,275399] (D (D L))) (W 8522758417 [9241,275399] (B 8522758417 (D (D L)) (W 17045516833 [229,14813] (D
  L)))))) (W 4261412863 [3833,3931] (B 4261412863 (W 8522825725 [275399] (D L)) (W 8522758417 [275399] (B
  8522758417 (D L) (W 17045516833 [229,14813] L)))))))))) (W 1023410041 [233] (M 1073733343 (M 2130434143 (M
  2147483647 (D (W 8589934585 [9241,14303,275399] (W 17179869169 [193] L))) (D (W 8589934585 [14303,275399] (W
  17179869169 [193] L)))) (M 2147483647 (W 4261412863 [3931] (B 4261412863 (W 8522825725 [9241,14303,275399] (D
  L)) (W 8522825725 [9241,14303,275399] (W 17045651449 [229,14813] L)))) (W 4261412863 [3931] (B 4261412863 (W
  8522825725 [14303,275399] (D L)) (W 8522825725 [14303,275399] L))))) (M 2130434143 (M 2147483647 (D (W
  8589934585 [9241,14303,275399] L)) (D (W 8589934585 [14303,275399] L))) (M 2147483647 (W 4261412863 [3931] (B
  4261412863 (W 8522825725 [9241,14303,275399] L) (W 8522758417 [9241,14303,275399] (B 8522758417 L L)))) (W
  4261412863 [3931] (B 4261412863 (W 8522825725 [14303,275399] L) (W 8522758417 [14303,275399] (B 8522758417 L
  L)))))))))) (W 511705021 [839,6043] (W 1023410041 [233] (M 1073733343 (M 2130434143 (M 2147483647 (W
  4294967293 [101] L) (W 4294967293 [101] L)) (M 2147483647 (W 4261412863 [101,3931] (B 4261412863 L L)) (W
  4261412863 [101,3931] (B 4261412863 L L)))) (M 2130434143 (M 2147483647 (W 4294967293 [101] L) (W 4294967293
  [101] L)) (M 2147483647 (W 4261412863 [101,3931] (B 4261412863 L L)) (W 4261412863 [101,3931] (B 4261412863 L
  L))))))))))) (W 67108333 [619] (D (W 151895047 [229] (B 151895047 (M 255852511 (W 511705021 [6043] (B
  511705021 (W 1023410041 [233] L) (W 1023410041 [233] L))) (W 511705021 [6043] (W 1023410041 [233] L))) (M
  255852511 (W 511705021 [839,6043] (B 511705021 (W 1023410041 [233] L) (W 1023410041 [233] L))) (W 511705021
  [839,6043] (W 1023410041 [233] L)))))))) (M 33554167 (W 67108333 [619] (W 134216665 [109] (M 151895047 (M
  255852511 (W 511705021 [6043] L) (W 511705021 [6043] L)) (M 255852511 (W 511705021 [839,6043] L) (W 511705021
  [839,6043] L))))) (W 67108333 [619] (W 134216665 [109] (W 151895047 [229] (B 151895047 (M 255852511 L L) (M
  255852511 L L)))))))))) (M 13393927 (W 16777183 [1447] (B 16777183 (M 31981567 (M 33554167 (D (D (D (W
  428605663 [839] (B 428605663 (W 857211325 [233,6043] L) (W 857211325 [233,6043] L)))))) (D (D (W 268433329
  [229] (W 428605663 [839] (B 428605663 L L)))))) (M 33554167 (D (M 72957463 (D (D (M 428605663 L L))) (D (W
  291829849 [4861] (W 428605663 [839] (B 428605663 L L)))))) (D (M 72957463 (W 145914925 [229] (D L)) (W
  145914925 [229] (W 291829849 [4861] L)))))) (M 31981567 (M 33554167 (D (D (D L))) (D (D (W 268433329 [229]
  L)))) (M 33554167 (D (M 72957463 (D (D L)) (D (W 291829849 [4861] L)))) (D (M 72957463 (W 145914925 [229] L)
  (W 145914925 [229] L))))))) (W 16777183 [113,1447] (B 16777183 (M 31981567 (M 33554167 (D (D (M 151895047 (D
  L) (D L)))) (D (D (W 151895047 [229] (B 151895047 L (D L)))))) (M 33554167 (M 63463423 (D (D L)) (M 72957463
  (D (D L)) (D (M 151895047 L L)))) (M 63463423 (D L) (M 72957463 (W 145914925 [229] L) (W 145914925 [229]
  L))))) (M 31981567 (M 33554167 (D (W 134216665 [109] L)) (D (W 134216665 [109] L))) (M 33554167 (M 63463423 (D
  L) (M 72957463 (W 145914925 [109] L) (W 145914925 [109] L))) (M 63463423 (D L) (M 72957463 (W 145914925
  [109,229] L) (W 145914925 [109,229] L)))))))))) (M 6433303 (D (W 16777183 [113,1447] (B 16777183 (M 33292033
  (W 66584065 [271] (D L)) (W 66584065 [271] (M 67108351 (D L) (D L)))) (M 33292033 (W 66584065 [271] L) (W
  66584065 [271] L))))) (M 7995391 (M 13393927 (M 15990781 (W 16777183 [1447] (B 16777183 (W 33554365 [467] (M
  67108351 (D (D L)) (D L))) (W 33554365 [467] (M 67108351 (D L) (D L))))) (W 16777183 [1447] (B 16777183 (D (W
  67108351 [619] (B 67108351 (D L) (D L)))) (D (W 67108351 [619] (B 67108351 (D L) (D L))))))) (M 15990781 (W
  16777183 [113,1447] (B 16777183 (W 33292033 [467] (B 33292033 (D (D L)) (D (M 67108351 (D L) (D L))))) (W
  33292033 [467] (B 33292033 (D (D L)) (D (M 67108351 (W 134216701 [109] L) (W 134216701 [109] L))))))) (W
  16777183 [113,1447] (B 16777183 (M 33292033 (W 66584065 [619] (D L)) (W 66584065 [619] (M 67108351 (D L) (D
  L)))) (M 33292033 (W 66584065 [619] L) (W 66584065 [619] L)))))) (M 13393927 (W 16777183 [223,1447] (B
  16777183 (M 31981567 (D L) (D L)) (M 31981567 (D L) (D L)))) (W 16777183 [113,223,1447] (B 16777183 (M
  31981567 (M 33292033 (D L) (D L)) (M 33292033 (D L) (M 63463423 L L))) (M 31981567 (M 33292033 (D L) (D L)) (M
  33292033 (D L) (M 63463423 L L))))))))) (M 4194271 (M 6433303 (D (W 16777183 [113,1447] (B 16777183 (M
  33554167 (M 35282707 (W 70565413 [271] (B 70565413 (D L) (D L))) (W 70565413 [271,10177] (W 141130825 [11113]
  L))) (M 35282707 (W 70565413 [271] L) (W 70565413 [271,10177] L))) (M 33554167 (M 35282707 (W 70565413 [271]
  L) (W 70565413 [271,10177] L)) (M 35282707 (W 70565413 [271] L) (W 70565413 [271,10177] L)))))) (M 7313167 (D
  (W 16777183 [1447] (B 16777183 (M 33554167 (D L) (D L)) (M 33554167 (D L) (D L))))) (M 7995391 (M 13393927 (M
  15990781 (W 16777183 [1447] (B 16777183 (W 33554167 [467] (B 33554167 (M 35282707 (D (B 70565413 (D (D L)) (D
  (D L)))) (W 70565413 [10177] (D L))) (M 35282707 (D (B 70565413 (W 141130825 [229] L) (W 141130825 [229] L)))
  (W 70565413 [10177] (W 141130825 [229] L))))) (W 33554167 [467] (B 33554167 (M 35282707 (D (B 70565413 (D L)
  (D L))) (W 70565413 [10177] (M 123731731 L L))) (M 35282707 (D (B 70565413 (W 141130825 [229] L) (W 141130825
  [229] L))) (W 70565413 [10177] (M 123731731 L L))))))) (W 16777183 [1447] (B 16777183 (M 33554167 (M 35282707
  (W 70565413 [619] (B 70565413 (D L) (D L))) (W 70565413 [619,10177] (D L))) (M 35282707 (W 70565413 [619] (B
  70565413 (W 141130825 [229] L) (W 141130825 [229] L))) (W 70565413 [619,10177] (W 141130825 [229] L)))) (M
  33554167 (M 35282707 (W 70565413 [619] (B 70565413 (D L) (D L))) (W 70565413 [619,10177] (M 123731731 L L)))
  (M 35282707 (W 70565413 [619] L) (W 70565413 [619,10177] L)))))) (M 15990781 (W 16777183 [113,1447] (B
  16777183 (W 33554167 [467] (B 33554167 (M 35282707 (D (B 70565413 (D L) (D L))) (M 49779007 (D L) (W 99558013
  [10177] L))) (M 35282707 (D (B 70565413 (W 141130825 [229] L) (W 141130825 [229] L))) (M 49779007 (D L) (W
  99558013 [10177] L))))) (W 33554167 [467] (B 33554167 (M 35282707 (D (B 70565413 (W 141130825 [109] L) (W
  141130825 [109] L))) (M 49779007 (D L) (W 99558013 [10177] L))) (M 35282707 (D L) (M 49779007 (D L) (W
  99558013 [10177] L))))))) (W 16777183 [113,1447] (B 16777183 (M 33554167 (M 35282707 (W 70565413 [619] (B
  70565413 (D L) (D L))) (M 49779007 (W 99558013 [619] L) (W 99558013 [619,10177] L))) (M 35282707 (W 70565413
  [619] L) (M 49779007 (W 99558013 [619] L) (W 99558013 [619,10177] L)))) (M 33554167 (M 35282707 (W 70565413
  [619] L) (M 49779007 (W 99558013 [619] L) (W 99558013 [619,10177] L))) (M 35282707 (W 70565413 [619] L) (M
  49779007 (W 99558013 [619] L) (W 99558013 [619,10177] L)))))))) (M 13393927 (W 16777183 [1447] (B 16777183 (M
  31981567 (M 33554167 (M 35282707 (D L) (W 70565413 [10177] L)) (M 35282707 (D L) (W 70565413 [10177] L))) (M
  33554167 (M 35282707 (D L) (W 70565413 [10177] L)) (M 35282707 (D L) (W 70565413 [10177] L)))) (M 31981567 (M
  33554167 (M 35282707 (D L) (W 70565413 [10177] L)) (M 35282707 (D L) (W 70565413 [10177] L))) (M 33554167 (M
  35282707 (D L) (W 70565413 [10177] L)) (M 35282707 (D L) (W 70565413 [10177] L)))))) (W 16777183 [113,1447] (B
  16777183 (M 31981567 (M 33554167 (M 35282707 (D L) (M 49779007 (D L) (W 99558013 [10177] L))) (M 35282707 (D
  L) (M 49779007 L (W 99558013 [10177] L)))) (M 33554167 (M 35282707 (M 63463423 L L) (M 49779007 L (W 63463423
  [10177] (B 63463423 L L)))) (M 35282707 (M 63463423 L L) (M 49779007 L L)))) (M 31981567 (M 33554167 (M
  35282707 (D L) (M 49779007 L L)) (M 35282707 (D L) (M 49779007 L L))) (M 33554167 (M 35282707 (M 63463423 L L)
  (M 49779007 L L)) (M 35282707 (M 63463423 L L) (M 49779007 L L)))))))))) (M 6433303 (D (W 16777183 [113,1447]
  (B 16777183 (M 33292033 (M 35282707 L L) (M 35282707 L (W 67108351 [271,10177] (B 67108351 L L)))) (M 33292033
  L L)))) (M 7313167 (D (W 16777183 [1447] (B 16777183 (D L) (D L)))) (M 7995391 (M 13393927 (M 15990781 (W
  16777183 [1447] (B 16777183 (W 33554365 [467] (M 35282707 (M 67108351 L L) (W 67108351 [10177] (B 67108351 L
  L)))) (W 33554365 [467] (M 35282707 (M 67108351 L L) (W 67108351 [10177] (B 67108351 L L)))))) (W 16777183
  [1447] (B 16777183 (D (M 35282707 (W 67108351 [619] (B 67108351 L L)) (W 67108351 [619,10177] (B 67108351 L
  L)))) (D (M 35282707 L L))))) (M 15990781 (W 16777183 [113,1447] (B 16777183 (W 33292033 [467] (B 33292033 (M
  35282707 (D L) (M 49779007 L L)) (M 35282707 (M 67108351 L L) (M 49779007 L L)))) (W 33292033 [467] (B
  33292033 (M 35282707 L (M 49779007 L L)) (M 35282707 (M 67108351 L L) (M 49779007 L L)))))) (W 16777183
  [113,1447] (B 16777183 (M 33292033 (M 35282707 L (M 49779007 L L)) (M 35282707 (W 67108351 [619] (B 67108351 L
  L)) (M 49779007 L L))) (M 33292033 L (M 35282707 L L)))))) (M 13393927 (W 16777183 [223,1447] (B 16777183 (M
  31981567 (M 35282707 L L) L) (M 31981567 L L))) (W 16777183 [113,223,1447] (B 16777183 (M 31981567 L L) (M
  31981567 L L)))))))))))))
set_option maxHeartbeats 20000000 in
private theorem hc_20 : chk c_20 [524287,524221,262111,149503,131071,13183,8191,127,103,73,61,37,31,19,13,7,59,313,157,79,3] [499711,241663,74167,31231,18541,16381,15493,9343,1951,823,487,5] 524287 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_21 : T :=
  W 1048573 [241] (M 1828291 (D (M 4194271 (D L) (D L))) (W 3348481 [991] (B 3348481 (M 3866623 (M 4194271 (M
  7995391 (D L) (D L)) (M 7995391 (D L) L)) (M 4194271 (M 7995391 (D L) L) (M 7995391 L L))) (M 3866623 (M
  4194271 (M 6433303 (D L) (M 7995391 (M 13393927 L L) (M 13393927 L L))) (M 6433303 (D L) (M 7995391 (M
  13393927 L L) L))) (M 4194271 (M 6433303 (D L) (M 7313167 L (M 7995391 L L))) (M 6433303 (D L) (M 7313167 L
  L)))))))
set_option maxHeartbeats 20000000 in
private theorem hc_21 : chk c_21 [524221,262111,149503,131071,13183,8191,127,103,73,61,37,31,19,13,7,59,313,157,79,3] [524287,499711,241663,74167,31231,18541,16381,15493,9343,1951,823,487,5] 524287 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_22 : T :=
  M 524287 (W 1048573 [241] (B 1048573 (M 1828291 (D (M 4194271 (W 8388541 [137] (D (W 33554161 [761] L))) (W
  8388541 [137] (D L)))) (W 3348481 [991] (B 3348481 (M 3866623 (M 4194271 (M 7995391 (W 15990781 [137] (B
  15990781 (D L) (D L))) (W 15990781 [137] (D L))) (M 7995391 (W 15990781 [137] (B 15990781 (D L) (D L))) (W
  15990781 [137,223] (D L)))) (M 4194271 (M 7995391 (W 15990781 [137] (B 15990781 (D L) (D L))) (W 15990781
  [137] L)) (M 7995391 (W 15990781 [137] L) (W 15990781 [137,223] L)))) (M 3866623 (M 4194271 (M 6433303 (W
  12866605 [137] (W 25733209 [113] L)) (M 7995391 (W 13393927 [137] (B 13393927 (M 15990781 (D L) (D L)) (M
  15990781 (W 31981561 [113] L) (W 31981561 [113] L)))) (W 13393927 [137] (B 13393927 (D L) (W 26787853 [113]
  L))))) (M 6433303 (W 12866605 [137] (W 25733209 [113] L)) (M 7995391 (W 13393927 [137] (B 13393927 (M 15990781
  L L) (M 15990781 (W 31981561 [113] L) L))) (W 13393927 [137] (B 13393927 (W 26787853 [223] L) (W 26787853
  [113,223] L)))))) (M 4194271 (M 6433303 (W 12866605 [137] (W 25733209 [113] L)) (M 7313167 (W 14626333 [137]
  L) (M 7995391 (W 13393927 [137] (B 13393927 (M 15990781 L L) (M 15990781 (W 31981561 [113] L) L))) (W 13393927
  [137] (B 13393927 L (W 26787853 [113] L)))))) (M 6433303 (W 12866605 [137] L) (M 7313167 (W 14626333 [137] L)
  (M 7995391 (W 13393927 [137] (B 13393927 L L)) (W 13393927 [137] (B 13393927 L L)))))))))) (M 1828291 (D (M
  4194271 (W 8388541 [137] (D L)) (W 8388541 [137] L))) (W 3348481 [991] (B 3348481 (M 3866623 (M 4194271 (M
  7995391 (W 15990781 [137] L) (W 15990781 [137] L)) (M 7995391 (W 15990781 [137] L) (W 15990781 [137,223] L)))
  (M 4194271 (M 7995391 (W 15990781 [137] L) (W 15990781 [137] L)) (M 7995391 (W 15990781 [137] L) L))) (M
  3866623 (M 4194271 (M 6433303 (W 12866605 [137] L) (M 7995391 (W 13393927 [137] (B 13393927 L L)) (W 13393927
  [137] (B 13393927 L L)))) (M 6433303 (W 12866605 [137] L) (M 7995391 (W 13393927 [137] (B 13393927 L L)) (W
  13393927 [137] (B 13393927 L L))))) (M 4194271 (M 6433303 (W 12866605 [137] L) (M 7313167 L (M 7995391 (W
  13393927 [137] (B 13393927 L L)) (W 13393927 [137] (B 13393927 L L))))) (M 6433303 (W 12866605 [137] L) (M
  7313167 L (M 7995391 (W 13393927 [137] (B 13393927 L L)) L)))))))))) (W 1048573 [241] (M 1828291 (D L) (W
  3348481 [991] (B 3348481 (M 3866623 (M 4194271 (M 7995391 L L) L) L) (M 3866623 (M 4194271 (M 6433303 L L) (M
  6433303 L L)) (M 4194271 L L))))))
set_option maxHeartbeats 20000000 in
private theorem hc_22 : chk c_22 [262111,149503,131071,13183,8191,127,103,73,61,37,31,19,13,7,59,313,157,79,3] [524221,499711,241663,74167,31231,18541,16381,15493,9343,1951,823,487,5] 524221 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_23 : T :=
  W 499711 [337] (B 499711 (M 524287 (M 1048447 (M 1048573 (M 2096893 (M 3348481 (M 3866623 (W 4194271 [317] (B
  4194271 (D (D L)) (D (D L)))) (W 4194271 [317] (B 4194271 (D (D L)) (D (D L))))) (M 3866623 (W 4194271 [317]
  (B 4194271 (D (M 13393927 L L)) (D (M 13393927 L L)))) (W 4194271 [317] (B 4194271 (D (M 13393927 L L)) (D (M
  13393927 L L)))))) (M 3348481 (M 3866623 (W 4194271 [317] (B 4194271 (D (D L)) (D (D L)))) (W 4194271 [317] (B
  4194271 (D (D L)) (D L)))) (M 3866623 (W 4194271 [317] (B 4194271 (D (M 13393927 L L)) (D (M 13393927 L L))))
  (W 4194271 [317] (B 4194271 (D (M 13393927 L L)) (D L)))))) (M 2096893 (M 3348481 (M 3866623 (W 4194271 [317]
  (B 4194271 (D L) (D L))) (W 4194271 [317] (B 4194271 (D L) (D L)))) (M 3866623 (W 4194271 [317] (B 4194271 (D
  L) (D L))) (W 4194271 [317] (B 4194271 (D L) (D L))))) (M 3348481 (M 3866623 (W 4194271 [317] (B 4194271 (D L)
  (D L))) (W 4194271 [317] (B 4194271 (D L) (D L)))) (M 3866623 (W 4194271 [317] (B 4194271 (D L) (D L))) (W
  4194271 [317] (B 4194271 (D L) (D L))))))) (M 1048573 (D (M 3348481 (M 3866623 (W 4194271 [317] (B 4194271 (D
  L) (D L))) (W 4194271 [317] (B 4194271 (D L) (D L)))) (M 3866623 (W 4194271 [317] (B 4194271 (D L) (D L))) (W
  4194271 [317] (B 4194271 (D L) (D L)))))) (D (M 3348481 (M 3866623 (W 4194271 [317] (B 4194271 (D L) (D L)))
  (W 4194271 [317] (B 4194271 (D L) (D L)))) (M 3866623 (W 4194271 [317] (B 4194271 (D L) (D L))) (W 4194271
  [317] (B 4194271 (D L) (D L)))))))) (M 1048447 (D (B 2096893 (M 3348481 (M 3866623 L L) (M 3866623 L L)) (M
  3348481 L L))) (D (M 3348481 L L)))) (M 524287 (W 1048447 [181,241] (B 1048447 (M 1048573 (M 1828291 (M
  2096893 (D (M 4194271 (D L) (D L))) (D L)) (W 2096893 [991] (B 2096893 (M 3348481 (M 3866623 (M 4194271 (M
  7995391 L L) (M 7995391 L L)) (M 4194271 (M 7995391 L L) (M 7995391 L L))) (M 3866623 (M 4194271 (M 6433303 L
  L) (M 6433303 L L)) (M 4194271 (M 6433303 L L) (M 6433303 L L)))) (M 3348481 (M 3866623 (M 4194271 (M 7995391
  L L) (M 7995391 L L)) (M 4194271 (M 7995391 L L) (M 7995391 L L))) (M 3866623 (M 4194271 (M 6433303 L L) (M
  6433303 L L)) (M 4194271 (M 6433303 L L) (M 6433303 L L))))))) (M 1828291 (M 2096893 (D L) (D L)) (W 2096893
  [991] (B 2096893 (M 3348481 (M 3866623 (M 4194271 (M 7995391 L L) L) L) (M 3866623 (M 4194271 (M 6433303 L L)
  (M 6433303 L L)) (M 4194271 L L))) (M 3348481 (M 3866623 L L) (M 3866623 L L)))))) (M 1048573 (M 1828291 (D L)
  (W 3348481 [991] (B 3348481 (M 3866623 L L) (M 3866623 L L)))) (M 1828291 (D L) (W 3348481 [991] (B 3348481 L
  L)))))) (W 1048447 [181,241] (B 1048447 (M 1828291 (M 2096893 (D L) L) (W 2096893 [991] (B 2096893 (M 3348481
  L L) (M 3348481 L L)))) (M 1828291 L (W 3348481 [991] (B 3348481 L L)))))))
set_option maxHeartbeats 20000000 in
private theorem hc_23 : chk c_23 [149503,131071,13183,8191,127,103,73,61,37,31,19,13,7,59,313,157,79,3] [262111,241663,74167,31231,18541,16381,15493,9343,1951,823,487,5] 262111 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_24 : T :=
  W 262111 [157] (B 262111 (W 499711 [241] (B 499711 (M 524221 (M 524287 (D (B 1048573 (W 2097145 [269,293,523]
  (M 3348481 (W 4194271 [317] (B 4194271 U (D (W 16777081 [1447] (D (M 38273023 U (M 63963007 (M 67108351 U (W
  127926013 [4987] (B 127926013 U (W 255852025 [1823] (D (W 612366631 [233,617] (B 612366631 U (W 1224733261
  [359,8941] (M 1714422271 U (M 1955512903 (M 2046816223 U (M 2147477503 U (M 2147483647 U (D (W 8589934585
  [1087301] (D (W 34359738337 [482093] (M 68718952447 (D (W 274842779647 [223] (B 274842779647 U (M 506802593797
  (D (W 2027210375185 [1423] (W 4054420750369 [13367,26627] (D (W 16217683001473 [431,1907377] (D (D L))))))) (M
  1013478556183 (D (W 4053914224729 [13367,26627] (D (W 8796067856383 [1907377] (B 8796067856383 (W
  17592135712765 [431] L) (W 17592135712765 [431] L)))))) (W 2026957112365 [1423] (W 4053914224729
  [13367,26627,31147] (D L)))))))) (D (W 274842779647 [223,1103] (B 274842779647 (M 506802593797 (D (M
  1099503239167 (D L) (D L))) (D (M 1099500093463 (D L) (M 1099503239167 (W 2199006478333 [31147] L) (W
  2199006478333 [31147] L))))) (M 506802593797 (D L) (M 1013478556183 L L))))))))))))) (M 2046816223 (M
  2147477503 U (M 2147483647 U (W 4294967293 [227] (W 8589934585 [1087301] (M 9032396287 U (W 18064792573 [277]
  (M 31288206463 (D (M 68718952447 U (D (W 274842779647 [223,1103,2383] (B 274842779647 (M 506802593797 (D (M
  1099503239167 (D (W 4191879624703 [13367] (B 4191879624703 (D (W 16767518498809 [431] L)) (D (W 16767518498809
  [431] L))))) (D (W 4191879624703 [13367] (B 4191879624703 (W 8383759249405 [311] L) (W 8383759249405 [311]
  L)))))) (D (M 1099500093463 (D (W 4191879624703 [13367] (B 4191879624703 (D L) (D L)))) (M 1099503239167 (W
  2199006478333 [31147] (W 4191879624703 [13367] (B 4191879624703 (D L) (D L)))) (W 2199006478333 [31147] (W
  4191879624703 [127,13367] (B 4191879624703 L L))))))) (M 506802593797 (D (W 1099503239167 [1423] (B
  1099503239167 (D (W 4191879624703 [13367] (B 4191879624703 L L))) (W 2199006478333 [6337] (W 4191879624703
  [13367] (B 4191879624703 L L)))))) (M 1013478556183 (M 1099500093463 (D L) (M 1099503239167 (D (W
  4191879624703 [13367] (B 4191879624703 L L))) (D L))) (W 1099500093463 [1423] (B 1099500093463 (D L) (M
  1099503239167 (W 2199006478333 [31147] (W 4191879624703 [13367] (B 4191879624703 L L))) (W 2199006478333
  [6337,31147] L))))))))))) (D (M 68718952447 (W 137437904893 [40177,127033] (W 274842779647 [127,223] (B
  274842779647 (M 438892101631 (M 506802593797 (D L) (W 1013605187593 [5407,18041] L)) (M 506802593797 (D L) (W
  1013605187593 [5407,18041] L))) (M 438892101631 (M 506802593797 (D L) (W 1013478556183 [5407,18041] (B
  1013478556183 L L))) (M 506802593797 (D L) (W 1013478556183 [5407,18041] (B 1013478556183 L L))))))) (W
  137437904893 [40177,127033] (W 274842779647 [127,223,1103] (B 274842779647 (W 438892101631 [12457] (B
  438892101631 (M 506802593797 L (W 1013605187593 [5407,18041] L)) (M 506802593797 L L))) (W 438892101631
  [12457] (B 438892101631 (M 506802593797 L L) (M 506802593797 L L))))))))))))))) (M 2147477503 (M 2147483647 U
  (W 4294967293 [227] (W 8589934585 [1087301] (M 9032396287 U (W 18064792573 [277,8731] (M 31288206463 (W
  62576412925 [482093] (M 68718952447 (D (W 274842779647 [223,2383] (B 274842779647 (W 549685559293 [1511] (D (D
  L))) (W 549685559293 [1511] (M 1013478556183 L L))))) (D (W 274842779647 [223,1103,2383] (B 274842779647 (W
  549685559293 [1511] (D L)) (W 549685559293 [1511] L)))))) (W 62576412925 [937,482093] (M 68718952447 (W
  137437904893 [40177,127033] (W 274842779647 [223] (B 274842779647 (W 438892101631 [1511,7949] (B 438892101631
  L L)) (W 438892101631 [1511,7949] (B 438892101631 L L))))) (W 137437904893 [40177,127033] (W 274842779647
  [223,1103] (B 274842779647 (W 438892101631 [1511,7949,12457] (B 438892101631 L L)) (W 438892101631
  [1511,7949,12457] (B 438892101631 L L))))))))))))) (M 2147483647 (W 4294967293 [227] (W 8589934585
  [9241,1087301] (M 9032396287 U (W 18064792573 [277,8731] (M 31288206463 (W 62576412925 [482093] (M 68718952447
  (D (W 274842779647 [223,2383] (B 274842779647 (M 506802593797 (D (D L)) (D (D L))) (M 506802593797 (D (W
  2027210375185 [1423] L)) (M 1013478556183 (D L) (W 2026957112365 [1423] L)))))) (D (W 274842779647
  [223,1103,2383] (B 274842779647 (M 506802593797 (D L) (D L)) (M 506802593797 (D L) (M 1013478556183 L L)))))))
  (W 62576412925 [937,482093] (M 68718952447 (W 137437904893 [40177,127033] (W 274842779647 [127,223] (B
  274842779647 (M 313532612461 (M 438892101631 (M 506802593797 L L) L) (M 438892101631 (M 506802593797 L L) (M
  506802593797 L L))) (M 313532612461 (M 438892101631 L L) (M 438892101631 L L))))) (W 137437904893
  [40177,127033] (W 274842779647 [127,223,1103] (B 274842779647 (W 313532612461 [12457] (B 313532612461 (M
  438892101631 L L) (M 438892101631 L L))) (W 313532612461 [12457] (B 313532612461 L (M 438892101631 L
  L))))))))))))) (W 4294967293 [227] (W 8589934585 [1087301] (M 9032396287 (D (W 36129585145 [113,482093] (M
  68718952447 L L))) (W 18064792573 [277,8731] (M 31288206463 (W 62576412925 [482093] L) (W 62576412925
  [937,482093] L))))))))))))))))))) (M 67108351 (D (W 268433401 [1823,9013] (W 536866801 [293] (M 536866807 U (W
  612366631 [233,617] (B 612366631 U (D (M 1714422271 (M 2147477503 (M 2147483647 U (W 4294967293
  [113,227,76831] (W 8589934585 [761,1087301] (M 9032396287 (D (W 36129585145 [113] (D (W 144518340577 [223] (W
  274842779647 [54493,100361] (B 274842779647 L L)))))) (W 18064792573 [277] (D (W 72259170289 [24109] (M
  74708793343 (W 149417586685 [223] L) (W 149417586685 [223,127033] L))))))))) (M 2147483647 (W 4294967293
  [113,227,76831] (W 8589934585 [761,9241,1087301] (M 9032396287 (D (W 36129585145 [113] (D (W 144518340577
  [223] (W 274842779647 [54493,100361] (B 274842779647 L L)))))) (W 18064792573 [277] (D (W 72259170289 [24109]
  (M 74708793343 (W 149417586685 [223] L) (W 149417586685 [223,127033] L)))))))) (W 4294967293 [113,227,76831]
  (W 8589934585 [761,1087301] (M 9032396287 (D (W 36129585145 [113] L)) (W 18064792573 [277] (D L))))))) (M
  1955512903 (M 2147477503 (M 2147483647 U (W 4294967293 [76831] (W 8589934585 [761,1087301] (D (D (D L)))))) (M
  2147483647 (W 4294967293 [76831] (W 8589934585 [761,9241,1087301] (D (D (D L))))) (W 4294967293 [76831] (W
  8589934585 [761,1087301] (D (D L)))))) (M 2147477503 (M 2147483647 (W 4294967293 [227,76831] (W 8589934585
  [761,9241,1087301] (M 9032396287 (D (W 36129585145 [113] (D (W 144518340577 [223,40177] L)))) (W 18064792573
  [277] (M 31288206463 (D L) (W 62576412925 [24109] L)))))) (W 4294967293 [227,76831] (W 8589934585
  [761,1087301] (M 9032396287 (D (W 36129585145 [113] L)) (W 18064792573 [277] (M 31288206463 L L)))))) (M
  2147483647 (W 4294967293 [227,76831] (W 8589934585 [761,9241,1087301] (M 9032396287 (D (W 36129585145 [113]
  L)) (W 18064792573 [277] (M 31288206463 L L))))) (W 4294967293 [227,76831] (W 8589934585 [761,1087301] (M
  9032396287 (D L) (W 18064792573 [277] L))))))))))))))) (W 134216701 [4987] (W 268433401 [1823,9013] (W
  536866801 [293] (W 612366631 [233,617] (B 612366631 (W 1224733261 [8941] L) (W 1224733261 [359,8941]
  L)))))))))))))) (W 4194271 [317] (B 4194271 (D (M 13393927 (W 26787853 [1447] (M 33554167 U (M 38273023 U (M
  63963007 U (D (W 255852025 [229,1823] (W 428605663 [293,9013] (B 428605663 U (W 612366631 [233,617] (B
  612366631 (D (M 2147483647 U (W 4294967293 [76831] (W 8589934585 [1087301] (D (D (D (W 137437872127 [21433] (B
  137437872127 (W 274842779647 [223,54493] (B 274842779647 L L)) (W 274842779647 [223,54493] (B 274842779647 L
  L))))))))))) (D (W 2147477503 [29209] (B 2147477503 (M 2147483647 (W 4294967293 [227,6199,76831] (W 8589934585
  [311,9241,1087301] (M 9032396287 (D (W 36129585145 [113] L)) (W 18064792573 [277] (M 31288213471 L L))))) (W
  4294967293 [227,6199,76831] (W 8589934585 [311,1087301] (M 9032396287 (D L) (W 18064792573 [277] L))))) (M
  2147483647 (W 4294967293 [227,6199,76831] (W 8589934585 [311,9241,1087301] (M 9032396287 (D L) (W 18064792573
  [277] L)))) (W 4294967293 [227,6199,76831] (W 8589934585 [311,1087301] (M 9032396287 (D L) (W 18064792573
  [277] L)))))))))))))))))) (W 26787853 [113,1447] (M 30795487 (M 33554167 (M 61590973 U (M 63963007 U (D (D (W
  511704049 [131,9013] (W 1023408097 [233] (M 1073733343 (M 2130434143 L L) (M 2130434143 L L)))))))) (M
  61590973 (M 63963007 (D (B 127926013 (W 255852025 [229] (W 492727783 [131] (B 492727783 (W 985455565 [233] (D
  (M 2130434143 (M 2147477503 (M 2147483647 (W 4294967293 [109] (W 8589934585 [9241,1087301] (M 16374529663 (W
  32749059325 [193] L) (W 32749059325 [193] L)))) (W 4294967293 [109] (W 8589934585 [1087301] (M 16374529663 L
  L)))) (M 2147483647 (W 4294967293 [109] (W 8589934585 [9241,1087301] (M 16374529663 L L))) (W 4294967293 [109]
  (W 8589934585 [1087301] (M 16374529663 L L))))) (M 2147477503 (M 2147483647 (W 4261412863 [109,197] (B
  4261412863 (W 8522825725 [9241,1087301] (M 16374529663 (D L) (D L))) (W 8522825725 [9241,1087301] (M
  16374529663 (W 32749059325 [131] L) L)))) (W 4261412863 [109,197] (B 4261412863 (W 8522825725 [1087301] (M
  16374529663 L L)) (W 8522825725 [1087301] (M 16374529663 L L))))) (M 2147483647 (W 4261412863 [109,197] (B
  4261412863 (W 8522825725 [9241,1087301] (M 16374529663 L L)) (W 8522825725 [9241,1087301] (M 16374529663 L
  L)))) (W 4261412863 [109,197] (B 4261412863 (W 8522825725 [1087301] (M 16374529663 L L)) (W 8522825725
  [1087301] L)))))))) (W 985455565 [233] (D (M 2130434143 (M 2147477503 (M 2147483647 (D (W 8589934585
  [571,9241,1087301] L)) (D (W 8589934585 [571,1087301] L))) (M 2147483647 (D (W 8589934585 [571,9241,1087301]
  L)) (D L))) (M 2147477503 (M 2147483647 (W 4261412863 [197] (B 4261412863 (W 8522825725 [571,9241,1087301] L)
  (W 8522825725 [571,9241,1087301] L))) (W 4261412863 [197] (B 4261412863 (W 8522825725 [571,1087301] L) (W
  8522825725 [571,1087301] L)))) (M 2147483647 (W 4261412863 [197] (B 4261412863 (W 8522825725
  [571,9241,1087301] L) (W 8522825725 [571,9241,1087301] L))) (W 4261412863 [197] (B 4261412863 (W 8522825725
  [571,1087301] L) L)))))))))) (W 255852025 [229] (W 492727783 [131] (B 492727783 (W 985455565 [233] (D L)) (W
  985455565 [233] (D L))))))) (D (W 255852025 [229] (W 492727783 [131,9013] (B 492727783 (W 985455565 [233] L)
  (W 985455565 [233] L)))))) (M 63963007 (D (B 127926013 (W 255852025 [229] (W 511704049 [131] (W 1023408097
  [233] L))) (W 255852025 [229] (W 511704049 [131] (W 1023408097 [233] L))))) (D (W 255852025 [229] (W 511704049
  [131,9013] L)))))) (M 33554167 (M 38273023 (M 63963007 (D (B 127926013 U (D (W 511704049 [131] (W 1023408097
  [233] (M 1073733343 (M 2046816223 (M 2130434143 (M 2147477503 (M 2147483647 (D (W 8589934585
  [9241,275399,1087301] (W 17179869169 [193] L))) (D (W 8589934585 [275399,1087301] L))) (M 2147483647 (D (W
  8589934585 [9241,275399,1087301] L)) (D (W 8589934585 [275399,1087301] L)))) (M 2147477503 (M 2147483647 (W
  4261412863 [197] (B 4261412863 (W 8522825725 [9241,275399,1087301] (D L)) (W 8522825725 [9241,275399,1087301]
  (W 17045651449 [157,229] L)))) (W 4261412863 [197] (B 4261412863 (W 8522825725 [275399,1087301] L) (W
  8522825725 [275399,1087301] L)))) (M 2147483647 (W 4261412863 [197] (B 4261412863 (W 8522825725
  [9241,275399,1087301] L) (W 8522825725 [9241,275399,1087301] L))) (W 4261412863 [197] (B 4261412863 (W
  8522825725 [275399,1087301] L) (W 8522825725 [275399,1087301] L)))))) (M 2130434143 (M 2147477503 (M
  2147483647 (D (W 8589934585 [9241,275399,1087301] L)) (D (W 8589934585 [275399,1087301] L))) (M 2147483647 (D
  (W 8589934585 [9241,275399,1087301] L)) (D (W 8589934585 [275399,1087301] L)))) (M 2147477503 (M 2147483647 (W
  4261412863 [197] (B 4261412863 (W 8522825725 [9241,275399,1087301] L) (W 8522825725 [9241,275399,1087301] L)))
  (W 4261412863 [197] (B 4261412863 (W 8522825725 [275399,1087301] L) (W 8522825725 [275399,1087301] L)))) (M
  2147483647 (W 4261412863 [197] (B 4261412863 (W 8522825725 [9241,275399,1087301] L) (W 8522825725
  [9241,275399,1087301] L))) (W 4261412863 [197] (B 4261412863 (W 8522825725 [275399,1087301] L) (W 8522825725
  [275399,1087301] L))))))) (M 2046816223 (M 2130434143 (M 2147477503 (M 2147483647 (D (W 8589934585
  [9241,275399,1087301] L)) (D (W 8589934585 [275399,1087301] L))) (M 2147483647 (D (W 8589934585
  [9241,275399,1087301] L)) (D (W 8589934585 [275399,1087301] L)))) (M 2147477503 (M 2147483647 (W 4261412863
  [197] (B 4261412863 (W 8522825725 [9241,275399,1087301] L) (W 8522758417 [9241,275399,1087301] (B 8522758417 L
  L)))) (W 4261412863 [197] (B 4261412863 (W 8522825725 [275399,1087301] L) (W 8522758417 [275399,1087301] (B
  8522758417 L L))))) (M 2147483647 (W 4261412863 [197] (B 4261412863 (W 8522825725 [9241,275399,1087301] L) (W
  8522758417 [9241,275399,1087301] (B 8522758417 L L)))) (W 4261412863 [197] (B 4261412863 (W 8522825725
  [275399,1087301] L) (W 8522758417 [275399,1087301] (B 8522758417 L L))))))) (M 2130434143 (M 2147477503 (M
  2147483647 (D (W 8589934585 [9241,275399,1087301] L)) (D (W 8589934585 [275399,1087301] L))) (M 2147483647 (D
  (W 8589934585 [9241,275399,1087301] L)) (D L))) (M 2147477503 (M 2147483647 (W 4261412863 [197] (B 4261412863
  (W 8522825725 [9241,275399,1087301] L) (W 8522758417 [9241,275399,1087301] (B 8522758417 L L)))) (W 4261412863
  [197] (B 4261412863 (W 8522825725 [275399,1087301] L) (W 8522758417 [275399,1087301] (B 8522758417 L L))))) (M
  2147483647 (W 4261412863 [197] (B 4261412863 (W 8522825725 [9241,275399,1087301] L) (W 8522758417
  [9241,275399,1087301] (B 8522758417 L L)))) (W 4261412863 [197] (B 4261412863 (W 8522825725 [275399,1087301]
  L) L)))))))))))) (D (D (W 511704049 [131,9013] (W 1023408097 [233] L))))) (M 63963007 (D (B 127926013 (W
  255852025 [1823] (W 303792127 [131] (B 303792127 (W 607584253 [233] (W 1073733343 [421] (B 1073733343 L L)))
  (W 607584253 [233,617] (M 612366631 (M 1073733343 L L) (M 977756743 L L)))))) (W 255852025 [1823] (W 303792127
  [131] (B 303792127 (W 607584253 [233] (W 1073733343 [421] (B 1073733343 L L))) (W 607584253 [233,617] (M
  612366631 (M 1073733343 L L) (M 977756743 L L)))))))) (D (W 255852025 [1823] (W 303792127 [131,293,9013] (B
  303792127 (W 607584253 [233] L) (W 607584253 [233,617] L))))))) (M 38273023 (M 63963007 (D (B 127926013 (W
  255852025 [229] (W 511704049 [131] (W 1023408097 [233] L))) (W 255852025 [229] (W 511704049 [131] (W
  1023408097 [233] L))))) (D (W 255852025 [229] (W 511704049 [131,9013] L)))) (M 63963007 (D (B 127926013 (W
  255852025 [229,1823] (W 303792127 [131] (B 303792127 (W 607584253 [233] L) (W 607584253 [233,617] L)))) (W
  255852025 [229,1823] (W 303792127 [131] (B 303792127 (W 607584253 [233] L) (W 607584253 [233,617] L)))))) (D
  (W 255852025 [229,1823] (W 303792127 [131,293,9013] (B 303792127 L L))))))))))) (D (M 13393927 (W 26787853
  [1447] (M 38273023 (M 63963007 (M 67108351 (M 127926013 L L) (M 127926013 L L)) (M 67108351 (D L) (D L))) (M
  63963007 (M 67108351 (M 127926013 L L) (W 127926013 [4987] (B 127926013 L L))) (M 67108351 (D L) (W 134216701
  [4987] L))))) (W 26787853 [113,1447] (M 30795487 (M 33292033 (M 61590973 (M 63963007 (D L) (D L)) (M 63963007
  (D L) L)) (M 61590973 (M 63963007 (M 67108351 (M 127926013 L L) (M 127926013 L L)) (M 67108351 (D L) (D L)))
  (M 63963007 (M 67108351 (M 127926013 L L) (M 127926013 L L)) L))) (M 33292033 (M 38273023 (M 63963007 (D L) (D
  L)) (M 63963007 (D L) L)) (M 38273023 (M 63963007 (M 67108351 (M 127926013 L L) (M 127926013 L L)) (M 67108351
  (D L) (D L))) (M 63963007 (M 67108351 (M 127926013 L L) L) L))))))))))) (W 2097145 [269,293,523] (M 3348481 (W
  4194271 [317] (B 4194271 (D (W 16777081 [1447] (M 16777183 (M 33554167 L L) (M 33554167 L L)))) (D (W 16777081
  [1447] (M 16777183 (D L) (D L)))))) (W 4194271 [317] (B 4194271 (D (M 13393927 (W 16777183 [1447] (B 16777183
  (M 33554167 L L) (M 33554167 L L))) (W 16777183 [113,1447] (B 16777183 (M 30795487 L L) (M 30795487 L L)))))
  (D (M 13393927 (W 16777183 [1447] (B 16777183 L L)) (W 16777183 [113,1447] (B 16777183 L L)))))))))) (D (W
  2097145 [269,293,523] (M 3348481 (W 4194271 [317] (B 4194271 (D L) (D L))) (W 4194271 [317] (B 4194271 (D L)
  (D L))))))) (M 524287 (D (B 1048573 (W 2097145 [269,293,523] (M 3348481 (W 4194271 [317] (B 4194271 (W 8388541
  [137] (D L)) (W 8388541 [137] (D L)))) (W 4194271 [317] (B 4194271 (W 8388541 [137] (M 13393927 L L)) (W
  8388541 [137] (M 13393927 L L)))))) (W 2097145 [269,293,523] (M 3348481 (W 4194271 [317] (B 4194271 (W 8388541
  [137] L) (W 8388541 [137] L))) (W 4194271 [317] (B 4194271 (W 8388541 [137] L) (W 8388541 [137] L))))))) (D (W
  2097145 [269,293,523] (M 3348481 L (W 4194271 [317] (B 4194271 L L))))))) (M 524221 (M 524287 (M 569983 (M
  1048573 (W 2097145 [269] (M 3348481 (M 4194271 (D (W 16777081 [1447] (D (M 33554167 U (D (D (W 268433329 [229]
  (D (W 1073733313 [233] L))))))))) (D (W 16777081 [1447] (D (D L))))) (M 4194271 (D (M 13393927 (W 26787853
  [1447] (M 33554167 (D (D L)) (D L))) (W 26787853 [113,1447] (M 33554167 (D L) (D L))))) (D (M 13393927 (W
  26787853 [1447] (D L)) (W 26787853 [113,1447] (M 33292033 L L))))))) (W 2097145 [269] (M 3348481 (M 4194271 (D
  (W 16777081 [1447] L)) (D (W 16777081 [1447] L))) (M 4194271 (D (M 13393927 L (W 16777183 [113,1447] (B
  16777183 L L)))) (D (M 13393927 L L)))))) (M 1048573 (W 2097145 [269,293,523,991] (M 3348481 (M 4194271 (M
  7995391 (D L) (W 15990781 [127] L)) (M 7995391 (D L) (W 15990781 [127,223] L))) (M 4194271 (M 6433303 (D L) (M
  7995391 (M 13393927 L L) (W 13393927 [127] (B 13393927 L L)))) (M 6433303 (D L) (M 7995391 (M 13393927 L L) (W
  13393927 [127] (B 13393927 L L))))))) (W 2097145 [269,293,523,991] (M 3348481 (M 4194271 (M 7995391 L L) (M
  7995391 L L)) (M 4194271 (M 6433303 L (M 7995391 L L)) (M 6433303 L L)))))) (M 569983 (D (W 2279929 [269] (M
  3348481 (M 4194271 (D L) (D L)) (M 4194271 (D L) (D L))))) (D (W 2279929 [269,293,523,991] (M 3348481 L (M
  4194271 L L)))))) (M 524287 (M 569983 (M 1048573 (W 2097145 [269] (M 3348481 (M 4194271 (W 8388541 [137] L) (W
  8388541 [137] L)) (M 4194271 (W 8388541 [137] L) (W 8388541 [137] L)))) (W 2097145 [269] (M 3348481 (M 4194271
  (W 8388541 [137] L) (W 8388541 [137] L)) (M 4194271 (W 8388541 [137] L) (W 8388541 [137] L))))) (M 1048573 (W
  2097145 [269,293,523,991] (M 3348481 (M 4194271 (M 7995391 L L) (M 7995391 L L)) (M 4194271 (M 6433303 L L) (M
  6433303 L L)))) (W 2097145 [269,293,523,991] (M 3348481 (M 4194271 L L) (M 4194271 L L))))) (M 569983 (D (W
  2279929 [269] (M 3348481 L L))) (D (W 2279929 [269,293,523,991] (M 3348481 L L)))))))) (W 499711 [241] (B
  499711 (M 524287 (M 1048447 (M 1048573 (W 2096893 [269,293,523] (B 2096893 (M 3348481 (W 4194271 [317] (B
  4194271 (D L) L)) (W 4194271 [317] (B 4194271 (D L) (D L)))) (M 3348481 (W 4194271 [317] (B 4194271 L L)) (W
  4194271 [317] (B 4194271 L L))))) (W 2096893 [269,293,523] (B 2096893 (M 3348481 (W 4194271 [317] (B 4194271 L
  L)) (W 4194271 [317] (B 4194271 L L))) (M 3348481 L L)))) (M 1048573 (W 2097145 [269,293,523] (M 3348481 L L))
  (W 2097145 [269,293,523] (M 3348481 L L)))) (M 1048447 (W 2096893 [269,293,523] (B 2096893 (M 3348481 L L) (M
  3348481 L L))) (W 2096893 [269,293,523] L))) (M 524287 (M 569983 (M 1048447 (M 1048573 (W 2096893 [269] (B
  2096893 (M 3348481 (M 4194271 L L) (M 4194271 L L)) (M 3348481 L (M 4194271 L L)))) (W 2096893 [269] (B
  2096893 (M 3348481 L L) (M 3348481 L L)))) (M 1048573 (W 2097145 [269] (M 3348481 L L)) (W 2097145 [269] (M
  3348481 L L)))) (W 1048447 [181] (B 1048447 (M 1048573 (W 2096893 [269,293,523,991] (B 2096893 (M 3348481 L L)
  (M 3348481 L L))) (W 2096893 [269,293,523,991] (B 2096893 (M 3348481 L L) (M 3348481 L L)))) (M 1048573 (W
  2097145 [269,293,523,991] (M 3348481 L L)) (W 2097145 [269,293,523,991] (M 3348481 L L)))))) (M 569983 (M
  1048447 (W 2096893 [269] L) (W 2096893 [269] L)) (W 1048447 [181] (B 1048447 (W 2096893 [269,293,523,991] L)
  (W 2096893 [269,293,523,991] L))))))))
set_option maxHeartbeats 20000000 in
private theorem hc_24 : chk c_24 [241663,131071,13183,8191,127,103,73,61,37,31,19,13,7,59,313,157,79,3] [149503,74167,31231,18541,16381,15493,9343,1951,823,487,5] 241663 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_25 : T :=
  W 262111 [157] (B 262111 (W 499711 [241,337,373] (B 499711 (M 524221 (M 524287 (D (B 1048573 (W 2097145
  [293,523] (M 3348481 (M 3866623 (W 4194271 [317] (B 4194271 (D L) (D L))) (W 4194271 [317] (B 4194271 (D L) (D
  L)))) (M 3866623 (W 4194271 [317] (B 4194271 (D L) (D L))) (W 4194271 [317] (B 4194271 (D L) (D L)))))) (W
  2097145 [293,523] (M 3348481 (M 3866623 L L) (M 3866623 (W 4194271 [317] (B 4194271 L L)) L))))) (D (W 2097145
  [293,523] (M 3348481 L L)))) (M 524287 (D (B 1048573 (W 2097145 [293,523] (M 3348481 L L)) (W 2097145
  [293,523] (M 3348481 L L)))) (D (W 2097145 [293,523] L)))) (M 524221 (M 524287 (M 569983 (M 1048573 (D (M
  3348481 (M 3866623 L L) (M 3866623 (M 4194271 (D L) L) L))) (D (M 3348481 L L))) (W 1048573 [241] (B 1048573
  (W 1828291 [523] (B 1828291 (W 3656581 [293] L) (W 3348481 [293,991] (B 3348481 L L)))) (W 1828291 [523] (B
  1828291 (W 3656581 [293] L) (W 3348481 [293,991] (B 3348481 L L))))))) (M 569983 (D (D L)) (W 1139965 [241] (W
  1828291 [523] (B 1828291 L (W 3348481 [293,991] (B 3348481 L L))))))) (M 524287 (M 569983 (M 1048573 (D (M
  3348481 L L)) (D (M 3348481 L L))) (W 1048573 [241] (B 1048573 (W 1828291 [523] (B 1828291 (W 3656581 [293] L)
  (W 3348481 [293,991] (B 3348481 L L)))) (W 1828291 [523] (B 1828291 L (W 3348481 [293,991] (B 3348481 L
  L))))))) (M 569983 (D (D L)) (W 1139965 [241] (W 1828291 [523] (B 1828291 L L)))))))) (W 499711 [241,337,373]
  (B 499711 (M 524287 (M 1048447 (M 1048573 (W 2096893 [293,523] (B 2096893 (M 3348481 L L) (M 3348481 L L))) (W
  2096893 [293,523] (B 2096893 L L))) (M 1048573 (W 2097145 [293,523] L) (W 2097145 [293,523] L))) (M 1048447 (W
  2096893 [293,523] L) (W 2096893 [293,523] L))) (M 524287 (M 569983 (M 1048447 (M 1048573 (M 2096893 L L) (M
  2096893 L L)) (M 1048573 (D L) (D L))) (W 1048447 [181,241] (B 1048447 (M 1048573 (W 1828291 [523] (B 1828291
  L L)) (W 1828291 [523] (B 1828291 L L))) (M 1048573 (W 1828291 [523] (B 1828291 L L)) (W 1828291 [523] (B
  1828291 L L)))))) (M 569983 (M 1048447 (D L) (D L)) (W 1048447 [181,241] (B 1048447 (W 1828291 [523] (B
  1828291 L L)) (W 1828291 [523] (B 1828291 L L)))))))))
set_option maxHeartbeats 20000000 in
private theorem hc_25 : chk c_25 [131071,13183,8191,127,103,73,61,37,31,19,13,7,59,313,157,79,3] [241663,149503,74167,31231,18541,16381,15493,9343,1951,823,487,5] 241663 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_26 : T :=
  M 149503 (M 241663 (W 262111 [157] (B 262111 (M 499711 (M 524221 (M 524287 (D (B 1048573 (W 2097145 [269] (M
  3348481 (W 6696961 [317] (D (W 26787841 [1447] L))) (W 6696961 [317] (D (M 13393927 (W 26787853 [1447] L) (W
  26787853 [113,1447] L)))))) (W 2097145 [269] (M 3348481 (W 6696961 [317] (D L)) (W 6696961 [317] (D L)))))) (D
  (W 2097145 [269] (M 3348481 (W 6696961 [317] L) (W 6696961 [317] L))))) (M 524287 (D (B 1048573 (W 2097145
  [269] (M 3348481 (W 6696961 [317] L) (W 6696961 [317] L))) (W 2097145 [269] (M 3348481 (W 6696961 [317] L) (W
  6696961 [317] L))))) (D (W 2097145 [269] (M 3348481 L L))))) (M 524221 (M 524287 (D (B 1048573 (W 2097145
  [269,991] (M 3348481 (D L) (M 6433303 L L))) (W 2097145 [269,991] (M 3348481 (D L) (M 6433303 L L))))) (D (W
  2097145 [269,991] (M 3348481 L L)))) (M 524287 (D (B 1048573 (W 2097145 [269,991] (M 3348481 L (M 6433303 L
  L))) (W 2097145 [269,991] (M 3348481 L L)))) (D (W 2097145 [269,991] L))))) (M 499711 (M 524287 (M 1048447 (M
  1048573 (W 2096893 [269] (B 2096893 (M 3348481 L L) (M 3348481 L L))) (W 2096893 [269] (B 2096893 (M 3348481 L
  L) (M 3348481 L L)))) (M 1048573 (W 2097145 [269] (M 3348481 L L)) (W 2097145 [269] (M 3348481 L L)))) (M
  1048447 (W 2096893 [269] L) (W 2096893 [269] L))) (M 524287 (W 1048447 [181] (B 1048447 (M 1048573 (W 2096893
  [269,991] (B 2096893 (M 3348481 L L) (M 3348481 L L))) (W 2096893 [269,991] (B 2096893 (M 3348481 L L) L))) (M
  1048573 (W 2097145 [269,991] L) (W 2097145 [269,991] L)))) (W 1048447 [181] (B 1048447 (W 2096893 [269,991] L)
  (W 2096893 [269,991] L))))))) (W 262111 [157] (B 262111 (W 499711 [337] (B 499711 (M 524221 (M 524287 (D (B
  1048573 (D (M 3348481 L L)) (D (M 3348481 L L)))) (D (D L))) (M 524287 (D (B 1048573 (D (M 3348481 L L)) (D (M
  3348481 L L)))) (D (D L)))) (M 524221 (M 524287 (W 1048573 [241] (B 1048573 (M 1828291 (D L) (W 3348481 [991]
  (B 3348481 L L))) (M 1828291 L (W 3348481 [991] (B 3348481 L L))))) (W 1048573 [241] (M 1828291 L L))) (M
  524287 (W 1048573 [241] (B 1048573 (M 1828291 L (W 3348481 [991] (B 3348481 L L))) (M 1828291 L L))) (W
  1048573 [241] (M 1828291 L L)))))) (W 499711 [337] (B 499711 (M 524287 (M 1048447 (M 1048573 (M 2096893 L L)
  (M 2096893 L L)) (M 1048573 (D L) (D L))) (M 1048447 (D L) (D L))) (M 524287 (W 1048447 [181,241] (B 1048447
  (M 1048573 (M 1828291 L L) (M 1828291 L L)) (M 1048573 (M 1828291 L L) (M 1828291 L L)))) (W 1048447 [181,241]
  (B 1048447 (M 1828291 L L) L)))))))) (M 241663 (W 262111 [157] (B 262111 (W 499711 [241] (B 499711 (M 524221
  (M 524287 (D (B 1048573 (W 2097145 [269,293,523] (M 3348481 L L)) (W 2097145 [269,293,523] L))) (D (W 2097145
  [269,293,523] L))) (M 524287 (D (B 1048573 (W 2097145 [269,293,523] L) (W 2097145 [269,293,523] L))) (D (W
  2097145 [269,293,523] L)))) (M 524221 (M 524287 (M 569983 (M 1048573 (W 2097145 [269] L) (W 2097145 [269] L))
  (M 1048573 (W 2097145 [269,293,523,991] L) (W 2097145 [269,293,523,991] L))) (M 569983 (D (W 2279929 [269] L))
  (D (W 2279929 [269,293,523,991] L)))) (M 524287 (M 569983 (M 1048573 (W 2097145 [269] L) (W 2097145 [269] L))
  (M 1048573 (W 2097145 [269,293,523,991] L) (W 2097145 [269,293,523,991] L))) (M 569983 (D L) (D L)))))) (W
  499711 [241] (B 499711 (M 524287 (M 1048447 (M 1048573 (W 2096893 [269,293,523] (B 2096893 L L)) (W 2096893
  [269,293,523] (B 2096893 L L))) (M 1048573 (W 2097145 [269,293,523] L) (W 2097145 [269,293,523] L))) (M
  1048447 L L)) (M 524287 (M 569983 (M 1048447 (M 1048573 (W 2096893 [269] (B 2096893 L L)) (W 2096893 [269] (B
  2096893 L L))) (M 1048573 (W 2097145 [269] L) (W 2097145 [269] L))) (W 1048447 [181] (B 1048447 (M 1048573 (W
  2096893 [269,293,523,991] (B 2096893 L L)) (W 2096893 [269,293,523,991] (B 2096893 L L))) (M 1048573 (W
  2097145 [269,293,523,991] L) (W 2097145 [269,293,523,991] L))))) (M 569983 (M 1048447 L L) (W 1048447 [181] (B
  1048447 L L)))))))) (W 262111 [157] (B 262111 (W 499711 [241,337,373] (B 499711 (M 524221 (M 524287 (D (B
  1048573 (W 2097145 [293,523] L) (W 2097145 [293,523] L))) (D (W 2097145 [293,523] L))) (M 524287 (D (B 1048573
  (W 2097145 [293,523] L) (W 2097145 [293,523] L))) (D L))) (M 524221 (M 524287 (M 569983 (M 1048573 (D L) (D
  L)) (W 1048573 [241] (B 1048573 (W 1828291 [523] (B 1828291 L L)) (W 1828291 [523] (B 1828291 L L))))) (M
  569983 (D L) (W 1139965 [241] L))) (M 524287 (M 569983 (M 1048573 (D L) (D L)) (W 1048573 [241] (B 1048573 (W
  1828291 [523] (B 1828291 L L)) (W 1828291 [523] (B 1828291 L L))))) (M 569983 (D L) (W 1139965 [241] L))))))
  (W 499711 [241,337,373] (B 499711 (M 524287 (M 1048447 L L) (M 1048447 L L)) (M 524287 (M 569983 (M 1048447 L
  L) (W 1048447 [181,241] (B 1048447 L L))) (M 569983 (M 1048447 L L) (W 1048447 [181,241] (B 1048447 L
  L)))))))))
set_option maxHeartbeats 20000000 in
private theorem hc_26 : chk c_26 [13183,8191,127,103,73,61,37,31,19,13,7,59,313,157,79,3] [131071,74167,31231,18541,16381,15493,9343,1951,823,487,5] 131071 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_27 : T :=
  M 16381 U (W 32761 [109] (D (W 97231 [137] (B 97231 (M 131071 (M 149503 (W 262111 [139] (B 262111 (D (B 524221
  (M 524287 (D (B 1048573 (M 1983103 (D (M 4194271 (D (M 12445567 U (W 24891133 [1447] (M 33554167 (D (D (D (W
  536866657 [839] (W 1073733313 [233] L))))) (D (D (W 268433329 [229] (W 536866657 [839] L)))))))) (D (M
  12445567 (W 24891133 [1447] (W 49782265 [239] (M 67108351 (D L) (D L)))) (W 24891133 [1447] (D (M 67108351 L
  L))))))) (D (M 4194271 (D (M 12445567 (W 24891133 [1447] (W 33554167 [239] (B 33554167 (D L) (D L)))) (W
  24891133 [1447] (M 33554167 L L)))) (D (M 12445567 (W 24891133 [1447] L) (W 24891133 [1447] L)))))) (M 1983103
  (D (M 4194271 (D (M 12445567 (W 16777183 [1447] (B 16777183 (W 33554167 [239] (B 33554167 L L)) (W 33554167
  [239] (B 33554167 L L)))) (W 16777183 [1447] (B 16777183 (M 33554167 L L) L)))) (D (M 12445567 (W 16777183
  [1447] (B 16777183 L L)) (W 16777183 [1447] (B 16777183 L L)))))) (D (M 4194271 (D (M 12445567 L L)) (D (M
  12445567 L L))))))) (D (M 1983103 (D (M 4194271 (D L) (D L))) (D L)))) (M 524287 (D (B 1048573 (M 1983103 (D
  (M 4194271 (W 8388541 [137] L) (W 8388541 [137] L))) (D (M 4194271 (W 8388541 [137] L) (W 8388541 [137] L))))
  (M 1983103 (D (M 4194271 (W 8388541 [137] L) (W 8388541 [137] L))) (D (M 4194271 (W 8388541 [137] L) (W
  8388541 [137] L)))))) (D (M 1983103 (D L) (D L)))))) (D (M 524287 (M 1048447 (M 1048573 (M 1983103 (M 2096893
  (D L) (D L)) (M 2096893 (D L) (D L))) (M 1983103 (M 2096893 (D L) (D L)) (M 2096893 (D L) (D L)))) (M 1048573
  (M 1983103 (D L) (D L)) (M 1983103 (D L) (D L)))) (M 1048447 (M 1983103 L L) (M 1983103 L L)))))) (W 262111
  [139] (B 262111 (D (B 524221 (M 524287 (D (B 1048573 (M 1983103 (D L) (D L)) (M 1983103 (D L) L))) (D (M
  1983103 L L))) (M 524287 (D (B 1048573 (M 1983103 L L) (M 1983103 L L))) (D (M 1983103 L L))))) (D (M 524287
  (M 1048447 (M 1048573 (M 1983103 L L) (M 1983103 L L)) (M 1048573 (M 1983103 L L) (M 1983103 L L))) (M 1048447
  L L)))))) (M 149503 (W 262111 [139] (B 262111 (D (B 524221 (M 524287 (D (B 1048573 (M 1983103 L L) (M 1983103
  L L))) (D (M 1983103 L L))) (M 524287 (D (B 1048573 (M 1983103 L L) (M 1983103 L L))) (D L)))) (D (M 524287 (M
  1048447 L L) (M 1048447 L L))))) (W 262111 [139] (B 262111 (D (B 524221 (M 524287 (D L) (D L)) (M 524287 (D L)
  (D L)))) (D L))))) (M 131071 (M 149503 (M 210943 (M 241663 (M 262111 (D (B 524221 (M 524287 (D (B 1048573 (W
  1983103 [269] (B 1983103 (D (M 4194271 (D (W 16777081 [1447] L)) (D (W 16777081 [1447] L)))) (D (M 4194271 (D
  (W 16777081 [1447] L)) (D L))))) (W 1983103 [269] (B 1983103 (D (M 4194271 (D L) (D L))) (D (M 4194271 (D L)
  (D L))))))) (D (W 1983103 [269] (B 1983103 (D L) (D L))))) (M 524287 (D (B 1048573 (W 1983103 [269] (B 1983103
  (D (M 4194271 (W 8388541 [137] L) (W 8388541 [137] L))) (D (M 4194271 (W 8388541 [137] L) (W 8388541 [137]
  L))))) (W 1983103 [269] (B 1983103 (D L) (D L))))) (D (W 1983103 [269] (B 1983103 (D L) (D L))))))) (D (M
  524287 (M 1048447 (M 1048573 (W 1983103 [269] (B 1983103 (M 2096893 (D L) (D L)) (M 2096893 (D L) (D L)))) (W
  1983103 [269] (B 1983103 (M 2096893 (D L) (D L)) (M 2096893 (D L) (D L))))) (M 1048573 (W 1983103 [269] (B
  1983103 (D L) (D L))) (W 1983103 [269] (B 1983103 (D L) (D L))))) (M 1048447 (W 1983103 [269] (B 1983103 L L))
  (W 1983103 [269] (B 1983103 L L)))))) (M 262111 (D (B 524221 (M 524287 (D (B 1048573 (M 1983103 (M 3866623 L
  L) (W 3866623 [293] (B 3866623 L L))) (M 1983103 (M 3866623 L L) (W 3866623 [293] (B 3866623 L L))))) (D (M
  1983103 L L))) (M 524287 (D (B 1048573 (M 1983103 (M 3866623 L L) (W 3866623 [293] (B 3866623 L L))) (M
  1983103 (M 3866623 L L) L))) (D (M 1983103 L L))))) (D (M 524287 (M 1048447 (M 1048573 (M 1983103 L L) (M
  1983103 L L)) (M 1048573 (M 1983103 L L) (M 1983103 L L))) (M 1048447 (M 1983103 L L) (M 1983103 L L)))))) (M
  241663 (M 262111 (D (B 524221 (M 524287 (D (B 1048573 (W 1983103 [269] (B 1983103 (D L) (M 3191557 L L))) (W
  1983103 [269] (B 1983103 (D L) (M 3191557 L L))))) (D (W 1983103 [269] (B 1983103 L L)))) (M 524287 (D (B
  1048573 (W 1983103 [269] (B 1983103 (D L) (M 3191557 L L))) (W 1983103 [269] (B 1983103 L L)))) (D (W 1983103
  [269] (B 1983103 L L)))))) (D (M 524287 (M 1048447 (M 1048573 (W 1983103 [269] (B 1983103 L L)) (W 1983103
  [269] (B 1983103 L L))) (M 1048573 (W 1983103 [269] (B 1983103 L L)) (W 1983103 [269] (B 1983103 L L)))) (M
  1048447 (W 1983103 [269] (B 1983103 L L)) L)))) (M 262111 (D (B 524221 (M 524287 (D (B 1048573 (M 1555711 L (M
  1983103 L L)) (M 1555711 L L))) (D (M 1555711 L L))) (M 524287 (D (B 1048573 (M 1555711 L L) (M 1555711 L L)))
  (D L)))) (D (M 524287 (M 1048447 (M 1048573 (M 1555711 L L) (M 1555711 L L)) L) (M 1048447 L L)))))) (M 210943
  (M 241663 (M 262111 (D (B 524221 (M 524287 (D (B 1048573 (W 1983103 [269] (B 1983103 (D L) (D L))) (W 1983103
  [269] (B 1983103 L L)))) (D (W 1983103 [269] (B 1983103 L L)))) (M 524287 (D (B 1048573 (W 1983103 [269] (B
  1983103 L L)) (W 1983103 [269] (B 1983103 L L)))) (D (W 1983103 [269] (B 1983103 L L)))))) (D (M 524287 (M
  1048447 (M 1048573 (W 1983103 [269] (B 1983103 L L)) (W 1983103 [269] (B 1983103 L L))) (M 1048573 (W 1983103
  [269] (B 1983103 L L)) (W 1983103 [269] (B 1983103 L L)))) (M 1048447 L L)))) (M 262111 (W 524221 [373] (B
  524221 (M 524287 (D (B 1048573 (M 1983103 L L) (M 1983103 L L))) (D L)) (M 524287 (D (B 1048573 (M 1983103 L
  L) (M 1983103 L L))) (D L)))) (W 524221 [373] (M 524287 (M 1048447 L L) (M 1048447 L L))))) (M 240607 (M
  241663 (M 262111 (D (B 524221 (M 524287 (D (B 1048573 (W 1983103 [269] (B 1983103 L L)) (W 1983103 [269] (B
  1983103 L L)))) (D (W 1983103 [269] (B 1983103 L L)))) (M 524287 (D (B 1048573 (W 1983103 [269] (B 1983103 L
  L)) (W 1983103 [269] (B 1983103 L L)))) (D L)))) (D (M 524287 (M 1048447 (M 1048573 (W 1983103 [269] (B
  1983103 L L)) (W 1983103 [269] (B 1983103 L L))) L) (M 1048447 L L)))) (M 262111 (D (B 524221 (M 524287 (D (B
  1048573 (M 1983103 L L) (M 1983103 L L))) (D L)) (M 524287 (D L) (D L)))) (D (M 524287 (M 1048447 L L) (M
  1048447 L L))))) (M 241663 (M 262111 (D (B 524221 (M 524287 (M 962431 (M 1048573 (M 1924861 L L) (M 1924861 L
  L)) (M 1048573 (W 1983103 [269] (B 1983103 L L)) (W 1983103 [269] (B 1983103 L L)))) (M 962431 L (D L))) (M
  524287 (M 962431 (M 1048573 (M 1924861 L L) L) (M 1048573 (W 1983103 [269] (B 1983103 L L)) (W 1983103 [269]
  (B 1983103 L L)))) (M 962431 L L)))) (D (M 524287 (M 962431 L L) (M 962431 L L)))) (M 262111 (W 524221 [373]
  (B 524221 (M 524287 (M 962431 L L) (M 962431 L L)) (M 524287 (M 962431 L L) (M 962431 L L)))) (W 524221 [373]
  (M 524287 (M 962431 L L) (M 962431 L L)))))))) (M 149503 (M 210943 (M 241663 (M 262111 (D (B 524221 (M 524287
  (D (B 1048573 (W 1983103 [269] (B 1983103 L L)) (W 1983103 [269] (B 1983103 L L)))) (D (W 1983103 [269] (B
  1983103 L L)))) (M 524287 (D (B 1048573 (W 1983103 [269] (B 1983103 L L)) (W 1983103 [269] (B 1983103 L L))))
  (D L)))) (D (M 524287 (M 1048447 L L) (M 1048447 L L)))) (M 262111 (D (B 524221 (M 524287 (D (B 1048573 (M
  1983103 L L) (M 1983103 L L))) (D L)) (M 524287 (D L) (D L)))) (D (M 524287 (M 1048447 L L) (M 1048447 L
  L))))) (M 241663 (M 262111 (D (B 524221 (M 524287 (D L) (D L)) (M 524287 (D L) (D L)))) (D (M 524287 (M
  1048447 L L) (M 1048447 L L)))) (M 262111 (D (B 524221 (M 524287 (D L) (D L)) (M 524287 (D L) (D L)))) (D
  L)))) (M 210943 (M 241663 (M 262111 (D (B 524221 (M 524287 (D L) (D L)) (M 524287 (D L) (D L)))) (D (M 524287
  (M 1048447 L L) (M 1048447 L L)))) (M 262111 (W 524221 [373] (B 524221 (M 524287 (D L) (D L)) (M 524287 (D L)
  (D L)))) (W 524221 [373] L))) (M 240607 (M 241663 (M 262111 (D (B 524221 (M 524287 (D L) (D L)) (M 524287 (D
  L) (D L)))) (D L)) (M 262111 (D L) (D L))) (M 241663 (M 262111 (D (B 524221 (M 524287 (M 962431 L L) (M 962431
  L L)) (M 524287 (M 962431 L L) (M 962431 L L)))) (D L)) (M 262111 (W 524221 [373] L) (W 524221 [373]
  L)))))))))))
set_option maxHeartbeats 20000000 in
private theorem hc_27 : chk c_27 [15493,8191,127,103,73,61,37,31,19,13,7,59,313,157,79,3] [13183,9343,1951,823,487,5] 15493 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_28 : T :=
  M 18541 U (W 26161 [109] (B 26161 U (M 31231 (W 62461 [181] (W 74167 [137] (B 74167 U (M 97231 U (W 131071
  [101,227] (B 131071 U (M 149503 U (M 210943 (M 241663 U (W 483325 [241,337,373] (M 524287 U (D (W 2097145
  [233,523] (M 3866623 (W 7733245 [113] (W 15466489 [541] (W 18238903 [113] (B 18238903 (W 33548287 [157] (B
  33548287 (W 67096573 [443] L) (W 66572383 [443] (B 66572383 L L)))) (W 30797677 [157] (B 30797677 (M 33548287
  (W 67096573 [17191] L) L) (M 33548287 (M 38273023 (W 76546045 [397,443] L) L) (M 38273023 L L)))))))) (W
  7733245 [113] (W 15466489 [541] (W 18238903 [113,4999] (B 18238903 (W 33548287 [157] (B 33548287 L L)) (W
  30797677 [157] (B 30797677 L L)))))))))))) (M 240607 (M 241663 U (W 483325 [337] (M 524287 U (D (W 2097145
  [233] (M 3866623 (W 7699423 [113] (B 7699423 (D L) (D L))) (W 7699423 [113] (B 7699423 (D L) (D L))))))))) (M
  241663 (W 483325 [241] (M 524287 U (M 962431 (D (B 1924861 U (W 3849721 [233,269] (W 7699441 [113] (D (W
  30797761 [113] (M 33548287 (D L) (M 66572383 L L)))))))) (W 1924861 [523,547] (W 3849721 [233,269] (W 7699441
  [113] (W 15398881 [101,541] L))))))) (W 483325 [241,337,373] (M 524287 (M 962431 (M 1048573 (M 1924861 (W
  3849721 [233] (M 3866623 (W 7733245 [113] (D (W 30932977 [113] L))) (W 7733245 [113] (D L)))) (W 3849721 [233]
  (M 3866623 (W 7733245 [113] (D L)) (W 7733245 [113] (D L))))) (M 1924861 (W 3849721 [233] (M 3866623 (W
  7733245 [113] (D L)) (W 7733245 [113] (D L)))) (W 3849721 [233] (M 3866623 (W 7733245 [113] L) (W 7733245
  [113] L))))) (M 1048573 (W 1555711 [523] (B 1555711 (W 3111421 [233] (W 6222841 [113] (W 12445681 [541] L)))
  (W 3111421 [233,547] (M 3866623 (W 7733245 [113] L) (W 7733245 [113] L))))) (W 1555711 [523] (B 1555711 (W
  3111421 [233] (W 6222841 [113] L)) (W 3111421 [233,547] (M 3866623 (W 7733245 [113] L) (W 7733245 [113]
  L))))))) (M 962431 (D (B 1924861 (W 3849721 [233] L) (W 3849721 [233] L))) (W 1555711 [523] (B 1555711 (W
  3111421 [233] L) (W 3111421 [233,547] L)))))))))))))))) (W 50263 [181] (B 50263 (W 74167 [137] (B 74167 (M
  131071 U (M 241663 U (D (M 524287 (D (B 1048573 (W 2097145 [233] (M 3866623 (W 7733245 [811] (D L)) (W 7733245
  [811] (D L)))) (W 2097145 [233] (M 3866623 (W 7733245 [811] L) (W 7733245 [811] L))))) (D (W 2097145 [233] (M
  3866623 L L))))))) (W 131071 [101] (B 131071 (M 149503 (M 241663 U (W 483325 [337] (M 524287 (D (B 1048573 (W
  2097145 [233] (M 3866623 (W 4194271 [113] (B 4194271 U (W 8388541 [811] (M 12766801 (D (M 33548287 (D (W
  67108351 [397] (B 67108351 (M 102134407 (D (W 408537625 [839] (W 536866807 [6043] (B 536866807 (W 1073733613
  [233,1483] (D (M 2147477503 (M 2147483647 (D L) (D L)) (M 2147483647 (D L) (D L))))) (W 1073733613 [233,1483]
  (D L)))))) (D (W 408537625 [839] (W 536866807 [1777,6043] (B 536866807 (W 1073733613 [233,1483] L) (W
  1073733613 [233,1483] L)))))) (M 102134407 (D (W 408537625 [839] (W 817075249 [233,6043] L))) (D (W 408537625
  [839] (W 817075249 [233,1777,6043] L))))))) (D (M 67108351 (M 102134407 (W 204268813 [1381] (W 408537625 [839]
  (W 536866807 [6043] (B 536866807 L L)))) (W 204268813 [1381] (W 408537625 [839] L))) (M 102134407 (W 204268813
  [1381] (W 408537625 [839] L)) (W 204268813 [1381] (W 408537625 [839] L))))))) (W 25533601 [113] (M 33292033 (M
  33548287 (D (W 134193145 [397,971] (D L))) (D (W 134193145 [971] (W 268386289 [1381] L)))) (M 33548287 (M
  51067207 (W 67108351 [397] (B 67108351 (W 134216701 [509] (D L)) (W 134216701 [509] (D L)))) (W 67108351 [397]
  (B 67108351 (W 134216701 [971] (M 151895047 (D L) (W 303790093 [131] L))) (W 134216701 [971] (M 151895047 L (W
  303790093 [131] L)))))) (M 51067207 (M 67108351 (W 134216701 [509,1381] (D L)) (W 134216701 [509,1381] L)) (M
  66572383 (M 67108351 (W 134216701 [971] (D L)) (W 134216701 [971] L)) (M 67108351 (W 134216701 [971,1381] (M
  151895047 L L)) (W 134216701 [971,1381] L))))))))))) (W 4194271 [113] (B 4194271 (W 8388541 [811] (M 12766801
  (D (M 33548287 (M 33554167 (M 35282707 U (W 70565413 [397,10177] (M 102134407 (W 204268813 [23087] (W
  408537625 [839] (W 817075249 [103,233] (W 1073733343 [1483] (B 1073733343 (D L) (D L)))))) (W 204268813
  [23087] (W 408537625 [839] (W 817075249 [103,233,1777] L)))))) (M 35282707 (W 70565413 [397] (B 70565413 (M
  102134407 (W 204268813 [229] (D (W 817075249 [149,233] (W 1634150497 [1483] (M 2147477503 (M 2147483647 (D (W
  8589934585 [9241] (W 17179869169 [13297] (D L)))) (D (D (W 17179869169 [13297] L)))) (M 2147483647 (D (W
  8589934585 [9241] (W 17179869169 [13297] L))) (D (D L)))))))) (W 204268813 [229] (D (W 817075249
  [149,233,1777] (W 1634150497 [1483] L))))) (M 102134407 (W 204268813 [229] (D (W 817075249 [233] (W 1129046623
  [1483] (B 1129046623 L L))))) (W 204268813 [229] (D (W 817075249 [233,1777] L)))))) (W 70565413 [397,10177] (M
  102134407 (W 204268813 [229,23087] (W 408537625 [839] L)) (W 204268813 [229,23087] (W 408537625 [839] L))))))
  (M 33554167 (M 35282707 (D (B 70565413 (M 102134407 (W 204268813 [1381] (D (W 817075249 [149,233] (M
  1073733343 (W 2147466685 [7247] (M 2147477503 (M 2147483647 U (D (D (W 17179869169 [13297] (D L))))) (M
  2147483647 (D (W 8589934585 [9241] (W 17179869169 [13297] (D (W 68719476673 [211] L))))) (D (D (W 17179869169
  [13297] L)))))) (W 2147466685 [7247] (M 2147477503 (M 2147483647 (D (W 8589934585 [9241] (W 17179869169
  [13297] (D L)))) (D (D (W 17179869169 [13297] L)))) (M 2147483647 (D (W 8589934585 [9241] (W 17179869169
  [13297] L))) (D (D L))))))))) (W 204268813 [1381] (D (W 817075249 [149,233,1777] (M 1073733343 (W 2147466685
  [227,7247] L) (W 2147466685 [227,7247] L)))))) (M 102134407 (W 204268813 [1381] (D (W 817075249 [233] (M
  1073733343 L L)))) (W 204268813 [1381] (D (W 817075249 [233,1777] L)))))) (W 70565413 [10177] (M 102134407 (W
  204268813 [1381,23087] (W 408537625 [839] L)) (W 204268813 [1381,23087] (W 408537625 [839] L))))) (M 35282707
  (D (B 70565413 (M 102134407 (W 204268813 [229,1381] (D (W 817075249 [149,233] L))) (W 204268813 [229,1381] (D
  L))) (M 102134407 (W 204268813 [229,1381] (D L)) (W 204268813 [229,1381] (D L))))) (W 70565413 [10177] (M
  102134407 (W 204268813 [229,1381,23087] (W 408537625 [839] L)) (W 204268813 [229,1381,23087] L))))))) (W
  25533601 [113] (M 33548287 (M 33554167 (M 35282707 (M 51067207 (W 70565413 [397] (B 70565413 (W 141130825
  [509] (D (W 564523297 [233] L))) (W 141130825 [509] (D L)))) (W 70565413 [397] (B 70565413 (W 141130825 [971]
  (W 282261649 [131] L)) (W 141130825 [971] (W 282261649 [131] L))))) (M 51067207 (W 102134413 [397,10177] (W
  204268825 [509,23087] L)) (W 102134413 [397,10177] (W 151895047 [971,11113,23087] (B 151895047 (D L) (W
  303790093 [131] L)))))) (M 35282707 (M 51067207 (W 70565413 [397] (B 70565413 (W 141130825 [229,509] (D L)) (W
  141130825 [229,509] (D L)))) (W 70565413 [397] (B 70565413 (W 141130825 [229,971] (W 282261649 [131] L)) (W
  141130825 [229,971] (W 282261649 [131] L))))) (M 51067207 (W 102134413 [397,10177] (W 204268825
  [229,509,23087] L)) (W 102134413 [397,10177] (W 151895047 [229,971,11113,23087] (B 151895047 L L)))))) (M
  33554167 (M 35282707 (M 51067207 (M 70565413 (W 141130825 [509,1381] (D L)) (W 141130825 [509,1381] (D L))) (M
  66572383 (M 70565413 (W 141130825 [971] (D L)) (W 141130825 [971] (D L))) (M 70565413 (W 141130825 [971,1381]
  (W 282261649 [131] L)) (W 141130825 [971,1381] (W 282261649 [131] L))))) (M 51067207 (W 102134413 [10177] (W
  204268825 [509,1381,23087] L)) (W 66572383 [10177] (B 66572383 (W 133144765 [971] (W 266289529 [23087] L)) (W
  133144765 [971,11113] (W 151895047 [1381,23087] (B 151895047 L L))))))) (M 35282707 (M 51067207 (M 70565413 (W
  141130825 [229,509,1381] L) (W 141130825 [229,509,1381] L)) (M 66572383 (M 70565413 (W 141130825 [229,971] L)
  (W 141130825 [229,971] L)) (M 70565413 (W 141130825 [229,971,1381] L) (W 141130825 [229,971,1381] L)))) (M
  51067207 (W 102134413 [10177] (W 204268825 [229,509,1381,23087] L)) (W 66572383 [10177] (B 66572383 (W
  133144765 [971] L) (W 133144765 [971,11113] L)))))))))) (W 8388541 [811] (M 12766801 (D (M 33548287 (M
  35282707 (W 67108351 [397] (B 67108351 L L)) (W 67108351 [397,10177] (B 67108351 L L))) (M 35282707 (M
  67108351 L L) (W 67108351 [10177] (B 67108351 L L))))) (W 25533601 [113] (M 33292033 (M 33548287 (M 35282707
  (W 70565413 [397] L) (W 70565413 [397,10177] L)) (M 35282707 (D L) (W 70565413 [10177] L))) (M 33548287 (M
  35282707 (M 51067207 L L) (M 51067207 L L)) (M 35282707 (M 51067207 L L) (M 51067207 L L))))))))))) (W 2097145
  [233] (M 3866623 (W 4194271 [113] (B 4194271 (W 8388541 [811] (M 12766801 (M 16777183 (M 33548287 L L) (M
  33548287 L L)) (W 16777183 [113] (B 16777183 (M 33548287 L L) (M 33548287 L L))))) (W 8388541 [811] (M
  12766801 (M 16777183 L L) (W 16777183 [113] (B 16777183 (M 33292033 L L) L)))))) (W 4194271 [113] (B 4194271
  (W 8388541 [811] (M 12766801 (M 16777183 L L) (W 16777183 [113] (B 16777183 (M 33548287 L L) L)))) (W 8388541
  [811] (M 12766801 L (W 16777183 [113] (B 16777183 L L)))))))))) (D (W 2097145 [233] (M 3866623 (W 4194271
  [113] (B 4194271 (W 8388541 [811] L) (W 8388541 [811] L))) (W 4194271 [113] (B 4194271 (W 8388541 [811] L) (W
  8388541 [811] L))))))))) (M 241663 (W 483325 [241] (M 524287 (D (B 1048573 (W 2097145 [233,269,523] (W 4194271
  [113] (B 4194271 (W 8388541 [811] L) (W 8388541 [811] L)))) (W 2097145 [233,269,523] (W 4194271 [113] (B
  4194271 (W 8388541 [811] L) (W 8388541 [811] L)))))) (D (W 2097145 [233,269,523] (W 4194271 [113] (B 4194271 L
  L)))))) (W 483325 [241,337,373] (M 524287 (D (B 1048573 (W 2097145 [233,523] (M 3866623 L L)) (W 2097145
  [233,523] (M 3866623 L L)))) (D (W 2097145 [233,523] L)))))) (M 149503 (M 241663 (D (M 524287 (D (B 1048573 (W
  2097145 [233,269] (W 4194289 [113] L)) (W 2097145 [233,269] (W 4194289 [113] L)))) (D (W 2097145 [233,269]
  L)))) (W 483325 [337] (M 524287 (D (B 1048573 (W 2097145 [233] L) (W 2097145 [233] L))) (D (W 2097145 [233]
  L))))) (M 241663 (W 483325 [241] (M 524287 (D (B 1048573 (W 2097145 [233,269,523] L) (W 2097145 [233,269,523]
  L))) (D L))) (W 483325 [241,337,373] (M 524287 (D L) (D L))))))))) (W 74167 [137] (B 74167 (M 97231 (M 131071
  (W 262141 [139] (M 499711 (M 524287 (D (B 1048573 (W 2097145 [233] (W 4194271 [317] (B 4194271 (D (M 12445567
  (D L) (D L))) (D (M 12445567 (D L) (D L)))))) (W 2097145 [233] (W 4194271 [317] (B 4194271 (D L) (D L)))))) (D
  (W 2097145 [233] (W 4194271 [317] (B 4194271 L L))))) (M 524287 (D (B 1048573 (W 2097145 [233,991] (M 4194271
  (M 7995391 L L) (M 7995391 L L))) (W 2097145 [233,991] (M 4194271 L L)))) (D (W 2097145 [233,991] (M 4194271 L
  L)))))) (W 262141 [139] (M 499711 (M 524287 (D (B 1048573 (W 2097145 [233] L) (W 2097145 [233] L))) (D L)) (M
  524287 (D (B 1048573 (W 2097145 [233,991] L) (W 2097145 [233,991] L))) (D L))))) (M 131071 (M 210943 (M 241663
  (D (M 499711 (M 524287 (D (B 1048573 (W 2097145 [233,269] (W 4194271 [317] (B 4194271 (D L) (D L)))) (W
  2097145 [233,269] (W 4194271 [317] (B 4194271 (D L) (D L)))))) (D (W 2097145 [233,269] (W 4194271 [317] (B
  4194271 L L))))) (M 524287 (D (B 1048573 (W 2097145 [233,269,991] (M 4194271 L L)) (W 2097145 [233,269,991] (M
  4194271 L L)))) (D (W 2097145 [233,269,991] (M 4194271 L L)))))) (D (M 499711 (M 524287 (D (B 1048573 (W
  2097145 [233] (M 3866623 L L)) (W 2097145 [233] (M 3866623 L L)))) (D (W 2097145 [233] L))) (M 524287 (W
  1048573 [241] (B 1048573 (W 2097145 [233,991] L) (W 2097145 [233,991] L))) (W 1048573 [241] (W 2097145
  [233,991] L)))))) (M 241663 (D (M 499711 (M 524287 (D (B 1048573 (W 2097145 [233,269] (W 4194271 [317] (B
  4194271 L L))) (W 2097145 [233,269] (W 4194271 [317] (B 4194271 L L))))) (D (W 2097145 [233,269] L))) (M
  524287 (D (B 1048573 (W 2097145 [233,269,991] L) (W 2097145 [233,269,991] L))) (D (W 2097145 [233,269,991]
  L))))) (D (M 499711 (M 524287 (D (B 1048573 (M 1555711 L (W 3111421 [233] L)) (M 1555711 L L))) (D (M 1555711
  L L))) (M 524287 (W 1048573 [241] (B 1048573 (M 1555711 L L) (M 1555711 L L))) (W 1048573 [241] L)))))) (M
  210943 (M 241663 (D (M 499711 (M 524287 (D (B 1048573 (W 2097145 [233,269] L) (W 2097145 [233,269] L))) (D (W
  2097145 [233,269] L))) (M 524287 (D (B 1048573 (W 2097145 [233,269,991] L) (W 2097145 [233,269,991] L))) (D
  L)))) (D (M 499711 (M 524287 (D L) (D L)) (M 524287 (W 1048573 [241] L) (W 1048573 [241] L))))) (M 241663 (D
  (M 499711 (M 524287 (D L) (D L)) (M 524287 (D L) (D L)))) (D (M 499711 (M 524287 (D L) (D L)) (M 524287 (W
  1048573 [241] L) (W 1048573 [241] L)))))))) (M 97231 (M 131071 (M 149503 (W 299005 [139,157] (M 499711 (M
  524287 (D (B 1048573 (W 2097145 [233] (W 4194271 [113,317] (B 4194271 L L))) (W 2097145 [233] L))) (D (W
  2097145 [233] L))) (M 524287 (D (B 1048573 (W 2097145 [233,991] L) (W 2097145 [233,991] L))) (D (W 2097145
  [233,991] L))))) (W 299005 [139,157,241] (M 499711 (M 524287 (D (B 1048573 (W 2097145 [233,523] L) (W 2097145
  [233,523] L))) (D L)) (M 524287 (M 569983 (M 1048573 (W 2097145 [233] L) L) (M 1048573 (W 2097145
  [233,523,991] L) L)) (M 569983 (D L) (D L)))))) (M 149503 (W 299005 [139,157] (M 499711 (M 524287 (D L) (D L))
  (M 524287 (D L) (D L)))) (W 299005 [139,157,241] (M 499711 (M 524287 (D L) (D L)) (M 524287 (M 569983 (M
  1048573 L L) (M 1048573 L L)) L))))) (W 131071 [101,227] (B 131071 (M 149503 (M 210943 (M 241663 (W 483325
  [157] (M 499711 (M 524287 (D (B 1048573 (W 2097145 [233,269] (W 4194271 [113,317] (B 4194271 L L))) (W 2097145
  [233,269] L))) (D (W 2097145 [233,269] L))) (M 524287 (D (B 1048573 (W 2097145 [233,269,991] L) (W 2097145
  [233,269,991] L))) (D (W 2097145 [233,269,991] L))))) (W 483325 [157,337] (M 499711 (M 524287 (D (B 1048573 (W
  2097145 [233] L) (W 2097145 [233] L))) (D (W 2097145 [233] L))) (M 524287 (W 1048573 [241] (B 1048573 (M
  1828291 L L) (M 1828291 L L))) (W 1048573 [241] L))))) (M 241663 (W 483325 [157] (M 499711 (M 524287 (D (B
  1048573 (W 2097145 [233,269,547] L) (W 2097145 [233,269,547] L))) (D (W 2097145 [233,269,547] L))) (M 524287
  (D (B 1048573 (W 2097145 [233,269,547,991] L) (W 2097145 [233,269,547,991] L))) (D L)))) (W 483325 [157,337]
  (M 499711 (M 524287 (D L) (D L)) (M 524287 (W 1048573 [241] L) (W 1048573 [241] L)))))) (M 210943 (M 241663 (W
  483325 [157,241] (M 499711 (M 524287 (D (B 1048573 (W 2097145 [233,269,523] L) (W 2097145 [233,269,523] L)))
  (D L)) (M 524287 (M 569983 (M 1048573 (W 2097145 [233,269] L) L) (M 1048573 (W 2097145 [233,269,523,991] L) (W
  2097145 [233,269,523,991] L))) (M 569983 (D L) (D L))))) (W 483325 [157,241,337,373] (M 499711 (M 524287 (D L)
  (D L)) (M 524287 (M 569983 (M 1048573 L L) (W 1048573 [241] (B 1048573 L L))) (M 569983 (D L) (W 1139965 [241]
  L)))))) (M 240607 (M 241663 (W 483325 [157] (M 499711 (M 524287 (D L) (D L)) (M 524287 (D L) (D L)))) (W
  483325 [157,337] (M 499711 (M 524287 (D L) (D L)) (M 524287 (W 1048573 [241] L) (W 1048573 [241] L))))) (M
  241663 (W 483325 [157,241] (M 499711 (M 524287 (M 962431 L L) (M 962431 L L)) (M 524287 (M 569983 (M 1048573 L
  L) (M 917317 L L)) (M 569983 (D L) (M 917317 L L))))) (W 483325 [157,241,337,373] (M 499711 (M 524287 (M
  962431 L L) (M 962431 L L)) (M 524287 (M 569983 (M 1048573 L L) (M 917317 L L)) (M 569983 L (M 917317 L
  L))))))))) (M 149503 (M 210943 (M 241663 (W 483325 [157] (M 499711 (M 524287 (D L) (D L)) (M 524287 (D L) (D
  L)))) (W 483325 [157,337] (M 499711 (M 524287 (D L) (D L)) (M 524287 (W 1048573 [241] L) (W 1048573 [241]
  L))))) (M 241663 (W 483325 [157] (M 499711 (M 524287 (D L) (D L)) (M 524287 (D L) (D L)))) (W 483325 [157,337]
  (M 499711 (M 524287 (D L) (D L)) (M 524287 (W 1048573 [241] L) L))))) (M 210943 (M 241663 (W 483325 [157,241]
  (M 499711 (M 524287 (D L) (D L)) (M 524287 (M 569983 (M 1048573 L L) (M 1048573 L L)) (M 569983 L L)))) (W
  483325 [157,241,337,373] (M 499711 (M 524287 (D L) L) L))) (M 240607 (M 241663 (W 483325 [157] L) (W 483325
  [157,337] L)) (M 241663 (W 483325 [157,241] L) (W 483325 [157,241,337,373] L)))))))))))))))
set_option maxHeartbeats 20000000 in
private theorem hc_28 : chk c_28 [16381,8191,127,103,73,61,37,31,19,13,7,59,313,157,79,3] [15493,13183,9343,1951,823,487,5] 16381 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_29 : T :=
  M 131071 U (W 262111 [139] (B 262111 U (D (M 524287 (M 1048447 U (M 1048573 U (D (M 2373247 U (D (D (M 9492991
  (M 12445567 (W 16777183 [1531] (B 16777183 (W 33554365 [239] (D (W 134217457 [439] L))) (W 33554365 [239] (D
  (W 134217457 [439] L))))) (W 16777183 [1531] (B 16777183 (D (D L)) (D (D L))))) (M 12445567 (W 16777183 [1531]
  (B 16777183 (W 33554365 [239] (D L)) (W 33554365 [239] (D L)))) (W 16777183 [1531] (B 16777183 (D (D L)) (D (D
  L)))))))))))) (M 1048447 (D (B 2096893 (M 2373247 (D (B 4746493 (D (M 12445567 (D (W 49782265 [173,239] (D
  L))) (D (W 49782265 [173] (D L))))) (D (M 12445567 (D (W 49782265 [239] L)) (D (D L)))))) (D (D (M 9492991 (M
  12445567 (D L) (D L)) (M 12445567 (D L) (D L)))))) (M 2373247 (D (B 4746493 (D (M 12445567 (D L) (D L))) (D (M
  12445567 (D L) (D L))))) (D (D L))))) (D (M 2373247 (D (B 4746493 (D L) (D L))) (D (D L)))))))))
set_option maxHeartbeats 20000000 in
private theorem hc_29 : chk c_29 [97231,31231,18541,8191,127,103,73,61,37,31,19,13,7,59,313,157,79,3] [16381,15493,13183,9343,1951,823,487,5] 97231 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_30 : T :=
  M 241663 U (M 262111 U (D (M 524287 U (M 1048447 U (D (M 2373247 U (M 3866623 U (M 4194271 U (D (M 9492991 (W
  18985981 [1531] (W 37971961 [157] (W 67108351 [233,10177] (B 67108351 (W 134216701 [439] (D L)) (W 134216701
  [439] (D L)))))) (W 17502703 [1531] (B 17502703 (W 35005405 [157] (M 67108351 (D L) (D L))) (W 35005405 [157]
  (W 67108351 [233,10177] (B 67108351 (D L) (D L))))))))))))))))
set_option maxHeartbeats 20000000 in
private theorem hc_30 : chk c_30 [210943,131071,31231,18541,8191,127,103,73,61,37,31,19,13,7,59,313,157,79,3] [97231,16381,15493,13183,9343,1951,823,487,5] 210943 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_31 : T :=
  M 262111 U (D (M 524287 U (M 1048447 U (W 2096893 [269] (M 2373247 (M 4194271 (M 4746493 U (M 6749383 U (D (W
  26997529 [1531,2803] (M 33554167 (M 54001663 (D (D L)) (D (M 199130311 L L))) (M 54001663 (D (W 216006649
  [229] L)) (D (W 199130311 [229] (B 199130311 L L))))))))) (M 4746493 (M 6749383 (D (D (W 53995057 [173] (M
  53995063 (M 67108351 U (D (D (D (W 607551103 [233] (B 607551103 U (W 1215102205 [8941] (M 2147483647 (W
  4294967293 [149] (W 8186956801 [9241,1087301] (B 8186956801 (W 16373913601 [149] (D L)) (W 16373913601 [149]
  (D L))))) (W 4294967293 [149] (W 8186956801 [1087301] (B 8186956801 (W 16373913601 [149] L) (W 16373913601
  [149] L)))))))))))) (M 67108351 (D (D (D (M 536866807 (W 607551103 [233] (B 607551103 (D (M 2147483647 (W
  4294967293 [149] (W 8589934585 [9241,36979,1087301] (W 17179869169 [7879] L))) (W 4294967293 [149] (W
  8589934585 [36979,1087301] (W 17179869169 [7879] L))))) (D (M 2147483647 (W 4294967293 [149] (W 8589934585
  [9241,1087301] L)) (W 4294967293 [149] (W 8589934585 [1087301] L)))))) (W 607551103 [233] (B 607551103 (D (M
  2147483647 (W 4294967293 [149] (W 8589934585 [761,9241,36979,1087301] L)) (W 4294967293 [149] L))) (D (M
  2147483647 (W 4294967293 [149] L) (W 4294967293 [149] L))))))))) (D (D (D (W 607551103 [233] (B 607551103 (W
  1215102205 [8941] L) (W 1215102205 [8941] L))))))))))) (D (W 26997529 [1531,2803] (W 53995057 [173] (M
  54001663 (M 67108351 (D L) (D L)) (M 67108351 (D L) (D L))))))) (M 6749383 (D (D (D (M 53995063 (M 67108351 (D
  L) L) (M 67108351 L L))))) (D (W 26997529 [1531,2803] (D L)))))) (M 4194271 (M 6749383 (M 9492991 (D (M
  33554167 (M 53995063 L L) (M 53995063 L L))) (D (M 33554167 (M 53995063 L L) (M 53995063 L L)))) (M 9492991 (W
  18985981 [1531] (W 33554167 [2803] (B 33554167 (M 54001663 L L) (M 54001663 L L)))) (M 15277783 (W 30555565
  [1531] L) (W 30555565 [1531,2803] L)))) (M 6749383 (M 9492991 (D (D L)) (D (D L))) (M 9492991 (W 18985981
  [1531] (W 37971961 [2803] L)) (M 15277783 (W 30555565 [1531] L) (W 30555565 [1531,2803] L))))))))))
set_option maxHeartbeats 20000000 in
private theorem hc_31 : chk c_31 [241663,131071,31231,18541,8191,127,103,73,61,37,31,19,13,7,59,313,157,79,3] [210943,97231,16381,15493,13183,9343,1951,823,487,5] 241663 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_32 : T :=
  D (B 524221 U (M 524287 U (D (M 1555711 (M 2373247 (M 4194271 U (M 4746493 U (W 9492985 [137] (M 12445687 U (D
  (W 49782745 [761] (W 67108351 [131] (B 67108351 (D (W 268433401 [137] (W 536866801 [5197] L))) (D (W 268433401
  [137] L)))))))))) (M 4194271 (W 8388541 [137] (M 9492991 (M 12445687 (D (W 33554167 [761] (B 33554167 (D (W
  134216665 [439] (D (W 536866657 [5197] L)))) (D (W 134216665 [439] (W 268433329 [229] L)))))) (D (W 33554167
  [761] (B 33554167 (W 67108333 [131] (W 134216665 [439] L)) (W 67108333 [131] (W 134216665 [439] L)))))) (M
  12445687 (D (W 33554167 [761] (B 33554167 (D (D L)) (D (D L))))) (D (W 33554167 [761] (B 33554167 (W 67108333
  [131] L) (W 67108333 [131] L))))))) (W 8388541 [137] (M 9492991 (M 12445687 (D (W 49782745 [761] L)) (D (W
  49782745 [761] L))) (M 12445687 (D (W 49782745 [761] L)) (D (W 49782745 [761] L))))))) (M 2373247 (M 3866623
  (M 4194271 (M 4746493 U (W 9492985 [137] (D (W 33554167 [761,2803] (B 33554167 (M 54001663 (D L) (D L)) (M
  54001663 (D L) (D L))))))) (M 4746493 (W 9492985 [137] (D (W 37971937 [761,2803] (W 54001663 [173] (B 54001663
  (M 67108351 (D L) (D L)) (M 67108351 (D L) (D L))))))) (W 9492985 [137] (D (W 37971937 [761,2803] L))))) (M
  4194271 (M 4746493 (W 9492985 [137] (D (W 33554167 [761,2803] (B 33554167 (W 54001663 [173] (B 54001663 (W
  108003325 [10177] L) (W 108003325 [10177] L))) (W 54001663 [173] (B 54001663 (W 108003325 [10177] L) (W
  108003325 [10177] L))))))) (W 9492985 [137] (D (W 33554167 [761,2803] (B 33554167 (M 54001663 L L) (M 54001663
  L L)))))) (M 4746493 (W 9492985 [137] (D (W 37971937 [761,2803] L))) (W 9492985 [137] (D (W 37971937
  [761,2803] L)))))) (M 3866623 (M 4194271 (W 8388541 [137] (M 9492991 (D (W 33554167 [761,2803] (B 33554167 L
  L))) (M 15277783 (D L) (W 30555565 [2803] L)))) (W 8388541 [137] (M 9492991 (D (W 37971961 [761,2803] L)) (M
  15277783 (D L) (W 30555565 [2803] L))))) (M 4194271 (W 8388541 [137] (M 9492991 (D (W 33554167 [761,2803] (B
  33554167 L L))) (M 15277783 (D L) (M 17502703 L (W 33554167 [761,2803] (B 33554167 L L)))))) (W 8388541 [137]
  (M 9492991 (D L) (M 15277783 L L))))))))))
set_option maxHeartbeats 20000000 in
private theorem hc_32 : chk c_32 [262111,131071,31231,18541,8191,127,103,73,61,37,31,19,13,7,59,313,157,79,3] [241663,210943,97231,16381,15493,13183,9343,1951,823,487,5] 262111 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_33 : T :=
  D (M 524287 (M 1048447 (M 1048573 (M 1555711 (M 2096893 (M 2373247 U (M 4194271 U (D (M 9492991 U (M 12445687
  U (D (D (W 67108351 [131] (B 67108351 U (D (M 151887871 U (W 303775741 [137] (W 607551481 [233] (M 607551487
  (W 1215102973 [8941] (M 2147477503 (M 2147483647 (M 3186096127 (W 6372192253 [149,9241,21407] (M 8186956801 (D
  (W 32747827201 [151] L)) (D (W 32747827201 [151] L)))) (W 6372192253 [149,9241,21407] (M 8186956801 (W
  16373913601 [5099] (W 32747827201 [151] L)) (W 16373913601 [5099] (W 32747827201 [151] L))))) (M 3186096127 (W
  6372192253 [149,21407] (M 8186956801 (D L) (D L))) (W 6372192253 [149,21407] (M 8186956801 (W 16373913601
  [5099] L) (W 16373913601 [5099] L))))) (M 2147483647 (M 3186096127 (W 6372192253 [149,9241,21407] (M
  8186956801 (D L) (D L))) (W 6372192253 [149,9241,21407] (M 8186956801 (W 16373913601 [5099] L) (W 16373913601
  [5099] L)))) (M 3186096127 (W 6372192253 [149,21407] (M 8186956801 (D L) (D L))) (W 6372192253 [149,21407] (M
  8186956801 L (W 16373913601 [5099] L))))))) (W 1158107941 [8941] (B 1158107941 (M 2147477503 (M 2147483647 (M
  3186096127 (W 6372192253 [9241,21407] (M 9264863527 (D L) (D L))) (W 6372192253 [9241,21407] (M 9264863527 (W
  18529727053 [5099] L) L))) (M 3186096127 (W 6372192253 [21407] (M 9264863527 L L)) (W 6372192253 [21407] L)))
  (M 2147483647 (M 3186096127 (W 6372192253 [9241,21407] (M 9264863527 L L)) (W 6372192253 [9241,21407] (M
  9264863527 L L))) (M 3186096127 (W 6372192253 [21407] L) (W 6372192253 [21407] L)))) (M 2147477503 (M
  2147483647 (M 2430205951 (M 3186096127 (W 4860411901 [149,9241,21407] (B 4860411901 (M 8186956801 (D L) (D L))
  (M 8186956801 (D L) (D L)))) (W 4860411901 [149,9241,21407] (B 4860411901 (M 8186956801 (W 16373913601 [5099]
  L) (W 16373913601 [5099] L)) (M 8186956801 L L)))) (M 3186096127 (W 6372192253 [149,263,9241,21407] (M
  8186956801 L L)) (W 6372192253 [149,263,9241,21407] (M 8186956801 L L)))) (M 2430205951 (M 3186096127 (W
  4860411901 [149,21407] (B 4860411901 (M 8186956801 L L) (M 8186956801 L L))) (W 4860411901 [149,21407] (B
  4860411901 (M 8186956801 L L) (M 8186956801 L L)))) (M 3186096127 (W 6372192253 [149,263,21407] L) (W
  6372192253 [149,263,21407] L)))) (M 2147483647 (M 2430205951 (M 3186096127 (W 4860411901 [149,9241,21407] (B
  4860411901 (M 8186956801 L (D L)) (M 8186956801 L L))) (W 4860411901 [149,9241,21407] (B 4860411901 (M
  8186956801 L L) (M 8186956801 L L)))) (M 3186096127 (W 6372192253 [149,263,9241,21407] (M 8186956801 L L)) (W
  6372192253 [149,263,9241,21407] L))) (M 2430205951 (M 3186096127 (W 4860411901 [149,21407] (B 4860411901 (M
  8186956801 L L) (M 8186956801 L L))) (W 4860411901 [149,21407] (B 4860411901 (M 8186956801 L L) (M 8186956801
  L L)))) (M 3186096127 (W 6372192253 [149,263,21407] L) (W 6372192253 [149,263,21407] L))))))))))))))))))))) (M
  2373247 (M 4194271 U (M 4746493 U (D (M 12445687 U (D (D (W 67108351 [131] (B 67108351 (D (W 268433401 [137]
  (D L))) (D (W 268433401 [137] (D L))))))))))) (M 4194271 (D (M 9492991 (M 12445687 (D (M 33554167 (D (W
  134216665 [439] (D (D (W 1073733313 [233] L))))) (D (W 134216665 [439] (W 268433329 [229] (D L)))))) (D (M
  33554167 (W 67108333 [131] (W 134216665 [439] (W 268433329 [137] L))) (W 67108333 [131] (W 134216665 [439]
  L))))) (M 12445687 (D (M 33554167 (D (D L)) (D (D L)))) (D (M 33554167 (W 67108333 [131] (D L)) (W 67108333
  [131] L)))))) (D (M 9492991 (M 12445687 (D (D (M 67108351 L L))) (D (D L))) (M 12445687 (D (D L)) (D (D
  L)))))))) (M 2096893 (M 2373247 (M 3866623 U (M 4194271 U (M 4746493 (D (D (W 37971937 [2803] (W 54001663
  [173] (B 54001663 U (W 67108351 [10177] (B 67108351 U (D (D (M 471713023 (W 607551103 [233] (B 607551103 (W
  1215102205 [271,6091,8941] (W 2147477503 [9007] (B 2147477503 L L))) (W 1215102205 [271,6091,8941] (W
  2147477503 [9007] (B 2147477503 L L))))) (W 607551103 [233] (B 607551103 (W 1215102205 [271,6091,8941] (W
  2147477503 [113,9007] (B 2147477503 L L))) (W 1215102205 [271,6091,8941] (W 2147477503 [113,9007] (B
  2147477503 L L))))))))))))))) (D (D (W 37971937 [2803] (M 54001663 (W 67108351 [10177] (B 67108351 (D L) (D
  L))) (W 67108351 [10177] (B 67108351 (D L) (D L)))))))))) (M 3866623 (M 4194271 (D (M 9492991 (D (W 33554167
  [2803] (B 33554167 (M 54001663 U (W 108003325 [439] (D (D (W 864026593 [233,271,6043] (W 1073733343 [6091] (B
  1073733343 (W 2147466685 [9007] L) (W 2147466685 [9007] L)))))))) (M 54001663 (W 108003325 [439] (W 216006649
  [229] (D (W 864026593 [233,6043] L)))) (W 108003325 [439] (W 216006649 [229] (D L))))))) (M 15277783 (D (M
  33554167 (D (W 134216665 [6653] (D (W 536866657 [6043] L)))) (D (W 134216665 [6653] (W 268433329 [229] L)))))
  (W 30555565 [2803] (M 33554167 (M 54001663 (D (M 151887871 (D L) (D L))) (D (M 151887871 (D L) L))) (M
  54001663 (D (W 151887871 [229] (B 151887871 L L))) (D (W 151887871 [229] (B 151887871 L L))))))))) (D (M
  9492991 (D (W 37971961 [2803] (M 54001663 (M 67108351 (W 134216701 [439] L) (W 134216701 [439] L)) (M 67108351
  (W 134216701 [439] L) L)))) (M 15277783 (D (D L)) (W 30555565 [2803] (M 54001663 L L)))))) (M 4194271 (D (M
  9492991 (D (W 33554167 [2803] (B 33554167 (M 54001663 (W 108003325 [439,10177] L) (W 108003325 [439,10177] L))
  (M 54001663 (W 108003325 [439,10177] L) (W 108003325 [439,10177] L))))) (M 15277783 (D (M 33554167 (W 67108333
  [10177] L) (W 67108333 [10177] L))) (M 17502703 (W 33554167 [2803] (B 33554167 (M 54001663 L L) (M 54001663 L
  L))) (W 33554167 [2803] (B 33554167 (M 54001663 L L) (M 54001663 L L))))))) (D (M 9492991 (D (W 37971961
  [2803] L)) (M 15277783 (D L) (M 17502703 (W 35005405 [2803] L) (W 35005405 [2803] L)))))))) (M 2373247 (M
  3866623 (M 4194271 (M 4746493 U (D (D (W 33554167 [2803] (B 33554167 (M 54001663 (D (D L)) (D L)) (M 54001663
  (D L) (D L))))))) (M 4746493 (D (D (W 37971937 [2803] (W 54001663 [173] (B 54001663 (M 67108351 (D L) (D L))
  (M 67108351 (D L) (D L))))))) (D (D (W 37971937 [2803] (M 54001663 L L)))))) (M 4194271 (M 4746493 (D (D (W
  33554167 [2803] (B 33554167 (W 54001663 [173] (B 54001663 (W 108003325 [10177] L) (W 108003325 [10177] L))) (W
  54001663 [173] (B 54001663 (W 108003325 [10177] L) (W 108003325 [10177] L))))))) (D (D (W 33554167 [2803] (B
  33554167 (M 54001663 L L) (M 54001663 L L)))))) (M 4746493 (D (D (W 37971937 [2803] L))) (D (D (W 37971937
  [2803] L)))))) (M 3866623 (M 4194271 (D (M 9492991 (D (W 33554167 [2803] (B 33554167 (M 54001663 L L) (M
  54001663 L L)))) (M 15277783 (D L) (W 30555565 [2803] L)))) (D (M 9492991 (D (W 37971961 [2803] L)) (M
  15277783 (D L) (W 30555565 [2803] L))))) (M 4194271 (D (M 9492991 (D (W 33554167 [2803] (B 33554167 L L))) (M
  15277783 (D L) (M 17502703 (W 33554167 [2803] (B 33554167 L L)) (W 33554167 [2803] (B 33554167 L L)))))) (D (M
  9492991 (D L) (M 15277783 L (M 17502703 L L))))))))) (M 1555711 (M 2096893 (M 2373247 (M 4194271 (M 4746493 (D
  (M 12445687 (M 16777183 U (M 33554167 U (W 67108333 [173] (D (W 268433329 [229] (D (W 607551103 [233] (B
  607551103 (D (M 2147483647 (W 4294967293 [149,21407] L) (W 4294967293 [149,21407] L))) (D (M 2147483647 (W
  4294967293 [149,21407] L) (W 4294967293 [149,21407] L))))))))))) (M 16777183 (M 33554167 U (W 67108333
  [131,173] (D (W 268433329 [137,229] (D (W 607551103 [233] (B 607551103 (D L) L))))))) (M 33554167 (W 67108333
  [131,173] (D (W 268433329 [137] (D L)))) (W 67108333 [131,173] (D (W 268433329 [137,229] L))))))) (D (M
  12445687 (M 16777183 (M 33554167 (D (D L)) (D (D L))) (M 33554167 (D (D L)) (D (D L)))) (M 16777183 (M
  33554167 (W 67108333 [131] (D L)) (W 67108333 [131] (D L))) (M 33554167 (W 67108333 [131] L) (W 67108333 [131]
  L)))))) (M 4746493 (D (M 12445687 (M 16777183 (D (W 67108351 [173] (B 67108351 (D L) (D L)))) (D (W 67108351
  [173] (B 67108351 (D L) L)))) (M 16777183 (D (W 67108351 [131,173] (B 67108351 L L))) (D (W 67108351 [131,173]
  (B 67108351 L L)))))) (D (M 12445687 (M 16777183 (D (M 67108351 L L)) (D (M 67108351 L L))) (M 16777183 (D (W
  67108351 [131] (B 67108351 L L))) (D L)))))) (M 4194271 (D (M 9492991 (M 12445687 (M 16777183 (M 33554167 (D
  L) (D L)) (M 33554167 L L)) (M 16777183 (M 33554167 L L) (M 33554167 L L))) (M 12445687 (M 16777183 (M
  33554167 L L) (M 33554167 L L)) (M 16777183 (M 33554167 L L) (M 33554167 L L))))) (D (M 9492991 (M 12445687 (M
  16777183 (D L) (D L)) (M 16777183 (D L) (D L))) (M 12445687 (M 16777183 (D L) (D L)) (M 16777183 (D L) L))))))
  (M 2373247 (M 4194271 (M 4746493 (D (M 12445687 (M 16777183 (M 33554167 (W 67108333 [173] L) (W 67108333 [173]
  L)) (M 33554167 (W 67108333 [173] L) L)) (M 16777183 (M 33554167 (W 67108333 [131,173] L) L) (M 33554167 L
  L)))) (D (M 12445687 (M 16777183 (M 33554167 L L) (M 33554167 L L)) (M 16777183 (M 33554167 L L) (M 33554167 L
  L))))) (M 4746493 (D (M 12445687 (M 16777183 (D L) (D L)) (M 16777183 (D L) (D L)))) (D (M 12445687 (M
  16777183 (D L) (D L)) (M 16777183 (D L) L))))) (M 4194271 (D (M 9492991 (M 12445687 (M 16777183 (M 33554167 L
  L) L) (M 16777183 L L)) (M 12445687 (M 16777183 L L) (M 16777183 L L)))) (D (M 9492991 (M 12445687 (M 16777183
  L L) L) (M 12445687 L L)))))) (M 2096893 (M 2373247 (M 3866623 (M 4194271 (M 4746493 (D (M 16777183 (W
  33554167 [2803] (B 33554167 (W 54001663 [173] (B 54001663 L L)) (W 54001663 [173] (B 54001663 L L)))) (W
  33554167 [2803] (B 33554167 (W 54001663 [173] (B 54001663 L L)) (W 54001663 [173] (B 54001663 L L)))))) (D (M
  16777183 (W 33554167 [2803] (B 33554167 L L)) (W 33554167 [2803] (B 33554167 L L))))) (M 4746493 (D (M
  16777183 (W 33554365 [2803] L) (W 33554365 [2803] L))) (D (M 16777183 (W 33554365 [2803] L) (W 33554365 [2803]
  L))))) (M 4194271 (M 4746493 (D (M 16777183 (W 33554167 [2803] (B 33554167 L L)) (W 33554167 [2803] (B
  33554167 L L)))) (D (M 16777183 (W 33554167 [2803] (B 33554167 L L)) (W 33554167 [2803] (B 33554167 L L)))))
  (M 4746493 (D (M 16777183 (W 33554365 [2803] L) (W 33554365 [2803] L))) (D (M 16777183 L L))))) (M 3866623 (M
  4194271 (D (M 9492991 (M 16777183 (W 33554167 [2803] (B 33554167 L L)) (W 33554167 [2803] (B 33554167 L L)))
  (M 15277783 (M 16777183 L L) (M 16777183 (W 33554167 [2803] (B 33554167 L L)) L)))) (D (M 9492991 (M 16777183
  L L) (M 15277783 L L)))) (M 4194271 (D (M 9492991 (M 16777183 L L) (M 15277783 L L))) (D (M 9492991 (M
  16777183 L L) (M 15277783 L L)))))) (M 2373247 (M 3866623 (M 4194271 (M 4746493 (D (M 16777183 (W 33554167
  [2803] (B 33554167 L L)) (W 33554167 [2803] (B 33554167 L L)))) (D (M 16777183 L L))) (M 4746493 (D (M
  16777183 L L)) (D (M 16777183 L L)))) (M 4194271 (M 4746493 (D (M 16777183 L L)) (D (M 16777183 L L))) (M
  4746493 (D (M 16777183 L L)) (D (M 16777183 L L))))) (M 3866623 (M 4194271 (D (M 9492991 (M 16777183 L L) (M
  15277783 L L))) (D (M 9492991 (M 16777183 L L) (M 15277783 L L)))) (M 4194271 (D (M 9492991 (M 16777183 L L)
  (M 15277783 L L))) (D (M 9492991 L L)))))))) (M 1048573 (M 1555711 (M 2373247 (M 4194271 (M 4746493 (D (M
  12445687 (W 24891373 [1531] (M 33554167 (W 67108333 [173] L) L)) (W 24891373 [1531] (M 33554167 L L)))) (D (M
  12445687 (W 24891373 [1531] L) (W 24891373 [1531] L)))) (M 4746493 (D (M 12445687 (W 24891373 [1531] L) (W
  24891373 [1531] L))) (D (M 12445687 (W 24891373 [1531] L) (W 24891373 [1531] L))))) (M 4194271 (D (M 9492991
  (M 12445687 (W 24891373 [1531] L) (W 24891373 [1531] L)) (M 12445687 (W 24891373 [1531] L) (W 24891373 [1531]
  L)))) (D (M 9492991 (M 12445687 (W 24891373 [1531] L) L) (M 12445687 L L))))) (M 2373247 (M 3866623 (M 4194271
  (M 4746493 (M 6749383 (D (D L)) (D (W 26997529 [1531,2803] L))) (M 6749383 (D (D L)) (D (W 26997529
  [1531,2803] L)))) (M 4746493 (M 6749383 (D (D L)) (D (W 26997529 [1531,2803] L))) (M 6749383 (D L) (D L)))) (M
  4194271 (M 4746493 (M 6749383 (D (D L)) (D (W 26997529 [1531,2803] L))) (M 6749383 (D L) (D L))) (M 4746493 (M
  6749383 (D L) (D L)) (M 6749383 (D L) (D L))))) (M 3866623 (M 4194271 (M 6749383 (M 9492991 (D L) (D L)) (M
  9492991 (W 18985981 [1531] L) (M 15277783 L L))) (M 6749383 (M 9492991 (D L) (D L)) (M 9492991 (W 18985981
  [1531] L) (M 15277783 L L)))) (M 4194271 (M 6749383 (M 9492991 (D L) L) (M 9492991 (W 18985981 [1531] L) (M
  15277783 L L))) (M 6749383 (M 9492991 L L) (M 9492991 L L)))))) (M 1555711 (M 2373247 (M 4194271 (M 4746493 (D
  (M 12445687 L L)) (D L)) (M 4746493 (D L) (D L))) (M 4194271 (D L) (D L))) (M 2373247 (M 3866623 (M 4194271 (M
  4746493 (M 6749383 (D L) (D L)) (M 6749383 (D L) (D L))) (M 4746493 (M 6749383 (D L) (D L)) (M 6749383 (D L)
  (D L)))) (M 4194271 (M 4746493 (M 6749383 (D L) (D L)) (M 6749383 (D L) (D L))) (M 4746493 (M 6749383 (D L) (D
  L)) (M 6749383 L (D L))))) (M 3866623 (M 4194271 (M 6749383 L (M 9492991 L L)) (M 6749383 L L)) (M 4194271 (M
  6749383 L L) (M 6749383 L L))))))) (M 1048447 (M 1555711 (M 2096893 (M 2373247 (M 4194271 (M 4746493 (D L) (D
  L)) (M 4746493 (D L) (D L))) (M 4194271 (D L) (D L))) (M 2373247 (M 4194271 (M 4746493 (D L) (D L)) (M 4746493
  (D L) (D L))) (M 4194271 (D L) L))) (M 2096893 (M 2373247 (M 3866623 (M 4194271 (M 4746493 (D L) (D L)) (M
  4746493 (D L) (D L))) (M 4194271 (M 4746493 (D L) (D L)) (M 4746493 (D L) (D L)))) (M 3866623 (M 4194271 (D L)
  (D L)) (M 4194271 (D L) (D L)))) (M 2373247 (M 3866623 (M 4194271 (M 4746493 (D L) (D L)) (M 4746493 (D L) (D
  L))) (M 4194271 (M 4746493 (D L) (D L)) (M 4746493 (D L) L))) (M 3866623 (M 4194271 (D L) (D L)) (M 4194271 (D
  L) L))))) (M 1555711 (M 2373247 (M 4194271 L L) (M 4194271 L L)) (M 2373247 (M 3866623 L L) (M 3866623 L
  L)))))
set_option maxHeartbeats 20000000 in
private theorem hc_33 : chk c_33 [131071,31231,18541,8191,127,103,73,61,37,31,19,13,7,59,313,157,79,3] [262111,241663,210943,97231,16381,15493,13183,9343,1951,823,487,5] 262111 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_34 : T :=
  M 210943 (M 241663 (M 262111 U (D (M 524287 (M 1048447 (M 1048573 U (W 2096893 [269] (B 2096893 (M 2373247 U
  (D (D (M 9492991 (M 16777183 (W 33554365 [157] (D (W 134217457 [439] L))) (W 33554365 [157] (D L))) (M
  16777183 (W 33554365 [157] (D L)) (W 33554365 [157] (D L))))))) (M 2373247 (D (B 4746493 (D (M 16777183 (W
  33554365 [157] (W 67108729 [173] (D L))) (W 33554365 [157] (W 67108729 [173] (D L))))) (D (M 16777183 (W
  33554365 [157] (D L)) (W 33554365 [157] (D L)))))) (D (D (M 9492991 (M 16777183 (W 33554365 [157] L) (W
  33554365 [157] L)) (M 16777183 (W 33554365 [157] L) (W 33554365 [157] L))))))))) (M 1048573 (W 2097145 [269]
  (M 2373247 (D (B 4746493 (D (W 18985969 [1531] (W 37971937 [157] (W 75943873 [173] (D L))))) (D (W 18985969
  [1531] (W 37971937 [157] (D L)))))) (D (D (M 9492991 (W 18985981 [1531] (W 37971961 [157] L)) (W 18985981
  [1531] (W 37971961 [157] L))))))) (W 2097145 [269] (M 2373247 (D (B 4746493 (D (W 16777183 [1531] (B 16777183
  L L))) (D (W 16777183 [1531] (B 16777183 L L))))) (D (D L)))))) (M 1048447 (W 2096893 [269] (B 2096893 (M
  2373247 (D (B 4746493 (D L) (D L))) (D (D L))) (M 2373247 (D (B 4746493 (D L) (D L))) (D (D L))))) (W 2096893
  [269] (M 2373247 (D L) (D L))))))) (M 262111 (D (B 524221 (M 524287 (D (B 1048573 U (D (M 2373247 U (M 3866623
  U (D (M 9492991 (W 16777183 [1447] (B 16777183 (W 33554365 [157] (W 67108729 [233,10177] (W 134217457 [439] (D
  (M 471713023 L (W 943426045 [233] L)))))) (W 33554365 [157] (W 67108729 [233,10177] (W 123731731 [439] (B
  123731731 (D L) (D L))))))) (W 16777183 [1447] (B 16777183 (M 17502703 (W 35005405 [157] (D (D (D L)))) (W
  35005405 [157] (W 70010809 [233,10177] (D L)))) (M 17502703 (W 35005405 [157] (D (D L))) (W 35005405 [157] (W
  70010809 [233,10177] (M 123731731 L L))))))))))))) (D (D (M 2373247 (M 3866623 (M 4746493 (D (W 18985969
  [1447] L)) (D (W 18985969 [1447] L))) (M 4746493 (D (W 18985969 [1447] L)) (D L))) (M 3866623 (D L) (D L))))))
  (M 524287 (D (B 1048573 (D (M 2373247 (M 3866623 (M 4746493 (W 9492985 [137] (D (W 37971937 [157,761] (W
  75943873 [173] L)))) (W 9492985 [137] (D (W 37971937 [157,761] L)))) (M 4746493 (W 9492985 [137] (D (W
  37971937 [157,761] L))) (W 9492985 [137] (D (W 37971937 [157,761] L))))) (M 3866623 (D (W 9492991 [137] (B
  9492991 (D (W 37971961 [157,761] L)) (D L)))) (D (W 9492991 [137] (B 9492991 (D L) (M 17502703 L L))))))) (D
  (M 2373247 (M 3866623 (M 4746493 (W 9492985 [137] (M 16777183 L L)) (W 9492985 [137] (M 16777183 L L))) (M
  4746493 (W 9492985 [137] (M 16777183 L L)) (W 9492985 [137] (M 16777183 L L)))) (M 3866623 (D (W 9492991 [137]
  (B 9492991 L L))) (D L)))))) (D (D (M 2373247 (M 3866623 (M 4746493 L L) (M 4746493 L L)) (M 3866623 L
  L))))))) (D (M 524287 (M 1048447 (M 1048573 (M 2096893 (M 2373247 (M 3866623 (M 4746493 (D L) (D L)) (M
  4746493 (D L) (D L))) (M 3866623 (D L) (D L))) (M 2373247 (M 3866623 (M 4746493 (D L) (D L)) (M 4746493 L L))
  (M 3866623 (D L) (D L)))) (M 2096893 (M 2373247 (M 3866623 (M 4746493 L L) (M 4746493 L L)) (M 3866623 L L))
  (M 2373247 (M 3866623 L L) (M 3866623 L L)))) (M 1048573 (D (M 2373247 (M 3866623 L L) (M 3866623 L L))) (D (M
  2373247 (M 3866623 L L) (M 3866623 L L))))) (M 1048447 (D L) (D L)))))) (M 241663 (M 262111 (D (B 524221 (M
  524287 (D (B 1048573 U (W 2097145 [269] (M 2373247 (D (B 4746493 (D (W 16777183 [1447] (B 16777183 (W 33554365
  [2803] (W 54001663 [173] (B 54001663 (D (D L)) (D (M 199130311 L L))))) (W 33554365 [2803] (W 54001663 [173]
  (B 54001663 (D L) (M 108003121 L L))))))) (D (W 16777183 [1447] (B 16777183 (W 33554365 [2803] (M 54001663 L
  L)) (W 33554365 [2803] (M 54001663 L L))))))) (D (D (M 9492991 (W 16777183 [1447] (B 16777183 (W 33554365
  [2803] L) (W 33554365 [2803] L))) (M 15277783 (W 16777183 [1447] (B 16777183 (D L) (D L))) (W 16777183 [1447]
  (B 16777183 (W 33554365 [2803] L) (W 33554365 [2803] L))))))))))) (D (W 2097145 [269] (M 2373247 (D (B 4746493
  (D L) (D L))) (D (D L)))))) (M 524287 (D (B 1048573 (W 2097145 [269] (M 2373247 (D (B 4746493 (W 9492985 [137]
  (D L)) (W 9492985 [137] (D L)))) (D (W 9492985 [137] L)))) (W 2097145 [269] (M 2373247 (D (B 4746493 (W
  9492985 [137] L) (W 9492985 [137] L))) (D (W 9492985 [137] L)))))) (D (W 2097145 [269] (M 2373247 (D L) (D
  L))))))) (D (M 524287 (M 1048447 (M 1048573 (W 2096893 [269] (B 2096893 (M 2373247 (D L) (D L)) (M 2373247 (D
  L) (D L)))) (W 2096893 [269] (B 2096893 (M 2373247 (D L) (D L)) (M 2373247 (D L) (D L))))) (M 1048573 (W
  2097145 [269] (M 2373247 (D L) (D L))) (W 2097145 [269] (M 2373247 (D L) (D L))))) (M 1048447 (W 2096893 [269]
  L) (W 2096893 [269] L))))) (M 262111 (D (B 524221 (M 524287 (D (B 1048573 (M 1555711 (M 2373247 (D (B 4746493
  (D L) (D L))) (D L)) (M 2373247 (M 3866623 (M 4746493 (D L) (D L)) (M 4746493 (D L) L)) (M 3866623 (D L) (D
  L)))) (M 1555711 (M 2373247 (D L) (D L)) (M 2373247 (M 3866623 L L) (M 3866623 L L))))) (D (M 1555711 (M
  2373247 L L) (M 2373247 L L)))) (M 524287 (D (B 1048573 (M 1555711 (M 2373247 (D L) (D L)) (M 2373247 (M
  3866623 L L) (M 3866623 L L))) (M 1555711 (M 2373247 (D L) L) (M 2373247 (M 3866623 L L) L)))) (D (M 1555711 L
  (M 2373247 L L)))))) (D (M 524287 (M 1048447 (M 1048573 (M 1555711 (M 2096893 L L) (M 2096893 L L)) (M 1555711
  L (M 2096893 L L))) (M 1048573 (M 1555711 L (M 2373247 L L)) (M 1555711 L L))) (M 1048447 (M 1555711 L L) (M
  1555711 L L))))))
set_option maxHeartbeats 20000000 in
private theorem hc_34 : chk c_34 [31231,18541,8191,127,103,73,61,37,31,19,13,7,59,313,157,79,3] [131071,97231,16381,15493,13183,9343,1951,823,487,5] 131071 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_35 : T :=
  M 50263 (D (M 131071 (M 241663 (M 262111 (D (B 524221 (M 524287 (D (B 1048573 (W 2097145 [269] (M 2373247 (M
  4194271 (M 4746493 L L) L) (M 4194271 L L))) (W 2097145 [269] (M 2373247 (M 4194271 L L) (M 4194271 L L)))))
  (D (W 2097145 [269] L))) (M 524287 (D (B 1048573 (W 2097145 [269] (M 2373247 (M 4194271 L L) (M 4194271 L L)))
  (W 2097145 [269] (M 2373247 L L)))) (D (W 2097145 [269] L))))) (D (M 524287 (M 1048447 (M 1048573 (W 2096893
  [269] (B 2096893 L L)) (W 2096893 [269] (B 2096893 L L))) (M 1048573 (W 2097145 [269] L) (W 2097145 [269] L)))
  (M 1048447 (W 2096893 [269] L) (W 2096893 [269] L))))) (M 262111 (D (B 524221 (M 524287 (D (B 1048573 (D L) (D
  L))) (D (D L))) (M 524287 (D (B 1048573 (D L) (D L))) (D (D L))))) (D (M 524287 (M 1048447 (M 1048573 (M
  2096893 L L) (M 2096893 L L)) (M 1048573 (D L) (D L))) (M 1048447 L L))))) (M 241663 (M 262111 (D (B 524221 (M
  524287 (D (B 1048573 (W 2097145 [269] L) (W 2097145 [269] L))) (D L)) (M 524287 (D L) (D L)))) (D (M 524287 (M
  1048447 L L) (M 1048447 L L)))) (M 262111 (D (B 524221 (M 524287 (D L) (D L)) (M 524287 (D L) (D L)))) (D
  L))))) (M 97231 (M 131071 (W 262111 [139] (B 262111 (M 499711 (M 524221 (M 524287 (D L) (D L)) (M 524287 (D L)
  (D L))) (M 524221 (M 524287 (D L) (D L)) (M 524287 (D L) (D L)))) (M 499711 (M 524287 (M 1048447 L L) (M
  1048447 L L)) (M 524287 (W 1048447 [181] (B 1048447 L L)) (W 1048447 [181] (B 1048447 L L)))))) (W 262111
  [139] (B 262111 (M 499711 L L) (M 499711 L L)))) (M 131071 (M 210943 (M 241663 (M 262111 (M 499711 (M 524221
  (M 524287 (D L) (D L)) (M 524287 (D L) (D L))) (M 524221 (M 524287 (D L) (D L)) (M 524287 (D L) (D L)))) (M
  499711 (M 524287 (M 1048447 L L) (M 1048447 L L)) (M 524287 (W 1048447 [181] (B 1048447 L L)) (W 1048447 [181]
  (B 1048447 L L))))) (M 262111 (M 499711 (M 524221 (M 524287 (D L) (D L)) (M 524287 (D L) (D L))) (M 524221 (M
  524287 (W 1048573 [241] L) (W 1048573 [241] L)) (M 524287 (W 1048573 [241] L) (W 1048573 [241] L)))) (M 499711
  (M 524287 (M 1048447 L L) (M 1048447 L L)) L))) (M 241663 (M 262111 (M 499711 (M 524221 (M 524287 (D L) (D L))
  (M 524287 (D L) (D L))) (M 524221 (M 524287 (D L) (D L)) (M 524287 (D L) (D L)))) (M 499711 (M 524287 (M
  1048447 L L) L) L)) (M 262111 (M 499711 (M 524221 (M 524287 (D L) (D L)) L) L) (M 499711 L L)))) (M 210943 (M
  241663 (M 262111 (M 499711 L L) (M 499711 L L)) (M 262111 (M 499711 L L) (M 499711 L L))) (M 241663 (M 262111
  (M 499711 L L) (M 499711 L L)) (M 262111 (M 499711 L L) (M 499711 L L))))))
set_option maxHeartbeats 20000000 in
private theorem hc_35 : chk c_35 [18541,8191,127,103,73,61,37,31,19,13,7,59,313,157,79,3] [31231,16381,15493,13183,9343,1951,823,487,5] 31231 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_36 : T :=
  M 31231 (M 52321 (W 104641 [137] (W 131071 [269] (B 131071 (M 149503 U (M 241663 U (M 262111 U (W 524221 [373]
  (M 524287 U (M 1048447 (M 1674271 U (M 2096893 (M 3866623 U (M 4194271 U (M 6697087 U (D (W 18238903 [4999] (B
  18238903 (M 26788351 (D (W 67108351 [3389,10177] (B 67108351 U (D (M 145911223 (D (W 583644889 [233] (W
  1167289777 [8941] (W 2147483647 [113] (B 2147483647 (M 3428908927 (W 6857817853 [9241,21407] L) (W 6857817853
  [9241,21407] L)) (M 3428908927 L L)))))) (D (W 583644889 [233] (W 1167289777 [8941] (W 2147483647 [113] (B
  2147483647 L L)))))))))) (D (W 67108351 [10177] (B 67108351 (D (M 145911223 (D (M 536866807 (W 1073733613
  [233] L) L)) (D (M 536866807 L L)))) (D (M 145911223 (D (W 583644889 [233] L)) (D L))))))) (M 26788351 (M
  38273023 (W 67108351 [3389,10177] (B 67108351 (D (D (M 471713023 (M 536866807 (W 1073733613 [233] L) (W
  1073733613 [233] L)) (M 536866807 (W 1073733613 [233] L) (W 1073733613 [233] L))))) (D (D (M 471713023 L
  L))))) (W 67108351 [3389,10177] (B 67108351 (D (D (M 282263551 (M 536866807 L L) (W 471713023 [14447] (B
  471713023 L L))))) (W 134216701 [4987] (D L))))) (M 30555463 (D (W 67108351 [10177] (B 67108351 (D (D L)) (D
  (D L))))) (M 38273023 (W 67108351 [10177] (B 67108351 (D (D L)) (D (D L)))) (W 67108351 [10177] (B 67108351 (D
  (D L)) (W 134216701 [4987] (D L))))))))))))) (M 3866623 (M 4194271 (M 6697087 U (D (M 18238903 (M 26788351 U
  (M 33554167 U (D (D (W 145911223 [229] (B 145911223 (D (W 583644889 [233,6043] (D L))) (D (W 583644889
  [233,6043] L)))))))) (M 26788351 (M 33554167 (M 38273023 U (W 76546045 [3389] (D (D (W 612368353 [233,6043] (M
  1073733343 L L)))))) (M 38273023 (W 76546045 [3389] (W 153092089 [229] (D (W 612368353 [233,6043] (D L))))) (W
  76546045 [3389] (W 153092089 [229] (D (W 612368353 [233,6043] L)))))) (M 30555463 (M 33554167 (D (D (D (W
  536866657 [6043] (W 1073733313 [233] L))))) (D (D (W 268433329 [229] (W 536866657 [6043] L))))) (M 33554167 (M
  38273023 (D (D (D (W 612368353 [233,6043] L)))) (D (D (D L)))) (M 38273023 (D (W 153092089 [229] (D L))) (D (W
  153092089 [229] (D L)))))))))) (M 6697087 (D (M 18238903 (D (M 67108351 (D (M 145911223 L L)) (D L))) (D (M
  38273023 (M 67108351 (D L) (D L)) (M 67108351 (D L) (W 134216701 [4987] L)))))) (D (M 18238903 (M 26788351 (D
  (W 67108351 [3389] (B 67108351 L L))) (D L)) (M 26788351 (M 38273023 (W 67108351 [3389] (B 67108351 L L)) (W
  67108351 [3389] (B 67108351 L L))) (M 30555463 (D L) (M 38273023 (M 67108351 L L) (M 67108351 L L)))))))) (M
  4194271 (M 6697087 (D (W 18238903 [4999] (B 18238903 (M 33554167 (W 67108333 [10177] (D L)) (W 67108333
  [10177] (D L))) (M 33554167 (M 38273023 (W 76546045 [10177] (D L)) (W 76546045 [10177] (D L))) (M 38273023 (W
  76546045 [10177] (W 153092089 [229] L)) (W 76546045 [10177] (W 153092089 [229] L))))))) (D (W 18238903 [4999]
  (B 18238903 (M 26788351 (M 33554167 (W 67108333 [3389,10177] L) (W 67108333 [3389,10177] L)) (M 33554167 (W
  67108333 [10177] L) (W 67108333 [10177] L))) (M 26788351 (M 33554167 (M 38273023 (W 76546045 [3389,10177] L)
  (W 76546045 [3389,10177] L)) (M 38273023 (W 76546045 [3389,10177] L) (W 76546045 [3389,10177] L))) (M 30555463
  (M 33554167 (W 67108333 [10177] L) (W 67108333 [10177] L)) (M 33554167 (M 38273023 (W 76546045 [10177] L) (W
  76546045 [10177] L)) (M 38273023 (W 76546045 [10177] L) (W 76546045 [10177] L))))))))) (M 6697087 (D (W
  18238903 [4999] (B 18238903 (D (W 67108351 [10177] (B 67108351 L L))) (D (M 38273023 (W 67108351 [10177] (B
  67108351 L L)) L))))) (D (W 18238903 [4999] (B 18238903 (M 26788351 (D L) L) (M 26788351 (M 38273023 L L) (M
  30555463 L L)))))))))) (M 1674271 (D (M 3866623 (M 4194271 (D (W 16777081 [1531] (M 18238903 (M 33554167 (D L)
  (D L)) (M 33554167 (M 38273023 (D L) (D L)) (M 38273023 (D L) L))))) (D (W 16777081 [1531] (M 18238903 (D L)
  (D L))))) (M 4194271 (D (W 16777081 [1531] (W 18238903 [4999] (B 18238903 (M 33554167 L L) (M 33554167 L
  L))))) (D (W 16777081 [1531] (W 18238903 [4999] (B 18238903 L L))))))) (D (M 3866623 (M 4194271 (M 6697087 (D
  (W 18238903 [1531] (B 18238903 L L))) (D (W 18238903 [1531] (B 18238903 L L)))) (M 6697087 (D (W 18238903
  [1531] (B 18238903 L L))) (D L))) (M 4194271 (M 6697087 (D (W 18238903 [1531,4999] (B 18238903 L L))) (D L))
  (M 6697087 (D L) (D L)))))))))))) (M 149503 (M 241663 U (M 262111 U (D (M 524287 (M 1048447 U (M 1048573 U (M
  1674271 U (D (M 3866623 (M 6697087 (D (W 16777183 [1531] (B 16777183 (D (D (D (M 214306783 L L)))) (D (D (D
  L)))))) (D (W 16777183 [1531] (B 16777183 (M 26788351 (D (W 107153401 [3389] L)) (D (D L))) (M 26788351 (D (W
  107153401 [3389] L)) (D L)))))) (M 6697087 (D (W 16777183 [1531] (B 16777183 (D (M 35282707 (D L) (W 70565413
  [10177] L))) (D (M 35282707 (D L) (W 70565413 [10177] L)))))) (D (W 16777183 [1531] (B 16777183 (M 26788351 (M
  35282707 L L) (M 35282707 L L)) (M 26788351 (M 35282707 L L) (M 35282707 L L))))))))))) (M 1048447 (M 1674271
  (M 2096893 (M 3866623 (D (D (D (D (D L))))) (D (D (D (M 35282707 L L))))) (M 3866623 (D (D (D L))) (D (D L))))
  (M 2096893 (M 3866623 (M 6697087 (D (D L)) (D (D L))) (M 6697087 (D (D L)) (D (D L)))) (M 3866623 (M 6697087
  (D L) (D L)) (M 6697087 (D L) (D L))))) (M 1674271 (D (M 3866623 (D (D L)) (D L))) (D (M 3866623 (M 6697087 (D
  L) L) (M 6697087 L L))))))))) (M 241663 (M 262111 (D (B 524221 U (M 524287 U (D (M 1674271 (W 3348541 [269] (D
  (W 13394161 [137] (M 18238903 (W 36477805 [761] L) (W 36477805 [761] L))))) (W 3348541 [269] (D (M 6697087 (W
  13394173 [137] L) (W 13394173 [137] L))))))))) (D (M 524287 (M 1048447 (M 1048573 (M 1674271 (W 2096893 [269]
  (B 2096893 (D (D (D (M 18238903 (D (D (D (M 145911223 (D L) (D L))))) (D (M 38273023 (D (D L)) (D (W 153092089
  [1823] L)))))))) (D (D (D (M 18238903 (D L) (D L))))))) (W 2096893 [269] (B 2096893 (D (M 6697087 (D (M
  18238903 (D L) (D L))) (D (M 18238903 (M 26788351 L L) (M 26788351 L L))))) (D (M 6697087 (D (M 18238903 L L))
  (D L)))))) (M 1674271 (W 2096893 [269] (B 2096893 (D (D (D L))) (D (D (D L))))) (W 2096893 [269] (B 2096893 (D
  (M 6697087 (D L) (D L))) (D (M 6697087 (D L) (D L))))))) (M 1048573 (M 1674271 (W 3348541 [269] (D (D L))) (W
  3348541 [269] (D (M 6697087 (D L) (D L))))) (M 1674271 (W 3348541 [269] (D L)) (W 3348541 [269] (D L))))) (M
  1048447 (M 1674271 (W 2096893 [269] (B 2096893 (D (D L)) (D L))) (W 2096893 [269] (B 2096893 (D L) (D L)))) (M
  1674271 (W 3348541 [269] L) (W 3348541 [269] L)))))) (M 262111 (W 524221 [373] (B 524221 (M 524287 (D (B
  1048573 (M 1674271 U (D (M 3866623 (M 6697087 (D (W 18238903 [1447] (B 18238903 (D (D (D L))) (D (M 38273023
  (D (D L)) (D (D L))))))) (D (W 18238903 [1447] (B 18238903 (M 26788351 (D (W 107153401 [3389] L)) (D L)) (M
  26788351 (M 38273023 (W 76546045 [3389] L) (W 76546045 [3389] L)) (M 30555463 (D L) (M 38273023 (D L) (D
  L)))))))) (M 6697087 (D (W 18238903 [1447,4999] (B 18238903 (D (W 72955609 [10177] L)) (D (M 38273023 (W
  76546045 [10177] L) L))))) (D (W 18238903 [1447,4999] (B 18238903 (M 26788351 (D L) L) (M 26788351 (M 38273023
  L L) (M 30555463 L L))))))))) (M 1674271 (D (M 3866623 (D (D (W 16777183 [1447] (B 16777183 (M 18238903 (D L)
  (D L)) (M 18238903 (D L) (D L)))))) (D (D (W 16777183 [1447] (B 16777183 (W 18238903 [4999] (B 18238903 L (D
  L))) (W 18238903 [4999] (B 18238903 L L)))))))) (D (M 3866623 (M 6697087 (D (W 16777183 [1447] (B 16777183 L
  L))) (D L)) (M 6697087 (D L) (D L))))))) (D (M 1674271 (D (M 3866623 (D L) (D L))) (D (M 3866623 (M 6697087 L
  L) (M 6697087 L L)))))) (M 524287 (D (B 1048573 (M 1674271 (D (M 3866623 (D (W 15466489 [137] L)) (D (W
  15466489 [137] L)))) (D (M 3866623 (M 6697087 (W 13394173 [137] L) (W 13394173 [137] L)) (M 6697087 (W
  13394173 [137] L) L)))) (M 1674271 (D (M 3866623 (D L) (D L))) (D (M 3866623 (M 6697087 L L) (M 6697087 L
  L)))))) (D (M 1674271 (D L) (D L)))))) (W 524221 [373] (M 524287 (M 1048447 (M 1048573 (M 1674271 (M 2096893
  (M 3866623 (D L) L) (M 3866623 L L)) (M 2096893 (M 3866623 L L) (M 3866623 L L))) (M 1674271 (M 2096893 (M
  3866623 L L) (M 3866623 L L)) (M 2096893 (M 3866623 L L) (M 3866623 L L)))) (M 1048573 (M 1674271 (D L) (D L))
  (M 1674271 (D L) (D L)))) (M 1048447 (M 1674271 (M 2096893 L L) (M 2096893 L L)) (M 1674271 L L)))))))))) (W
  104641 [137] (M 131071 (M 149503 (M 241663 (M 262111 (D (B 524221 (M 524287 (D (B 1048573 (W 2097145 [269] (W
  4194271 [709] (B 4194271 (D (M 13394431 (W 26788861 [1447] L) (W 26788861 [1447] L))) (D (M 13394431 (W
  26788861 [1447] L) (W 26788861 [1447] L)))))) (W 2097145 [269] (W 4194271 [709] (B 4194271 (D (M 13394431 L
  L)) (D L)))))) (D (W 2097145 [269] (W 4194271 [709] (B 4194271 L L))))) (M 524287 (D (B 1048573 (W 2097145
  [269] (W 4194271 [709] (B 4194271 (W 8388541 [137] L) (W 8388541 [137] L)))) (W 2097145 [269] (W 4194271 [709]
  (B 4194271 (W 8388541 [137] L) (W 8388541 [137] L)))))) (D (W 2097145 [269] (W 4194271 [709] (B 4194271 L
  L))))))) (D (M 524287 (M 1048447 (M 1048573 (W 2096893 [269] (B 2096893 (W 4193785 [709] L) (W 4193785 [709]
  L))) (W 2096893 [269] (B 2096893 (W 4193785 [709] L) (W 4193785 [709] L)))) (M 1048573 (W 2097145 [269] (W
  4194271 [709] (B 4194271 L L))) (W 2097145 [269] (W 4194271 [709] (B 4194271 L L))))) (M 1048447 (W 2096893
  [269] L) (W 2096893 [269] L))))) (M 262111 (D (B 524221 (M 524287 (D (B 1048573 (D (W 3866623 [709] (B 3866623
  L L))) (D (W 3866623 [709] (B 3866623 L L))))) (D (D L))) (M 524287 (D (B 1048573 (D (W 3866623 [709] (B
  3866623 L L))) (D (W 3866623 [709] (B 3866623 L L))))) (D (D L))))) (D (M 524287 (M 1048447 (M 1048573 (M
  2096893 L L) (M 2096893 L L)) (M 1048573 (D L) (D L))) (M 1048447 (D L) (D L)))))) (M 241663 (M 262111 (D (B
  524221 (M 524287 (D (B 1048573 (W 2097145 [269] (W 4194271 [709] (B 4194271 L L))) (W 2097145 [269] L))) (D (W
  2097145 [269] L))) (M 524287 (D (B 1048573 (W 2097145 [269] L) (W 2097145 [269] L))) (D (W 2097145 [269]
  L))))) (D (M 524287 (M 1048447 (M 1048573 (W 2096893 [269] (B 2096893 L L)) (W 2096893 [269] (B 2096893 L L)))
  (M 1048573 (W 2097145 [269] L) (W 2097145 [269] L))) (M 1048447 L L)))) (M 262111 (W 524221 [373] (B 524221 (M
  524287 (D (B 1048573 (D L) (D L))) (D (D L))) (M 524287 (D (B 1048573 (D L) (D L))) (D L)))) (W 524221 [373]
  (M 524287 (M 1048447 L L) (M 1048447 L L)))))) (M 149503 (M 241663 (M 262111 (D (B 524221 (M 524287 (D (B
  1048573 (W 2097145 [269] L) (W 2097145 [269] L))) (D (W 2097145 [269] L))) (M 524287 (D (B 1048573 (W 2097145
  [269] L) (W 2097145 [269] L))) (D L)))) (D (M 524287 (M 1048447 (M 1048573 (W 2096893 [269] (B 2096893 L L))
  (W 2096893 [269] (B 2096893 L L))) L) (M 1048447 L L)))) (M 262111 (D (B 524221 (M 524287 (D (B 1048573 (D L)
  (D L))) (D L)) (M 524287 (D L) (D L)))) (D (M 524287 (M 1048447 L L) (M 1048447 L L))))) (M 241663 (M 262111
  (D (B 524221 (M 524287 (D L) (D L)) (M 524287 (D L) (D L)))) (D (M 524287 (M 1048447 L L) (M 1048447 L L))))
  (M 262111 (W 524221 [373] (B 524221 (M 524287 (D L) (D L)) (M 524287 (D L) (D L)))) (W 524221 [373] L)))))))
  (M 52321 (W 104641 [137] (W 131071 [269] (B 131071 (M 149503 (M 241663 (M 262111 (M 499711 (M 524221 (M 524287
  (D (B 1048573 (M 1674271 L L) (M 1674271 L L))) (D (M 1674271 L L))) (M 524287 (D (B 1048573 (M 1674271 L L)
  (M 1674271 L L))) (D L))) (M 524221 (M 524287 (D (B 1048573 (M 1674271 L L) (M 1674271 L L))) (D L)) (M 524287
  (D (B 1048573 (M 1674271 L L) (M 1674271 L L))) (D L)))) (M 499711 (M 524287 (M 1048447 L L) (M 1048447 L L))
  (M 524287 (W 1048447 [181] (B 1048447 L L)) (W 1048447 [181] (B 1048447 L L))))) (M 262111 (M 499711 (M 524221
  (M 524287 (D L) (D L)) (M 524287 (D L) (D L))) (M 524221 (M 524287 (W 1048573 [241] L) (W 1048573 [241] L)) (M
  524287 (W 1048573 [241] L) (W 1048573 [241] L)))) (M 499711 (M 524287 (M 1048447 L L) (M 1048447 L L)) (M
  524287 (W 1048447 [181,241] (B 1048447 L L)) (W 1048447 [181,241] (B 1048447 L L)))))) (M 241663 (M 262111 (M
  499711 (M 524221 (M 524287 (D L) (D L)) (M 524287 (D L) (D L))) (M 524221 (M 524287 (M 569983 (M 1048573 L L)
  (M 1048573 L L)) (M 569983 (D L) (D L))) (M 524287 (M 569983 (M 1048573 L L) (M 1048573 L L)) (M 569983 (D L)
  (D L))))) (M 499711 (M 524287 (M 1048447 L L) (M 1048447 L L)) (M 524287 (M 569983 (M 1048447 L L) (W 1048447
  [181] (B 1048447 L L))) (M 569983 L L)))) (M 262111 (W 499711 [373] (B 499711 (M 524221 (M 524287 (D L) (D L))
  (M 524287 (D L) (D L))) (M 524221 (M 524287 (M 569983 (M 1048573 L L) (W 1048573 [241] (B 1048573 L L))) (M
  569983 L (W 1139965 [241] L))) (M 524287 (M 569983 (M 1048573 L L) (W 1048573 [241] (B 1048573 L L))) (M
  569983 L L))))) (W 499711 [373] (B 499711 (M 524287 (M 1048447 L L) L) L))))) (M 149503 (M 241663 (M 262111 (M
  499711 (M 524221 (M 524287 (D L) (D L)) (M 524287 (D L) (D L))) (M 524221 (M 524287 (D L) (D L)) (M 524287 (D
  L) (D L)))) (M 499711 L L)) (M 262111 (M 499711 L L) (M 499711 L L))) (M 241663 (M 262111 (M 499711 L L) (M
  499711 L L)) (M 262111 (W 499711 [373] (B 499711 L L)) (W 499711 [373] (B 499711 L L)))))))) (W 104641 [137]
  (M 131071 (M 149503 (M 241663 (M 262111 (M 499711 L L) (M 499711 L L)) (M 262111 (M 499711 L L) (M 499711 L
  L))) (M 241663 (M 262111 (M 499711 L L) (M 499711 L L)) (M 262111 (W 499711 [373] (B 499711 L L)) (W 499711
  [373] (B 499711 L L))))) (M 149503 (M 241663 (M 262111 (M 499711 L L) (M 499711 L L)) (M 262111 (M 499711 L L)
  L)) (M 241663 (M 262111 (M 499711 L L) L) L)))))
set_option maxHeartbeats 20000000 in
private theorem hc_36 : chk c_36 [26161,8191,127,103,73,61,37,31,19,13,7,59,313,157,79,3] [18541,16381,15493,13183,9343,1951,823,487,5] 26161 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_37 : T :=
  M 31231 (D (W 74167 [137] (B 74167 (M 97231 (M 131071 (W 262111 [139] (B 262111 (D L) (D L))) (W 262111 [139]
  (B 262111 (D L) (D L)))) (M 131071 (M 210943 (M 241663 (M 262111 (D L) (D L)) (M 262111 (D L) (D L))) (M
  241663 (M 262111 (D L) (D L)) (M 262111 (D L) (D L)))) (M 210943 (M 241663 (M 262111 (D L) (D L)) (M 262111 (D
  L) (D L))) (M 241663 (M 262111 (D L) (D L)) (M 262111 (D L) (D L)))))) (M 97231 (M 131071 (M 149503 (W 262111
  [139] (B 262111 (D L) (D L))) (W 262111 [139] (B 262111 (W 524221 [241] L) (W 524221 [241] L)))) (M 149503 (W
  262111 [139] (B 262111 (D L) (D L))) (W 262111 [139] (B 262111 (W 524221 [241] L) L)))) (W 131071 [101,227] (B
  131071 (M 149503 (M 210943 (M 241663 (M 262111 (D L) (D L)) (M 262111 (W 524221 [337] L) (W 524221 [337] L)))
  (M 241663 (M 262111 (D L) (D L)) (M 262111 (W 524221 [337] L) (W 524221 [337] L)))) (M 210943 (M 241663 (M
  262111 (W 524221 [241] L) (W 524221 [241] L)) (M 262111 (W 524221 [241,337,373] L) (W 524221 [241,337,373]
  L))) (M 240607 (M 241663 (M 262111 (D L) (D L)) (M 262111 (W 524221 [337] L) (W 524221 [337] L))) (M 241663 (M
  262111 (W 524221 [241] L) (W 524221 [241] L)) (M 262111 (W 524221 [241,337,373] L) (W 524221 [241,337,373]
  L)))))) (M 149503 (M 210943 (M 241663 (M 262111 (D L) (D L)) (M 262111 (W 524221 [337] L) (W 524221 [337] L)))
  (M 241663 (M 262111 (D L) (D L)) (M 262111 (W 524221 [337] L) (W 524221 [337] L)))) (M 210943 (M 241663 (M
  262111 (W 524221 [241] L) (W 524221 [241] L)) (M 262111 (W 524221 [241,337,373] L) L)) (M 240607 L L)))))))))
  (M 50263 (W 74167 [137] (B 74167 (M 131071 (M 241663 (M 262111 (D L) (D L)) (M 262111 L L)) (M 241663 L L)) (W
  131071 [101] (B 131071 (M 149503 (M 241663 (M 262111 (D L) (D L)) (M 262111 (W 524221 [337] L) L)) (M 241663 L
  L)) (M 149503 (M 241663 L L) (M 241663 L L)))))) (W 74167 [137] (B 74167 (M 97231 (M 131071 (W 262111 [139] (B
  262111 L L)) (W 262111 [139] (B 262111 L L))) (M 131071 (M 210943 (M 241663 L L) L) (M 210943 L L))) (M 97231
  (M 131071 (M 149503 (W 262111 [139,157] (B 262111 L L)) (W 262111 [139,157] (B 262111 L L))) (M 149503 (W
  262111 [139,157] (B 262111 L L)) (W 262111 [139,157] (B 262111 L L)))) (W 131071 [101,227] (B 131071 (M 149503
  (M 210943 (M 241663 L L) (M 241663 L L)) (M 210943 L L)) (M 149503 (M 210943 L L) (M 210943 L L))))))))
set_option maxHeartbeats 20000000 in
private theorem hc_37 : chk c_37 [8191,127,103,73,61,37,31,19,13,7,59,313,157,79,3] [26161,18541,16381,15493,13183,9343,1951,823,487,5] 26161 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_38 : T :=
  M 9343 (M 13183 (M 15493 U (D (M 31231 (D (W 124921 [101,263] (M 131071 U (M 241663 (D (M 524287 U (D (W
  2097145 [269,331] (M 3348481 (D (D L)) (D (D L))))))) (W 483325 [337] (M 524287 (D (B 1048573 (W 2097145 [331]
  (W 3348481 [1429] (B 3348481 (M 3866623 (D L) (D L)) (M 3866623 (D L) (D L))))) (W 2097145 [331] (W 3348481
  [1429] (B 3348481 (M 3866623 (D L) (D L)) (M 3866623 (D L) (D L))))))) (D (W 2097145 [331] (W 3348481 [1429]
  (B 3348481 L L)))))))))) (D (W 124921 [101,263] (M 131071 (M 241663 (W 483325 [157] (M 499711 (M 524287 (D L)
  (D L)) (M 524287 (D L) (D L)))) (W 483325 [157,337] (M 499711 (M 524287 (D L) (D L)) (M 524287 (W 1048573
  [241] L) (W 1048573 [241] L))))) (M 241663 (W 483325 [157] L) (W 483325 [157,337] L)))))))) (M 15493 (W 30985
  [109] (D (M 97231 (M 131071 (W 262141 [139] (D L)) (W 262141 [139] L)) (M 131071 (M 210943 (M 241663 (D L) (D
  L)) (M 241663 (D L) (D L))) (M 210943 (M 241663 (D L) (D L)) (M 241663 (D L) (D L))))))) (W 26161 [109] (B
  26161 (M 31231 (M 52321 (D (W 131071 [269] (B 131071 (M 241663 (D (M 524287 (D (B 1048573 (W 1674271 [331] (B
  1674271 (W 3348541 [269] L) L)) (W 1674271 [331] (B 1674271 L L)))) (D (W 1674271 [331] (B 1674271 L L))))) (D
  (M 524287 (D (B 1048573 (W 1674271 [331] (B 1674271 L L)) (W 1674271 [331] (B 1674271 L L)))) (D L)))) (M
  241663 (D (M 524287 (D L) (D L))) (D (M 524287 (D L) L)))))) (D (M 131071 (M 241663 (D L) (D L)) (M 241663 (D
  L) (D L))))) (M 52321 (D (W 131071 [269] (B 131071 (M 241663 (D L) (D L)) (M 241663 L L)))) (D (M 131071 (M
  241663 L L) (M 241663 L L))))) (M 31231 (D (M 97231 (M 131071 (W 262141 [139] L) (W 262141 [139] L)) (W 131071
  [101,227] (B 131071 (M 210943 (M 241663 (D L) L) (M 241663 L L)) (M 210943 L L))))) (M 50263 (D (W 131071
  [101] (B 131071 (M 241663 L L) L))) (M 97231 (M 131071 (W 262141 [139,157] L) L) (W 131071 [101,227] (B 131071
  (M 210943 L L) L))))))))) (M 13183 (M 15493 (D (D (W 123937 [137,263] (M 131071 (M 149503 (M 241663 L L) (M
  241663 L L)) (M 149503 (M 241663 L L) (M 241663 L L)))))) (M 18541 (M 31231 (D (W 124921 [263] (M 131071 (M
  241663 (D L) (D L)) (M 241663 L L)))) (D (W 124921 [263] (M 131071 (M 241663 L L) (M 241663 L L))))) (M 31231
  (D (W 74167 [137] (B 74167 (W 131071 [263] (B 131071 (M 241663 L L) L)) (W 131071 [101,263] (B 131071 (M
  149503 (M 241663 L L) (M 241663 L L)) L))))) (D (W 74167 [137] (B 74167 (W 131071 [263] (B 131071 L L)) (W
  131071 [101,263] (B 131071 L L)))))))) (M 15493 (W 30985 [109] (D (W 97231 [137] (B 97231 L L)))) (M 18541 (W
  31231 [109] (B 31231 (D (M 97231 L L)) (M 50263 (D L) (M 97231 L L)))) (W 26161 [109] (B 26161 (M 31231 (M
  52321 (W 104641 [137] L) (W 104641 [137] L)) (M 52321 (W 104641 [137] L) (W 104641 [137] L))) (M 31231 (D (W
  74167 [137] (B 74167 L (M 97231 L L)))) (M 50263 (W 74167 [137] (B 74167 L L)) (W 74167 [137] (B 74167 L
  L)))))))))
set_option maxHeartbeats 20000000 in
private theorem hc_38 : chk c_38 [127,103,73,61,37,31,19,13,7,59,313,157,79,3] [8191,1951,823,487,5] 8191 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_39 : T :=
  D (M 487 (M 823 (D (D L)) (D (D L))) (M 823 (D (M 1951 L L)) (D L)))
set_option maxHeartbeats 20000000 in
private theorem hc_39 : chk c_39 [103,73,61,37,31,19,13,7,59,313,157,79,3] [127,5] 127 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_40 : T :=
  M 127 (D (M 487 (D (M 1663 (D L) (M 3067 L L))) (D (M 1663 L L)))) (D (M 487 (D L) (D L)))
set_option maxHeartbeats 20000000 in
private theorem hc_40 : chk c_40 [73,61,37,31,19,13,7,59,313,157,79,3] [103,5] 103 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_41 : T :=
  M 103 (M 127 (D (M 487 (M 823 (D L) (D L)) (M 823 (D L) (D L)))) (D (M 487 (M 823 L L) (M 823 L L)))) (M 127
  (D (M 487 (D L) (D L))) (D (M 487 L L)))
set_option maxHeartbeats 20000000 in
private theorem hc_41 : chk c_41 [61,37,31,19,13,7,59,313,157,79,3] [73,5] 73 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_42 : T :=
  M 73 (M 103 (M 127 (D (D (M 823 (M 991 L L) (M 991 L L)))) (D (D L))) (M 127 (D (D (M 991 L L))) (D (D L))))
  (M 103 (M 127 (D (D L)) (D (D L))) (M 127 (D (D L)) (D L)))
set_option maxHeartbeats 20000000 in
private theorem hc_42 : chk c_42 [37,31,19,13,7,59,313,157,79,3] [61,5] 61 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_43 : T :=
  M 61 (M 103 (M 127 (M 151 (D (M 487 L L)) (D (M 487 L L))) (M 151 (D L) (D L))) (M 127 (M 151 (D (M 487 L L))
  (D L)) (M 151 (D L) (D L)))) (M 103 (M 127 (M 151 (D L) (D L)) (M 151 (D L) (D L))) (M 127 (M 151 (D L) (D L))
  (M 151 (D L) (D L))))
set_option maxHeartbeats 20000000 in
private theorem hc_43 : chk c_43 [31,19,13,7,59,313,157,79,3] [37,5] 37 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_44 : T :=
  M 37 (D (B 73 (M 103 (M 127 (D L) (D L)) (M 127 (D L) (D L))) (M 103 (M 127 (D L) (D L)) (M 127 (D L) L)))) (D
  (M 103 (M 127 (M 151 L L) L) L))
set_option maxHeartbeats 20000000 in
private theorem hc_44 : chk c_44 [19,13,7,59,313,157,79,3] [31,5] 31 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_45 : T :=
  M 31 (D (B 61 (M 103 (M 127 (D L) L) (M 127 (D L) L)) (M 103 (M 127 (D L) L) L))) (D (M 103 L L))
set_option maxHeartbeats 20000000 in
private theorem hc_45 : chk c_45 [13,7,59,313,157,79,3] [19,5] 19 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_46 : T :=
  M 19 (M 31 (M 37 (M 61 (M 73 (M 127 (M 223 L L) (M 223 L L)) (M 127 (M 223 L L) L)) (M 73 (M 127 (M 223 L L)
  L) (M 127 L L))) (M 61 (D L) (D L))) (M 37 (D L) (D L))) (M 31 (D L) (D L))
set_option maxHeartbeats 20000000 in
private theorem hc_46 : chk c_46 [7,59,313,157,79,3] [13,5] 13 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_47 : T :=
  D (M 19 (M 31 (M 37 (M 61 L L) L) L) (M 31 L L))
set_option maxHeartbeats 20000000 in
private theorem hc_47 : chk c_47 [59,313,157,79,3] [7,5] 7 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_48 : T :=
  B 7 (D (B 13 (D (M 31 (D (B 61 (M 103 L L) (M 103 L L))) (D L))) (D (M 31 (D L) (D L))))) (D (D L))
set_option maxHeartbeats 20000000 in
private theorem hc_48 : chk c_48 [149,313,157,79,3] [5] 7 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_49 : T :=
  B 7 (D (B 13 (M 19 (M 31 (M 37 (M 61 (M 73 (M 103 (M 127 (D (M 487 (M 823 (M 1279 (D L) (M 1459 (D L) (M 2539
  L L))) (M 1279 (D L) (M 1459 (D L) (M 2539 L L)))) (M 823 (M 1279 (M 1951 L L) (M 1459 L (M 1951 L L))) (M
  1279 (M 1951 L L) (M 1459 L L))))) (D (M 487 (M 823 (M 1279 L L) L) (M 823 L L)))) (M 127 (D (M 487 (D L) (D
  L))) (D (M 487 (D L) L)))) (M 103 (M 127 (D (M 487 (M 739 L L) (M 739 L L))) (D (M 487 L L))) (M 127 (D (M 487
  L L)) (D (M 487 L L))))) (M 73 (M 103 (M 127 (D (D (M 619 L L))) (D (D L))) (M 127 (D (D L)) (D (D L)))) (M
  103 (M 127 (D (D L)) (D (D L))) (M 127 (D (D L)) (D L))))) (M 61 (M 103 (M 127 (M 151 (D (M 487 L L)) (D (M
  379 L L))) (M 151 (D L) (D L))) (M 127 (M 151 (D L) (D L)) (M 151 (D L) (D L)))) (M 103 (M 127 (M 151 (D L) (D
  L)) (M 151 (D L) (D L))) (M 127 (M 151 (D L) (D L)) (M 151 (D L) (D L)))))) (M 37 (D (B 73 (M 103 (M 127 (D L)
  (D L)) (M 127 (D L) (D L))) (M 103 (M 127 (D L) (D L)) (M 127 (D L) (D L))))) (D (M 103 (M 127 (M 151 L L) L)
  L)))) (M 31 (D (B 61 (M 103 (M 127 (M 199 L L) L) (M 127 (M 199 L L) L)) (M 103 (M 127 (M 199 L L) L) L))) (D
  (M 103 L L)))) (M 19 (M 31 (M 37 (M 61 (M 73 (M 127 (M 139 (D L) (M 223 L L)) (M 139 L L)) (M 127 (M 139 L (M
  223 L L)) L)) (M 73 (M 127 (M 139 L (M 223 L L)) L) (M 127 (M 139 L L) L))) (M 61 (D L) (D L))) (M 37 (D (B 73
  (M 127 L L) (M 127 L L))) (D L))) (M 31 (D (B 61 (D L) (D L))) (D L))))) (D (M 19 (M 31 (M 37 (M 61 L L) (M 61
  L L)) (M 37 L L)) (M 31 (D L) L)))
set_option maxHeartbeats 20000000 in
private theorem hc_49 : chk c_49 [191,313,157,79,3] [5] 7 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_50 : T :=
  B 7 (D (B 13 (M 19 (M 31 (M 37 (M 61 (M 73 (M 103 (M 127 (D (M 487 (M 823 (D L) (D L)) (M 823 (D L) (D L))))
  (D (M 487 (M 823 L L) (M 823 L L)))) (M 127 (D (M 487 (D L) (D L))) (D (M 487 L L)))) (M 103 (M 127 (D (M 487
  (M 823 L L) (M 823 L L))) (D (M 487 L L))) (M 127 (D (M 487 L L)) (D (M 487 L L))))) (M 73 (M 103 (M 127 (D (D
  L)) (D (D L))) (M 127 (D (D L)) (D (D L)))) (M 103 (M 127 (D (D L)) (D L)) (M 127 (D (D L)) (D L))))) (M 61 (M
  103 (M 127 (M 151 (D (M 487 L L)) (D L)) (M 151 (D L) (D L))) (M 127 (M 151 (D L) (D L)) (M 151 (D L) (D L))))
  (M 103 (M 127 (M 151 (D L) (D L)) (M 151 (D L) (D L))) (M 127 (M 151 (D L) (D L)) (M 151 L L))))) (M 37 (D (B
  73 (M 103 (M 127 (D L) (D L)) (M 127 (D L) (D L))) (M 103 (M 127 (D L) L) (M 127 (D L) L)))) (D (M 103 L L))))
  (M 31 (D (B 61 (M 103 (M 127 (D L) L) L) (M 103 L L))) (D L))) (M 19 (M 31 (M 37 (M 61 (M 73 (M 127 (M 223 L
  L) L) (M 127 (M 223 L L) L)) (M 73 (M 127 L L) (M 127 L L))) (M 61 (D L) (D L))) (M 37 (D L) (D L))) (M 31 (D
  L) (D L))))) (D (M 19 (M 31 (M 37 (M 61 L L) L) L) (M 31 L L)))
set_option maxHeartbeats 20000000 in
private theorem hc_50 : chk c_50 [239,313,157,79,3] [5] 7 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_51 : T :=
  B 7 (D (B 13 (M 19 (M 31 (M 37 (M 61 (M 73 (M 103 (M 127 (D (M 487 (M 823 (M 1279 (M 1531 (M 2557 L L) (M 2557
  L L)) (M 1459 L L)) (M 1279 (M 1531 L L) (M 1459 L L))) (M 823 (M 1279 (M 1531 L L) L) (M 1279 L L)))) (D (M
  487 (M 823 L L) (M 823 L L)))) (M 127 (D (M 487 (D L) (D L))) (D (M 487 L L)))) (M 103 (M 127 (D (M 487 (M 739
  L L) (M 739 L L))) (D (M 487 L L))) (M 127 (D (M 487 L L)) (D (M 487 L L))))) (M 73 (M 103 (M 127 (D (D (M 619
  L L))) (D (D L))) (M 127 (D (D L)) (D (D L)))) (M 103 (M 127 (D (D L)) (D (D L))) (M 127 (D (D L)) (D L)))))
  (M 61 (M 103 (M 127 (M 151 (D (M 487 L L)) (D L)) (M 151 (D L) (D L))) (M 127 (M 151 (D L) (D L)) (M 151 (D L)
  (D L)))) (M 103 (M 127 (M 151 (D L) (D L)) (M 151 (D L) (D L))) (M 127 (M 151 (D L) (D L)) (M 151 (D L) (D
  L)))))) (M 37 (D (B 73 (M 103 (M 127 (D L) (D L)) (M 127 (D L) (D L))) (M 103 (M 127 (D L) (D L)) (M 127 (D L)
  (D L))))) (D (M 103 (M 127 (M 151 L L) L) L)))) (M 31 (D (B 61 (M 103 (M 127 (M 199 L L) L) (M 127 (M 199 L L)
  L)) (M 103 (M 127 (M 199 L L) L) L))) (D (M 103 L L)))) (M 19 (M 31 (M 37 (M 61 (M 73 (M 127 (M 139 (D L) (M
  223 L L)) (M 139 L L)) (M 127 (M 139 L (M 223 L L)) L)) (M 73 (M 127 (M 139 L (M 223 L L)) L) (M 127 L L))) (M
  61 (D L) (D L))) (M 37 (D L) (D L))) (M 31 (D (B 61 (D L) (D L))) (D L))))) (D (M 19 (M 31 (M 37 (M 61 L L) (M
  61 L L)) L) (M 31 (D L) L)))
set_option maxHeartbeats 20000000 in
private theorem hc_51 : chk c_51 [383,313,157,79,3] [5] 7 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_52 : T :=
  B 7 (D (B 13 (M 19 (M 31 (M 37 (M 61 (M 73 (M 103 (M 127 (D (M 487 (M 823 (D L) (D L)) (M 823 (D L) (D L))))
  (D (M 487 (M 823 L L) (M 823 L L)))) (M 127 (D (M 487 (D L) (D L))) (D (M 487 L L)))) (M 103 (M 127 (D (M 487
  (M 823 L L) (M 823 L L))) (D (M 487 L L))) (M 127 (D (M 487 L L)) (D (M 487 L L))))) (M 73 (M 103 (M 127 (D (D
  L)) (D (D L))) (M 127 (D (D L)) (D L))) (M 103 (M 127 (D (D L)) (D L)) (M 127 (D (D L)) (D L))))) (M 61 (M 103
  (M 127 (M 151 (D L) (D L)) (M 151 (D L) (D L))) (M 127 (M 151 (D L) (D L)) (M 151 (D L) (D L)))) (M 103 (M 127
  (M 151 (D L) (D L)) (M 151 (D L) (D L))) (M 127 (M 151 (D L) (D L)) (M 151 L L))))) (M 37 (D (B 73 (M 103 (M
  127 (D L) (D L)) (M 127 (D L) L)) (M 103 (M 127 (D L) L) (M 127 (D L) L)))) (D (M 103 L L)))) (M 31 (D (B 61
  (M 103 (M 127 (D L) L) L) (M 103 L L))) (D L))) (M 19 (M 31 (M 37 (M 61 (M 73 (M 127 (M 223 L L) L) (M 127 L
  L)) (M 73 (M 127 L L) (M 127 L L))) (M 61 (D L) (D L))) (M 37 (D L) (D L))) (M 31 (D L) (D L))))) (D (M 19 (M
  31 (M 37 (M 61 L L) L) L) (M 31 L L)))
set_option maxHeartbeats 20000000 in
private theorem hc_52 : chk c_52 [479,313,157,79,3] [5] 7 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_53 : T :=
  B 7 (D (B 13 (D (M 31 (D (B 61 (M 103 L L) (M 103 L L))) (D L))) (D (M 31 (D L) (D L))))) (D (D L))
set_option maxHeartbeats 20000000 in
private theorem hc_53 : chk c_53 [599,313,157,79,3] [5] 7 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_54 : T :=
  B 7 (D (B 13 (D (M 31 (D (B 61 (M 103 L L) (M 103 L L))) (D L))) (D (M 31 (D L) (D L))))) (D (D L))
set_option maxHeartbeats 20000000 in
private theorem hc_54 : chk c_54 [2399,313,157,79,3] [5] 7 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_55 : T :=
  B 7 (D (B 13 (D (M 31 (D (B 61 (M 103 L L) (M 103 L L))) (D L))) (D (M 31 (D L) (D L))))) (D (D L))
set_option maxHeartbeats 20000000 in
private theorem hc_55 : chk c_55 [4799,313,157,79,3] [5] 7 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_56 : T :=
  B 7 (D (B 13 (M 19 (M 31 (M 37 (M 61 (M 73 (M 103 (M 127 (D (M 487 (M 823 (M 1279 L L) (M 1279 L L)) (M 823 (M
  1279 L L) (M 1279 L L)))) (D (M 487 (M 823 L L) (M 823 L L)))) (M 127 (D (M 487 (D L) (D L))) (D (M 487 L
  L)))) (M 103 (M 127 (D (M 487 (M 739 L L) (M 739 L L))) (D (M 487 L L))) (M 127 (D (M 487 L L)) (D (M 487 L
  L))))) (M 73 (M 103 (M 127 (D (D L)) (D (D L))) (M 127 (D (D L)) (D (D L)))) (M 103 (M 127 (D (D L)) (D (D
  L))) (M 127 (D (D L)) (D L))))) (M 61 (M 103 (M 127 (M 151 (D (M 487 L L)) (D L)) (M 151 (D L) (D L))) (M 127
  (M 151 (D L) (D L)) (M 151 (D L) (D L)))) (M 103 (M 127 (M 151 (D L) (D L)) (M 151 (D L) (D L))) (M 127 (M 151
  (D L) (D L)) (M 151 (D L) (D L)))))) (M 37 (D (B 73 (M 103 (M 127 (D L) (D L)) (M 127 (D L) (D L))) (M 103 (M
  127 (D L) (D L)) (M 127 (D L) L)))) (D (M 103 (M 127 (M 151 L L) L) L)))) (M 31 (D (B 61 (M 103 (M 127 (M 199
  L L) L) (M 127 (M 199 L L) L)) (M 103 (M 127 (M 199 L L) L) L))) (D (M 103 L L)))) (M 19 (M 31 (M 37 (M 61 (M
  73 (M 127 (M 139 (D L) (M 223 L L)) (M 139 L L)) (M 127 (M 139 L (M 223 L L)) L)) (M 73 (M 127 (M 139 L L) L)
  (M 127 L L))) (M 61 (D L) (D L))) (M 37 (D L) (D L))) (M 31 (D (B 61 (D L) (D L))) (D L))))) (D (M 19 (M 31 (M
  37 (M 61 L L) (M 61 L L)) L) (M 31 (D L) L)))
set_option maxHeartbeats 20000000 in
private theorem hc_56 : chk c_56 [6143,313,157,79,3] [5] 7 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_57 : T :=
  B 7 (D (B 13 (M 19 (M 31 (M 37 (M 61 (M 73 (M 103 (M 127 (D (M 487 (M 823 (D L) (D L)) (M 823 (D L) (D L))))
  (D (M 487 (M 823 L L) L))) (M 127 (D (M 487 (D L) (D L))) (D (M 487 L L)))) (M 103 (M 127 (D (M 487 (M 823 L
  L) L)) (D (M 487 L L))) (M 127 (D (M 487 L L)) (D L)))) (M 73 (M 103 (M 127 (D (D L)) (D (D L))) (M 127 (D (D
  L)) (D L))) (M 103 (M 127 (D (D L)) (D L)) (M 127 (D L) (D L))))) (M 61 (M 103 (M 127 (M 151 (D L) (D L)) (M
  151 (D L) (D L))) (M 127 (M 151 (D L) (D L)) (M 151 (D L) (D L)))) (M 103 (M 127 (M 151 (D L) (D L)) (M 151 (D
  L) L)) (M 127 (M 151 (D L) (D L)) (M 151 L L))))) (M 37 (D (B 73 (M 103 (M 127 (D L) (D L)) (M 127 (D L) L))
  (M 103 (M 127 (D L) L) (M 127 (D L) L)))) (D (M 103 L L)))) (M 31 (D (B 61 (M 103 (M 127 (D L) L) L) (M 103 L
  L))) (D L))) (M 19 (M 31 (M 37 (M 61 (M 73 (M 127 (M 223 L L) L) (M 127 L L)) (M 73 (M 127 L L) (M 127 L L)))
  (M 61 (D L) (D L))) (M 37 (D L) (D L))) (M 31 (D L) (D L))))) (D (M 19 (M 31 (M 37 (M 61 L L) L) L) (M 31 L
  L)))
set_option maxHeartbeats 20000000 in
private theorem hc_57 : chk c_57 [15359,313,157,79,3] [5] 7 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_58 : T :=
  B 7 (D (B 13 (M 19 (M 31 (M 37 (M 61 (M 73 (M 103 (M 127 (D (M 487 (M 823 (D L) (D L)) (M 823 (D L) L))) (D (M
  487 (M 823 L L) L))) (M 127 (D (M 487 (D L) (D L))) (D (M 487 L L)))) (M 103 (M 127 (D (M 487 (M 823 L L) L))
  (D (M 487 L L))) (M 127 (D (M 487 L L)) (D L)))) (M 73 (M 103 (M 127 (D (D L)) (D (D L))) (M 127 (D (D L)) (D
  L))) (M 103 (M 127 (D (D L)) (D L)) (M 127 (D L) (D L))))) (M 61 (M 103 (M 127 (M 151 (D L) (D L)) (M 151 (D
  L) (D L))) (M 127 (M 151 (D L) (D L)) (M 151 (D L) (D L)))) (M 103 (M 127 (M 151 (D L) (D L)) (M 151 (D L) L))
  (M 127 (M 151 (D L) (D L)) (M 151 L L))))) (M 37 (D (B 73 (M 103 (M 127 (D L) (D L)) (M 127 (D L) L)) (M 103
  (M 127 (D L) L) (M 127 (D L) L)))) (D (M 103 L L)))) (M 31 (D (B 61 (M 103 (M 127 (D L) L) L) (M 103 L L))) (D
  L))) (M 19 (M 31 (M 37 (M 61 (M 73 (M 127 (M 223 L L) L) (M 127 L L)) (M 73 (M 127 L L) (M 127 L L))) (M 61 (D
  L) (D L))) (M 37 (D L) (D L))) (M 31 (D L) (D L))))) (D (M 19 (M 31 (M 37 (M 61 L L) L) L) (M 31 L L)))
set_option maxHeartbeats 20000000 in
private theorem hc_58 : chk c_58 [245759,313,157,79,3] [5] 7 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_59 : T :=
  B 7 (D (B 13 (M 19 (M 31 (M 37 (M 61 (M 73 (M 103 (M 127 (D (M 487 (M 823 (M 1279 L L) (M 1279 L L)) (M 823 (M
  1279 L L) (M 1279 L L)))) (D (M 487 (M 823 L L) (M 823 L L)))) (M 127 (D (M 487 (D L) (D L))) (D (M 487 L
  L)))) (M 103 (M 127 (D (M 487 (M 739 L L) (M 739 L L))) (D (M 487 L L))) (M 127 (D (M 487 L L)) (D (M 487 L
  L))))) (M 73 (M 103 (M 127 (D (D L)) (D (D L))) (M 127 (D (D L)) (D (D L)))) (M 103 (M 127 (D (D L)) (D (D
  L))) (M 127 (D (D L)) (D L))))) (M 61 (M 103 (M 127 (M 151 (D (M 487 L L)) (D L)) (M 151 (D L) (D L))) (M 127
  (M 151 (D L) (D L)) (M 151 (D L) (D L)))) (M 103 (M 127 (M 151 (D L) (D L)) (M 151 (D L) (D L))) (M 127 (M 151
  (D L) (D L)) (M 151 (D L) (D L)))))) (M 37 (D (B 73 (M 103 (M 127 (D L) (D L)) (M 127 (D L) (D L))) (M 103 (M
  127 (D L) (D L)) (M 127 (D L) L)))) (D (M 103 (M 127 (M 151 L L) L) L)))) (M 31 (D (B 61 (M 103 (M 127 (M 199
  L L) L) (M 127 (M 199 L L) L)) (M 103 (M 127 (M 199 L L) L) L))) (D (M 103 L L)))) (M 19 (M 31 (M 37 (M 61 (M
  73 (M 127 (M 139 (D L) (M 223 L L)) (M 139 L L)) (M 127 (M 139 L (M 223 L L)) L)) (M 73 (M 127 (M 139 L L) L)
  (M 127 L L))) (M 61 (D L) (D L))) (M 37 (D L) (D L))) (M 31 (D (B 61 (D L) (D L))) (D L))))) (D (M 19 (M 31 (M
  37 (M 61 L L) (M 61 L L)) L) (M 31 (D L) L)))
set_option maxHeartbeats 20000000 in
private theorem hc_59 : chk c_59 [786431,313,157,79,3] [5] 7 = true := by decide +kernel

set_option maxRecDepth 200000 in
private def c_60 : T :=
  B 7 (D (B 13 (M 19 (M 31 (M 37 (M 61 (M 73 (M 103 (M 127 (D (M 487 (M 823 (D L) (D L)) (M 823 (D L) L))) (D (M
  487 (M 823 L L) L))) (M 127 (D (M 487 (D L) (D L))) (D (M 487 L L)))) (M 103 (M 127 (D (M 487 (M 823 L L) L))
  (D (M 487 L L))) (M 127 (D (M 487 L L)) (D L)))) (M 73 (M 103 (M 127 (D (D L)) (D (D L))) (M 127 (D (D L)) (D
  L))) (M 103 (M 127 (D (D L)) (D L)) (M 127 (D L) (D L))))) (M 61 (M 103 (M 127 (M 151 (D L) (D L)) (M 151 (D
  L) (D L))) (M 127 (M 151 (D L) (D L)) (M 151 (D L) (D L)))) (M 103 (M 127 (M 151 (D L) (D L)) (M 151 (D L) L))
  (M 127 (M 151 (D L) (D L)) (M 151 L L))))) (M 37 (D (B 73 (M 103 (M 127 (D L) (D L)) (M 127 (D L) L)) (M 103
  (M 127 (D L) L) (M 127 (D L) L)))) (D (M 103 L L)))) (M 31 (D (B 61 (M 103 (M 127 (D L) L) L) (M 103 L L))) (D
  L))) (M 19 (M 31 (M 37 (M 61 (M 73 (M 127 (M 223 L L) L) (M 127 L L)) (M 73 (M 127 L L) (M 127 L L))) (M 61 (D
  L) (D L))) (M 37 (D L) (D L))) (M 31 (D L) (D L))))) (D (M 19 (M 31 (M 37 (M 61 L L) L) L) (M 31 L L)))
set_option maxHeartbeats 20000000 in
private theorem hc_60 : chk c_60 [1966079,313,157,79,3] [5] 7 = true := by decide +kernel

-- Section 6. Flat term-mode spines and main reduction theorem.

private theorem sp_0 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 29)
    (hs : St P 29 [61, 37, 31, 19, 13, 7, 29, 313, 157, 79, 3] [5] 73) : False :=
  branch 73 hs (by decide) (fun hs => sound C c_0 [73, 61, 37, 31, 19, 13, 7, 29, 313, 157, 79, 3] [5] 73 hc_0 hs) (fun hs => sound C c_1 [61, 37, 31, 19, 13, 7, 29, 313, 157, 79, 3] [73, 5] 73 hc_1 hs)

private theorem sp_1 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 29)
    (hs : St P 29 [61, 37, 31, 19, 13, 7, 29, 313, 157, 79, 3] [5] 61) : False :=
  stepW C [] 73 hs (by decide +kernel) (sp_0 C)

private theorem sp_2 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 29)
    (hs : St P 29 [37, 31, 19, 13, 7, 29, 313, 157, 79, 3] [5] 61) : False :=
  branch 61 hs (by decide) (sp_1 C) (fun hs => sound C c_2 [37, 31, 19, 13, 7, 29, 313, 157, 79, 3] [61, 5] 61 hc_2 hs)

private theorem sp_3 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 29)
    (hs : St P 29 [37, 31, 19, 13, 7, 29, 313, 157, 79, 3] [5] 37) : False :=
  stepW C [] 61 hs (by decide +kernel) (sp_2 C)

private theorem sp_4 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 29)
    (hs : St P 29 [31, 19, 13, 7, 29, 313, 157, 79, 3] [5] 37) : False :=
  branch 37 hs (by decide) (sp_3 C) (fun hs => sound C c_3 [31, 19, 13, 7, 29, 313, 157, 79, 3] [37, 5] 37 hc_3 hs)

private theorem sp_5 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 29)
    (hs : St P 29 [31, 19, 13, 7, 29, 313, 157, 79, 3] [5] 31) : False :=
  stepW C [] 37 hs (by decide +kernel) (sp_4 C)

private theorem sp_6 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 29)
    (hs : St P 29 [19, 13, 7, 29, 313, 157, 79, 3] [5] 31) : False :=
  branch 31 hs (by decide) (sp_5 C) (fun hs => sound C c_4 [19, 13, 7, 29, 313, 157, 79, 3] [31, 5] 31 hc_4 hs)

private theorem sp_7 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 29)
    (hs : St P 29 [19, 13, 7, 29, 313, 157, 79, 3] [5] 19) : False :=
  stepW C [] 31 hs (by decide +kernel) (sp_6 C)

private theorem sp_8 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 29)
    (hs : St P 29 [13, 7, 29, 313, 157, 79, 3] [5] 19) : False :=
  branch 19 hs (by decide) (sp_7 C) (fun hs => sound C c_5 [13, 7, 29, 313, 157, 79, 3] [19, 5] 19 hc_5 hs)

private theorem sp_9 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 29)
    (hs : St P 29 [13, 7, 29, 313, 157, 79, 3] [5] 13) : False :=
  stepW C [] 19 hs (by decide +kernel) (sp_8 C)

private theorem sp_10 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 29)
    (hs : St P 29 [7, 29, 313, 157, 79, 3] [5] 13) : False :=
  branch 13 hs (by decide) (sp_9 C) (fun hs => sound C c_6 [7, 29, 313, 157, 79, 3] [13, 5] 13 hc_6 hs)

private theorem sp_11 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 29)
    (hs : St P 29 [7, 29, 313, 157, 79, 3] [5] 7) : False :=
  stepW C [] 13 hs (by decide +kernel) (sp_10 C)

private theorem sp_12 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 29)
    (hs : St P 29 [29, 313, 157, 79, 3] [5] 7) : False :=
  branch 7 hs (by decide) (sp_11 C) (fun hs => sound C c_7 [29, 313, 157, 79, 3] [7, 5] 7 hc_7 hs)

private theorem kill_q_29 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 29)
    (hs : St P 29 [29, 313, 157, 79, 3] [5] 7) : False :=
  (sp_12 C) hs

private theorem sp_13 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [241663, 149503, 131071, 13183, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [74167, 31231, 18541, 16381, 15493, 9343, 1951, 823, 487, 5] 262111) : False :=
  branch 262111 hs (by decide) (fun hs => sound C c_17 [262111, 241663, 149503, 131071, 13183, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [74167, 31231, 18541, 16381, 15493, 9343, 1951, 823, 487, 5] 262111 hc_17 hs) (fun hs => sound C c_18 [241663, 149503, 131071, 13183, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [262111, 74167, 31231, 18541, 16381, 15493, 9343, 1951, 823, 487, 5] 262111 hc_18 hs)

private theorem sp_14 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [241663, 149503, 131071, 13183, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [74167, 31231, 18541, 16381, 15493, 9343, 1951, 823, 487, 5] 241663) : False :=
  stepW C [157] 262111 hs (by decide +kernel) (sp_13 C)

private theorem sp_15 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [524221, 262111, 149503, 131071, 13183, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [499711, 241663, 74167, 31231, 18541, 16381, 15493, 9343, 1951, 823, 487, 5] 524287) : False :=
  branch 524287 hs (by decide) (fun hs => sound C c_20 [524287, 524221, 262111, 149503, 131071, 13183, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [499711, 241663, 74167, 31231, 18541, 16381, 15493, 9343, 1951, 823, 487, 5] 524287 hc_20 hs) (fun hs => sound C c_21 [524221, 262111, 149503, 131071, 13183, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [524287, 499711, 241663, 74167, 31231, 18541, 16381, 15493, 9343, 1951, 823, 487, 5] 524287 hc_21 hs)

private theorem sp_16 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [524221, 262111, 149503, 131071, 13183, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [499711, 241663, 74167, 31231, 18541, 16381, 15493, 9343, 1951, 823, 487, 5] 524221) : False :=
  stepW C [] 524287 hs (by decide +kernel) (sp_15 C)

private theorem sp_17 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [262111, 149503, 131071, 13183, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [499711, 241663, 74167, 31231, 18541, 16381, 15493, 9343, 1951, 823, 487, 5] 524221) : False :=
  branch 524221 hs (by decide) (sp_16 C) (fun hs => sound C c_22 [262111, 149503, 131071, 13183, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [524221, 499711, 241663, 74167, 31231, 18541, 16381, 15493, 9343, 1951, 823, 487, 5] 524221 hc_22 hs)

private theorem sp_18 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [262111, 149503, 131071, 13183, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [499711, 241663, 74167, 31231, 18541, 16381, 15493, 9343, 1951, 823, 487, 5] 499711) : False :=
  stepW C [] 524221 hs (by decide +kernel) (sp_17 C)

private theorem sp_19 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [262111, 149503, 131071, 13183, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [241663, 74167, 31231, 18541, 16381, 15493, 9343, 1951, 823, 487, 5] 499711) : False :=
  branch 499711 hs (by decide) (fun hs => sound C c_19 [499711, 262111, 149503, 131071, 13183, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [241663, 74167, 31231, 18541, 16381, 15493, 9343, 1951, 823, 487, 5] 499711 hc_19 hs) (sp_18 C)

private theorem sp_20 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [262111, 149503, 131071, 13183, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [241663, 74167, 31231, 18541, 16381, 15493, 9343, 1951, 823, 487, 5] 262111) : False :=
  stepW C [337] 499711 hs (by decide +kernel) (sp_19 C)

private theorem sp_21 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [149503, 131071, 13183, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [241663, 74167, 31231, 18541, 16381, 15493, 9343, 1951, 823, 487, 5] 262111) : False :=
  branch 262111 hs (by decide) (sp_20 C) (fun hs => sound C c_23 [149503, 131071, 13183, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [262111, 241663, 74167, 31231, 18541, 16381, 15493, 9343, 1951, 823, 487, 5] 262111 hc_23 hs)

private theorem sp_22 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [149503, 131071, 13183, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [241663, 74167, 31231, 18541, 16381, 15493, 9343, 1951, 823, 487, 5] 241663) : False :=
  stepW C [157] 262111 hs (by decide +kernel) (sp_21 C)

private theorem sp_23 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [149503, 131071, 13183, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [74167, 31231, 18541, 16381, 15493, 9343, 1951, 823, 487, 5] 241663) : False :=
  branch 241663 hs (by decide) (sp_14 C) (sp_22 C)

private theorem sp_24 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [149503, 131071, 13183, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [74167, 31231, 18541, 16381, 15493, 9343, 1951, 823, 487, 5] 149503) : False :=
  stepW C [] 241663 hs (by decide +kernel) (sp_23 C)

private theorem sp_25 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [131071, 13183, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [149503, 74167, 31231, 18541, 16381, 15493, 9343, 1951, 823, 487, 5] 241663) : False :=
  branch 241663 hs (by decide) (fun hs => sound C c_24 [241663, 131071, 13183, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [149503, 74167, 31231, 18541, 16381, 15493, 9343, 1951, 823, 487, 5] 241663 hc_24 hs) (fun hs => sound C c_25 [131071, 13183, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [241663, 149503, 74167, 31231, 18541, 16381, 15493, 9343, 1951, 823, 487, 5] 241663 hc_25 hs)

private theorem sp_26 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [131071, 13183, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [149503, 74167, 31231, 18541, 16381, 15493, 9343, 1951, 823, 487, 5] 149503) : False :=
  stepW C [] 241663 hs (by decide +kernel) (sp_25 C)

private theorem sp_27 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [131071, 13183, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [74167, 31231, 18541, 16381, 15493, 9343, 1951, 823, 487, 5] 149503) : False :=
  branch 149503 hs (by decide) (sp_24 C) (sp_26 C)

private theorem sp_28 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [131071, 13183, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [74167, 31231, 18541, 16381, 15493, 9343, 1951, 823, 487, 5] 131071) : False :=
  stepW C [] 149503 hs (by decide +kernel) (sp_27 C)

private theorem sp_29 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [13183, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [74167, 31231, 18541, 16381, 15493, 9343, 1951, 823, 487, 5] 131071) : False :=
  branch 131071 hs (by decide) (sp_28 C) (fun hs => sound C c_26 [13183, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [131071, 74167, 31231, 18541, 16381, 15493, 9343, 1951, 823, 487, 5] 131071 hc_26 hs)

private theorem sp_30 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [13183, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [74167, 31231, 18541, 16381, 15493, 9343, 1951, 823, 487, 5] 74167) : False :=
  stepW C [101, 263] 131071 hs (by decide +kernel) (sp_29 C)

private theorem sp_31 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [13183, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [31231, 18541, 16381, 15493, 9343, 1951, 823, 487, 5] 74167) : False :=
  branch 74167 hs (by decide) (fun hs => sound C c_16 [74167, 13183, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [31231, 18541, 16381, 15493, 9343, 1951, 823, 487, 5] 74167 hc_16 hs) (sp_30 C)

private theorem sp_32 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [13183, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [31231, 18541, 16381, 15493, 9343, 1951, 823, 487, 5] 62461) : False :=
  stepW C [137] 74167 hs (by decide +kernel) (sp_31 C)

private theorem sp_33 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [13183, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [31231, 18541, 16381, 15493, 9343, 1951, 823, 487, 5] 31231) : False :=
  stepW C [] 62461 hs (by decide +kernel) (sp_32 C)

private theorem sp_34 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [13183, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [18541, 16381, 15493, 9343, 1951, 823, 487, 5] 31231) : False :=
  branch 31231 hs (by decide) (fun hs => sound C c_15 [31231, 13183, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [18541, 16381, 15493, 9343, 1951, 823, 487, 5] 31231 hc_15 hs) (sp_33 C)

private theorem sp_35 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [13183, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [18541, 16381, 15493, 9343, 1951, 823, 487, 5] 18541) : False :=
  stepW C [] 31231 hs (by decide +kernel) (sp_34 C)

private theorem sp_36 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [13183, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [16381, 15493, 9343, 1951, 823, 487, 5] 18541) : False :=
  branch 18541 hs (by decide) (fun hs => sound C c_14 [18541, 13183, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [16381, 15493, 9343, 1951, 823, 487, 5] 18541 hc_14 hs) (sp_35 C)

private theorem sp_37 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [13183, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [16381, 15493, 9343, 1951, 823, 487, 5] 16381) : False :=
  stepW C [] 18541 hs (by decide +kernel) (sp_36 C)

private theorem sp_38 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [13183, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [15493, 9343, 1951, 823, 487, 5] 16381) : False :=
  branch 16381 hs (by decide) (fun hs => sound C c_13 [16381, 13183, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [15493, 9343, 1951, 823, 487, 5] 16381 hc_13 hs) (sp_37 C)

private theorem sp_39 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [13183, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [15493, 9343, 1951, 823, 487, 5] 15493) : False :=
  stepW C [] 16381 hs (by decide +kernel) (sp_38 C)

private theorem sp_40 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [13183, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [9343, 1951, 823, 487, 5] 15493) : False :=
  branch 15493 hs (by decide) (fun hs => sound C c_12 [15493, 13183, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [9343, 1951, 823, 487, 5] 15493 hc_12 hs) (sp_39 C)

private theorem sp_41 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [13183, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [9343, 1951, 823, 487, 5] 13183) : False :=
  stepW C [] 15493 hs (by decide +kernel) (sp_40 C)

private theorem sp_42 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [131071, 31231, 18541, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [241663, 210943, 97231, 16381, 15493, 13183, 9343, 1951, 823, 487, 5] 262111) : False :=
  branch 262111 hs (by decide) (fun hs => sound C c_32 [262111, 131071, 31231, 18541, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [241663, 210943, 97231, 16381, 15493, 13183, 9343, 1951, 823, 487, 5] 262111 hc_32 hs) (fun hs => sound C c_33 [131071, 31231, 18541, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [262111, 241663, 210943, 97231, 16381, 15493, 13183, 9343, 1951, 823, 487, 5] 262111 hc_33 hs)

private theorem sp_43 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [131071, 31231, 18541, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [241663, 210943, 97231, 16381, 15493, 13183, 9343, 1951, 823, 487, 5] 241663) : False :=
  stepW C [] 262111 hs (by decide +kernel) (sp_42 C)

private theorem sp_44 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [131071, 31231, 18541, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [210943, 97231, 16381, 15493, 13183, 9343, 1951, 823, 487, 5] 241663) : False :=
  branch 241663 hs (by decide) (fun hs => sound C c_31 [241663, 131071, 31231, 18541, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [210943, 97231, 16381, 15493, 13183, 9343, 1951, 823, 487, 5] 241663 hc_31 hs) (sp_43 C)

private theorem sp_45 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [131071, 31231, 18541, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [210943, 97231, 16381, 15493, 13183, 9343, 1951, 823, 487, 5] 210943) : False :=
  stepW C [] 241663 hs (by decide +kernel) (sp_44 C)

private theorem sp_46 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [131071, 31231, 18541, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [97231, 16381, 15493, 13183, 9343, 1951, 823, 487, 5] 210943) : False :=
  branch 210943 hs (by decide) (fun hs => sound C c_30 [210943, 131071, 31231, 18541, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [97231, 16381, 15493, 13183, 9343, 1951, 823, 487, 5] 210943 hc_30 hs) (sp_45 C)

private theorem sp_47 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [131071, 31231, 18541, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [97231, 16381, 15493, 13183, 9343, 1951, 823, 487, 5] 131071) : False :=
  stepW C [] 210943 hs (by decide +kernel) (sp_46 C)

private theorem sp_48 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [31231, 18541, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [97231, 16381, 15493, 13183, 9343, 1951, 823, 487, 5] 131071) : False :=
  branch 131071 hs (by decide) (sp_47 C) (fun hs => sound C c_34 [31231, 18541, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [131071, 97231, 16381, 15493, 13183, 9343, 1951, 823, 487, 5] 131071 hc_34 hs)

private theorem sp_49 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [31231, 18541, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [97231, 16381, 15493, 13183, 9343, 1951, 823, 487, 5] 97231) : False :=
  stepW C [] 131071 hs (by decide +kernel) (sp_48 C)

private theorem sp_50 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [31231, 18541, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [16381, 15493, 13183, 9343, 1951, 823, 487, 5] 97231) : False :=
  branch 97231 hs (by decide) (fun hs => sound C c_29 [97231, 31231, 18541, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [16381, 15493, 13183, 9343, 1951, 823, 487, 5] 97231 hc_29 hs) (sp_49 C)

private theorem sp_51 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [31231, 18541, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [16381, 15493, 13183, 9343, 1951, 823, 487, 5] 62461) : False :=
  stepW C [] 97231 hs (by decide +kernel) (sp_50 C)

private theorem sp_52 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [31231, 18541, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [16381, 15493, 13183, 9343, 1951, 823, 487, 5] 31231) : False :=
  stepW C [] 62461 hs (by decide +kernel) (sp_51 C)

private theorem sp_53 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [18541, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [16381, 15493, 13183, 9343, 1951, 823, 487, 5] 31231) : False :=
  branch 31231 hs (by decide) (sp_52 C) (fun hs => sound C c_35 [18541, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [31231, 16381, 15493, 13183, 9343, 1951, 823, 487, 5] 31231 hc_35 hs)

private theorem sp_54 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [18541, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [16381, 15493, 13183, 9343, 1951, 823, 487, 5] 18541) : False :=
  stepW C [109] 31231 hs (by decide +kernel) (sp_53 C)

private theorem sp_55 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [18541, 16381, 15493, 13183, 9343, 1951, 823, 487, 5] 26161) : False :=
  branch 26161 hs (by decide) (fun hs => sound C c_36 [26161, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [18541, 16381, 15493, 13183, 9343, 1951, 823, 487, 5] 26161 hc_36 hs) (fun hs => sound C c_37 [8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [26161, 18541, 16381, 15493, 13183, 9343, 1951, 823, 487, 5] 26161 hc_37 hs)

private theorem sp_56 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [18541, 16381, 15493, 13183, 9343, 1951, 823, 487, 5] 18541) : False :=
  stepW C [109] 26161 hs (by decide +kernel) (sp_55 C)

private theorem sp_57 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [16381, 15493, 13183, 9343, 1951, 823, 487, 5] 18541) : False :=
  branch 18541 hs (by decide) (sp_54 C) (sp_56 C)

private theorem sp_58 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [16381, 15493, 13183, 9343, 1951, 823, 487, 5] 16381) : False :=
  stepW C [] 18541 hs (by decide +kernel) (sp_57 C)

private theorem sp_59 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [15493, 13183, 9343, 1951, 823, 487, 5] 16381) : False :=
  branch 16381 hs (by decide) (fun hs => sound C c_28 [16381, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [15493, 13183, 9343, 1951, 823, 487, 5] 16381 hc_28 hs) (sp_58 C)

private theorem sp_60 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [15493, 13183, 9343, 1951, 823, 487, 5] 15493) : False :=
  stepW C [] 16381 hs (by decide +kernel) (sp_59 C)

private theorem sp_61 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [13183, 9343, 1951, 823, 487, 5] 15493) : False :=
  branch 15493 hs (by decide) (fun hs => sound C c_27 [15493, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [13183, 9343, 1951, 823, 487, 5] 15493 hc_27 hs) (sp_60 C)

private theorem sp_62 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [13183, 9343, 1951, 823, 487, 5] 13183) : False :=
  stepW C [] 15493 hs (by decide +kernel) (sp_61 C)

private theorem sp_63 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [9343, 1951, 823, 487, 5] 13183) : False :=
  branch 13183 hs (by decide) (sp_41 C) (sp_62 C)

private theorem sp_64 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [9343, 1951, 823, 487, 5] 9343) : False :=
  stepW C [] 13183 hs (by decide +kernel) (sp_63 C)

private theorem sp_65 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [1951, 823, 487, 5] 9343) : False :=
  branch 9343 hs (by decide) (fun hs => sound C c_11 [9343, 8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [1951, 823, 487, 5] 9343 hc_11 hs) (sp_64 C)

private theorem sp_66 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [8191, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [1951, 823, 487, 5] 8191) : False :=
  stepW C [] 9343 hs (by decide +kernel) (sp_65 C)

private theorem sp_67 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [1951, 823, 487, 5] 8191) : False :=
  branch 8191 hs (by decide) (sp_66 C) (fun hs => sound C c_38 [127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [8191, 1951, 823, 487, 5] 8191 hc_38 hs)

private theorem sp_68 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [1951, 823, 487, 5] 7801) : False :=
  stepW C [] 8191 hs (by decide +kernel) (sp_67 C)

private theorem sp_69 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [1951, 823, 487, 5] 3901) : False :=
  stepW C [] 7801 hs (by decide +kernel) (sp_68 C)

private theorem sp_70 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [1951, 823, 487, 5] 1951) : False :=
  stepW C [] 3901 hs (by decide +kernel) (sp_69 C)

private theorem sp_71 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [823, 487, 5] 1951) : False :=
  branch 1951 hs (by decide) (fun hs => sound C c_10 [1951, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [823, 487, 5] 1951 hc_10 hs) (sp_70 C)

private theorem sp_72 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [823, 487, 5] 1645) : False :=
  stepW C [] 1951 hs (by decide +kernel) (sp_71 C)

private theorem sp_73 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [823, 487, 5] 823) : False :=
  stepW C [] 1645 hs (by decide +kernel) (sp_72 C)

private theorem sp_74 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [487, 5] 823) : False :=
  branch 823 hs (by decide) (fun hs => sound C c_9 [823, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [487, 5] 823 hc_9 hs) (sp_73 C)

private theorem sp_75 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [487, 5] 487) : False :=
  stepW C [] 823 hs (by decide +kernel) (sp_74 C)

private theorem sp_76 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [5] 487) : False :=
  branch 487 hs (by decide) (fun hs => sound C c_8 [487, 127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [5] 487 hc_8 hs) (sp_75 C)

private theorem sp_77 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [5] 253) : False :=
  stepW C [] 487 hs (by decide +kernel) (sp_76 C)

private theorem sp_78 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [127, 103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [5] 127) : False :=
  stepW C [] 253 hs (by decide +kernel) (sp_77 C)

private theorem sp_79 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [5] 127) : False :=
  branch 127 hs (by decide) (sp_78 C) (fun hs => sound C c_39 [103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [127, 5] 127 hc_39 hs)

private theorem sp_80 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [103, 73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [5] 103) : False :=
  stepW C [] 127 hs (by decide +kernel) (sp_79 C)

private theorem sp_81 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [5] 103) : False :=
  branch 103 hs (by decide) (sp_80 C) (fun hs => sound C c_40 [73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [103, 5] 103 hc_40 hs)

private theorem sp_82 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [73, 61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [5] 73) : False :=
  stepW C [] 103 hs (by decide +kernel) (sp_81 C)

private theorem sp_83 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [5] 73) : False :=
  branch 73 hs (by decide) (sp_82 C) (fun hs => sound C c_41 [61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [73, 5] 73 hc_41 hs)

private theorem sp_84 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [61, 37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [5] 61) : False :=
  stepW C [] 73 hs (by decide +kernel) (sp_83 C)

private theorem sp_85 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [5] 61) : False :=
  branch 61 hs (by decide) (sp_84 C) (fun hs => sound C c_42 [37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [61, 5] 61 hc_42 hs)

private theorem sp_86 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [37, 31, 19, 13, 7, 59, 313, 157, 79, 3] [5] 37) : False :=
  stepW C [] 61 hs (by decide +kernel) (sp_85 C)

private theorem sp_87 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [31, 19, 13, 7, 59, 313, 157, 79, 3] [5] 37) : False :=
  branch 37 hs (by decide) (sp_86 C) (fun hs => sound C c_43 [31, 19, 13, 7, 59, 313, 157, 79, 3] [37, 5] 37 hc_43 hs)

private theorem sp_88 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [31, 19, 13, 7, 59, 313, 157, 79, 3] [5] 31) : False :=
  stepW C [] 37 hs (by decide +kernel) (sp_87 C)

private theorem sp_89 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [19, 13, 7, 59, 313, 157, 79, 3] [5] 31) : False :=
  branch 31 hs (by decide) (sp_88 C) (fun hs => sound C c_44 [19, 13, 7, 59, 313, 157, 79, 3] [31, 5] 31 hc_44 hs)

private theorem sp_90 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [19, 13, 7, 59, 313, 157, 79, 3] [5] 19) : False :=
  stepW C [] 31 hs (by decide +kernel) (sp_89 C)

private theorem sp_91 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [13, 7, 59, 313, 157, 79, 3] [5] 19) : False :=
  branch 19 hs (by decide) (sp_90 C) (fun hs => sound C c_45 [13, 7, 59, 313, 157, 79, 3] [19, 5] 19 hc_45 hs)

private theorem sp_92 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [13, 7, 59, 313, 157, 79, 3] [5] 13) : False :=
  stepW C [] 19 hs (by decide +kernel) (sp_91 C)

private theorem sp_93 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [7, 59, 313, 157, 79, 3] [5] 13) : False :=
  branch 13 hs (by decide) (sp_92 C) (fun hs => sound C c_46 [7, 59, 313, 157, 79, 3] [13, 5] 13 hc_46 hs)

private theorem sp_94 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [7, 59, 313, 157, 79, 3] [5] 7) : False :=
  stepW C [] 13 hs (by decide +kernel) (sp_93 C)

private theorem sp_95 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [59, 313, 157, 79, 3] [5] 7) : False :=
  branch 7 hs (by decide) (sp_94 C) (fun hs => sound C c_47 [59, 313, 157, 79, 3] [7, 5] 7 hc_47 hs)

private theorem kill_q_59 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 59)
    (hs : St P 59 [59, 313, 157, 79, 3] [5] 7) : False :=
  (sp_95 C) hs

private theorem kill_q_149 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 149)
    (hs : St P 149 [149, 313, 157, 79, 3] [5] 7) : False :=
  (fun hs => sound C c_48 [149, 313, 157, 79, 3] [5] 7 hc_48 hs) hs

private theorem kill_q_191 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 191)
    (hs : St P 191 [191, 313, 157, 79, 3] [5] 7) : False :=
  (fun hs => sound C c_49 [191, 313, 157, 79, 3] [5] 7 hc_49 hs) hs

private theorem kill_q_239 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 239)
    (hs : St P 239 [239, 313, 157, 79, 3] [5] 7) : False :=
  (fun hs => sound C c_50 [239, 313, 157, 79, 3] [5] 7 hc_50 hs) hs

private theorem kill_q_383 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 383)
    (hs : St P 383 [383, 313, 157, 79, 3] [5] 7) : False :=
  (fun hs => sound C c_51 [383, 313, 157, 79, 3] [5] 7 hc_51 hs) hs

private theorem kill_q_479 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 479)
    (hs : St P 479 [479, 313, 157, 79, 3] [5] 7) : False :=
  (fun hs => sound C c_52 [479, 313, 157, 79, 3] [5] 7 hc_52 hs) hs

private theorem kill_q_599 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 599)
    (hs : St P 599 [599, 313, 157, 79, 3] [5] 7) : False :=
  (fun hs => sound C c_53 [599, 313, 157, 79, 3] [5] 7 hc_53 hs) hs

private theorem kill_q_2399 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 2399)
    (hs : St P 2399 [2399, 313, 157, 79, 3] [5] 7) : False :=
  (fun hs => sound C c_54 [2399, 313, 157, 79, 3] [5] 7 hc_54 hs) hs

private theorem kill_q_4799 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 4799)
    (hs : St P 4799 [4799, 313, 157, 79, 3] [5] 7) : False :=
  (fun hs => sound C c_55 [4799, 313, 157, 79, 3] [5] 7 hc_55 hs) hs

private theorem kill_q_6143 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 6143)
    (hs : St P 6143 [6143, 313, 157, 79, 3] [5] 7) : False :=
  (fun hs => sound C c_56 [6143, 313, 157, 79, 3] [5] 7 hc_56 hs) hs

private theorem kill_q_15359 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 15359)
    (hs : St P 15359 [15359, 313, 157, 79, 3] [5] 7) : False :=
  (fun hs => sound C c_57 [15359, 313, 157, 79, 3] [5] 7 hc_57 hs) hs

private theorem kill_q_245759 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 245759)
    (hs : St P 245759 [245759, 313, 157, 79, 3] [5] 7) : False :=
  (fun hs => sound C c_58 [245759, 313, 157, 79, 3] [5] 7 hc_58 hs) hs

private theorem kill_q_786431 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 786431)
    (hs : St P 786431 [786431, 313, 157, 79, 3] [5] 7) : False :=
  (fun hs => sound C c_59 [786431, 313, 157, 79, 3] [5] 7 hc_59 hs) hs

private theorem kill_q_1966079 {m : ℕ} {P : Finset ℕ} (C : Ctx P m 1966079)
    (hs : St P 1966079 [1966079, 313, 157, 79, 3] [5] 7) : False :=
  (fun hs => sound C c_60 [1966079, 313, 157, 79, 3] [5] 7 hc_60 hs) hs

/-- Remaining `v_5(q + 1) = 0` supplier `q = 11`. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 → 128 ≤ padicValNat 2 n →
    11 ∣ n → 3 ∣ n → 79 ∣ n → 157 ∣ n → 313 ∣ n →
    (∀ p : ℕ, p.Prime → p ∣ n → p ∉ ({2, 3, 5, 11} : Finset ℕ) → p % 3 = 1) →
    ∑ p ∈ ((n.primeFactors.erase 2).erase 5).erase 79, (p + 1).factorization 5 ≤ 2 →
    padicValNat 2 n ≤ A

/-- Remaining `v_5(q + 1) = 0` supplier `q = 23`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 → 128 ≤ padicValNat 2 n →
    23 ∣ n → 3 ∣ n → 79 ∣ n → 157 ∣ n → 313 ∣ n →
    (∀ p : ℕ, p.Prime → p ∣ n → p ∉ ({2, 3, 5, 23} : Finset ℕ) → p % 3 = 1) →
    ∑ p ∈ ((n.primeFactors.erase 2).erase 5).erase 79, (p + 1).factorization 5 ≤ 2 →
    padicValNat 2 n ≤ A

/-- Remaining `v_5(q + 1) = 0` supplier `q = 47`. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    padicValNat 2 n % 4 = 2 → 128 ≤ padicValNat 2 n →
    47 ∣ n → 3 ∣ n → 79 ∣ n → 157 ∣ n → 313 ∣ n →
    (∀ p : ℕ, p.Prime → p ∣ n → p ∉ ({2, 3, 5, 47} : Finset ℕ) → p % 3 = 1) →
    ∑ p ∈ ((n.primeFactors.erase 2).erase 5).erase 79, (p + 1).factorization 5 ≤ 2 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R1.H1 :=
  fun h1 h2 h3 => smooth_q_dispatch h1 h2 h3 (@kill_q_29) (@kill_q_59) (@kill_q_149) (@kill_q_191) (@kill_q_239) (@kill_q_383) (@kill_q_479) (@kill_q_599) (@kill_q_2399) (@kill_q_4799) (@kill_q_6143) (@kill_q_15359) (@kill_q_245759) (@kill_q_786431) (@kill_q_1966079)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R2
