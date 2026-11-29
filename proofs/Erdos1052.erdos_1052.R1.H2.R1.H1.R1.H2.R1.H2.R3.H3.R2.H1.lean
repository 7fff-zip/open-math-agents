import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R3_H3_R2

/-!
Closes H1 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R3.H3.R2 with uniform bound K = 0
by stripping D = {3, 79, 157, 313} from P and running a verified weight-frontier search.
Adapted from the kernel search framework of @aroth01.
-/

namespace OMA.Z5E4HighDyadicClosed

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

-- Section 1. Computable search primitives.

def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProdsLe N t ++ ((subProdsLe N t).map (fun d => c * d)).filter (fun d => decide (d ≤ N))

def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % v
  | f + 1, b, e => (powMod v f b (e / 256)) ^ 256 * b ^ (e % 256) % v

def comp (v : ℕ) : Bool :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47].any (fun q => v % q == 0 && Nat.blt q v) ||
    (Nat.blt v (2 ^ 64) &&
      (powMod v 8 2 (v - 1) != 1 % v || (Nat.blt 3 v && powMod v 8 3 (v - 1) != 1 % v)))

def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => X.all (fun x => (x + 1) % c != 0))

def opensCons (y : ℕ) (X O : List ℕ) : List ℕ :=
  (if (y :: X).all (fun x => (x + 1) % y != 0) then [y] else []) ++
    O.filter (fun c => (y + 1) % c != 0)

def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

def v5Cap (x : ℕ) : ℕ :=
  if (x + 1) % 125 == 0 then 3
  else if (x + 1) % 25 == 0 then 2
  else if (x + 1) % 5 == 0 then 1
  else 0

def sumV5 (X : List ℕ) : ℕ := (X.map v5Cap).sum

def has3 (X : List ℕ) : Bool := X.any (fun x => (x + 1) % 3 == 0)

def uList (X : List ℕ) (N : ℕ) : List ℕ :=
  (if Nat.ble (2 * N) 10485761 || has3 X then [0] else [0, 1]).flatMap (fun b =>
    (List.range (3 - sumV5 X + 1)).map (fun c => 3 ^ b * 5 ^ c))

def candsA (X O : List ℕ) (N : ℕ) : List ℕ :=
  (((uList X N).filter (fun u => Nat.ble u N)).flatMap (fun u =>
    (subProdsLe (N / u) O).map (fun d =>
      2 ^ (Nat.log2 (N / (u * d)) + 1) * (u * d) - 1))).filter (fun v => Nat.blt (v + 1) (2 * N))

def cands (X : List ℕ) (N : ℕ) : List ℕ := candsA X (opens X) N

def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => Nat.beq v x || memB v t

def bad (v : ℕ) : Bool :=
  Nat.ble v 5 || v == 79 || v == 157 || v == 313

def dead (X Y : List ℕ) (v : ℕ) : Bool :=
  bad v || comp v || memB v X || memB v Y

def minOpt : List ℕ → Option ℕ
  | [] => none
  | v :: t => match minOpt t with
    | none => some v
    | some u => some (min v u)

def firstLive (X Y : List ℕ) : ℕ → List ℕ → Option (ℕ × List ℕ)
  | 0, _ => none
  | f + 1, l => match minOpt l with
    | none => none
    | some v => if dead X Y v then firstLive X Y f (l.filter (fun u => u != v))
      else some (v, l.filter (fun u => u != v))

def upOkA (Pi S : ℕ) : Bool := Nat.ble (375 * Pi) (256 * S)

def upOk (X : List ℕ) : Bool := upOkA X.prod (succProd X)

def lowOkA (O : List ℕ) (S Pi N : ℕ) : Bool :=
  Nat.ble 7 N &&
    Nat.blt ((2 ^ 64 + 1) * 256 * S * (N + 1) ^ (O.length + 8))
      (2 ^ 64 * 375 * Pi * (N - 1) ^ O.length * (N - 3) ^ 8)

def lowOk (X : List ℕ) (N : ℕ) : Bool := lowOkA (opens X) (succProd X) X.prod N

-- Section 2. Context and search state on stripped prime set Q = P \ {3, 79, 157, 313}.

structure Ctx (Q : Finset ℕ) (m : ℕ) : Prop where
  hQ : ∀ q ∈ Q, q.Prime ∧ 7 ≤ q ∧ q ≠ 79 ∧ q ≠ 157 ∧ q ≠ 313
  EQ : (2 ^ m + 1) * 256 * ∏ q ∈ Q, (q + 1) = 2 ^ m * 375 * ∏ q ∈ Q, q
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ≠ 5 → ∀ q ∈ Q, c ∣ q + 1 → c ∈ Q
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ q ∈ Q, ∀ q' ∈ Q, c ∣ q + 1 → c ∣ q' + 1 → q = q'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ q ∈ Q, ¬ c * c ∣ q + 1
  h3lt : ∀ q ∈ Q, q < 10485761 → ¬ 3 ∣ q + 1
  hv5 : ∀ F : Finset ℕ, F ⊆ Q → ¬ 625 ∣ ∏ q ∈ F, (q + 1)
  hm : 64 ≤ m

def St (Q : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ Q) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ Q) ∧ ∀ p ∈ Q, p < N → p ∈ X

theorem incl {Q : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St Q X Y N) (hy : y ∈ Q) (hyX : y ∉ X) :
    St Q (y :: X) Y N := by
  obtain ⟨hXQ, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXQ x hx

theorem excl {Q : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St Q X Y N) (hy : y ∉ Q) : St Q X (y :: Y) N := by
  obtain ⟨hXQ, hXn, hY, hcl⟩ := h
  refine ⟨hXQ, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

-- Section 3. Elementary lemmas.

theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
    d ∈ subProdsLe N l
  | [], _, d, hd, _ => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd, hdN => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProdsLe
    rw [List.mem_append, List.mem_filter, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd'N : d' ≤ N := (Nat.le_mul_of_pos_left d' hc.pos).trans hdN
      exact Or.inr ⟨⟨d', mem_subProdsLe N t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd) hd'N, rfl⟩,
        decide_eq_true hdN⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProdsLe N t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd) hdN)

theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 256 ^ f → powMod v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    have hlt : e / 256 < 256 ^ f := by
      rw [pow_succ] at h
      omega
    unfold powMod
    rw [powMod_eq v f b (e / 256) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem not_comp {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : comp p = false := by
  have hfermat : ∀ b : ℕ, b.Prime → b ≠ p → b ^ (p - 1) % p = 1 % p := fun b hb hbp => by
    have hcop : Nat.Coprime b p := (Nat.coprime_primes hb hp).mpr hbp
    have h := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hp] at h
    exact h
  have hsm : ∀ q ∈ [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47], 1 < q := by decide
  unfold comp
  rw [Bool.or_eq_false_iff]
  refine ⟨?_, ?_⟩
  · rw [List.any_eq_false]
    intro q hq hc
    rw [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hc
    have hq1 : 1 < q := hsm q hq
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hc.1) with h | h <;> omega
  · rw [Bool.and_eq_false_iff]
    by_cases hlt : p < 2 ^ 64
    · right
      have hfuel : p - 1 < 256 ^ 8 := by
        norm_num at hlt ⊢
        omega
      rw [Bool.or_eq_false_iff, powMod_eq p 8 2 (p - 1) hfuel, hfermat 2 Nat.prime_two (Ne.symm hp2)]
      refine ⟨bne_self_eq_false' .., ?_⟩
      rw [Bool.and_eq_false_iff]
      by_cases h3 : 3 < p
      · right
        rw [powMod_eq p 8 3 (p - 1) hfuel, hfermat 3 Nat.prime_three (by omega)]
        exact bne_self_eq_false' ..
      · left
        by_contra hb
        rw [Bool.not_eq_false, Nat.blt_eq] at hb
        exact h3 hb
    · left
      by_contra hb
      rw [Bool.not_eq_false, Nat.blt_eq] at hb
      exact hlt hb

theorem not_bad {p : ℕ} (hp7 : 7 ≤ p) (h79 : p ≠ 79) (h157 : p ≠ 157) (h313 : p ≠ 313) :
    bad p = false := by
  unfold bad
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff,
    beq_eq_false_iff_ne, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
  refine ⟨⟨⟨?_, h79⟩, h157⟩, h313⟩
  by_contra hb
  rw [Bool.not_eq_false, Nat.ble_eq] at hb
  omega

theorem one_le_of_not_bad {v : ℕ} (h : bad v = false) : 1 ≤ v := by
  unfold bad at h
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at h
  have h5 : ¬ v ≤ 5 := fun hv => by
    have hb : Nat.ble v 5 = true := Nat.ble_eq.mpr hv
    rw [hb] at h
    exact absurd h.1.1.1 (by simp)
  omega

theorem minOpt_none : ∀ l : List ℕ, minOpt l = none → l = []
  | [], _ => rfl
  | v :: t, h => by
    unfold minOpt at h
    split at h <;> exact absurd h (by simp)

theorem minOpt_some : ∀ (l : List ℕ) (y : ℕ), minOpt l = some y → y ∈ l ∧ ∀ v ∈ l, y ≤ v
  | [], y, h => by simp [minOpt] at h
  | v :: t, y, h => by
    unfold minOpt at h
    split at h
    · rename_i hn
      have ht := minOpt_none t hn
      rw [Option.some.injEq] at h
      subst h
      subst ht
      exact ⟨List.mem_cons_self, fun w hw => by rw [List.mem_singleton.mp hw]⟩
    · rename_i u hu
      obtain ⟨hut, hmin⟩ := minOpt_some t u hu
      rw [Option.some.injEq] at h
      subst h
      refine ⟨?_, fun w hw => ?_⟩
      · rcases Nat.le_total v u with hvu | huv
        · rw [Nat.min_eq_left hvu]
          exact List.mem_cons_self
        · rw [Nat.min_eq_right huv]
          exact List.mem_cons_of_mem _ hut
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact Nat.min_le_left _ _
        · exact (Nat.min_le_right _ _).trans (hmin w hw)

theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    unfold memB
    rw [Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

theorem dead_cons {X Y : List ℕ} {y v : ℕ} (h : dead X (y :: Y) v = false) : dead X Y v = false ∧ v ≠ y := by
  unfold dead at h ⊢
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at h ⊢
  have h2 : ¬ v ∈ y :: Y := fun hm => by
    rw [(memB_iff v (y :: Y)).mpr hm] at h
    exact absurd h.2 (by simp)
  refine ⟨⟨h.1, ?_⟩, fun hvy => h2 (hvy ▸ List.mem_cons_self)⟩
  by_contra hc
  rw [Bool.not_eq_false, memB_iff] at hc
  exact h2 (List.mem_cons_of_mem _ hc)

theorem firstLive_some (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ) (y : ℕ) (r : List ℕ),
    firstLive X Y f l = some (y, r) →
    y ∈ l ∧ dead X Y y = false ∧ (∀ v ∈ l, dead X Y v = false → y ≤ v) ∧
      (∀ v ∈ l, dead X Y v = false → v ≠ y → v ∈ r) ∧ ∀ v ∈ r, v ∈ l
  | 0, _, _, _, h => by simp [firstLive] at h
  | f + 1, l, y, r, h => by
    unfold firstLive at h
    split at h
    · exact absurd h (by simp)
    · rename_i v hv
      obtain ⟨hvl, hvmin⟩ := minOpt_some l v hv
      split_ifs at h with hd
      · obtain ⟨hy, hyd, hymin, hrest, hsub⟩ := firstLive_some X Y f _ y r h
        have hne : ∀ w ∈ l, dead X Y w = false → (w != v) = true := fun w _ hwd => by
          rw [bne_iff_ne]
          rintro rfl
          rw [hd] at hwd
          exact absurd hwd (by simp)
        exact ⟨(List.mem_filter.mp hy).1, hyd,
          fun w hw hwd => hymin w (List.mem_filter.mpr ⟨hw, hne w hw hwd⟩) hwd,
          fun w hw hwd hwy => hrest w (List.mem_filter.mpr ⟨hw, hne w hw hwd⟩) hwd hwy,
          fun w hw => (List.mem_filter.mp (hsub w hw)).1⟩
      · rw [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hvl, by simpa using hd, fun w hw _ => hvmin w hw,
          fun w hw _ hwy => List.mem_filter.mpr ⟨hw, by rw [bne_iff_ne]; exact hwy⟩,
          fun w hw => (List.mem_filter.mp hw).1⟩

theorem firstLive_none (X Y : List ℕ) : ∀ (f : ℕ) (l : List ℕ), l.length < f → firstLive X Y f l = none →
    ∀ v ∈ l, dead X Y v = true
  | 0, _, hf, _ => absurd hf (Nat.not_lt_zero _)
  | f + 1, l, hf, h => by
    unfold firstLive at h
    split at h
    · rename_i hn
      rw [minOpt_none l hn]
      intro v hv
      exact absurd hv List.not_mem_nil
    · rename_i v hv
      obtain ⟨hvl, -⟩ := minOpt_some l v hv
      split_ifs at h with hd
      · have hlen : (l.filter (fun u => u != v)).length < l.length :=
          List.length_filter_lt_length_iff_exists.mpr ⟨v, hvl, by simp⟩
        have ih := firstLive_none X Y f _ (by omega) h
        intro w hw
        by_cases hwv : w = v
        · rw [hwv]
          exact hd
        · exact ih w (List.mem_filter.mpr ⟨hw, by rw [bne_iff_ne]; exact hwv⟩)

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [List.all_eq_true, bne_iff_ne, ne_eq]
  exact fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)

theorem opens_cons (y : ℕ) (X : List ℕ) : opens (y :: X) = opensCons y X (opens X) := by
  unfold opens opensCons
  rw [List.filter_cons, List.filter_filter]
  have hrest : List.filter (fun c => (y :: X).all (fun x => (x + 1) % c != 0)) X =
      List.filter (fun c => ((y + 1) % c != 0) && X.all (fun x => (x + 1) % c != 0)) X := by
    refine List.filter_congr fun c _ => ?_
    rw [List.all_cons]
  rw [hrest]
  split_ifs <;> rfl

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

theorem pow5_v5Cap_dvd (x : ℕ) : 5 ^ v5Cap x ∣ x + 1 := by
  unfold v5Cap
  split_ifs with h125 h25 h5
  · rw [beq_iff_eq] at h125
    simpa using Nat.dvd_of_mod_eq_zero h125
  · rw [beq_iff_eq] at h25
    simpa using Nat.dvd_of_mod_eq_zero h25
  · rw [beq_iff_eq] at h5
    simpa using Nat.dvd_of_mod_eq_zero h5
  · simp

theorem pow5_sumV5_dvd : ∀ X : List ℕ, 5 ^ sumV5 X ∣ succProd X
  | [] => by simp [sumV5, succProd]
  | x :: t => by
    unfold sumV5 succProd
    rw [List.map_cons, List.sum_cons, pow_add, List.map_cons, List.prod_cons]
    exact mul_dvd_mul (pow5_v5Cap_dvd x) (pow5_sumV5_dvd t)

theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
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

-- Section 4. Window completeness.

theorem cand_mem {m : ℕ} {Q : Finset ℕ} (C : Ctx Q m) {X Y : List ℕ} {N : ℕ} (h : St Q X Y N)
    {p : ℕ} (hp : p ∈ Q) (hpN : ¬ p < N) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X) :
    p ∈ cands X N ∧ dead X Y p = false := by
  obtain ⟨hXQ, hXn, hY, hcl⟩ := h
  obtain ⟨hpp, hp7, hp79, hp157, hp313⟩ := C.hQ p hp
  have hp2 : p ≠ 2 := by omega
  obtain ⟨i, u1, hu1, hiu1⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu10 : u1 ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu1
    omega
  obtain ⟨b, u2, hu2, hbu2⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u1) hu10 3 (by norm_num)
  have hu20 : u2 ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hbu2
    exact hu10 hbu2
  obtain ⟨c, d, hd, hcd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u2) hu20 5 (by norm_num)
  have hpw : p + 1 = 2 ^ i * (3 ^ b * 5 ^ c * d) := by
    rw [hiu1, hbu2, hcd]
    ring
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * (3 ^ b * 5 ^ c), by rw [hpw]; ring⟩
  have h3dvd : 3 ^ b ∣ p + 1 := ⟨2 ^ i * 5 ^ c * d, by rw [hpw]; ring⟩
  have h5dvd : 5 ^ c ∣ p + 1 := ⟨2 ^ i * 3 ^ b * d, by rw [hpw]; ring⟩
  have hb1 : b ≤ 1 := by
    by_contra hgt
    obtain ⟨t, rfl⟩ : ∃ t, b = t + 2 := ⟨b - 2, by omega⟩
    have h9 : 3 * 3 ∣ 3 ^ (t + 2) := ⟨3 ^ t, by ring⟩
    exact C.s6 3 Nat.prime_three (by decide) (by decide) p hp (h9.trans h3dvd)
  have hb_mem : b ∈ (if Nat.ble (2 * N) 10485761 || has3 X then [0] else [0, 1]) := by
    split_ifs with hcond
    · rw [Bool.or_eq_true, Nat.ble_eq] at hcond
      have hb0 : b = 0 := by
        by_contra hne
        have h3p : 3 ∣ p + 1 := (dvd_pow_self 3 hne).trans h3dvd
        rcases hcond with hsmall | hh3
        · exact C.h3lt p hp (by omega) h3p
        · unfold has3 at hh3
          rw [List.any_eq_true] at hh3
          obtain ⟨x, hxX, hx3⟩ := hh3
          rw [beq_iff_eq] at hx3
          have heq := C.s3 3 Nat.prime_three (by decide) (by decide) p hp x (hXQ x hxX)
            h3p (Nat.dvd_of_mod_eq_zero hx3)
          exact hpX (heq ▸ hxX)
      simp [hb0]
    · interval_cases b <;> simp
  have hc_le : c ≤ 3 - sumV5 X := by
    have hsub : insert p X.toFinset ⊆ Q := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · exact hXQ x (List.mem_toFinset.mp hx)
    have hp_not : p ∉ X.toFinset := fun hm => hpX (List.mem_toFinset.mp hm)
    have hprod5 : 5 ^ (c + sumV5 X) ∣ ∏ q ∈ insert p X.toFinset, (q + 1) := by
      rw [pow_add, Finset.prod_insert hp_not, succProd_eq hXn]
      exact mul_dvd_mul h5dvd (pow5_sumV5_dvd X)
    by_contra hgt
    have h4 : 4 ≤ c + sumV5 X := by omega
    have h625 : 625 ∣ 5 ^ (c + sumV5 X) := by
      simpa using Nat.pow_dvd_pow 5 h4
    exact C.hv5 _ hsub (h625.trans hprod5)
  have hu_mem : 3 ^ b * 5 ^ c ∈ uList X N := by
    unfold uList
    rw [List.mem_flatMap]
    exact ⟨b, hb_mem, List.mem_map.mpr ⟨c, List.mem_range.mpr (by omega), rfl⟩⟩
  have hprime : ∀ q : ℕ, q.Prime → q ∣ d → q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 := fun q _ hqd =>
    ⟨fun h2 => hu1 (by rw [hbu2, hcd]; exact ((h2 ▸ hqd).mul_left _).mul_left _),
      fun h3 => hu2 (by rw [hcd]; exact (h3 ▸ hqd).mul_left _),
      fun h5 => hd (h5 ▸ hqd)⟩
  have hopen : ∀ q : ℕ, q.Prime → q ∣ d → q ∈ opens X := fun q hq hqd => by
    obtain ⟨hq2, hq3, hq5⟩ := hprime q hq hqd
    have hqp : q ∣ p + 1 := hqd.trans hdvd
    have hqQ : q ∈ Q := C.s1 q hq hq2 hq3 hq5 p hp hqp
    have h2q := two_mul_le hq hq2 hpp hp2 hqp
    have hqX : q ∈ X := hcl q hqQ (by omega)
    refine mem_opens hqX fun x hx hqx => ?_
    exact hpX ((C.s3 q hq hq2 hq5 p hp x (hXQ x hx) hqp hqx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun q hq hqq => by
      obtain ⟨hq2, -, hq5⟩ := hprime q hq ((Dvd.intro q rfl : q ∣ q * q).trans hqq)
      exact C.s6 q hq hq2 hq5 p hp (hqq.trans hdvd))
    (fun q hq hqd => List.dvd_prod (hopen q hq hqd))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu1
    rcases hpp.eq_two_or_odd with rfl | hpodd
    · exact hp2 rfl
    · exact hu1 ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 3 ^ b * 5 ^ c * d := by
    have : 3 ^ b * (5 ^ c * d) ≠ 0 := by rw [← hcd, ← hbu2]; exact hu10
    have : 3 ^ b * 5 ^ c * d ≠ 0 := by simpa [mul_assoc] using this
    exact Nat.pos_of_ne_zero this
  have hwN : 3 ^ b * 5 ^ c * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ b * 5 ^ c * d) ≤ 2 ^ i * (3 ^ b * 5 ^ c * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hu0 : 0 < 3 ^ b * 5 ^ c := by positivity
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hw0)
  have huN : 3 ^ b * 5 ^ c ≤ N := (Nat.le_mul_of_pos_right _ hd0).trans hwN
  have hmem : d ∈ subProdsLe (N / (3 ^ b * 5 ^ c)) (opens X) := mem_subProdsLe _ _
    (fun q hq => (C.hQ q (hXQ q (List.mem_filter.mp hq).1)).1) d hdD
    ((Nat.le_div_iff_mul_le hu0).mpr (by rw [mul_comm]; exact hwN))
  have hv : 2 ^ (Nat.log2 (N / (3 ^ b * 5 ^ c * d)) + 1) * (3 ^ b * 5 ^ c * d) - 1 = p := by
    rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
  refine ⟨?_, ?_⟩
  · unfold cands candsA
    rw [List.mem_filter, List.mem_flatMap, Nat.blt_eq]
    refine ⟨⟨3 ^ b * 5 ^ c, List.mem_filter.mpr ⟨hu_mem, Nat.ble_eq.mpr huN⟩,
      List.mem_map.mpr ⟨d, hmem, hv⟩⟩, hpN'⟩
  · unfold dead
    rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff]
    refine ⟨⟨⟨not_bad hp7 hp79 hp157 hp313, not_comp hpp hp2⟩, ?_⟩, ?_⟩
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hpX hc
    · by_contra hc
      rw [Bool.not_eq_false, memB_iff] at hc
      exact hY p hc hp

theorem extend {m : ℕ} {Q : Finset ℕ} (C : Ctx Q m) {X Y : List ℕ} {N N' : ℕ}
    (h : St Q X Y N) (hN' : N' < 2 * N) (hchk : ∀ v ∈ cands X N, dead X Y v = false → N' ≤ v) :
    St Q X Y N' := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact h.2.2.2 p hp hpN
  by_contra hpX
  obtain ⟨hc, hd⟩ := cand_mem C h hp hpN (by omega) hpX
  have := hchk p hc hd
  omega

-- Section 5. Upper and lower contradictions.

theorem up_kill {m : ℕ} {Q : Finset ℕ} (C : Ctx Q m) {X Y : List ℕ} {N : ℕ}
    (h : St Q X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXQ, hXn, -, -⟩ := h
  simp only [upOk, upOkA, Nat.ble_eq] at hchk
  have hF : X.toFinset ⊆ Q := fun x hx => hXQ x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hR : ∏ p ∈ Q \ X.toFinset, p ≤ ∏ p ∈ Q \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ Q \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have EQ := C.EQ
  rw [← h1, ← h2] at EQ
  have key : 2 ^ m * 375 * ((∏ p ∈ Q \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 256 * ((∏ p ∈ Q \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ m * 375 * ((∏ p ∈ Q \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ Q \ X.toFinset, p) * (375 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ Q \ X.toFinset, (p + 1)) * (256 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hR hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ Q \ X.toFinset, (p + 1)) * (256 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (by positivity))
      _ = (2 ^ m + 1) * 256 * ((∏ p ∈ Q \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd EQ.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {Q : Finset ℕ} (C : Ctx Q m) :
    (1 + 1 / (2 : ℚ) ^ m) * 256 * ∏ q ∈ Q, (1 + 1 / (q : ℚ)) = 375 := by
  have hpos : ∀ q ∈ Q, 0 < q := fun q hq => (C.hQ q hq).1.pos
  have hY : (0 : ℚ) < ∏ q ∈ Q, (q : ℚ) := Finset.prod_pos fun q hq => by exact_mod_cast hpos q hq
  have hcast : ((2 : ℚ) ^ m + 1) * 256 * ∏ q ∈ Q, ((q : ℚ) + 1) = 2 ^ m * 375 * ∏ q ∈ Q, (q : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.EQ
    push_cast at h
    exact h
  have e : ∏ q ∈ Q, (1 + 1 / (q : ℚ)) = (∏ q ∈ Q, ((q : ℚ) + 1)) / ∏ q ∈ Q, (q : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun q hq => ?_
    have : (0 : ℚ) < q := by exact_mod_cast hpos q hq
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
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

theorem ufib {N : ℕ} (hN : 5 ≤ N) : ∀ (us : List ℕ) (L : Finset ℕ),
    (∀ u ∈ us, 0 < u) →
    (∀ q ∈ L, ∃ u ∈ us, ∃ k, q + 1 = 2 ^ k * u) →
    (∀ q ∈ L, N ≤ q) →
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ (((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ us.length
  | [], L, _, hL, _ => by
    have hemp : L = ∅ := by
      ext q
      constructor
      · intro hq
        obtain ⟨u, hu, -⟩ := hL q hq
        exact absurd hu List.not_mem_nil
      · intro hq
        cases hq
    rw [hemp, List.length_nil, pow_zero, Finset.prod_empty]
  | u :: t, L, hus, hL, hLN => by
    classical
    have hu0 : 0 < u := hus u List.mem_cons_self
    have hN5 : (5 : ℚ) ≤ N := by exact_mod_cast hN
    have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := div_nonneg (by linarith) (by linarith)
    have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => ∃ k, q + 1 = 2 ^ k * u)
      (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
    have h1 : ∏ q ∈ L.filter (fun q => ∃ k, q + 1 = 2 ^ k * u), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
        ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
      refine tail_bound _ _ N rfl (by omega) (fun q hq => hLN q (Finset.mem_filter.mp hq).1)
        (fun q hq q' hq' hlt => ?_)
      obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hq).2
      obtain ⟨k', hk'⟩ := (Finset.mem_filter.mp hq').2
      have hkk : k < k' := by
        by_contra hge
        have := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
        omega
      have h3 : 2 ^ (k + 1) * u ≤ 2 ^ k' * u :=
        Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by norm_num : 0 < 2) hkk)
      have e : 2 ^ (k + 1) * u = 2 * (2 ^ k * u) := by ring
      omega
    have h2 := ufib hN t (L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k * u))
      (fun w hw => hus w (List.mem_cons_of_mem _ hw))
      (fun q hq => by
        obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
        obtain ⟨w, hw, k, hwk⟩ := hL q hqL
        rcases List.mem_cons.mp hw with rfl | hwt
        · exact absurd ⟨k, hwk⟩ hne
        · exact ⟨w, hwt, k, hwk⟩)
      (fun q hq => hLN q (Finset.mem_filter.mp hq).1)
    have h0 : (0 : ℚ) ≤ ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k * u),
        (((q : ℚ) + 1) / ((q : ℚ) - 1)) := Finset.prod_nonneg fun q hq => by
      have : (5 : ℚ) ≤ q := by exact_mod_cast hN.trans (hLN q (Finset.mem_filter.mp hq).1)
      exact div_nonneg (by linarith) (by linarith)
    rw [← hsplit, List.length_cons, pow_succ']
    exact mul_le_mul h1 h2 h0 hT0

theorem leaf_form_35 {m : ℕ} {Q : Finset ℕ} (C : Ctx Q m) {q : ℕ} (hq : q ∈ Q)
    (hodd : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({3, 5} : Finset ℕ)) :
    ∃ u ∈ ([1, 5, 25, 125, 3, 15, 75, 375] : List ℕ), ∃ k, q + 1 = 2 ^ k * u := by
  obtain ⟨k, m1, hm1, hkm1⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := q + 1) (by omega) 2 (by norm_num)
  have hm10 : m1 ≠ 0 := by rintro rfl; rw [mul_zero] at hkm1; omega
  obtain ⟨b, m2, hm2, hbm2⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := m1) hm10 3 (by norm_num)
  have hm20 : m2 ≠ 0 := by rintro rfl; rw [mul_zero] at hbm2; exact hm10 hbm2
  obtain ⟨c, m3, hm3, hcm3⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := m2) hm20 5 (by norm_num)
  have hqw : q + 1 = 2 ^ k * (3 ^ b * 5 ^ c * m3) := by rw [hkm1, hbm2, hcm3]; ring
  have hm3_eq : m3 = 1 := by
    refine Nat.eq_one_iff_not_exists_prime_dvd.mpr ?_
    intro p hp hpm3
    have hp2 : p ≠ 2 := fun h2 => hm1 (by rw [hbm2, hcm3]; exact ((h2 ▸ hpm3).mul_left _).mul_left _)
    have hp3 : p ≠ 3 := fun h3 => hm2 (by rw [hcm3]; exact (h3 ▸ hpm3).mul_left _)
    have hp5 : p ≠ 5 := fun h5 => hm3 (h5 ▸ hpm3)
    have hpq : p ∣ q + 1 := hpm3.trans ⟨2 ^ k * (3 ^ b * 5 ^ c), by rw [hqw]; ring⟩
    have hmem := hodd p hp hp2 hpq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact hp3 rfl
    · exact hp5 rfl
  subst hm3_eq
  rw [mul_one] at hqw
  have hb1 : b < 2 := by
    by_contra hge
    obtain ⟨t, rfl⟩ : ∃ t, b = t + 2 := ⟨b - 2, by omega⟩
    have h9 : 3 * 3 ∣ q + 1 := ⟨2 ^ k * 3 ^ t * 5 ^ c, by rw [hqw]; ring⟩
    exact C.s6 3 Nat.prime_three (by decide) (by decide) q hq h9
  have hc3 : c < 4 := by
    by_contra hge
    obtain ⟨t, rfl⟩ : ∃ t, c = t + 4 := ⟨c - 4, by omega⟩
    have h625 : 625 ∣ ∏ x ∈ ({q} : Finset ℕ), (x + 1) := by
      rw [Finset.prod_singleton]
      exact ⟨2 ^ k * 3 ^ b * 5 ^ t, by rw [hqw]; ring⟩
    exact C.hv5 {q} (Finset.singleton_subset_iff.mpr hq) h625
  refine ⟨3 ^ b * 5 ^ c, ?_, k, hqw⟩
  interval_cases b <;> interval_cases c <;> decide

theorem final_ineq {S Pi N E : ℕ} (hN : 7 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 64 + 1) * 256 * S * (N + 1) ^ (E + 8) <
      2 ^ 64 * 375 * Pi * (N - 1) ^ E * (N - 3) ^ 8) :
    (1 + 1 / (2 : ℚ) ^ 64) * 256 * ((S : ℚ) / Pi) *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E * (((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ 8 < 375 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : (1 + 1 / (2 : ℚ) ^ 64) * 256 * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) ^ 8 =
      (((2 : ℚ) ^ 64 + 1) * 256 * S * ((k : ℚ) + 3 + 1) ^ (E + 8)) /
        (2 ^ 64 * Pi * ((k : ℚ) + 2) ^ E * (k : ℚ) ^ 8) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow, div_pow, pow_add]
    field_simp
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {m : ℕ} {Q : Finset ℕ} (C : Ctx Q m) {X Y : List ℕ} {N : ℕ}
    (h : St Q X Y N) (hchk : lowOk X N = true) : False := by
  obtain ⟨hXQ, hXn, -, hcl⟩ := h
  simp only [lowOk, lowOkA, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨hN7, hnum⟩ := hchk
  have hN5 : 5 ≤ N := by omega
  classical
  obtain ⟨g, hg⟩ := exists_child ({3, 5} : Finset ℕ)
  have hn35 : ∀ {c : ℕ}, c ∉ ({3, 5} : Finset ℕ) → c ≠ 3 ∧ c ≠ 5 := fun h => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    exact h
  have hQQ : ∀ q ∈ Q.filter (fun p => p ∉ X), q ∈ Q := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ Q.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ Q.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQQ q hq) (by omega))
  have hgp : ∀ p ∈ Q, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ≠ 5 ∧ g p ∈ Q ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      obtain ⟨hc3, hc5⟩ := hn35 hcN
      have hpp := (C.hQ p hp).1
      have hp2 : p ≠ 2 := by have := (C.hQ p hp).2.1; omega
      exact ⟨hc, hc2, hc3, hc5, C.s1 _ hc hc2 hc3 hc5 p hp (hg p).1,
        two_mul_le hc hc2 hpp hp2 (hg p).1⟩
  have hg1 : ∀ q ∈ Q.filter (fun p => p ∉ X), g q ∈ Q.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hQ _ (hQQ _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (Q.filter (fun p => p ∉ X)).card
    (Q.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hQ q (hQQ q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, -, h2⟩ := hgp q (hQQ q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, -, hc5, -, -⟩ := hgp q (hQQ q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hc5 q (hQQ q hq) q' (hQQ q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hQ q (hQQ q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, -, h2⟩ := hgp q (hQQ q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (Q.filter (fun p => p ∉ X)).filter (fun q => g q ∉ Q.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ Q.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ Q.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ Q := fun q hq => hQQ q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqQ := hRP q hq
    obtain ⟨hc, hc2, -, hc5, hcQ, -⟩ := hgp q hqQ h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcQ, hcX⟩)
    refine mem_opens hcX fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hc5 q hqQ x (hXQ x hx) (hg q).1 hcx) ▸ hx)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hQ q (hRP q hq)).1.pos
  have hN5q : (5 : ℚ) ≤ N := by exact_mod_cast hN5
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, -, hc5, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hc5 q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (opens X).length := by
    refine le_trans ?_ (pow_le_pow_right₀ hBN1 hcardA)
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ R.filter (fun q => ¬ g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ 8 := by
    simpa using ufib hN5 [1, 5, 25, 125, 3, 15, 75, 375] (R.filter (fun q => ¬ g q ≠ 1))
      (by decide)
      (fun q hq => by
        obtain ⟨hqR, hg1'⟩ := Finset.mem_filter.mp hq
        exact leaf_form_35 C (hRP q hqR) ((hg q).2.1 (not_not.mp hg1')))
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp hq).1))
  have hsplit := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (opens X).length * (((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ 8 := by
    rw [← hsplit]
    exact mul_le_mul hprodA hprodB
      (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (pow_nonneg hB0 _)
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hQ x (hXQ x hx)).1.pos
  have hfil : Q.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXQ x h, h⟩⟩
  have hsplitQ := Finset.prod_filter_mul_prod_filter_not Q (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitQ
  have hbal := balance_q C
  rw [← hsplitQ] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hN7 hPipos hnum
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 64 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ Q.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * 256 *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ Q.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 64) * 256 * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (opens X).length *
        (((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ 8 := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * 256 ≤ (1 + 1 / (2 : ℚ) ^ 64) * 256 := by linarith
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ Q.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (opens X).length * (((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ 8) :=
      mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * 256 *
          ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ Q.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 64) * 256 * ((succProd X : ℚ) / (X.prod : ℚ) *
            ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (opens X).length * (((N : ℚ) + 1) / ((N : ℚ) - 3)) ^ 8)) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith

-- Section 6. Kernel search and soundness.

def search : ℕ → List ℕ → List ℕ → ℕ → List ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _, _ => false
  | f + 1, X, Y, N, O, S, Pi, l =>
    upOkA Pi S || lowOkA O S Pi N ||
      match firstLive X Y (l.length + 1) l with
      | none => search f X Y (2 * N - 1) O S Pi (candsA X O (2 * N - 1))
      | some (y, r) =>
        search f (y :: X) Y y (opensCons y X O) ((y + 1) * S) (y * Pi)
            (candsA (y :: X) (opensCons y X O) y) &&
          search f X (y :: Y) N O S Pi r

theorem sound {m : ℕ} {Q : Finset ℕ} (C : Ctx Q m) :
    ∀ (f : ℕ) (X Y : List ℕ) (N : ℕ) (O : List ℕ) (S Pi : ℕ) (l : List ℕ),
      O = opens X → S = succProd X → Pi = X.prod → 1 ≤ N →
      (∀ v ∈ cands X N, dead X Y v = false → v ∈ l) → (∀ v ∈ l, v ∈ cands X N) →
      search f X Y N O S Pi l = true → St Q X Y N → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => by simp [search] at h
  | f + 1, X, Y, N, O, S, Pi, l, hO, hS, hPi, hN1, hI, hII, h, hs => by
    subst hO hS hPi
    unfold search at h
    rw [Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · exact up_kill C hs h
    · exact low_kill C hs h
    · split at h
      · rename_i hnone
        have hall := firstLive_none X Y _ _ (Nat.lt_succ_self _) hnone
        refine sound C f X Y (2 * N - 1) _ _ _ _ rfl rfl rfl (by omega) (fun _ hv _ => hv)
          (fun _ hv => hv) h (extend C hs (by omega) fun v hv hd => ?_)
        rw [hall v (hI v hv hd)] at hd
        exact absurd hd (by simp)
      · rename_i y r hsome
        obtain ⟨hymem, hyd, hymin, hrest, hsub⟩ := firstLive_some X Y _ _ y r hsome
        have hylt : y + 1 < 2 * N := by
          have hyc := hII y hymem
          unfold cands candsA at hyc
          have := (List.mem_filter.mp hyc).2
          rwa [Nat.blt_eq] at this
        have hyd' := hyd
        unfold dead at hyd'
        rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at hyd'
        have hyX : y ∉ X := fun hm => by
          rw [(memB_iff y X).mpr hm] at hyd'
          exact absurd hyd'.1.2 (by simp)
        rw [Bool.and_eq_true] at h
        have hs' : St Q X Y y := extend C hs (by omega) fun v hv hd => hymin v (hI v hv hd) hd
        have hy1 : 1 ≤ y := one_le_of_not_bad hyd'.1.1.1
        by_cases hy : y ∈ Q
        · have hl : candsA (y :: X) (opensCons y X (opens X)) y = cands (y :: X) y := by
            unfold cands
            rw [opens_cons]
          exact sound C f (y :: X) Y y _ _ _ _ (opens_cons y X).symm rfl rfl hy1
            (fun v hv _ => hl ▸ hv) (fun v hv => hl ▸ hv) h.1 (incl hs' hy hyX)
        · exact sound C f X (y :: Y) N _ _ _ _ rfl rfl rfl hN1
            (fun v hv hd => hrest v (hI v hv (dead_cons hd).1) (dead_cons hd).1 (dead_cons hd).2)
            (fun v hv => hII v (hsub v hv)) h.2 (excl hs hy)

set_option maxHeartbeats 0 in
theorem cert : search 5000 [] [] 7 (opens []) (succProd []) ([] : List ℕ).prod (cands [] 7) = true := by
  decide +kernel

theorem result {m : ℕ} {Q : Finset ℕ} (C : Ctx Q m) : St Q [] [] 7 → False :=
  sound C 5000 [] [] 7 _ _ _ _ rfl rfl rfl (by norm_num) (fun _ hv _ => hv) (fun _ hv => hv) cert

-- Section 7. Main theorem: K = 0 closes H1.

theorem five_cases (t : ℕ) : 5 ≤ t ∨ t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega

theorem r0_big {r0 : ℕ} (hr0 : r0.Prime) (hr03 : r0 % 3 = 2) (hmod : r0 % 2097152 = 1) :
    10485761 ≤ r0 := by
  let t := r0 / 2097152
  have heq : r0 = 2097152 * t + 1 :=
    (Nat.div_add_mod r0 2097152).symm.trans (congrArg (fun x => 2097152 * t + x) hmod)
  rcases five_cases t with hge | ht | ht | ht | ht | ht
  · have h1 : 10485761 ≤ 2097152 * t + 1 :=
      le_trans (by norm_num : 10485761 ≤ 2097152 * 5 + 1)
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2097152 hge) 1)
    exact Eq.mp (congrArg (fun x => 10485761 ≤ x) heq.symm) h1
  · have hr : r0 = 1 := heq.trans ((congrArg (fun x => 2097152 * x + 1) ht).trans (by norm_num))
    exact absurd (Eq.mp (congrArg Nat.Prime hr) hr0) Nat.not_prime_one
  · have hr : r0 = 2097153 := heq.trans ((congrArg (fun x => 2097152 * x + 1) ht).trans (by norm_num))
    have h3 : 2 = 2097153 % 3 := hr03.symm.trans (congrArg (fun x => x % 3) hr)
    exact absurd h3 (by decide)
  · have hr : r0 = 5 * 838861 := heq.trans ((congrArg (fun x => 2097152 * x + 1) ht).trans (by norm_num))
    rcases (Nat.dvd_prime hr0).mp ⟨838861, hr⟩ with h1 | h5
    · exact absurd h1 (by decide)
    · exact absurd (h5.trans hr) (by norm_num)
  · have hr : r0 = 6291457 := heq.trans ((congrArg (fun x => 2097152 * x + 1) ht).trans (by norm_num))
    have h3 : 2 = 6291457 % 3 := hr03.symm.trans (congrArg (fun x => x % 3) hr)
    exact absurd h3 (by decide)
  · have hr : r0 = 8388609 := heq.trans ((congrArg (fun x => 2097152 * x + 1) ht).trans (by norm_num))
    have h3 : 2 = 8388609 % 3 := hr03.symm.trans (congrArg (fun x => x % 3) hr)
    exact absurd h3 (by decide)

theorem step_proof : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R3_H3_R2.H1 := by
  intro q _
  refine ⟨0, fun n hn hs he hm20 hr_unused hroots hquot_unused => ?_⟩
  clear hr_unused hquot_unused
  by_cases hm0 : padicValNat 2 n = 0
  · simp [hm0]
  · exfalso
    have hm_pos : 0 < padicValNat 2 n := Nat.pos_of_ne_zero hm0
    have hm_ge : 1048576 ≤ padicValNat 2 n := by
      simpa using Nat.le_of_dvd hm_pos hm20
    obtain ⟨hP, h5P, E⟩ := setup hn hs
    rw [he] at E
    generalize padicValNat 2 n = m at hm0 hm_pos hm_ge hm20 hroots E
    generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) = P at hP h5P E
    have hn5 : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
    obtain ⟨S1, S2, S3, -, -, S6, S7, -⟩ := facts hP (hK5 4) E
    have h313 : 313 ∈ P := S7 313 (by norm_num) (by decide) (by decide) (by norm_num)
    have h157 : 157 ∈ P := S1 157 (by norm_num) (by decide) (by decide) 313 h313 (by norm_num)
    have h79 : 79 ∈ P := S1 79 (by norm_num) (by decide) (by decide) 157 h157 (by norm_num)
    have hm4 : 4 ∣ m := dvd_trans (by norm_num : 4 ∣ 2 ^ 20) hm20
    clear hm20
    have hm3 : (2 ^ m + 1) % 3 = 2 := by
      obtain ⟨k, rfl⟩ := hm4
      rw [pow_mul, Nat.add_mod, Nat.pow_mod]
      norm_num
    obtain ⟨r0, hr0, hr0d, hr03⟩ := exists_prime_mod3 (2 ^ m + 1) hm3
    have hr0_mod : r0 % 2097152 = 1 := hroots r0 hr0 hr0d
    clear hroots hm4 hm3
    have hr0_big : 10485761 ≤ r0 := r0_big hr0 hr03 hr0_mod
    have hr02 : r0 ≠ 2 := fun e =>
      absurd ((congrArg (fun x => x % 2097152) e).symm.trans hr0_mod) (by norm_num)
    have hr05 : r0 ≠ 5 := fun e =>
      absurd ((congrArg (fun x => x % 2097152) e).symm.trans hr0_mod) (by norm_num)
    have hr0P : r0 ∈ P := S2 r0 hr0 hr02 (hn5 hr05) hr0d
    have h3r0 : 3 ∣ r0 + 1 := ⟨r0 / 3 + 1, by
      have := Nat.div_add_mod r0 3
      rw [hr03] at this
      linarith⟩
    have h3P : 3 ∈ P := S1 3 Nat.prime_three (by decide) (by decide) r0 hr0P h3r0
    have hDP : ({3, 79, 157, 313} : Finset ℕ) ⊆ P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hD1 : ∏ d ∈ ({3, 79, 157, 313} : Finset ℕ), (d + 1) = 4 * 80 * 158 * 314 := by decide
    have hD0 : ∏ d ∈ ({3, 79, 157, 313} : Finset ℕ), d = 3 * 79 * 157 * 313 := by decide
    have hs1 := Finset.prod_sdiff hDP (f := fun p => p + 1)
    have hs0 := Finset.prod_sdiff hDP (f := fun p => p)
    rw [hD1] at hs1
    rw [hD0] at hs0
    let Q : Finset ℕ := P \ {3, 79, 157, 313}
    have hQP : ∀ x ∈ Q, x ∈ P := fun x hx => (Finset.mem_sdiff.mp hx).1
    have hQD : ∀ x ∈ Q, x ∉ ({3, 79, 157, 313} : Finset ℕ) := fun x hx => (Finset.mem_sdiff.mp hx).2
    have EQ : (2 ^ m + 1) * 256 * ∏ x ∈ Q, (x + 1) = 2 ^ m * 375 * ∏ x ∈ Q, x := by
      have hmul : ((2 ^ m + 1) * 256 * ∏ x ∈ Q, (x + 1)) * 38821390 =
          (2 ^ m * 375 * ∏ x ∈ Q, x) * 38821390 :=
        calc ((2 ^ m + 1) * 256 * ∏ x ∈ Q, (x + 1)) * 38821390
            = (2 ^ m + 1) * (1 + 5 ^ 4) * ((∏ x ∈ Q, (x + 1)) * (4 * 80 * 158 * 314)) := by ring
          _ = (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) := by rw [hs1]
          _ = 2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p := E
          _ = 2 ^ m * 2 * 5 ^ 4 * ((∏ x ∈ Q, x) * (3 * 79 * 157 * 313)) := by rw [← hs0, pow_succ]
          _ = (2 ^ m * 375 * ∏ x ∈ Q, x) * 38821390 := by ring
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) hmul
    have hQinfo : ∀ x ∈ Q, x.Prime ∧ 7 ≤ x ∧ x ≠ 79 ∧ x ≠ 157 ∧ x ≠ 313 := fun x hx => by
      have hxP := hQP x hx
      have hxp := (hP x hxP).1
      have hx2 := (hP x hxP).2
      have hx5 : x ≠ 5 := fun e => h5P (e ▸ hxP)
      have hnot := hQD x hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      obtain ⟨hx3, hx79, hx157, hx313⟩ := hnot
      refine ⟨hxp, ?_, hx79, hx157, hx313⟩
      by_contra hlt
      interval_cases x <;> first | exact absurd rfl hx2 | exact absurd rfl hx3 | exact absurd rfl hx5 |
        exact absurd hxp (by norm_num)
    have C : Ctx Q m :=
      { hQ := hQinfo
        EQ := EQ
        s1 := fun c hc hc2 hc3 hc5 x hx hcx => by
          have hd1 : c ∣ (2 ^ m + 1) * 256 * ∏ y ∈ Q, (y + 1) :=
            (hcx.trans (Finset.dvd_prod_of_mem (fun y => y + 1) hx)).mul_left _
          rw [EQ] at hd1
          rcases hc.dvd_mul.mp hd1 with hd2 | hdQ
          · rcases hc.dvd_mul.mp hd2 with hd2m | hd375
            · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow hd2m)) hc2
            · have h375 : (375 : ℕ) = 3 * 5 ^ 3 := by norm_num
              rw [h375] at hd375
              rcases hc.dvd_mul.mp hd375 with hd3 | hd5
              · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp hd3) hc3
              · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_five).mp (hc.dvd_of_dvd_pow hd5)) hc5
          · obtain ⟨y, hyQ, hcy⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hdQ
            have hyeq := (Nat.prime_dvd_prime_iff_eq hc (hQinfo y hyQ).1).mp hcy
            exact hyeq ▸ hyQ
        s3 := fun c hc hc2 hc5 x hx y hy hcx hcy =>
          S3 c hc hc2 (hn5 hc5) x (hQP x hx) y (hQP y hy) hcx hcy
        s6 := fun c hc hc2 hc5 x hx =>
          S6 c hc hc2 (hn5 hc5) x (hQP x hx)
        h3lt := fun x hx hlt h3x => by
          have heq := S3 3 Nat.prime_three (by decide) (by decide) x (hQP x hx) r0 hr0P h3x h3r0
          exact absurd (Eq.mp (congrArg (fun y => y < 10485761) heq) hlt) (not_lt.mpr hr0_big)
        hv5 := fun F hF h625 => by
          have hd1 : 625 ∣ (2 ^ m + 1) * 256 * ∏ y ∈ Q, (y + 1) :=
            (h625.trans (Finset.prod_dvd_prod_of_subset _ _ _ hF)).mul_left _
          rw [EQ] at hd1
          have e1 : 2 ^ m * 375 * ∏ y ∈ Q, y = 125 * (2 ^ m * 3 * ∏ y ∈ Q, y) := by ring
          have e2 : (625 : ℕ) = 125 * 5 := by norm_num
          rw [e1, e2] at hd1
          have hd5 : 5 ∣ 2 ^ m * 3 * ∏ y ∈ Q, y := Nat.dvd_of_mul_dvd_mul_left (by norm_num) hd1
          rcases Nat.prime_five.dvd_mul.mp hd5 with hd23 | hdQ
          · rcases Nat.prime_five.dvd_mul.mp hd23 with hd2m | hd3
            · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five Nat.prime_two).mp
                (Nat.prime_five.dvd_of_dvd_pow hd2m)
              norm_num at this
            · norm_num at hd3
          · obtain ⟨y, hyQ, h5y⟩ := (Prime.dvd_finsetProd_iff Nat.prime_five.prime _).mp hdQ
            have hyeq := (Nat.prime_dvd_prime_iff_eq Nat.prime_five (hQinfo y hyQ).1).mp h5y
            have hy7 := (hQinfo y hyQ).2.1
            rw [← hyeq] at hy7
            norm_num at hy7
        hm := le_trans (by norm_num) hm_ge }
    apply result C
    refine ⟨by simp, by decide, by simp, fun p hp hp7 => ?_⟩
    exact absurd hp7 (not_lt.mpr (hQinfo p hp).2.1)

end OMA.Z5E4HighDyadicClosed

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R3_H3_R2.H1 :=
  OMA.Z5E4HighDyadicClosed.step_proof
