import OMAStatements.S_oeis_a324275

/-!
Complete proof of OEIS A324275.
Credit: 7fff-zip with Codex (gpt-6-astra).

Ignoring previously visited squares defines a deterministic first-choice map.
Every orbit reaches the four-cycle of squares 1,4,7,2. Its first entry
classifies the actual greedy walk: entry at 2 gives precisely the conjectured
reverse chain and an infinite top-row escape; the other entries stop.
The entry-at-4 case uses a least obstruction in a row sweep, followed by
either a short top-row trap or a second sweep and a fixed finite tail.
All visited-set conditions and all boundary cases are proved below.

This classification identifies the increasing enumeration of infinite starts.
The reverse-prefix property, closed formula, generating function, and order-7
recurrence are then proved for the sequence defined by the original walk.
No experimental computation or bound on the starting square is assumed.
-/


/- Basic. -/

namespace OMA.P_oeis_a324275
open OMA.S_oeis_a324275

lemma label_mod_two (p : Square) :
    label p % 2 = (if (p.1 + p.2) % 4 = 1 ∨ (p.1 + p.2) % 4 = 2
      then (p.2 + 2) % 2 else (p.2 + 1) % 2) := by
  rcases p with ⟨x,y⟩
  have hq : ((x+y)*(x+y+1)/2) % 2 =
      ((x+y) % 4 * (((x+y) % 4 + 1) % 4) % 4) / 2 := by
    rw [← Nat.mod_mul_right_div_self, show 2*2=4 from rfl,
      Nat.mul_mod]
    have ha : (x+y+1) % 4 = ((x+y) % 4 + 1) % 4 := by omega
    rw [ha]
  have hs : (x + y) % 4 < 4 := Nat.mod_lt _ (by decide)
  change ((x+y)*(x+y+1)/2+y+1) % 2 = _
  interval_cases h : (x + y) % 4 <;>
    norm_num [h] at hq ⊢ <;> omega

def up (d : ℕ) (p : Square) : List Square :=
  if d ≤ p.2 then [(p.1,p.2-d)] else []

def left (d : ℕ) (p : Square) : List Square :=
  if d ≤ p.1 then [(p.1-d,p.2)] else []

def priority (p : Square) : List Square :=
  if label p % 2 = 0 then
    if (p.1+p.2) % 2 = 0 then up 1 p ++ [(p.1+1,p.2)]
    else left 1 p ++ [(p.1,p.2+1)]
  else up 2 p ++ left 2 p ++ [(p.1+2,p.2),(p.1,p.2+2)]

def next (p : Square) (visited : Finset Square) : Option Square :=
  (priority p).find? fun q => decide (q ∉ visited)

lemma up_two_parity (x y : ℕ) (hy : 2 ≤ y) :
    label (x,y-2) % 2 ≠ label (x,y) % 2 := by
  rw [label_mod_two, label_mod_two]
  split_ifs <;> omega

lemma left_two_parity (x y : ℕ) (hx : 2 ≤ x) :
    label (x-2,y) % 2 ≠ label (x,y) % 2 := by
  rw [label_mod_two, label_mod_two]
  split_ifs <;> omega

lemma right_two_parity (x y : ℕ) :
    label (x+2,y) % 2 ≠ label (x,y) % 2 := by
  rw [label_mod_two, label_mod_two]
  split_ifs <;> omega

lemma down_two_parity (x y : ℕ) :
    label (x,y+2) % 2 ≠ label (x,y) % 2 := by
  rw [label_mod_two, label_mod_two]
  split_ifs <;> omega

lemma up_one_parity (x y : ℕ) (hy : 1 ≤ y) :
    (label (x,y-1) % 2 ≠ label (x,y) % 2) ↔ (x+y) % 2 = 0 := by
  rw [label_mod_two, label_mod_two]
  split_ifs <;> omega

lemma left_one_parity (x y : ℕ) (hx : 1 ≤ x) :
    (label (x-1,y) % 2 ≠ label (x,y) % 2) ↔ (x+y) % 2 ≠ 0 := by
  rw [label_mod_two, label_mod_two]
  split_ifs <;> omega

lemma right_one_parity (x y : ℕ) :
    (label (x+1,y) % 2 ≠ label (x,y) % 2) ↔ (x+y) % 2 = 0 := by
  rw [label_mod_two, label_mod_two]
  split_ifs <;> omega

lemma down_one_parity (x y : ℕ) :
    (label (x,y+1) % 2 ≠ label (x,y) % 2) ↔ (x+y) % 2 ≠ 0 := by
  rw [label_mod_two, label_mod_two]
  split_ifs <;> omega

lemma filter_moves (p : Square) :
    (moves p).filter (fun q => decide (label q % 2 ≠ label p % 2)) = priority p := by
  rcases p with ⟨x,y⟩
  by_cases hp : label (x,y) % 2 = 0
  · have hu : 1 ≤ y → (label (x,y-1) % 2 = 1 ↔ (x+y) % 2 = 0) := by
      intro hy; have := up_one_parity x y hy; omega
    have hl : 1 ≤ x → (label (x-1,y) % 2 = 1 ↔ (x+y) % 2 ≠ 0) := by
      intro hx; have := left_one_parity x y hx; omega
    have hr : (label (x+1,y) % 2 = 1 ↔ (x+y) % 2 = 0) := by
      have := right_one_parity x y; omega
    have hd : (label (x,y+1) % 2 = 1 ↔ (x+y) % 2 ≠ 0) := by
      have := down_one_parity x y; omega
    by_cases hs : (x+y) % 2 = 0 <;>
      by_cases hy : 1 ≤ y <;> by_cases hx : 1 ≤ x <;>
      simp [moves, priority, up, left, hp, hs, hy, hx,
        hu, hl, hr, hd]
  · by_cases hy : 2 ≤ y <;> by_cases hx : 2 ≤ x <;>
      simp [moves, priority, up, left, hp, hy, hx, up_two_parity, left_two_parity,
        right_two_parity, down_two_parity]

lemma nextSquare_eq (p : Square) (s : Finset Square) : nextSquare p s = next p s := by
  unfold next nextSquare
  rw [← filter_moves, List.find?_filter]
  simp

lemma trace_zero (p : Square) : trace p 0 = some (p, {p}) := rfl

lemma trace_succ (p : Square) (n : ℕ) : trace p (n+1) = advance (trace p n) :=
  Function.iterate_succ_apply' _ _ _

lemma stopped_stays (p : Square) {n : ℕ} (h : trace p n = none) (k : ℕ) :
    trace p (n+k) = none := by
  induction k with
  | zero => simpa using h
  | succ k ih => rw [Nat.add_succ, trace_succ, ih]; rfl

lemma not_infinite_of_stopped (p : Square) {n : ℕ} (h : trace p n = none) :
    ¬ InfinitePath p := by
  intro hi
  exact hi n (by simp [position, h])

end OMA.P_oeis_a324275


/- Fresh. -/

namespace OMA.P_oeis_a324275
open OMA.S_oeis_a324275

def fresh (p : Square) : Square := (priority p).head!

def core : Finset Square := {(0,0),(2,0),(3,0),(1,0)}

def ReachesCore (p : Square) : Prop := ∃ n, fresh^[n] p ∈ core

lemma reaches_of_fresh (p : Square) (h : ReachesCore (fresh p)) : ReachesCore p := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n+1, by simpa only [Function.iterate_succ_apply] using hn⟩

lemma reaches_of_core (p : Square) (h : p ∈ core) : ReachesCore p := ⟨0,h⟩

lemma fresh_odd_up (x y : ℕ) (hp : label (x,y) % 2 ≠ 0) (hy : 2 ≤ y) :
    fresh (x,y) = (x,y-2) := by
  simp [fresh, priority, up, hp, hy]

lemma fresh_odd_left (x y : ℕ) (hp : label (x,y) % 2 ≠ 0)
    (hy : y < 2) (hx : 2 ≤ x) : fresh (x,y) = (x-2,y) := by
  simp [fresh, priority, up, left, hp, hx, show ¬2 ≤ y by omega]

lemma fresh_even_up (x y : ℕ) (hp : label (x,y) % 2 = 0)
    (hs : (x+y) % 2 = 0) (hy : 1 ≤ y) : fresh (x,y) = (x,y-1) := by
  simp [fresh, priority, up, hp, hs, hy]

lemma fresh_even_left (x y : ℕ) (hp : label (x,y) % 2 = 0)
    (hs : (x+y) % 2 ≠ 0) (hx : 1 ≤ x) : fresh (x,y) = (x-1,y) := by
  simp [fresh, priority, left, hp, hs, hx]

lemma fresh_top_even (x : ℕ) (hp : label (x,0) % 2 = 0)
    (hs : x % 2 = 0) : fresh (x,0) = (x+1,0) := by
  simp [fresh, priority, up, hp, hs]

lemma fresh_left_even (y : ℕ) (hp : label (0,y) % 2 = 0)
    (hs : y % 2 ≠ 0) : fresh (0,y) = (0,y+1) := by
  simp [fresh, priority, left, hp, hs]

lemma every_fresh_orbit_reaches_core (p : Square) : ReachesCore p := by
  suffices ∀ n, ∀ p : Square, p.1+p.2 = n → ReachesCore p by
    exact this _ p rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rintro ⟨x,y⟩ hxy
    by_cases hp : label (x,y) % 2 = 0
    · by_cases hs : (x+y) % 2 = 0
      · by_cases hy : 1 ≤ y
        · apply reaches_of_fresh
          rw [fresh_even_up x y hp hs hy]
          exact ih (x+(y-1)) (by omega) _ rfl
        · have hy0 : y = 0 := by omega
          subst y
          have hx2 : x % 4 = 2 := by
            rw [label_mod_two] at hp
            simp only [Nat.add_zero] at hp hs
            split_ifs at hp <;> omega
          by_cases hx : x = 2
          · subst x; exact reaches_of_core _ (by decide)
          · apply reaches_of_fresh
            rw [fresh_top_even x hp (by simpa using hs)]
            apply reaches_of_fresh
            have hodd : label (x+1,0) % 2 ≠ 0 := by
              rw [label_mod_two]; split_ifs <;> omega
            rw [fresh_odd_left (x+1) 0 hodd (by omega) (by omega)]
            exact ih (x+1-2) (by omega) _ (by simp)
      · by_cases hx : 1 ≤ x
        · apply reaches_of_fresh
          rw [fresh_even_left x y hp hs hx]
          exact ih (x-1+y) (by omega) _ rfl
        · have hx0 : x = 0 := by omega
          subst x
          have hy3 : y % 4 = 3 := by
            rw [label_mod_two] at hp
            simp only [Nat.zero_add] at hp hs
            split_ifs at hp <;> omega
          apply reaches_of_fresh
          rw [fresh_left_even y hp (by simpa using hs)]
          apply reaches_of_fresh
          have hodd : label (0,y+1) % 2 ≠ 0 := by
            rw [label_mod_two]; split_ifs <;> omega
          rw [fresh_odd_up 0 (y+1) hodd (by omega)]
          exact ih (y+1-2) (by omega) _ (by simp)
    · by_cases hy : 2 ≤ y
      · apply reaches_of_fresh
        rw [fresh_odd_up x y hp hy]
        exact ih (x+(y-2)) (by omega) _ rfl
      · by_cases hx : 2 ≤ x
        · apply reaches_of_fresh
          rw [fresh_odd_left x y hp (by omega) hx]
          exact ih (x-2+y) (by omega) _ rfl
        · interval_cases x <;> interval_cases y <;> exact ⟨4,by decide⟩

end OMA.P_oeis_a324275


/- Chain. -/

namespace OMA.P_oeis_a324275
open OMA.S_oeis_a324275

lemma fresh_formula (x y : ℕ) :
    fresh (x,y) =
    if label (x,y) % 2 = 0 then
      if (x+y) % 2 = 0 then if 1 ≤ y then (x,y-1) else (x+1,y)
      else if 1 ≤ x then (x-1,y) else (x,y+1)
    else if 2 ≤ y then (x,y-2) else if 2 ≤ x then (x-2,y) else (x+2,y) := by
  simp only [fresh, priority, up, left]
  split_ifs <;> simp

lemma expected_one : expectedSquare 1 = (1,0) := rfl

lemma expected_block_one (k : ℕ) : expectedSquare (4*k+1) = (k+1,5*k) := by
  simp [expectedSquare]

lemma expected_block_two (k : ℕ) : expectedSquare (4*k+2) = (k+1,5*k+2) := by
  have hd : (4*k+2-1)/4 = k := by omega
  have hm : (4*k+2-1)%4 = 1 := by omega
  simp only [expectedSquare, hd, hm]
  rfl

lemma expected_block_three (k : ℕ) : expectedSquare (4*k+3) = (k+1,5*k+3) := by
  have hd : (4*k+3-1)/4 = k := by omega
  have hm : (4*k+3-1)%4 = 2 := by omega
  simp only [expectedSquare, hd, hm]
  rfl

lemma expected_block_four (k : ℕ) : expectedSquare (4*k+4) = (k+1,5*k+5) := by
  have hd : (4*k+4-1)/4 = k := by omega
  have hm : (4*k+4-1)%4 = 3 := by omega
  simp only [expectedSquare, hd, hm]
  rfl

set_option maxHeartbeats 2000000 in
lemma preimage_expected (n : ℕ) (hn : 0 < n) (p : Square) :
    fresh p = expectedSquare n ↔
      p = expectedSquare (n+1) ∨ (n = 1 ∧ p = (3,0)) := by
  rcases p with ⟨x,y⟩
  rw [fresh_formula, label_mod_two]
  have hr : (n-1)%4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases hm : (n-1)%4 <;>
    have he : n = 4*((n-1)/4) + ((n-1)%4) + 1 := by omega
  all_goals
    simp only [expectedSquare]
    have hd : (n+1-1)/4 = n/4 := by omega
    have hm' : (n+1-1)%4 = n%4 := by omega
    rw [hd, hm']
    have hnmod : n%4 = ((n-1)%4+1)%4 := by omega
    rw [hnmod, hm]
    norm_num
    split_ifs <;> simp only [Prod.mk.injEq] <;> omega

lemma fresh_expected_succ (n : ℕ) (hn : 0 < n) :
    fresh (expectedSquare (n+1)) = expectedSquare n :=
  (preimage_expected n hn _).2 (Or.inl rfl)

end OMA.P_oeis_a324275


/- Runs. -/

namespace OMA.P_oeis_a324275
open OMA.S_oeis_a324275

def Stops (p : Square) (s : Finset Square) : Prop :=
  ∃ n, advance^[n] (some (p,s)) = none

def Arrives (p : Square) (s : Finset Square) (q : Square) (t : Finset Square) : Prop :=
  ∃ n, advance^[n] (some (p,s)) = some (q,t)

lemma stops_of_next_none (p : Square) (s : Finset Square) (h : next p s = none) :
    Stops p s := by
  refine ⟨1, ?_⟩
  simp [advance, nextSquare_eq, h]

lemma stops_of_next (p q : Square) (s : Finset Square)
    (h : next p s = some q) (hs : Stops q (insert q s)) : Stops p s := by
  obtain ⟨n,hn⟩ := hs
  refine ⟨n+1, ?_⟩
  rw [Function.iterate_succ_apply]
  simpa [advance, nextSquare_eq, h] using hn

lemma arrives_refl (p : Square) (s : Finset Square) : Arrives p s p s := ⟨0,rfl⟩

lemma arrives_of_next (p q : Square) (s : Finset Square) (h : next p s = some q) :
    Arrives p s q (insert q s) := by
  refine ⟨1, ?_⟩
  simp [advance, nextSquare_eq, h]

lemma arrives_trans {p q r : Square} {s t u : Finset Square}
    (h : Arrives p s q t) (h' : Arrives q t r u) : Arrives p s r u := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨m,hm⟩ := h'
  refine ⟨m+n, ?_⟩
  rw [Function.iterate_add_apply, hn, hm]

lemma stops_of_arrives {p q : Square} {s t : Finset Square}
    (h : Arrives p s q t) (h' : Stops q t) : Stops p s := by
  obtain ⟨n,hn⟩ := h
  obtain ⟨m,hm⟩ := h'
  refine ⟨m+n, ?_⟩
  rw [Function.iterate_add_apply, hn, hm]

lemma not_infinite_of_stops {p : Square} (h : Stops p {p}) : ¬ InfinitePath p := by
  obtain ⟨n,hn⟩ := h
  exact not_infinite_of_stopped p hn

lemma priority_nonempty (p : Square) : priority p ≠ [] := by
  rcases p with ⟨x,y⟩
  unfold priority up left
  split_ifs <;> simp

lemma next_fresh (p : Square) (s : Finset Square) (h : fresh p ∉ s) :
    next p s = some (fresh p) := by
  have hne := priority_nonempty p
  unfold fresh at *
  unfold next
  cases he : priority p with
  | nil => exact (hne he).elim
  | cons q qs =>
    simp only [he, List.head!_cons] at h
    simp [h]

def history (q : ℕ → Square) (n : ℕ) : Finset Square :=
  (Finset.range (n+1)).image q

lemma history_zero (q : ℕ → Square) : history q 0 = {q 0} := by simp [history]

lemma history_succ (q : ℕ → Square) (n : ℕ) :
    history q (n+1) = insert (q (n+1)) (history q n) := by
  simp [history, Finset.range_add_one, Finset.image_insert]

lemma mem_history (q : ℕ → Square) (n : ℕ) (p : Square) :
    p ∈ history q n ↔ ∃ i, i ≤ n ∧ q i = p := by
  simp [history]

lemma trace_of_steps (q : ℕ → Square) (n : ℕ)
    (hs : ∀ k < n, next (q k) (history q k) = some (q (k+1))) :
    trace (q 0) n = some (q n, history q n) := by
  induction n with
  | zero => simp [trace, history_zero]
  | succ n ih =>
    rw [trace_succ, ih (fun k hk => hs k (by omega))]
    simp [advance, nextSquare_eq, hs n (by omega), history_succ]

lemma advance_none (n : ℕ) : advance^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

lemma infinite_of_forever_arrival (p q : Square) (s : Finset Square)
    (ha : Arrives p {p} q s) (hf : ∀ n, advance^[n] (some (q,s)) ≠ none) :
    InfinitePath p := by
  obtain ⟨m,hm⟩ := ha
  intro n hn
  have hn' : trace p n = none := by simpa [position] using hn
  have hh := congrArg (advance^[m]) hn'
  change advance^[m] (advance^[n] (some (p,{p}))) = advance^[m] none at hh
  rw [← Function.iterate_add_apply, Nat.add_comm m n, Function.iterate_add_apply,
    hm, advance_none] at hh
  exact hf n hh

end OMA.P_oeis_a324275


/- Orbit. -/

namespace OMA.P_oeis_a324275
open OMA.S_oeis_a324275

lemma core_invariant (p : Square) (hp : p ∈ core) : fresh p ∈ core := by
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> decide

lemma core_iterate (p : Square) (hp : p ∈ core) (n : ℕ) : fresh^[n] p ∈ core := by
  induction n with
  | zero => exact hp
  | succ n ih => rw [Function.iterate_succ_apply']; exact core_invariant _ ih

lemma core_period (p : Square) (hp : p ∈ core) : fresh^[4] p = p := by
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> decide

lemma core_first_four (p : Square) (hp : p ∈ core) (i j : ℕ)
    (hij : i < j) (hj : j < 4) : fresh^[i] p ≠ fresh^[j] p := by
  have hi : i < 4 := by omega
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;>
    interval_cases i <;> interval_cases j <;> first | omega | decide

def FirstEntry (p : Square) (m : ℕ) : Prop :=
  fresh^[m] p ∈ core ∧ ∀ k < m, fresh^[k] p ∉ core

lemma first_entry_exists (p : Square) : ∃ m, FirstEntry p m := by
  have h := every_fresh_orbit_reaches_core p
  refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
  intro k hk
  exact Nat.find_min h hk

lemma before_entry_injective {p : Square} {m : ℕ} (hm : FirstEntry p m)
    {i j : ℕ} (hi : i < j) (hj : j ≤ m) : fresh^[i] p ≠ fresh^[j] p := by
  intro he
  have h := congrArg (fresh^[m-j]) he
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at h
  have heq : m-j+j=m := by omega
  rw [heq] at h
  have hcore : fresh^[m-j+i] p ∈ core := h ▸ hm.1
  exact hm.2 _ (by omega) hcore

lemma full_cycle_prefix_injective {p : Square} {m : ℕ} (hm : FirstEntry p m)
    {i j : ℕ} (hi : i < j) (hj : j ≤ m+3) : fresh^[i] p ≠ fresh^[j] p := by
  by_cases hjm : j ≤ m
  · exact before_entry_injective hm hi hjm
  · have hje : fresh^[j] p = fresh^[j-m] (fresh^[m] p) := by
      rw [← Function.iterate_add_apply]
      congr 1
      omega
    by_cases him : i < m
    · intro he
      have hc := core_iterate _ hm.1 (j-m)
      rw [← hje, ← he] at hc
      exact hm.2 _ him hc
    · have hie : fresh^[i] p = fresh^[i-m] (fresh^[m] p) := by
        rw [← Function.iterate_add_apply]
        congr 1
        omega
      rw [hie, hje]
      exact core_first_four _ hm.1 _ _ (by omega) (by omega)

lemma follows_fresh_to_cycle {p : Square} {m : ℕ} (hm : FirstEntry p m) :
    trace p (m+3) = some (fresh^[m+3] p, history (fun n => fresh^[n] p) (m+3)) := by
  apply trace_of_steps (fun n => fresh^[n] p)
  intro k hk
  rw [Function.iterate_succ_apply']
  apply next_fresh
  intro he
  obtain ⟨i,hi,hie⟩ := (mem_history _ _ _).1 he
  exact full_cycle_prefix_injective hm (by omega : i < k+1) (by omega)
    (by simpa only [Function.iterate_succ_apply'] using hie)

lemma prefix_fresh_closed {p : Square} {m : ℕ} (hm : FirstEntry p m) :
    ∀ q ∈ history (fun n => fresh^[n] p) (m+3),
      fresh q ∈ history (fun n => fresh^[n] p) (m+3) := by
  intro q hq
  obtain ⟨i,hi,rfl⟩ := (mem_history _ _ _).1 hq
  by_cases hlt : i < m+3
  · apply (mem_history _ _ _).2
    exact ⟨i+1, by omega, Function.iterate_succ_apply' _ _ _⟩
  · have hie : i = m+3 := by omega
    subst i
    apply (mem_history _ _ _).2
    refine ⟨m, by omega, ?_⟩
    rw [← Function.iterate_succ_apply' fresh (m+3) p]
    have hsum : (m+3).succ = 4+m := by omega
    rw [hsum, Function.iterate_add_apply, core_period _ hm.1]

lemma origin_has_only_core_preimage (p : Square) (h : fresh p = (0,0)) : p = (1,0) := by
  rcases p with ⟨x,y⟩
  rw [fresh_formula, label_mod_two] at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;>
    apply Prod.ext <;> omega

lemma entry_origin_is_start {p : Square} {m : ℕ} (hm : FirstEntry p m)
    (he : fresh^[m] p = (0,0)) : m = 0 ∧ p = (0,0) := by
  by_cases hz : m = 0
  · simpa [hz] using And.intro hz he
  · have hmpos : 0 < m := by omega
    have hh : fresh (fresh^[m-1] p) = (0,0) := by
      rw [← Function.iterate_succ_apply' fresh (m-1) p]
      simpa [show m-1+1=m by omega] using he
    have hp := origin_has_only_core_preimage _ hh
    have hc : fresh^[m-1] p ∈ core := by rw [hp]; decide
    exact (hm.2 _ (by omega) hc).elim

set_option maxRecDepth 4000 in
lemma origin_stops : Stops (0,0) {(0,0)} := ⟨20, by decide⟩

lemma cycle_four_stops (s : Finset Square) (h : (3,0) ∈ s) : Stops (2,0) s := by
  apply stops_of_next_none
  simp [next, priority, up, label, h]

lemma shift_first_entry {p : Square} {m : ℕ} (hm : FirstEntry p m)
    (i : ℕ) (hi : i ≤ m) : FirstEntry (fresh^[i] p) (m-i) := by
  constructor
  · rw [← Function.iterate_add_apply, show m-i+i=m by omega]
    exact hm.1
  · intro k hk
    rw [← Function.iterate_add_apply]
    exact hm.2 _ (by omega)

lemma entry_two_start {p : Square} {m : ℕ} (hm : FirstEntry p m)
    (he : fresh^[m] p = (1,0)) : p = expectedSquare (m+1) := by
  induction m generalizing p with
  | zero => simpa [expected_one] using he
  | succ m ih =>
    have hshift := shift_first_entry hm 1 (by omega)
    have hh : FirstEntry (fresh p) m := by simpa using hshift
    have hh' : fresh^[m] (fresh p) = (1,0) := by
      simpa only [Function.iterate_succ_apply] using he
    have hf := ih hh hh'
    rcases (preimage_expected (m+1) (by omega) p).1 hf with hgood | hbad
    · simpa using hgood
    · obtain ⟨hz,hp⟩ := hbad
      subst p
      exact (hm.2 0 (by omega) (by decide)).elim

lemma entry_seven_stops {p : Square} {m : ℕ} (hm : FirstEntry p m)
    (he : fresh^[m] p = (3,0)) : Stops p {p} := by
  have hc : fresh^[m+3] p = (2,0) := by
    rw [Nat.add_comm m 3, Function.iterate_add_apply, he]
    decide
  have htrace := follows_fresh_to_cycle hm
  rw [hc] at htrace
  apply stops_of_arrives ⟨m+3,htrace⟩
  apply cycle_four_stops
  exact (mem_history _ _ _).2 ⟨m,by omega,he⟩

lemma follows_fresh_prefix {p : Square} {m : ℕ} (hm : FirstEntry p m)
    (N : ℕ) (hN : N ≤ m+3) :
    trace p N = some (fresh^[N] p, history (fun n => fresh^[n] p) N) := by
  apply trace_of_steps (fun n => fresh^[n] p)
  intro k hk
  rw [Function.iterate_succ_apply']
  apply next_fresh
  intro he
  obtain ⟨i,hi,hie⟩ := (mem_history _ _ _).1 he
  exact full_cycle_prefix_injective hm (by omega : i < k+1) (by omega)
    (by simpa only [Function.iterate_succ_apply'] using hie)

end OMA.P_oeis_a324275


/- Closed. -/

namespace OMA.P_oeis_a324275
open OMA.S_oeis_a324275

lemma fresh_top (x : ℕ) : (fresh (x,0)).2 = 0 := by
  rw [fresh_formula, label_mod_two]
  split_ifs <;> simp_all <;> omega

lemma fresh_region (g : ℕ) (hg : 4 ≤ g) (p : Square)
    (hp : p.2 = 0 ∨ p.1 < g) : (fresh p).2 = 0 ∨ (fresh p).1 < g := by
  rcases p with ⟨x,y⟩
  rw [fresh_formula, label_mod_two]
  split_ifs <;> simp_all <;> omega

lemma iterate_region (g : ℕ) (hg : 4 ≤ g) (p : Square)
    (hp : p.2 = 0 ∨ p.1 < g) (n : ℕ) :
    (fresh^[n] p).2 = 0 ∨ (fresh^[n] p).1 < g := by
  induction n with
  | zero => exact hp
  | succ n ih => rw [Function.iterate_succ_apply']; exact fresh_region g hg _ ih

lemma iterate_top (x n : ℕ) : (fresh^[n] (x,0)).2 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have he : fresh^[n] (x,0) = ((fresh^[n] (x,0)).1,0) := by
      apply Prod.ext <;> simp [ih]
    rw [he]
    exact fresh_top _

lemma gate_to_top (g : ℕ) (hg : g % 4 = 3) : fresh (g,1) = (g,0) := by
  apply fresh_even_up
  · rw [label_mod_two]; split_ifs <;> omega
  · omega
  · omega

lemma gate_controls_prefix (p : Square) (N g : ℕ) (hg : 4 ≤ g) (hmod : g % 4 = 3)
    (hgate : (g,1) ∈ history (fun n => fresh^[n] p) N) :
    ∀ q ∈ history (fun n => fresh^[n] p) N, 0 < q.2 → g ≤ q.1 := by
  obtain ⟨i,hi,hie⟩ := (mem_history _ _ _).1 hgate
  intro q hq hy
  obtain ⟨j,hj,rfl⟩ := (mem_history _ _ _).1 hq
  by_cases hji : j ≤ i
  · by_contra hlt
    have hr := iterate_region g hg (fresh^[j] p) (Or.inr (by omega)) (i-j)
    rw [← Function.iterate_add_apply, show i-j+j=i by omega, hie] at hr
    simp at hr
  · have htop : fresh^[i+1] p = (g,0) := by
      rw [Function.iterate_succ_apply', hie, gate_to_top g hmod]
    have hjtop : (fresh^[j] p).2 = 0 := by
      have hh := iterate_top g (j-(i+1))
      rw [← htop, ← Function.iterate_add_apply, show j-(i+1)+(i+1)=j by omega] at hh
      exact hh
    omega

lemma core_transitive (p q : Square) (hp : p ∈ core) (hq : q ∈ core) :
    ∃ i : Fin 4, fresh^[i.val] p = q := by
  simp only [core, Finset.mem_insert, Finset.mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl | rfl <;>
    rcases hq with rfl | rfl | rfl | rfl <;> decide

lemma core_subset_prefix {p : Square} {m : ℕ} (hm : FirstEntry p m) :
    core ⊆ history (fun n => fresh^[n] p) (m+3) := by
  intro q hq
  obtain ⟨i,hi⟩ := core_transitive _ q hm.1 hq
  apply (mem_history _ _ _).2
  exact ⟨i.val+m, by omega, by rw [Function.iterate_add_apply, hi]⟩

lemma entry_four_excludes_gate_three {p : Square} {m : ℕ} (hm : FirstEntry p m)
    (he : fresh^[m] p = (2,0)) :
    (3,1) ∉ history (fun n => fresh^[n] p) (m+3) := by
  intro hq
  obtain ⟨i,hi,hie⟩ := (mem_history _ _ _).1 hq
  have him : i < m := by
    by_contra hn
    have hc := core_iterate _ hm.1 (i-m)
    rw [← Function.iterate_add_apply, show i-m+m=i by omega, hie] at hc
    norm_num [core] at hc
  have hnext : fresh^[i+1] p = (3,0) := by
    rw [Function.iterate_succ_apply', hie]
    exact gate_to_top 3 rfl
  have hmle : m ≤ i+1 := by
    by_contra hlt
    exact hm.2 (i+1) (by omega) (by rw [hnext]; decide)
  have hm' : i+1=m := by omega
  rw [hm', he] at hnext
  cases hnext

def Admissible (s : Finset Square) : Prop :=
  core ⊆ s ∧ (∀ p ∈ s, fresh p ∈ s) ∧ (3,1) ∉ s ∧
    (∀ g, 4 ≤ g → g % 4 = 3 → (g,1) ∈ s → ∀ q ∈ s, 0 < q.2 → g ≤ q.1)

lemma entry_four_admissible {p : Square} {m : ℕ} (hm : FirstEntry p m)
    (he : fresh^[m] p = (2,0)) :
    Admissible (history (fun n => fresh^[n] p) (m+3)) := by
  exact ⟨core_subset_prefix hm, prefix_fresh_closed hm,
    entry_four_excludes_gate_three hm he,
    fun g hg hmod hgate => gate_controls_prefix p (m+3) g hg hmod hgate⟩

end OMA.P_oeis_a324275


/- Gates. -/

namespace OMA.P_oeis_a324275
open OMA.S_oeis_a324275

lemma admissible_iterate_mem {s : Finset Square} (hs : Admissible s)
    {p : Square} (hp : p ∈ s) (n : ℕ) : fresh^[n] p ∈ s := by
  induction n with
  | zero => exact hp
  | succ n ih => rw [Function.iterate_succ_apply']; exact hs.2.1 _ ih

lemma admissible_avoids {s : Finset Square} (hs : Admissible s) (p : Square) (n : ℕ)
    (h : fresh^[n] p = (3,1)) : p ∉ s := by
  intro hp
  have hh := admissible_iterate_mem hs hp n
  rw [h] at hh
  exact hs.2.2.1 hh

lemma row_one_zero (x : ℕ) (hx : 2 ≤ x) (hm : x % 4 = 0) :
    fresh (x,1) = (x-2,1) := by
  apply fresh_odd_left
  · rw [label_mod_two]; split_ifs <;> omega
  · omega
  · exact hx

lemma row_one_one (x : ℕ) (hx : 2 ≤ x) (hm : x % 4 = 1) :
    fresh (x,1) = (x-2,1) := by
  apply fresh_odd_left
  · rw [label_mod_two]; split_ifs <;> omega
  · omega
  · exact hx

lemma row_one_two (x : ℕ) (hm : x % 4 = 2) : fresh (x,1) = (x-1,1) := by
  apply fresh_even_left
  · rw [label_mod_two]; split_ifs <;> omega
  · omega
  · omega

lemma row_one_reaches_gate (x : ℕ) :
    ∃ g n, g ≤ max x 3 ∧ g % 4 = 3 ∧ fresh^[n] (x,1) = (g,1) := by
  by_cases hx : x < 7
  · interval_cases x
    · exact ⟨3,3,by decide⟩
    · exact ⟨3,1,by decide⟩
    · exact ⟨3,2,by decide⟩
    · exact ⟨3,0,by decide⟩
    · exact ⟨3,3,by decide⟩
    · exact ⟨3,1,by decide⟩
    · exact ⟨3,2,by decide⟩
  · have hm : x % 4 < 4 := Nat.mod_lt _ (by decide)
    interval_cases he : x % 4
    · refine ⟨x-5,3,by omega,by omega,?_⟩
      change fresh (fresh (fresh (x,1))) = (x-5,1)
      rw [row_one_zero x (by omega) he,
        row_one_two (x-2) (by omega), row_one_one (x-2-1) (by omega) (by omega)]
      congr 1 <;> omega
    · exact ⟨x-2,1,by omega,by omega,row_one_one x (by omega) he⟩
    · refine ⟨x-3,2,by omega,by omega,?_⟩
      change fresh (fresh (x,1)) = (x-3,1)
      rw [row_one_two x he, row_one_one (x-1) (by omega) (by omega)]
      congr 1 <;> omega
    · exact ⟨x,0,by omega,he,rfl⟩

lemma admissible_row_one_gate {s : Finset Square} (hs : Admissible s)
    {x : ℕ} (hx : (x,1) ∈ s) :
    ∃ g, 7 ≤ g ∧ g ≤ x ∧ g % 4 = 3 ∧ (g,1) ∈ s := by
  obtain ⟨g,n,hg,hm,he⟩ := row_one_reaches_gate x
  have hh := admissible_iterate_mem hs hx n
  rw [he] at hh
  have hne : g ≠ 3 := by intro h; subst g; exact hs.2.2.1 hh
  exact ⟨g,by omega,by omega,hm,hh⟩

lemma critical_gate_exists (s : Finset Square) :
    ∃ j, (4*j+3,1) ∈ s ∨ (4*j+3,0) ∉ s := by
  refine ⟨s.sup Prod.fst + 1, Or.inr ?_⟩
  intro hh
  have hle := Finset.le_sup (f := Prod.fst) hh
  simp only [Prod.fst] at hle
  omega

lemma least_gate {s : Finset Square} (hs : Admissible s) :
    ∃ j, 1 ≤ j ∧ ((4*j+3,1) ∈ s ∨ (4*j+3,0) ∉ s) ∧
      (∀ i < j, (4*i+3,1) ∉ s ∧ (4*i+3,0) ∈ s) ∧
      (∀ x < 4*j+3, (x,1) ∉ s) := by
  have he := critical_gate_exists s
  let j := Nat.find he
  have hj := Nat.find_spec he
  change (4*j+3,1) ∈ s ∨ (4*j+3,0) ∉ s at hj
  have hbefore : ∀ i < j, (4*i+3,1) ∉ s ∧ (4*i+3,0) ∈ s := by
    intro i hi
    have hh := Nat.find_min he hi
    tauto
  have hjpos : 1 ≤ j := by
    by_contra hn
    have hz : j = 0 := by omega
    rw [hz] at hj
    have hc : (3,0) ∈ s := hs.1 (by decide)
    simpa [hs.2.2.1, hc] using hj
  refine ⟨j,hjpos,hj,hbefore,?_⟩
  intro x hx hmem
  obtain ⟨g,hg,hgx,hmod,hgate⟩ := admissible_row_one_gate hs hmem
  have hge : g = 4*(g/4)+3 := by omega
  have hh := (hbefore (g/4) (by omega)).1
  exact hh (by simpa only [← hge] using hgate)

end OMA.P_oeis_a324275


/- SweepOne. -/

namespace OMA.P_oeis_a324275
open OMA.S_oeis_a324275

def middleSwap (n : ℕ) : ℕ :=
  if n % 4 = 1 then n+1 else if n % 4 = 2 then n-1 else n

def rowOne (n : ℕ) : Square := (middleSwap n,1)

lemma middleSwap_involutive (n : ℕ) : middleSwap (middleSwap n) = n := by
  unfold middleSwap
  split_ifs <;> omega

lemma mem_rowOne_history (n x y : ℕ) :
    (x,y) ∈ history rowOne n ↔ y = 1 ∧ middleSwap x ≤ n := by
  rw [mem_history]
  constructor
  · rintro ⟨i,hi,he⟩
    have he' : middleSwap i = x ∧ 1 = y := by simpa [rowOne] using he
    have hi' : i = middleSwap x := by rw [← he'.1, middleSwap_involutive]
    exact ⟨he'.2.symm, hi' ▸ hi⟩
  · rintro ⟨rfl,hx⟩
    exact ⟨middleSwap x,hx,by simp [rowOne, middleSwap_involutive]⟩

def row (y bound : ℕ) : Finset Square :=
  (Finset.range bound).image fun x => (x,y)

lemma mem_row (x y z bound : ℕ) : (x,y) ∈ row z bound ↔ y=z ∧ x<bound := by
  simp [row, and_comm, eq_comm]

lemma rowOne_history_full (g : ℕ) (hg : g % 4 = 3) :
    history rowOne (g-1) = row 1 g := by
  ext ⟨x,y⟩
  rw [mem_rowOne_history, mem_row]
  unfold middleSwap
  split_ifs <;> omega

set_option maxHeartbeats 2000000 in
lemma next_rowOne (s : Finset Square) (g n : ℕ) (hg : g % 4 = 3)
    (hn : n < g-1) (hrow : ∀ x < g, (x,1) ∉ s)
    (htop : n % 4 = 3 → (n,0) ∈ s) :
    next (rowOne n) (s ∪ history rowOne n) = some (rowOne (n+1)) := by
  have hnmod : n % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases hm : n % 4
  all_goals
    simp only [next, priority, rowOne, middleSwap, hm]
    norm_num
    simp only [label_mod_two, up, left]
    split_ifs <;> first
      | omega
      | (simp (disch := omega) [Finset.mem_union, hrow, htop,
           mem_rowOne_history, middleSwap, *] at * <;>
         (try split_ifs) <;> (try simp_all) <;> omega)

lemma rowOne_run (s : Finset Square) (g : ℕ) (hg : g % 4 = 3)
    (hrow : ∀ x < g, (x,1) ∉ s)
    (htop : ∀ n < g-1, n % 4 = 3 → (n,0) ∈ s) :
    ∀ n ≤ g-1, advance^[n] (some (rowOne 0, s ∪ {rowOne 0})) =
      some (rowOne n, s ∪ history rowOne n) := by
  intro n
  induction n with
  | zero => intro _; simp [history_zero]
  | succ n ih =>
    intro hn
    rw [Function.iterate_succ_apply', ih (by omega)]
    simp [advance, nextSquare_eq, next_rowOne s g n hg (by omega) hrow (htop n (by omega)),
      history_succ]

lemma origin_to_rowOne {s : Finset Square} (hs : Admissible s) :
    Arrives (0,0) s (rowOne 0) (insert (0,2) s ∪ {rowOne 0}) := by
  have h4 : (2,0) ∈ s := hs.1 (by decide)
  have h6 : (0,2) ∉ s := admissible_avoids hs _ 4 (by decide)
  have h3 : (0,1) ∉ s := admissible_avoids hs _ 3 (by decide)
  have hfirst : next (0,0) s = some (0,2) := by
    simp [next, priority, up, left, label, h4, h6]
  have hsecond : next (0,2) (insert (0,2) s) = some (0,1) := by
    simp [next, priority, up, left, label, h3]
  have hh := arrives_trans (arrives_of_next _ _ _ hfirst) (arrives_of_next _ _ _ hsecond)
  simpa [rowOne, middleSwap, Finset.insert_comm] using hh

lemma sweep_to_gate {s : Finset Square} (hs : Admissible s) (j : ℕ) (hj : 1 ≤ j)
    (hrow : ∀ x < 4*j+3, (x,1) ∉ s)
    (htop : ∀ i < j, (4*i+3,0) ∈ s) :
    Arrives (0,0) s (4*j+1,1) (insert (0,2) s ∪ row 1 (4*j+3)) := by
  have hg : (4*j+3)%4=3 := by omega
  have hrow' : ∀ x < 4*j+3, (x,1) ∉ insert (0,2) s := by
    intro x hx
    simp [hrow x hx]
  have htop' : ∀ n < 4*j+3-1, n%4=3 → (n,0) ∈ insert (0,2) s := by
    intro n hn hm
    have he : n = 4*(n/4)+3 := by omega
    have hh := htop (n/4) (by omega)
    exact Finset.mem_insert_of_mem (by simpa only [← he] using hh)
  have hh := rowOne_run (insert (0,2) s) (4*j+3) hg hrow' htop' (4*j+3-1) le_rfl
  have hlast : rowOne (4*j+3-1) = (4*j+1,1) := by
    unfold rowOne middleSwap
    split_ifs <;> simp_all <;> omega
  rw [hlast, rowOne_history_full _ hg] at hh
  exact arrives_trans (origin_to_rowOne hs) ⟨4*j+3-1,hh⟩

end OMA.P_oeis_a324275


/- Top. -/

namespace OMA.P_oeis_a324275
open OMA.S_oeis_a324275

lemma priority_top_one (x : ℕ) (hm : x % 4 = 1) :
    priority (x,0) = [(x-1,0),(x,1)] := by
  have hx : 1 ≤ x := by omega
  unfold priority
  rw [label_mod_two]
  split_ifs <;> simp_all [up,left] <;> omega

lemma priority_top_two (x : ℕ) (hm : x % 4 = 2) :
    priority (x,0) = [(x+1,0)] := by
  unfold priority
  rw [label_mod_two]
  split_ifs <;> simp_all [up,left] <;> omega

lemma priority_top_odd (x : ℕ) (hx : 2 ≤ x) (hm : x % 4 = 0 ∨ x % 4 = 3) :
    priority (x,0) = [(x-2,0),(x+2,0),(x,2)] := by
  unfold priority
  rw [label_mod_two]
  split_ifs <;> simp_all [up,left] <;> omega

lemma next_top_one (s : Finset Square) (x : ℕ) (hm : x % 4 = 1)
    (h : (x-1,0) ∉ s) : next (x,0) s = some (x-1,0) := by
  simp [next,priority_top_one x hm,h]

lemma stop_top_one (s : Finset Square) (x : ℕ) (hm : x % 4 = 1)
    (h : (x-1,0) ∈ s) (h' : (x,1) ∈ s) : Stops (x,0) s := by
  apply stops_of_next_none
  simp [next,priority_top_one x hm,h,h']

lemma stop_top_two (s : Finset Square) (x : ℕ) (hm : x % 4 = 2)
    (h : (x+1,0) ∈ s) : Stops (x,0) s := by
  apply stops_of_next_none
  simp [next,priority_top_two x hm,h]

lemma next_top_odd_left (s : Finset Square) (x : ℕ) (hx : 2 ≤ x)
    (hm : x % 4 = 0 ∨ x % 4 = 3) (h : (x-2,0) ∉ s) :
    next (x,0) s = some (x-2,0) := by
  simp [next,priority_top_odd x hx hm,h]

lemma next_top_odd_right (s : Finset Square) (x : ℕ) (hx : 2 ≤ x)
    (hm : x % 4 = 0 ∨ x % 4 = 3) (h : (x-2,0) ∈ s) (h' : (x+2,0) ∉ s) :
    next (x,0) s = some (x+2,0) := by
  simp [next,priority_top_odd x hx hm,h,h']

lemma fresh_top_two (x : ℕ) (hm : x % 4 = 2) : fresh (x,0) = (x+1,0) := by
  simp [fresh,priority_top_two x hm]

lemma fresh_top_one (x : ℕ) (hm : x % 4 = 1) : fresh (x,0) = (x-1,0) := by
  simp [fresh,priority_top_one x hm]

lemma fresh_top_odd (x : ℕ) (hx : 2 ≤ x) (hm : x % 4 = 0 ∨ x % 4 = 3) :
    fresh (x,0) = (x-2,0) := by
  simp [fresh,priority_top_odd x hx hm]

end OMA.P_oeis_a324275


/- TopTrap. -/

namespace OMA.P_oeis_a324275
open OMA.S_oeis_a324275

lemma top_trap (s : Finset Square) (g : ℕ) (hg : 7 ≤ g) (hm : g % 4 = 3)
    (hclosed : ∀ x, (x,0) ∈ s → fresh (x,0) ∈ s)
    (hprev : (g-4,0) ∈ s) (hrow : ∀ x ≤ g, (x,1) ∈ s)
    (hnew : (g,0) ∉ s) : Stops (g,0) (insert (g,0) s) := by
  have e1 : g-1+1=g := by omega
  have e2 : g+1-2=g-1 := by omega
  have e3 : g+2-1=g+1 := by omega
  have e4 : g-2-1=g-3 := by omega
  have e5 : g-3-2=g-5 := by omega
  have e6 : g-3+2=g-1 := by omega
  have e7 : g-5+1=g-4 := by omega
  have hd : (g-1,0) ∉ s := by
    intro hh
    have h := hclosed (g-1) hh
    rw [fresh_top_two _ (by omega), e1] at h
    exact hnew h
  have hb : (g+1,0) ∉ s := by
    intro hh
    have h := hclosed (g+1) hh
    rw [fresh_top_odd _ (by omega) (by omega), e2] at h
    exact hd h
  have hc : (g+2,0) ∉ s := by
    intro hh
    have h := hclosed (g+2) hh
    rw [fresh_top_one _ (by omega), e3] at h
    exact hb h
  by_cases hl : (g-2,0) ∈ s
  · apply stops_of_next (g,0) (g+2,0)
    · apply next_top_odd_right _ g (by omega) (by omega)
      · simp [hl]
      · simp [hc]
    · apply stops_of_next (g+2,0) (g+1,0)
      · have hh := next_top_one _ (g+2) (by omega)
          (show (g+2-1,0) ∉ insert (g+2,0) (insert (g,0) s) by
            simp [e3,hb,Prod.mk.injEq])
        simpa only [e3] using hh
      · apply stops_of_next (g+1,0) (g-1,0)
        · have hh := next_top_odd_left _ (g+1) (by omega) (by omega)
            (show (g+1-2,0) ∉ insert (g+1,0) (insert (g+2,0) (insert (g,0) s)) by
              simp [e2,hd,Prod.mk.injEq] <;> omega)
          simpa only [e2] using hh
        · apply stop_top_two _ (g-1) (by omega)
          simp [e1]
  · apply stops_of_next (g,0) (g-2,0)
    · apply next_top_odd_left _ g (by omega) (by omega)
      simp [hl,Prod.mk.injEq] <;> omega
    · by_cases hll : (g-3,0) ∈ s
      · apply stop_top_one _ (g-2) (by omega)
        · simp [e4,hll]
        · simp [hrow (g-2) (by omega)]
      · apply stops_of_next (g-2,0) (g-3,0)
        · have hh := next_top_one _ (g-2) (by omega)
            (show (g-2-1,0) ∉ insert (g-2,0) (insert (g,0) s) by
              simp [e4,hll,Prod.mk.injEq] <;> omega)
          simpa only [e4] using hh
        · by_cases hlll : (g-5,0) ∈ s
          · apply stops_of_next (g-3,0) (g-1,0)
            · have hh := next_top_odd_right _ (g-3) (by omega) (by omega)
                (show (g-3-2,0) ∈ insert (g-3,0) (insert (g-2,0) (insert (g,0) s)) by
                  simp [e5,hlll])
                (show (g-3+2,0) ∉ insert (g-3,0) (insert (g-2,0) (insert (g,0) s)) by
                  simp [e6,hd,Prod.mk.injEq] <;> omega)
              simpa only [e6] using hh
            · apply stop_top_two _ (g-1) (by omega)
              simp [e1]
          · apply stops_of_next (g-3,0) (g-5,0)
            · have hh := next_top_odd_left _ (g-3) (by omega) (by omega)
                (show (g-3-2,0) ∉ insert (g-3,0) (insert (g-2,0) (insert (g,0) s)) by
                  simp [e5,hlll,Prod.mk.injEq] <;> omega)
              simpa only [e5] using hh
            · apply stop_top_two _ (g-5) (by omega)
              simp [e7,hprev]

end OMA.P_oeis_a324275


/- Escape. -/

namespace OMA.P_oeis_a324275
open OMA.S_oeis_a324275

def sweepState (s : Finset Square) (g : ℕ) : Finset Square :=
  insert (0,2) s ∪ row 1 g

lemma mem_sweepState (s : Finset Square) (g x y : ℕ) :
    (x,y) ∈ sweepState s g ↔ (x=0 ∧ y=2) ∨ (x,y) ∈ s ∨ (y=1 ∧ x<g) := by
  simp [sweepState, mem_row, or_assoc]

lemma priority_row_one_odd (x : ℕ) (hx : 2 ≤ x) (hm : x % 4 = 1) :
    priority (x,1) = [(x-2,1),(x+2,1),(x,3)] := by
  unfold priority
  rw [label_mod_two]
  split_ifs <;> simp_all [up,left] <;> omega

lemma priority_gate (g : ℕ) (hm : g % 4 = 3) :
    priority (g,1) = [(g,0),(g+1,1)] := by
  unfold priority
  rw [label_mod_two]
  split_ifs <;> simp_all [up,left] <;> omega

lemma fresh_gate_stops {s : Finset Square} (hs : Admissible s) (j : ℕ) (hj : 1 ≤ j)
    (hgate : (4*j+3,1) ∉ s) (hnew : (4*j+3,0) ∉ s)
    (hprev : (4*(j-1)+3,0) ∈ s) :
    Stops (4*j+1,1) (sweepState s (4*j+3)) := by
  let g := 4*j+3
  have hg : 7 ≤ g := by dsimp [g]; omega
  have hmod : g%4=3 := by dsimp [g]; omega
  have eg : g-2=4*j+1 := by dsimp [g]; omega
  have eg' : g-2+2=g := by omega
  change Stops (4*j+1,1) (sweepState s g)
  rw [← eg]
  apply stops_of_next (g-2,1) (g,1)
  · have hleft : (g-2-2,1) ∈ sweepState s g := by
      exact (mem_sweepState s g (g-2-2) 1).2 (Or.inr (Or.inr ⟨rfl,by omega⟩))
    have hright : (g-2+2,1) ∉ sweepState s g := by
      simp [eg', mem_sweepState, show (g,1) ∉ s from hgate]
    simpa only [eg'] using
      (show next (g-2,1) (sweepState s g) = some (g-2+2,1) by
        simp [next,priority_row_one_odd (g-2) (by omega) (by omega),hleft,hright])
  · let t := insert (g,1) (sweepState s g)
    change Stops (g,1) t
    have hn : (g,0) ∉ t := by
      simp [t,mem_sweepState,show (g,0) ∉ s from hnew]
    apply stops_of_next (g,1) (g,0)
    · simp [next,priority_gate g hmod,hn]
    · apply top_trap t g hg hmod
      · intro x hx
        have hx' : (x,0) ∈ s := by simpa [t,mem_sweepState] using hx
        have hh := hs.2.1 _ hx'
        apply Finset.mem_insert_of_mem
        apply Finset.mem_union_left
        exact Finset.mem_insert_of_mem hh
      · have he : g-4=4*(j-1)+3 := by dsimp [g]; omega
        simp [t,mem_sweepState,he,hprev]
      · intro x hx
        by_cases he : x=g
        · subst x; exact Finset.mem_insert_self _ _
        · apply Finset.mem_insert_of_mem
          exact (mem_sweepState s g x 1).2 (Or.inr (Or.inr ⟨rfl,by omega⟩))
      · exact hn

end OMA.P_oeis_a324275


/- Ray. -/

namespace OMA.P_oeis_a324275
open OMA.S_oeis_a324275

def swap (n : ℕ) : ℕ := if n % 4 = 0 then n+1 else if n % 4 = 1 then n-1 else n

def ray (n : ℕ) : Square := (swap n,0)

lemma swap_involutive (n : ℕ) : swap (swap n) = n := by
  unfold swap
  split_ifs <;> omega

lemma swap_injective : Function.Injective swap := by
  intro a b h
  have hh := congrArg swap h
  simpa only [swap_involutive] using hh

lemma mem_ray_history (n x y : ℕ) :
    (x,y) ∈ history ray n ↔ y = 0 ∧ swap x ≤ n := by
  rw [mem_history]
  constructor
  · rintro ⟨i,hi,he⟩
    have he' : swap i = x ∧ 0 = y := by simpa [ray] using he
    have hi' : i = swap x := by rw [← he'.1, swap_involutive]
    exact ⟨he'.2.symm, hi' ▸ hi⟩
  · rintro ⟨rfl,hx⟩
    exact ⟨swap x,hx,by simp [ray, swap_involutive]⟩

set_option maxHeartbeats 2000000 in
lemma next_ray (s : Finset Square) (hs : ∀ x, (x,0) ∉ s) (n : ℕ) :
    next (ray n) (s ∪ history ray n) = some (ray (n+1)) := by
  have hn : n % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases hm : n % 4
  all_goals
    simp only [next, priority, ray, swap, hm]
    norm_num
    simp only [label_mod_two, up, left]
    split_ifs <;> first
      | omega
      | (simp_all [Finset.mem_union, hs, mem_ray_history, swap] <;>
         (try split_ifs) <;> (try simp_all) <;> omega)

lemma ray_run (s : Finset Square) (hs : ∀ x, (x,0) ∉ s) (n : ℕ) :
    advance^[n] (some (ray 0, s ∪ {ray 0})) =
      some (ray n, s ∪ history ray n) := by
  induction n with
  | zero => simp [history_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [advance, nextSquare_eq, next_ray s hs n, history_succ]

lemma ray_forever (s : Finset Square) (hs : ∀ x, (x,0) ∉ s) (n : ℕ) :
    advance^[n] (some (ray 0, s ∪ {ray 0})) ≠ none := by
  rw [ray_run s hs n]
  simp

end OMA.P_oeis_a324275


/- LowerBasic. -/

namespace OMA.P_oeis_a324275
open OMA.S_oeis_a324275

lemma top_interval {s : Finset Square} (hs : Admissible s) (j : ℕ)
    (hgate : (4*j+3,0) ∈ s) : ∀ x ≤ 4*j+1, (x,0) ∈ s := by
  induction j with
  | zero =>
    intro x hx
    interval_cases x <;> exact hs.1 (by decide)
  | succ j ih =>
    have he : 4*(j+1)+3=4*j+7 := by omega
    rw [he] at hgate
    have h5 := hs.2.1 _ hgate
    rw [fresh_top_odd _ (by omega) (by omega), show 4*j+7-2=4*j+5 by omega] at h5
    have h4 := hs.2.1 _ h5
    rw [fresh_top_one _ (by omega), show 4*j+5-1=4*j+4 by omega] at h4
    have h2 := hs.2.1 _ h4
    rw [fresh_top_odd _ (by omega) (by omega), show 4*j+4-2=4*j+2 by omega] at h2
    have h3 := hs.2.1 _ h2
    rw [fresh_top_two _ (by omega)] at h3
    have h3' : (4*j+3,0) ∈ s := by simpa [Nat.add_assoc] using h3
    intro x hx
    by_cases hx' : x ≤ 4*j+1
    · exact ih h3' x hx'
    · have hc : x=4*j+2 ∨ x=4*j+3 ∨ x=4*j+4 ∨ x=4*j+5 := by omega
      rcases hc with rfl | rfl | rfl | rfl
      · exact h2
      · exact h3'
      · exact h4
      · exact h5

def lower (j n : ℕ) : Square := (swap (4*j-n),2)

def lowerBase (s : Finset Square) (j : ℕ) : Finset Square :=
  insert (4*j+1,3) (sweepState s (4*j+3))

lemma mem_lower_history (j n x y : ℕ) (hn : n ≤ 4*j) :
    (x,y) ∈ history (lower j) n ↔ y=2 ∧ 4*j-n ≤ swap x ∧ swap x ≤ 4*j := by
  rw [mem_history]
  constructor
  · rintro ⟨i,hi,he⟩
    have he' : swap (4*j-i) = x ∧ 2 = y := by simpa [lower] using he
    have heq : 4*j-i=swap x := by rw [← he'.1,swap_involutive]
    exact ⟨he'.2.symm,by omega,by omega⟩
  · rintro ⟨rfl,hl,hu⟩
    refine ⟨4*j-swap x,by omega,?_⟩
    have he : 4*j-(4*j-swap x)=swap x := by omega
    simp [lower,he,swap_involutive]

lemma lower_history_final (j x y : ℕ) (hj : 1 ≤ j) :
    (x,y) ∈ history (lower j) (4*j-2) ↔
      y=2 ∧ ((2 ≤ x ∧ x ≤ 4*j-1) ∨ x=4*j+1) := by
  rw [mem_lower_history j (4*j-2) x y (by omega)]
  unfold swap
  split_ifs <;> omega

lemma lower_first (j : ℕ) : lower j 0 = (4*j+1,2) := by
  simp [lower,swap]

lemma lower_last (j : ℕ) (hj : 1 ≤ j) : lower j (4*j-2) = (2,2) := by
  have he : 4*j-(4*j-2)=2 := by omega
  simp [lower,swap,he]

end OMA.P_oeis_a324275


/- LowerRun. -/

namespace OMA.P_oeis_a324275
open OMA.S_oeis_a324275

lemma mem_lowerBase (s : Finset Square) (j x y : ℕ) :
    (x,y) ∈ lowerBase s j ↔ (x=4*j+1 ∧ y=3) ∨ (x=0 ∧ y=2) ∨
      (x,y) ∈ s ∨ (y=1 ∧ x<4*j+3) := by
  simp [lowerBase, mem_sweepState]

set_option maxHeartbeats 2000000 in
lemma next_lower (s : Finset Square) (j n : ℕ) (hj : 1 ≤ j) (hn : n < 4*j-2)
    (hpos : ∀ x < 4*j+3, ∀ y, 0 < y → (x,y) ∉ s)
    (htop : ∀ x ≤ 4*j+1, (x,0) ∈ s) :
    next (lower j n) (lowerBase s j ∪ history (lower j) n) = some (lower j (n+1)) := by
  have hnmod : (4*j-n)%4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases hm : (4*j-n)%4
  all_goals
    simp only [next,priority,lower,swap,hm]
    norm_num
    simp only [label_mod_two,up,left]
    split_ifs <;> first
      | omega
      | (simp (disch := omega) [Finset.mem_union, mem_lowerBase, mem_lower_history,
           hpos, htop, swap, *] at * <;>
         (try split_ifs) <;> (try simp_all) <;> omega)

lemma lower_run (s : Finset Square) (j : ℕ) (hj : 1 ≤ j)
    (hpos : ∀ x < 4*j+3, ∀ y, 0 < y → (x,y) ∉ s)
    (htop : ∀ x ≤ 4*j+1, (x,0) ∈ s) :
    ∀ n ≤ 4*j-2, advance^[n] (some (lower j 0, lowerBase s j ∪ {lower j 0})) =
      some (lower j n, lowerBase s j ∪ history (lower j) n) := by
  intro n
  induction n with
  | zero => intro _; simp [history_zero]
  | succ n ih =>
    intro hn
    rw [Function.iterate_succ_apply',ih (by omega)]
    simp [advance,nextSquare_eq,next_lower s j n hj (by omega) hpos htop,history_succ]

lemma priority_lower_entry (j : ℕ) :
    priority (4*j+1,3) = [(4*j+1,2),(4*j+2,3)] := by
  unfold priority
  rw [label_mod_two]
  split_ifs <;> simp_all [up,left] <;> omega

lemma start_lower (s : Finset Square) (j : ℕ) (hj : 1 ≤ j)
    (hgate : (4*j+3,1) ∈ s)
    (hpos : ∀ x < 4*j+3, ∀ y, 0 < y → (x,y) ∉ s) :
    Arrives (4*j+1,1) (sweepState s (4*j+3))
      (lower j 0) (lowerBase s j ∪ {lower j 0}) := by
  have he : 4*j+1+2=4*j+3 := by omega
  have hleft : (4*j+1-2,1) ∈ sweepState s (4*j+3) := by
    apply (mem_sweepState _ _ _ _).2
    exact Or.inr (Or.inr ⟨rfl,by omega⟩)
  have hright : (4*j+1+2,1) ∈ sweepState s (4*j+3) := by
    simp [he,mem_sweepState,hgate]
  have hdown : (4*j+1,3) ∉ sweepState s (4*j+3) := by
    simp (disch := omega) [mem_sweepState,hpos]
  have hleft' : (4*j-1,1) ∈ sweepState s (4*j+3) := by simpa using hleft
  have hnext : next (4*j+1,1) (sweepState s (4*j+3)) = some (4*j+1,3) := by
    simp [next,priority_row_one_odd (4*j+1) (by omega) (by omega),hleft',hright,hdown]
  have hnew : (4*j+1,2) ∉ lowerBase s j := by
    simp (disch := omega) [mem_lowerBase,hpos]
  have hsecond : next (4*j+1,3) (lowerBase s j) = some (4*j+1,2) := by
    simp [next,priority_lower_entry j,hnew]
  have hh := arrives_trans (arrives_of_next _ _ _ hnext) (arrives_of_next _ _ _ hsecond)
  simpa [lowerBase,lower_first,Finset.insert_comm] using hh

end OMA.P_oeis_a324275


/- LowerTail. -/

namespace OMA.P_oeis_a324275
open OMA.S_oeis_a324275

def lowerEnd (s : Finset Square) (j : ℕ) : Finset Square :=
  lowerBase s j ∪ history (lower j) (4*j-2)

lemma mem_lowerEnd (s : Finset Square) (j x y : ℕ) (hj : 1 ≤ j) :
    (x,y) ∈ lowerEnd s j ↔
      ((x=4*j+1 ∧ y=3) ∨ (x=0 ∧ y=2) ∨ (x,y) ∈ s ∨ (y=1 ∧ x<4*j+3)) ∨
      (y=2 ∧ ((2≤x ∧ x≤4*j-1) ∨ x=4*j+1)) := by
  simp only [lowerEnd,Finset.mem_union,mem_lowerBase,lower_history_final _ _ _ hj]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
lemma lower_tail_small (s : Finset Square)
    (hpos : ∀ x < 7, ∀ y, 0 < y → (x,y) ∉ s)
    (htop : ∀ x ≤ 5, (x,0) ∈ s) : Stops (2,2) (lowerEnd s 1) := by
  refine ⟨2,?_⟩
  simp (disch := omega) [Function.iterate_succ_apply,advance,nextSquare_eq,next,
    priority,label,up,left,List.find?,mem_lowerEnd s 1,hpos,htop]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
lemma lower_tail_large (s : Finset Square) (j : ℕ) (hj : 2 ≤ j)
    (hpos : ∀ x < 4*j+3, ∀ y, 0 < y → (x,y) ∉ s)
    (htop : ∀ x ≤ 4*j+1, (x,0) ∈ s) : Stops (2,2) (lowerEnd s j) := by
  refine ⟨12,?_⟩
  have hsmall : ∀ x ≤ 4, ∀ y, (x,y) ∈ lowerEnd s j ↔
      y=0 ∨ y=1 ∨ (y=2 ∧ (x=0 ∨ 2≤x)) := by
    intro x hx y
    rw [mem_lowerEnd s j x y (by omega)]
    by_cases hy : y=0
    · subst y
      simp (disch := omega) [htop]
    · have hn := hpos x (by omega) y (by omega)
      simp only [hn,false_or]
      omega
  simp (disch := omega) [Function.iterate_succ_apply,advance,nextSquare_eq,next,
    priority,label,up,left,List.find?,hsmall]

lemma occupied_gate_stops {s : Finset Square} (hs : Admissible s) (j : ℕ) (hj : 1 ≤ j)
    (hgate : (4*j+3,1) ∈ s) : Stops (4*j+1,1) (sweepState s (4*j+3)) := by
  have hpos : ∀ x < 4*j+3, ∀ y, 0 < y → (x,y) ∉ s := by
    intro x hx y hy hmem
    have hh := hs.2.2.2 (4*j+3) (by omega) (by omega) hgate (x,y) hmem hy
    omega
  have hg0 : (4*j+3,0) ∈ s := by
    have hh := hs.2.1 _ hgate
    rw [gate_to_top _ (by omega)] at hh
    exact hh
  have htop := top_interval hs j hg0
  have hstart := start_lower s j hj hgate hpos
  have hrun := lower_run s j hj hpos htop (4*j-2) le_rfl
  rw [lower_last j hj] at hrun
  have harr : Arrives (lower j 0) (lowerBase s j ∪ {lower j 0}) (2,2) (lowerEnd s j) :=
    ⟨4*j-2,hrun⟩
  apply stops_of_arrives (arrives_trans hstart harr)
  by_cases he : j=1
  · subst j
    exact lower_tail_small s hpos htop
  · exact lower_tail_large s j (by omega) hpos htop

end OMA.P_oeis_a324275


/- Infinite. -/

namespace OMA.P_oeis_a324275
open OMA.S_oeis_a324275

lemma expected_positive_row (n : ℕ) (hn : 1 < n) : 0 < (expectedSquare n).2 := by
  unfold expectedSquare
  have hr : (n-1)%4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases hm : (n-1)%4 <;> norm_num [hm] <;> omega

lemma entry_two_prefix_top {p : Square} {m : ℕ} (hm : FirstEntry p m)
    (he : fresh^[m] p = (1,0)) {i : ℕ} (hi : i < m) :
    0 < (fresh^[i] p).2 := by
  have hs := shift_first_entry hm i (by omega)
  have he' : fresh^[m-i] (fresh^[i] p) = (1,0) := by
    rw [← Function.iterate_add_apply, show m-i+i=m by omega, he]
  rw [entry_two_start hs he']
  exact expected_positive_row _ (by omega)

lemma entry_two_infinite {p : Square} {m : ℕ} (hm : FirstEntry p m)
    (he : fresh^[m] p = (1,0)) : InfinitePath p := by
  let s := history (fun n => fresh^[n] p) m
  let t := s.erase (1,0)
  have ht : ∀ x, (x,0) ∉ t := by
    intro x hx
    have hx' : (x,0) ≠ (1,0) ∧ (x,0) ∈ s := by simpa [t] using hx
    obtain ⟨i,hi,hie⟩ := (mem_history _ _ _).1 hx'.2
    by_cases him : i = m
    · rw [him, he] at hie
      exact hx'.1 hie.symm
    · have hh := entry_two_prefix_top hm he (by omega : i < m)
      rw [hie] at hh
      omega
  have hmem : (1,0) ∈ s := (mem_history _ _ _).2 ⟨m,le_rfl,he⟩
  have hset : t ∪ {ray 0} = s := by
    simpa [t, ray, swap, Finset.union_singleton] using Finset.insert_erase hmem
  have htrace := follows_fresh_prefix hm m (by omega)
  rw [he] at htrace
  have ha : Arrives p {p} (ray 0) (t ∪ {ray 0}) := by
    refine ⟨m,?_⟩
    rw [hset]
    exact htrace
  exact infinite_of_forever_arrival p (ray 0) _ ha (ray_forever t ht)

lemma expected_first_entry (m : ℕ) :
    FirstEntry (expectedSquare (m+1)) m ∧
      fresh^[m] (expectedSquare (m+1)) = (1,0) := by
  induction m with
  | zero => exact ⟨⟨by decide,by omega⟩,rfl⟩
  | succ m ih =>
    have hf : fresh (expectedSquare ((m+1)+1)) = expectedSquare (m+1) :=
      fresh_expected_succ (m+1) (by omega)
    constructor
    · constructor
      · rw [Function.iterate_succ_apply, hf]
        exact ih.1.1
      · intro k hk
        cases k with
        | zero =>
          intro he
          have hh := expected_positive_row ((m+1)+1) (by omega)
          have hy : (expectedSquare ((m+1)+1)).2 = 0 := by
            simp only [Function.iterate_zero_apply, core, Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with h | h | h | h <;> rw [h]
          omega
        | succ k =>
          rw [Function.iterate_succ_apply, hf]
          exact ih.1.2 k (by omega)
    · rw [Function.iterate_succ_apply, hf]
      exact ih.2

lemma expected_infinite (n : ℕ) (hn : 0 < n) : InfinitePath (expectedSquare n) := by
  have hh := expected_first_entry (n-1)
  have he : n-1+1=n := by omega
  rw [he] at hh
  exact entry_two_infinite hh.1 hh.2

end OMA.P_oeis_a324275


/- Classification. -/

namespace OMA.P_oeis_a324275
open OMA.S_oeis_a324275

lemma admissible_stops {s : Finset Square} (hs : Admissible s) : Stops (0,0) s := by
  obtain ⟨j,hj,hcrit,hbefore,hrow⟩ := least_gate hs
  have harr := sweep_to_gate hs j hj hrow (fun i hi => (hbefore i hi).2)
  change Arrives (0,0) s (4*j+1,1) (sweepState s (4*j+3)) at harr
  apply stops_of_arrives harr
  by_cases hgate : (4*j+3,1) ∈ s
  · exact occupied_gate_stops hs j hj hgate
  · have hnew : (4*j+3,0) ∉ s := hcrit.resolve_left hgate
    exact fresh_gate_stops hs j hj hgate hnew (hbefore (j-1) (by omega)).2

lemma entry_four_stops {p : Square} {m : ℕ} (hm : FirstEntry p m)
    (he : fresh^[m] p = (2,0)) : Stops p {p} := by
  have hc : fresh^[m+3] p = (0,0) := by
    rw [Nat.add_comm m 3,Function.iterate_add_apply,he]
    decide
  have hh := follows_fresh_to_cycle hm
  rw [hc] at hh
  exact stops_of_arrives ⟨m+3,hh⟩ (admissible_stops (entry_four_admissible hm he))

theorem infinite_classification (p : Square) :
    InfinitePath p ↔ ∃ n, 0 < n ∧ p = expectedSquare n := by
  constructor
  · intro hi
    obtain ⟨m,hm⟩ := first_entry_exists p
    have he := hm.1
    simp only [core,Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with he | he | he | he
    · have hp := (entry_origin_is_start hm he).2
      subst p
      exact (not_infinite_of_stops origin_stops hi).elim
    · exact (not_infinite_of_stops (entry_four_stops hm he) hi).elim
    · exact (not_infinite_of_stops (entry_seven_stops hm he) hi).elim
    · exact ⟨m+1,by omega,entry_two_start hm he⟩
  · rintro ⟨n,hn,rfl⟩
    exact expected_infinite n hn

end OMA.P_oeis_a324275


/- FormulaBasic. -/

namespace OMA.P_oeis_a324275
open OMA.S_oeis_a324275

def candidate (n : ℕ) : ℕ := if n=0 then 0 else label (expectedSquare n)

lemma label_block_one (k : ℕ) : label (expectedSquare (4*k+1)) = 18*k^2+14*k+2 := by
  rw [expected_block_one]
  unfold label
  have he : (k+1+5*k)*(k+1+5*k+1)=2*(18*k^2+9*k+1) := by ring
  rw [he]
  norm_num; ring

lemma label_block_two (k : ℕ) : label (expectedSquare (4*k+2)) = 18*k^2+26*k+9 := by
  rw [expected_block_two]
  unfold label
  have he : (k+1+(5*k+2))*(k+1+(5*k+2)+1)=2*(18*k^2+21*k+6) := by ring
  rw [he]
  norm_num; ring

lemma label_block_three (k : ℕ) : label (expectedSquare (4*k+3)) = 18*k^2+32*k+14 := by
  rw [expected_block_three]
  unfold label
  have he : (k+1+(5*k+3))*(k+1+(5*k+3)+1)=2*(18*k^2+27*k+10) := by ring
  rw [he]
  norm_num; ring

lemma label_block_four (k : ℕ) : label (expectedSquare (4*k+4)) = 18*k^2+44*k+27 := by
  rw [expected_block_four]
  unfold label
  have he : (k+1+(5*k+5))*(k+1+(5*k+5)+1)=2*(18*k^2+39*k+21) := by ring
  rw [he]
  norm_num; ring

lemma candidate_block_one (k : ℕ) : candidate (4*k+1) = 18*k^2+14*k+2 := by
  simp [candidate,label_block_one]

lemma candidate_block_two (k : ℕ) : candidate (4*k+2) = 18*k^2+26*k+9 := by
  simp [candidate,label_block_two]

lemma candidate_block_three (k : ℕ) : candidate (4*k+3) = 18*k^2+32*k+14 := by
  simp [candidate,label_block_three]

lemma candidate_block_four (k : ℕ) : candidate (4*k+4) = 18*k^2+44*k+27 := by
  simp [candidate,label_block_four]

lemma candidate_strictMono : StrictMono (fun n => candidate (n+1)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  generalize hk : n/4 = k
  have hr : n%4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases hm : n%4
  · have he : n=4*k := by omega
    rw [he]
    simp only [Nat.add_assoc,show 1+1=2 from rfl,candidate_block_one,candidate_block_two]
    omega
  · have he : n=4*k+1 := by omega
    rw [he]
    simp only [Nat.add_assoc,show 1+1=2 from rfl,show 1+2=3 from rfl,
      candidate_block_two,candidate_block_three]
    omega
  · have he : n=4*k+2 := by omega
    rw [he]
    simp only [Nat.add_assoc,show 2+1=3 from rfl,show 3+1=4 from rfl,
      candidate_block_three,candidate_block_four]
    omega
  · have he : n=4*k+3 := by omega
    rw [he]
    have he' : 4*k+3+1+1=4*(k+1)+1 := by omega
    rw [he',show 4*k+3+1=4*k+4 by omega,candidate_block_four,candidate_block_one]
    nlinarith

lemma candidate_formula (n : ℕ) (hn : 0 < n) :
    16 * (candidate n : ℚ) =
      5 + 7 * (-1)^n + phase n + (26 + 6 * (-1)^n) * n + 18 * (n : ℚ)^2 := by
  generalize hk : (n-1)/4 = k
  have hr : (n-1)%4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases hm : (n-1)%4
  · have he : n=4*k+1 := by omega
    rw [he,candidate_block_one]
    norm_num [phase,pow_add,pow_mul,Nat.add_mod,Nat.mul_mod]
    ring
  · have he : n=4*k+2 := by omega
    rw [he,candidate_block_two]
    norm_num [phase,pow_add,pow_mul,Nat.add_mod,Nat.mul_mod]
    ring
  · have he : n=4*k+3 := by omega
    rw [he,candidate_block_three]
    norm_num [phase,pow_add,pow_mul,Nat.add_mod,Nat.mul_mod]
    ring
  · have he : n=4*k+4 := by omega
    rw [he,candidate_block_four]
    norm_num [phase,pow_add,pow_mul,Nat.add_mod,Nat.mul_mod]
    ring

end OMA.P_oeis_a324275


/- Labels. -/

namespace OMA.P_oeis_a324275
open OMA.S_oeis_a324275

lemma label_lt_of_diagonal_lt (x y u v : ℕ) (h : x+y < u+v) :
    label (x,y) < label (u,v) := by
  have hm : (x+y+1)*(x+y+2) ≤ (u+v)*(u+v+1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hd := Nat.mod_add_div ((x+y)*(x+y+1)) 2
  have hd' := Nat.mod_add_div ((u+v)*(u+v+1)) 2
  have hr := Nat.mod_lt ((u+v)*(u+v+1)) (by decide : 0 < 2)
  have hb : (u+v)*(u+v+1) ≤ 2*((u+v)*(u+v+1)/2)+1 := by omega
  have ha : 2*((x+y)*(x+y+1)/2) ≤ (x+y)*(x+y+1) := by omega
  unfold label
  dsimp only
  nlinarith only [hm,hb,ha,Nat.zero_le x,Nat.zero_le v]

lemma label_injective : Function.Injective label := by
  rintro ⟨x,y⟩ ⟨u,v⟩ he
  have hd : x+y=u+v := by
    rcases lt_trichotomy (x+y) (u+v) with h | h | h
    · have := label_lt_of_diagonal_lt x y u v h
      omega
    · exact h
    · have := label_lt_of_diagonal_lt u v x y h
      omega
  simp only [label,hd] at he
  have hy : y=v := by omega
  have hx : x=u := by omega
  exact Prod.ext hx hy

end OMA.P_oeis_a324275


/- Sequence. -/

namespace OMA.P_oeis_a324275
open OMA.S_oeis_a324275

lemma infiniteLabel_iff (m : ℕ) :
    infiniteLabel m ↔ m ∈ Set.range (fun n => candidate (n+1)) := by
  constructor
  · rintro ⟨p,hp,hi⟩
    obtain ⟨n,hn,rfl⟩ := (infinite_classification p).1 hi
    refine ⟨n-1,?_⟩
    simpa [candidate,show n-1+1=n by omega,show n≠0 by omega] using hp
  · rintro ⟨n,rfl⟩
    exact ⟨expectedSquare (n+1),by simp [candidate],expected_infinite _ (by omega)⟩

lemma infiniteLabels : Set.Infinite (Set.ofPred infiniteLabel) := by
  have he : Set.ofPred infiniteLabel = Set.range (fun n => candidate (n+1)) := by
    ext m
    exact infiniteLabel_iff m
  rw [he]
  exact Set.infinite_range_of_injective candidate_strictMono.injective

lemma nth_infiniteLabel (n : ℕ) : Nat.nth infiniteLabel n = candidate (n+1) := by
  symm
  apply Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn
      (fun n => candidate (n+1))
  · intro m hm
    obtain ⟨k,hk⟩ := (infiniteLabel_iff m).1 hm
    exact ⟨k,fun hf => (infiniteLabels hf).elim,hk⟩
  · intro k _
    exact (infiniteLabel_iff _).2 ⟨k,rfl⟩
  · exact candidate_strictMono.strictMonoOn _
  · intro hf
    exact (infiniteLabels hf).elim

lemma a_eq_candidate (n : ℕ) : a n = candidate n := by
  by_cases hn : n=0
  · simp [a,candidate,hn]
  · rw [a,if_neg hn,nth_infiniteLabel,show n-1+1=n by omega]

lemma expected_reverse_prefix (n k : ℕ) (hn : 0 < n) (hk : k < n) :
    position (expectedSquare n) k = some (expectedSquare (n-k)) := by
  have hh := expected_first_entry (n-1)
  rw [show n-1+1=n by omega] at hh
  have hs := shift_first_entry hh.1 k (by omega)
  have he : fresh^[n-1-k] (fresh^[k] (expectedSquare n)) = (1,0) := by
    rw [← Function.iterate_add_apply,show n-1-k+k=n-1 by omega]
    exact hh.2
  have hpoint := entry_two_start hs he
  rw [show n-1-k+1=n-k by omega] at hpoint
  simp only [position,follows_fresh_prefix hh.1 k (by omega),Option.map_some,hpoint]

lemma reverse_prefix (n : ℕ) (hn : 0 < n) (p : Square) (hp : label p = a n)
    (k : ℕ) (hk : k < n) : (position p k).map label = some (a (n-k)) := by
  have he : p=expectedSquare n := by
    apply label_injective
    simpa [a_eq_candidate,candidate,show n≠0 by omega] using hp
  rw [he,expected_reverse_prefix n k hn hk,a_eq_candidate]
  simp [candidate,show n-k≠0 by omega]

end OMA.P_oeis_a324275


/- Recurrence. -/

namespace OMA.P_oeis_a324275
open OMA.S_oeis_a324275

lemma candidate_recurrence (n : ℕ) (hn : 7 < n) :
    (candidate n : ℤ) =
      candidate (n-1) + candidate (n-2) - candidate (n-3) + candidate (n-4) -
        candidate (n-5) - candidate (n-6) + candidate (n-7) := by
  by_cases he8 : n=8
  · subst n
    decide
  generalize hk : (n-1)/4 = k
  have hk2 : 2 ≤ k := by omega
  have hr : (n-1)%4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases hm : (n-1)%4
  · have he : n=4*k+1 := by omega
    rw [he]
    have e1 : 4*k+1-1=4*(k-1)+4 := by omega
    have e2 : 4*k+1-2=4*(k-1)+3 := by omega
    have e3 : 4*k+1-3=4*(k-1)+2 := by omega
    have e4 : 4*k+1-4=4*(k-1)+1 := by omega
    have e5 : 4*k+1-5=4*(k-2)+4 := by omega
    have e6 : 4*k+1-6=4*(k-2)+3 := by omega
    have e7 : 4*k+1-7=4*(k-2)+2 := by omega
    rw [e1,e2,e3,e4,e5,e6,e7]
    simp only [candidate_block_one,candidate_block_two,candidate_block_three,candidate_block_four]
    push_cast [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_sub (by omega : 2 ≤ k)]
    ring
  · have he : n=4*k+2 := by omega
    rw [he]
    have e1 : 4*k+2-1=4*k+1 := by omega
    have e2 : 4*k+2-2=4*(k-1)+4 := by omega
    have e3 : 4*k+2-3=4*(k-1)+3 := by omega
    have e4 : 4*k+2-4=4*(k-1)+2 := by omega
    have e5 : 4*k+2-5=4*(k-1)+1 := by omega
    have e6 : 4*k+2-6=4*(k-2)+4 := by omega
    have e7 : 4*k+2-7=4*(k-2)+3 := by omega
    rw [e1,e2,e3,e4,e5,e6,e7]
    simp only [candidate_block_one,candidate_block_two,candidate_block_three,candidate_block_four]
    push_cast [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_sub (by omega : 2 ≤ k)]
    ring
  · have he : n=4*k+3 := by omega
    rw [he]
    have e1 : 4*k+3-1=4*k+2 := by omega
    have e2 : 4*k+3-2=4*k+1 := by omega
    have e3 : 4*k+3-3=4*(k-1)+4 := by omega
    have e4 : 4*k+3-4=4*(k-1)+3 := by omega
    have e5 : 4*k+3-5=4*(k-1)+2 := by omega
    have e6 : 4*k+3-6=4*(k-1)+1 := by omega
    have e7 : 4*k+3-7=4*(k-2)+4 := by omega
    rw [e1,e2,e3,e4,e5,e6,e7]
    simp only [candidate_block_one,candidate_block_two,candidate_block_three,candidate_block_four]
    push_cast [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_sub (by omega : 2 ≤ k)]
    ring
  · have he : n=4*k+4 := by omega
    rw [he]
    have e1 : 4*k+4-1=4*k+3 := by omega
    have e2 : 4*k+4-2=4*k+2 := by omega
    have e3 : 4*k+4-3=4*k+1 := by omega
    have e4 : 4*k+4-4=4*(k-1)+4 := by omega
    have e5 : 4*k+4-5=4*(k-1)+3 := by omega
    have e6 : 4*k+4-6=4*(k-1)+2 := by omega
    have e7 : 4*k+4-7=4*(k-1)+1 := by omega
    rw [e1,e2,e3,e4,e5,e6,e7]
    simp only [candidate_block_one,candidate_block_two,candidate_block_three,candidate_block_four]
    push_cast [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_sub (by omega : 2 ≤ k)]
    ring

end OMA.P_oeis_a324275


/- Generating. -/

namespace OMA.P_oeis_a324275
open OMA.S_oeis_a324275

lemma candidate_generating_function :
    let X : PowerSeries ℚ := PowerSeries.X
    (1-X)^3*(1+X)^2*(1+X^2)*(PowerSeries.mk fun n => (candidate n : ℚ)) =
      X*(2+7*X+3*X^2+6*X^3-X^5+X^6) := by
  dsimp only
  let X : PowerSeries ℚ := PowerSeries.X
  let A : PowerSeries ℚ := PowerSeries.mk fun n => (candidate n : ℚ)
  change (1-X)^3*(1+X)^2*(1+X^2)*A = X*(2+7*X+3*X^2+6*X^3-X^5+X^6)
  have he : (1-X)^3*(1+X)^2*(1+X^2)*A =
      A-X^1*A-X^2*A+X^3*A-X^4*A+X^5*A+X^6*A-X^7*A := by ring
  have hr : X*(2+7*X+3*X^2+6*X^3-X^5+X^6) =
      PowerSeries.C 2*X^1+PowerSeries.C 7*X^2+PowerSeries.C 3*X^3+
        PowerSeries.C 6*X^4-X^6+X^7 := by
    simp only [map_ofNat]
    ring
  rw [he,hr]
  ext n
  dsimp only [X,A]
  simp only [map_add,map_sub,PowerSeries.coeff_X_pow_mul',PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow,PowerSeries.coeff_mk]
  by_cases hn : 7 < n
  · simp only [if_pos (by omega : 1≤n),if_pos (by omega : 2≤n),
      if_pos (by omega : 3≤n),if_pos (by omega : 4≤n),if_pos (by omega : 5≤n),
      if_pos (by omega : 6≤n),if_pos (by omega : 7≤n),
      if_neg (by omega : n≠1),if_neg (by omega : n≠2),if_neg (by omega : n≠3),
      if_neg (by omega : n≠4),if_neg (by omega : n≠6),if_neg (by omega : n≠7),
      mul_zero,add_zero,sub_zero]
    have hq : (candidate n : ℚ) =
        candidate (n-1)+candidate (n-2)-candidate (n-3)+candidate (n-4)-
          candidate (n-5)-candidate (n-6)+candidate (n-7) := by
      exact_mod_cast candidate_recurrence n hn
    linarith
  · have hsmall : n≤7 := by omega
    interval_cases n <;> norm_num [candidate,expectedSquare,label]

end OMA.P_oeis_a324275


/- Solution. -/

theorem OMA.solution : type_of% @OMA.S_oeis_a324275.main := by
  refine ⟨OMA.P_oeis_a324275.infinite_classification,OMA.P_oeis_a324275.reverse_prefix,?_,?_,?_⟩
  · intro n hn
    rw [OMA.P_oeis_a324275.a_eq_candidate]
    exact OMA.P_oeis_a324275.candidate_formula n hn
  · simpa only [OMA.S_oeis_a324275.series,OMA.P_oeis_a324275.a_eq_candidate] using
      OMA.P_oeis_a324275.candidate_generating_function
  · intro n hn
    simp only [OMA.P_oeis_a324275.a_eq_candidate]
    exact OMA.P_oeis_a324275.candidate_recurrence n hn
