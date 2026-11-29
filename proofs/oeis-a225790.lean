import OMAStatements.S_oeis_a225790

namespace Proof_S_oeis_a225790

open Equiv Equiv.Perm
open OMA.S_oeis_a225790 (colFlip rowFlip)

private abbrev Block (n : ℕ) := Fin n × Fin n
private abbrev Tile := Bool × Bool
private abbrev BlockPerm (n : ℕ) := Block n → Perm Tile

-- A coordinate consists of its reflected pair and a choice of side.
private def coord (n : ℕ) (p : Fin n × Bool) : Fin (2 * n) :=
  let lo := Fin.castLE (by omega : n ≤ 2 * n) p.1
  if p.2 then lo.rev else lo

private theorem coord_injective (n : ℕ) : Function.Injective (coord n) := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have hv := congrArg Fin.val h
  have hi := i.isLt
  have hj := j.isLt
  cases b <;> cases c <;> simp [coord, Fin.val_rev] at hv <;>
    first | exact congrArg (fun t => (t, _)) (Fin.ext (by omega)) | omega

private theorem coord_surjective (n : ℕ) : Function.Surjective (coord n) := by
  intro i
  have hi := i.isLt
  by_cases h : i.val < n
  · exact ⟨(⟨i.val, h⟩, false), Fin.ext rfl⟩
  · have hr : i.rev.val < n := by simp only [Fin.val_rev]; omega
    exact ⟨(⟨i.rev.val, hr⟩, true), Fin.rev_injective (Fin.ext (by simp [coord]))⟩

private theorem coord_not (n : ℕ) (i : Fin n) (b : Bool) :
    coord n (i, !b) = (coord n (i, b)).rev := by
  cases b <;> simp [coord]

private noncomputable def board (n : ℕ) :
    (Block n × Tile) ≃ (Fin (2 * n) × Fin (2 * n)) :=
  let e := Equiv.ofBijective (coord n) ⟨coord_injective n, coord_surjective n⟩
  (Equiv.prodProdProdComm _ _ _ _).trans (Equiv.prodCongr e e)

private def blockAction (n : ℕ) : BlockPerm n →* Perm (Block n × Tile) where
  toFun f :=
    { toFun := fun p => (p.1, f p.1 p.2)
      invFun := fun p => (p.1, (f p.1).symm p.2)
      left_inv := by rintro ⟨k, t⟩; simp
      right_inv := by rintro ⟨k, t⟩; simp }
  map_one' := by ext p <;> rfl
  map_mul' _ _ := by ext p <;> rfl

private noncomputable def embed (n : ℕ) : BlockPerm n →* Perm (Fin (2 * n) × Fin (2 * n)) :=
  (board n).permCongrHom.toMonoidHom.comp (blockAction n)

private theorem embed_apply (n : ℕ) (f : BlockPerm n) (k : Block n) (t : Tile) :
    embed n f (board n (k, t)) = board n (k, f k t) := by
  change board n (blockAction n f ((board n).symm (board n (k, t)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem embed_injective (n : ℕ) : Function.Injective (embed n) := by
  intro f g h
  funext k
  apply Equiv.ext
  intro t
  have h' := congrArg (fun p : Perm (Fin (2 * n) × Fin (2 * n)) => p (board n (k, t))) h
  rw [embed_apply, embed_apply] at h'
  exact congrArg Prod.snd ((board n).injective h')

private def rowEdge (b : Bool) : Perm Tile := Equiv.swap (b, false) (b, true)
private def colEdge (b : Bool) : Perm Tile := Equiv.swap (false, b) (true, b)

private theorem rowEdge_apply (b x y : Bool) :
    rowEdge b (x, y) = (x, if x = b then !y else y) := by
  cases b <;> cases x <;> cases y <;> rfl

private theorem colEdge_apply (b x y : Bool) :
    colEdge b (x, y) = (if y = b then !x else x, y) := by
  cases b <;> cases x <;> cases y <;> rfl

private def row {n : ℕ} (i : Fin n) (b : Bool) : BlockPerm n :=
  fun k => if k.1 = i then rowEdge b else 1

private def col {n : ℕ} (j : Fin n) (b : Bool) : BlockPerm n :=
  fun k => if k.2 = j then colEdge b else 1

private theorem embed_row {n : ℕ} (i : Fin n) (b : Bool) :
    embed n (row i b) = rowFlip (2 * n) (coord n (i, b)) := by
  apply Equiv.ext
  intro p
  obtain ⟨⟨⟨x, y⟩, ⟨s, t⟩⟩, rfl⟩ := (board n).surjective p
  rw [embed_apply]
  change (coord n (x, (row i b (x, y) (s, t)).1),
      coord n (y, (row i b (x, y) (s, t)).2)) =
    (if coord n (x, s) = coord n (i, b) then (coord n (x, s), (coord n (y, t)).rev)
      else (coord n (x, s), coord n (y, t)))
  have h : coord n (x, s) = coord n (i, b) ↔ x = i ∧ s = b := by
    rw [(coord_injective n).eq_iff, Prod.mk.injEq]
  simp only [h]
  by_cases hx : x = i <;> by_cases hs : s = b <;>
    simp [row, rowEdge_apply, hx, hs, coord_not]

private theorem embed_col {n : ℕ} (j : Fin n) (b : Bool) :
    embed n (col j b) = colFlip (2 * n) (coord n (j, b)) := by
  apply Equiv.ext
  intro p
  obtain ⟨⟨⟨x, y⟩, ⟨s, t⟩⟩, rfl⟩ := (board n).surjective p
  rw [embed_apply]
  change (coord n (x, (col j b (x, y) (s, t)).1),
      coord n (y, (col j b (x, y) (s, t)).2)) =
    (if coord n (y, t) = coord n (j, b) then ((coord n (x, s)).rev, coord n (y, t))
      else (coord n (x, s), coord n (y, t)))
  have h : coord n (y, t) = coord n (j, b) ↔ y = j ∧ t = b := by
    rw [(coord_injective n).eq_iff, Prod.mk.injEq]
  simp only [h]
  by_cases hy : y = j <;> by_cases ht : t = b <;>
    simp [col, colEdge_apply, hy, ht, coord_not]

private def moves (n : ℕ) : Subgroup (BlockPerm n) :=
  Subgroup.closure (Set.range (fun p : Fin n × Bool => col p.1 p.2) ∪
    Set.range (fun p : Fin n × Bool => row p.1 p.2))

private theorem row_mem {n : ℕ} (i : Fin n) (b : Bool) : row i b ∈ moves n :=
  Subgroup.subset_closure (Or.inr ⟨(i, b), rfl⟩)

private theorem col_mem {n : ℕ} (j : Fin n) (b : Bool) : col j b ∈ moves n :=
  Subgroup.subset_closure (Or.inl ⟨(j, b), rfl⟩)

private theorem card_moves (n : ℕ) : OMA.S_oeis_a225790.a (2 * n) = Nat.card (moves n) := by
  have hc : embed n '' Set.range (fun p : Fin n × Bool => col p.1 p.2) =
      Set.range (colFlip (2 * n)) := by
    rw [← Set.range_comp]
    change Set.range (fun p : Fin n × Bool => embed n (col p.1 p.2)) = _
    simp only [embed_col]
    exact (coord_surjective n).range_comp (colFlip (2 * n))
  have hr : embed n '' Set.range (fun p : Fin n × Bool => row p.1 p.2) =
      Set.range (rowFlip (2 * n)) := by
    rw [← Set.range_comp]
    change Set.range (fun p : Fin n × Bool => embed n (row p.1 p.2)) = _
    simp only [embed_row]
    exact (coord_surjective n).range_comp (rowFlip (2 * n))
  have h : (moves n).map (embed n) =
      Subgroup.closure (Set.range (colFlip (2 * n)) ∪ Set.range (rowFlip (2 * n))) := by
    rw [moves, MonoidHom.map_closure, Set.image_union, hc, hr]
  unfold OMA.S_oeis_a225790.a
  rw [← h]
  exact Nat.card_congr (Subgroup.equivMapOfInjective (moves n) (embed n) (embed_injective n)).toEquiv.symm

-- Squared products of a row and a column move have just one active block.
private def localCycle (b : Bool) : Perm Tile := (rowEdge false * colEdge b) ^ 2

private theorem localCycle_mem {n : ℕ} (i j : Fin n) (b : Bool) :
    (Pi.mulSingle (i, j) (localCycle b) : BlockPerm n) ∈ moves n := by
  have h : (row i false * col j b) ^ 2 = (Pi.mulSingle (i, j) (localCycle b) : BlockPerm n) := by
    funext k
    obtain ⟨x, y⟩ := k
    by_cases hx : x = i <;> by_cases hy : y = j <;>
      simp [row, col, rowEdge, colEdge, hx, hy, localCycle, Pi.mulSingle_apply,
        pow_two, Pi.mul_apply, Pi.pow_apply]
  rw [← h]
  exact (moves n).pow_mem ((moves n).mul_mem (row_mem i false) (col_mem j b)) 2

-- The two local cycles generate the even permutations of a block.
set_option maxHeartbeats 2000000 in
private theorem even_word : ∀ p : Perm Tile, p.sign = 1 →
    ∃ i : Fin 3, ∃ j : Fin 2, ∃ k : Fin 3,
      p = localCycle false ^ (i : ℕ) * localCycle true ^ (j : ℕ) *
        localCycle false ^ (k : ℕ) := by decide

private theorem all_even_mem {n : ℕ} (f : BlockPerm n) (h : ∀ k, (f k).sign = 1) :
    f ∈ moves n := by
  apply Subgroup.pi_mem_of_mulSingle_mem
  rintro ⟨i, j⟩
  obtain ⟨u, v, w, hp⟩ := even_word (f (i, j)) (h (i, j))
  rw [hp, Pi.mulSingle_mul, Pi.mulSingle_mul, Pi.mulSingle_pow, Pi.mulSingle_pow,
    Pi.mulSingle_pow]
  exact (moves n).mul_mem
    ((moves n).mul_mem ((moves n).pow_mem (localCycle_mem i j false) _)
      ((moves n).pow_mem (localCycle_mem i j true) _))
    ((moves n).pow_mem (localCycle_mem i j false) _)

private def signs (n : ℕ) : BlockPerm n →* (Block n → ℤˣ) where
  toFun f k := (f k).sign
  map_one' := by funext k; exact map_one Equiv.Perm.sign
  map_mul' f g := by funext k; exact map_mul Equiv.Perm.sign (f k) (g k)

private def moveSigns (n : ℕ) : moves n →* (Block n → ℤˣ) :=
  (signs n).comp (moves n).subtype

private def evenEquiv (n : ℕ) : (moveSigns n).ker ≃ (Block n → alternatingGroup Tile) where
  toFun g k := ⟨g.1.1 k, mem_alternatingGroup.mpr (congrFun (MonoidHom.mem_ker.mp g.2) k)⟩
  invFun g :=
    let f : BlockPerm n := fun k => (g k).1
    have hf : ∀ k, (f k).sign = 1 := fun k => mem_alternatingGroup.mp (g k).2
    ⟨⟨f, all_even_mem f hf⟩, MonoidHom.mem_ker.mpr (funext hf)⟩
  left_inv := by intro g; rfl
  right_inv := by intro g; rfl

private theorem card_even (n : ℕ) : Nat.card (moveSigns n).ker = 12 ^ (n ^ 2) := by
  have ht : Nat.card Tile = 4 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool]
  rw [Nat.card_congr (evenEquiv n), Nat.card_fun, nat_card_alternatingGroup, ht,
    Nat.card_prod, Nat.card_fin, pow_two n, show Nat.factorial 4 / 2 = 12 by decide]

private theorem sign_row {n : ℕ} (i : Fin n) (b : Bool) (k : Block n) :
    signs n (row i b) k = (Pi.mulSingle i (-1 : ℤˣ) : Fin n → ℤˣ) k.1 := by
  change (row i b k).sign = _
  by_cases h : k.1 = i <;> simp [row, rowEdge, h]

private theorem sign_col {n : ℕ} (j : Fin n) (b : Bool) (k : Block n) :
    signs n (col j b) k = (Pi.mulSingle j (-1 : ℤˣ) : Fin n → ℤˣ) k.2 := by
  change (col j b k).sign = _
  by_cases h : k.2 = j <;> simp [col, colEdge, h]

private abbrev SignParameters {n : ℕ} (j₀ : Fin n) :=
  (Fin n → ℤˣ) × ({j : Fin n // j ≠ j₀} → ℤˣ)

-- Fix the column factor at j₀ to obtain unique row and column factors.
private def pattern {n : ℕ} (j₀ : Fin n) : SignParameters j₀ →* (Block n → ℤˣ) where
  toFun p k := p.1 k.1 * if h : k.2 = j₀ then 1 else p.2 ⟨k.2, h⟩
  map_one' := by
    funext k
    by_cases h : k.2 = j₀ <;> simp [h]
  map_mul' p q := by
    funext k
    by_cases h : k.2 = j₀ <;> simp [h, mul_mul_mul_comm]

private theorem pattern_injective {n : ℕ} (j₀ : Fin n) : Function.Injective (pattern j₀) := by
  rintro ⟨r, c⟩ ⟨r', c'⟩ h
  have hr : r = r' := funext fun i => by simpa [pattern] using congrFun h (i, j₀)
  subst r'
  apply congrArg (Prod.mk r)
  funext j
  simpa [pattern, j.2] using congrFun h (j₀, j.1)

private theorem range_le_pattern {n : ℕ} (j₀ : Fin n) :
    (moveSigns n).range ≤ (pattern j₀).range := by
  have hle : moves n ≤ (pattern j₀).range.comap (signs n) := by
    apply (Subgroup.closure_le _).mpr
    rintro _ (⟨⟨j, b⟩, rfl⟩ | ⟨⟨i, b⟩, rfl⟩)
    · change signs n (col j b) ∈ (pattern j₀).range
      by_cases h : j = j₀
      · subst j
        refine ⟨(fun _ => -1, fun _ => -1), ?_⟩
        funext k
        rw [sign_col]
        by_cases hk : k.2 = j₀ <;> simp [pattern, hk]
      · refine ⟨(1, Pi.mulSingle ⟨j, h⟩ (-1)), ?_⟩
        funext k
        rw [sign_col]
        by_cases hk : k.2 = j₀
        · simp [pattern, hk, Ne.symm h]
        · simp [pattern, Pi.mulSingle_apply, hk, Subtype.ext_iff]
    · change signs n (row i b) ∈ (pattern j₀).range
      refine ⟨(Pi.mulSingle i (-1), 1), ?_⟩
      funext k
      rw [sign_row]
      by_cases hk : k.2 = j₀ <;> simp [pattern, hk]
  rintro _ ⟨f, rfl⟩
  exact hle f.2

private theorem pattern_le_range {n : ℕ} (j₀ : Fin n) :
    (pattern j₀).range ≤ (moveSigns n).range := by
  have hr (r : Fin n → ℤˣ) : pattern j₀ (r, 1) ∈ (moveSigns n).range := by
    change r ∈ (moveSigns n).range.comap ((pattern j₀).comp (MonoidHom.inl _ _))
    apply Subgroup.pi_mem_of_mulSingle_mem
    intro i
    rcases Int.units_eq_one_or (r i) with h | h
    · rw [h, Pi.mulSingle_one]
      exact Subgroup.one_mem _
    · rw [h]
      refine ⟨⟨row i false, row_mem i false⟩, ?_⟩
      funext k
      change signs n (row i false) k = pattern j₀ (Pi.mulSingle i (-1), 1) k
      rw [sign_row]
      by_cases hk : k.2 = j₀ <;> simp [pattern, hk]
  have hc (c : {j : Fin n // j ≠ j₀} → ℤˣ) : pattern j₀ (1, c) ∈ (moveSigns n).range := by
    change c ∈ (moveSigns n).range.comap ((pattern j₀).comp (MonoidHom.inr _ _))
    apply Subgroup.pi_mem_of_mulSingle_mem
    intro j
    rcases Int.units_eq_one_or (c j) with h | h
    · rw [h, Pi.mulSingle_one]
      exact Subgroup.one_mem _
    · rw [h]
      refine ⟨⟨col j.1 false, col_mem j.1 false⟩, ?_⟩
      funext k
      change signs n (col j.1 false) k = pattern j₀ (1, Pi.mulSingle j (-1)) k
      rw [sign_col]
      by_cases hk : k.2 = j₀
      · simp [pattern, hk, Ne.symm j.2]
      · simp [pattern, Pi.mulSingle_apply, hk, Subtype.ext_iff]
  rintro _ ⟨⟨r, c⟩, rfl⟩
  have h := (moveSigns n).range.mul_mem (hr r) (hc c)
  rw [← map_mul] at h
  simpa using h

private theorem card_signs {n : ℕ} (j₀ : Fin n) :
    Nat.card (moveSigns n).range = 2 ^ (2 * n - 1) := by
  have h := le_antisymm (range_le_pattern j₀) (pattern_le_range j₀)
  rw [h, ← Nat.card_congr ((pattern j₀).ofInjective (pattern_injective j₀)).toEquiv,
    Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fin]
  have hc : Nat.card {j : Fin n // j ≠ j₀} = n - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_subtype_eq]
  rw [hc, Nat.card_eq_fintype_card (α := ℤˣ), Fintype.card_units_int, ← pow_add]
  congr 1
  omega

theorem order_formula (n : ℕ) (hn : 1 ≤ n) :
    OMA.S_oeis_a225790.a (2 * n) = 2 ^ (2 * n ^ 2 + 2 * n - 1) * 3 ^ (n ^ 2) := by
  let j₀ : Fin n := ⟨0, hn⟩
  rw [card_moves, ← (moveSigns n).ker.card_mul_index, Subgroup.index_ker,
    card_even, card_signs j₀, show (12 : ℕ) = 2 ^ 2 * 3 by decide, mul_pow, ← pow_mul]
  calc
    2 ^ (2 * n ^ 2) * 3 ^ (n ^ 2) * 2 ^ (2 * n - 1) =
        (2 ^ (2 * n ^ 2) * 2 ^ (2 * n - 1)) * 3 ^ (n ^ 2) := by ac_rfl
    _ = _ := by
      rw [← pow_add]
      congr 2
      omega

end Proof_S_oeis_a225790

theorem OMA.solution : type_of% @OMA.S_oeis_a225790.main := by
  exact Proof_S_oeis_a225790.order_formula
