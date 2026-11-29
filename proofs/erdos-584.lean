import OMAStatements.S_erdos_584
import Mathlib

-- Credit: @jsnider3

namespace OMAerdos584

open OMA.S_erdos_584

abbrev Vertex (K : Type*) := Bool × K × K

def graph (K : Type*) [Field K] : SimpleGraph (Vertex K) where
  Adj a b := a.1 ≠ b.1 ∧ a.2.2 + b.2.2 = a.2.1 * b.2.1
  symm := ⟨fun a b h => ⟨h.1.symm, by rw [add_comm, mul_comm]; exact h.2⟩⟩
  loopless := ⟨fun a h => h.1 rfl⟩

lemma square {K : Type*} [Field K] {a b c d : Vertex K}
    (hab : (graph K).Adj a b) (hcb : (graph K).Adj c b)
    (had : (graph K).Adj a d) (hcd : (graph K).Adj c d) :
    a = c ∨ b = d := by
  obtain ⟨ta, xa, ya⟩ := a
  obtain ⟨tb, xb, yb⟩ := b
  obtain ⟨tc, xc, yc⟩ := c
  obtain ⟨td, xd, yd⟩ := d
  simp only [graph] at *
  have hz : (xa - xc) * (xb - xd) = 0 := by
    linear_combination -hab.2 + hcb.2 + had.2 - hcd.2
  rcases mul_eq_zero.mp hz with h | h
  · obtain rfl := sub_eq_zero.mp h
    obtain rfl : ya = yc := add_right_cancel (hab.2.trans hcb.2.symm)
    left
    cases ta <;> cases tb <;> cases tc <;> simp_all
  · obtain rfl := sub_eq_zero.mp h
    obtain rfl : yb = yd := add_left_cancel (hab.2.trans had.2.symm)
    right
    cases tb <;> cases ta <;> cases td <;> simp_all

lemma small {K V : Type*} [Field K] [Finite V] (i : V ≃ Vertex K)
    {H : SimpleGraph V} (hH : H ≤ (graph K).comap i)
    (hs : ShortCycles H 6) (ha : AdjacentEdgesOnFourCycles H) :
    H.edgeSet.ncard ≤ 1 := by
  by_contra! big
  obtain ⟨e, he, f, hf, hne⟩ := (Set.one_lt_ncard (Set.toFinite _)).mp big
  obtain ⟨v, w, hw, -, -, -⟩ := hs e he f hf hne
  have hl := hw.three_le_length
  have h₀ := w.adj_getVert_succ (i := 0) (by omega)
  have h₁ := w.adj_getVert_succ (i := 1) (by omega)
  have hn := hw.getVert_sub_one_ne_getVert_add_one (i := 1) (by omega)
  obtain ⟨u, q, hq, len, -, -⟩ := ha _ h₀ _ h₁ (by
    intro h
    exact (Sym2.eq_iff.mp h).elim (fun h => h₀.ne h.1) (fun h => hn h.1))
    ⟨w.getVert 1, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
  change q.length = 4 at len
  have ab := hH (q.adj_getVert_succ (i := 0) (by omega))
  have cb := hH (q.adj_getVert_succ (i := 1) (by omega)).symm
  have cd := hH (q.adj_getVert_succ (i := 2) (by omega))
  have da := hH (q.adj_getVert_succ (i := 3) (by omega))
  have close : q.getVert (3 + 1) = q.getVert 0 := by simp [← len]
  rw [close] at da
  rcases square ab cb da.symm cd with h | h
  · exact hq.getVert_sub_one_ne_getVert_add_one (i := 1) (by omega) (i.injective h)
  · exact hq.getVert_sub_one_ne_getVert_add_one (i := 2) (by omega) (i.injective h)

lemma dense {K V : Type*} [Field K] [Fintype K] [Fintype V] (i : V ≃ Vertex K) :
    Fintype.card K ^ 3 ≤ ((graph K).comap i).edgeSet.ncard := by
  classical
  let E (t : K × K × K) : ((graph K).comap i).edgeSet :=
    ⟨s(i.symm (false, t.1, t.2.1), i.symm (true, t.2.2, t.1 * t.2.2 - t.2.1)), by
      change (graph K).Adj (i _) (i _)
      simp [graph]⟩
  have inj : Function.Injective E := by
    rintro ⟨x,y,m⟩ ⟨x',y',m'⟩ h
    have h' := congrArg Subtype.val h
    change s(i.symm (false, x, y), i.symm (true, m, x*m-y)) =
      s(i.symm (false, x', y'), i.symm (true, m', x'*m'-y')) at h'
    simp [and_assoc] at h'
    simp [h'.1, h'.2.1, h'.2.2.1]
  have h := Fintype.card_le_of_injective E inj
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  simpa [pow_succ, Nat.mul_assoc] using h

end OMAerdos584

theorem OMA.disproof : ¬ (type_of% @OMA.S_erdos_584.main) := by
  rintro ⟨c, c', hc, -, hall⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hall
  obtain ⟨k, hk⟩ := exists_nat_gt (16 / c)
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (max N k)
  have : Fact p.Prime := ⟨hprime⟩
  obtain ⟨hNp, hkp⟩ := max_le_iff.mp hp
  have hNn : N ≤ 2 * p ^ 2 := by nlinarith [Nat.mul_le_mul_left p hprime.one_le]
  let i : Fin (2 * p ^ 2) ≃ OMAerdos584.Vertex (ZMod p) :=
    (Fintype.equivFinOfCardEq (by simp [OMAerdos584.Vertex, pow_two])).symm
  let G := (OMAerdos584.graph (ZMod p)).comap i
  obtain ⟨H, hH, hsize, hs, ha⟩ := (hN _ hNn G).1
  have hsmall := OMAerdos584.small i hH hs ha
  have hd : p ^ 3 ≤ G.edgeSet.ncard := by simpa [G] using OMAerdos584.dense i
  have hdR : (p : ℝ) ^ 3 ≤ (G.edgeSet.ncard : ℝ) := by exact_mod_cast hd
  have hcR : 16 < (p : ℝ) * c :=
    (div_lt_iff₀ hc).mp (hk.trans_le (by exact_mod_cast hkp))
  push_cast at hsize
  have hbound : (1 : ℝ) < c * ((G.edgeSet.ncard : ℝ) / (2 * (p : ℝ) ^ 2) ^ 2) ^ 3 *
      (2 * (p : ℝ) ^ 2) ^ 2 := by
    calc
      1 < c * p / 16 := by linarith
      _ = c * ((p : ℝ) ^ 3 / (2 * (p : ℝ) ^ 2) ^ 2) ^ 3 * (2 * (p : ℝ) ^ 2) ^ 2 := by
        field_simp
        ring
      _ ≤ _ := by gcongr
  exact (not_lt_of_ge (show (H.edgeSet.ncard : ℝ) ≤ 1 by exact_mod_cast hsmall))
    (hbound.trans_le hsize)
