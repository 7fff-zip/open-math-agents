import Mathlib

/-!
# question about sequences and series (complex analysis may be only elementary real analysis)

Source: https://mathoverflow.net/questions/284481
Credit: @xor2k

The question (MathOverflow 284481) reads:
  I would like to have your help about the proof of the following statement:
  If the sequences of complex numbers $\{F_N\}_{N \in \mathbb{N}},\{G_N\}_{N \in \mathbb{N}}$
  have the following properties:
  (i) $\lim_{N \rightarrow \infty} |F_N|^{1/N}=0;$
  (ii) $\limsup_{N \rightarrow \infty} |G_N|^{1/N}\leq 1;$
  (iii) there exists $N_0\in \mathbb{N}$ and $C>0$ such that
  $|F_N|\leq C|G_N| \sum_{k=N+1}^{\infty} |F_k|,$ for all $N \geq N_0$,
  then there exists $N_1\in \mathbb{N}$ such that $F_N=0$ for all $N \geq N_1.$
  [...]
  Could you provide me a proof of the statement or give me an idea of the proof?

What is stated: the quoted statement, for all complex sequences F, G. (The post also proves the
special case G_N = 1; that case is a remark of the post and is not stated separately.)

Reading choices:
* The sequences are indexed by ℕ = {0, 1, 2, ...}; the index set only matters through
  limits, so starting at 0 or at 1 makes no difference. |z| is the complex norm ‖z‖.
* |F_N|^{1/N} is the real power `‖F N‖ ^ ((1 : ℝ) / N)`; at N = 0 Lean gives 1/0 = 0, which
  does not affect any limit.
* (ii) limsup |G_N|^{1/N} ≤ 1 is written in its standard equivalent form: for every ε > 0,
  eventually |G_N|^{1/N} ≤ 1 + ε. (This avoids the junk value of `Filter.limsup` in ℝ for
  sequences that are not bounded above, which would make (ii) hold vacuously.)
* The tail sum ∑_{k=N+1}^∞ |F_k| is `∑' k : ℕ, ‖F (N + 1 + k)‖`. Lean's `tsum` is 0 for a
  non-summable family, but (i) implies summability by the root test, so under (i) this is the
  usual sum.
-/

namespace OMA.S_mo_284481

/-- The statement of the question: (i), (ii), (iii) imply that `F N = 0` for all large `N`. -/
theorem main : ∀ F G : ℕ → ℂ,
    Filter.Tendsto (fun N : ℕ => ‖F N‖ ^ ((1 : ℝ) / N)) Filter.atTop (nhds 0) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in Filter.atTop, ‖G N‖ ^ ((1 : ℝ) / N) ≤ 1 + ε) →
    (∃ N₀ : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, N₀ ≤ N → ‖F N‖ ≤ C * ‖G N‖ * ∑' k : ℕ, ‖F (N + 1 + k)‖) →
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → F N = 0 := by
  sorry

end OMA.S_mo_284481
