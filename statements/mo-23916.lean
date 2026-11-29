import Mathlib

/-!
# MathOverflow 23916: a tower modular exponentiation

Source: https://mathoverflow.net/questions/23916
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The question asks how to compute x_1^(x_2^(x_3)) mod M quickly for huge exponents, and gives the
concrete example 113317^(202000^102007) mod 622301.

Formalization notes:
* The algorithmic question is not formalized. We formalize the value of the example in the
  question: 113317^(202000^102007) mod 622301 equals 151627, where the exponent tower is the
  exact natural number 202000^102007 (right-associated: a^(b^c)).
* The value 151627 is the true residue; 622301 is prime, so it follows from Fermat's little
  theorem and the residue of the exponent modulo 622300.
-/

namespace OMA.S_mo_23916

theorem main : 113317 ^ (202000 ^ 102007) % 622301 = 151627 := by sorry

end OMA.S_mo_23916
