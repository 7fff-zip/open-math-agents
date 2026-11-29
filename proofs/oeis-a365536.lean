import OMAStatements.S_oeis_a365536

/-!
# Proof of OEIS A365536 Conjecture

We prove that every term `a(n)` (`n >= 1`) of OEIS A365536 is 7-smooth by establishing
Michael De Vlieger's exact period-73 multiplicative recurrence for `n >= 111`:
writing `n = 111 + 73 * m + r` (`0 <= r < 73`), we have
`a(111 + 73 * m + r) = R(r)^m * B(r)`,
where each `B(r)` and `R(r)` is 7-smooth (with `R(r) in {2, 2^6, 2^12, 3^10, 5^4, 7}`).
-/

namespace OMA.A365536Proof

open OMA.S_oeis_a365536

abbrev V4 := ℕ × ℕ × ℕ × ℕ

private def eval7 (v : V4) : ℕ :=
  2 ^ v.1 * 3 ^ v.2.1 * 5 ^ v.2.2.1 * 7 ^ v.2.2.2

private def addMul (b : V4) (m : ℕ) (s : V4) : V4 :=
  (b.1 + m * s.1, b.2.1 + m * s.2.1, b.2.2.1 + m * s.2.2.1, b.2.2.2 + m * s.2.2.2)

private def copVec (v w : V4) : Bool :=
  (v.1 == 0 || w.1 == 0) &&
  (v.2.1 == 0 || w.2.1 == 0) &&
  (v.2.2.1 == 0 || w.2.2.1 == 0) &&
  (v.2.2.2 == 0 || w.2.2.2 == 0)

private def radVec (v : V4) : Bool × Bool × Bool × Bool :=
  (v.1 != 0, v.2.1 != 0, v.2.2.1 != 0, v.2.2.2 != 0)

private def initVFun (i : ℕ) : V4 :=
  if i < 55 then
    if i < 27 then
      if i < 13 then
        if i < 6 then
          if i < 3 then
            (if i < 1 then (0, 0, 0, 0) else (if i < 2 then (0, 0, 0, 0) else (1, 0, 0, 0)))
          else
            (if i < 4 then (0, 1, 0, 0) else (if i < 5 then (2, 0, 0, 0) else (1, 1, 0, 0)))
        else
          if i < 9 then
            (if i < 7 then (0, 0, 1, 0) else (if i < 8 then (2, 1, 0, 0) else (1, 0, 1, 0)))
          else
            if i < 11 then
              (if i < 10 then (0, 2, 0, 0) else (2, 0, 1, 0))
            else
              (if i < 12 then (1, 2, 0, 0) else (0, 1, 1, 0))
      else
        if i < 20 then
          if i < 16 then
            (if i < 14 then (3, 0, 0, 0) else (if i < 15 then (1, 1, 1, 0) else (0, 0, 0, 1)))
          else
            if i < 18 then
              (if i < 17 then (2, 1, 1, 0) else (1, 0, 0, 1))
            else
              (if i < 19 then (0, 2, 1, 0) else (2, 0, 0, 1))
        else
          if i < 23 then
            (if i < 21 then (1, 2, 1, 0) else (if i < 22 then (0, 1, 0, 1) else (3, 0, 1, 0)))
          else
            if i < 25 then
              (if i < 24 then (1, 1, 0, 1) else (0, 0, 2, 0))
            else
              (if i < 26 then (2, 1, 0, 1) else (1, 0, 2, 0))
    else
      if i < 41 then
        if i < 34 then
          if i < 30 then
            (if i < 28 then (0, 2, 0, 1) else (if i < 29 then (2, 0, 2, 0) else (1, 2, 0, 1)))
          else
            if i < 32 then
              (if i < 31 then (0, 1, 2, 0) else (3, 0, 0, 1))
            else
              (if i < 33 then (1, 1, 2, 0) else (0, 0, 1, 1))
        else
          if i < 37 then
            (if i < 35 then (2, 2, 0, 0) else (if i < 36 then (1, 0, 1, 1) else (0, 3, 0, 0)))
          else
            if i < 39 then
              (if i < 38 then (3, 0, 2, 0) else (0, 3, 0, 1))
            else
              (if i < 40 then (4, 0, 2, 0) else (1, 3, 0, 1))
      else
        if i < 48 then
          if i < 44 then
            (if i < 42 then (0, 0, 3, 0) else (if i < 43 then (2, 3, 0, 1) else (1, 0, 3, 0)))
          else
            if i < 46 then
              (if i < 45 then (0, 4, 0, 1) else (5, 0, 2, 0))
            else
              (if i < 47 then (1, 4, 0, 1) else (0, 1, 3, 0))
        else
          if i < 51 then
            (if i < 49 then (4, 0, 0, 1) else (if i < 50 then (1, 1, 3, 0) else (0, 0, 0, 2)))
          else
            if i < 53 then
              (if i < 52 then (6, 0, 2, 0) else (0, 5, 0, 1))
            else
              (if i < 54 then (7, 0, 2, 0) else (1, 5, 0, 1))
  else
    if i < 83 then
      if i < 69 then
        if i < 62 then
          if i < 58 then
            (if i < 56 then (2, 0, 3, 0) else (if i < 57 then (0, 6, 0, 1) else (8, 0, 2, 0)))
          else
            if i < 60 then
              (if i < 59 then (1, 6, 0, 1) else (0, 0, 4, 0))
            else
              (if i < 61 then (2, 6, 0, 1) else (1, 0, 4, 0))
        else
          if i < 65 then
            (if i < 63 then (0, 7, 0, 1) else (if i < 64 then (9, 0, 2, 0) else (1, 7, 0, 1)))
          else
            if i < 67 then
              (if i < 66 then (0, 1, 4, 0) else (5, 0, 0, 1))
            else
              (if i < 68 then (1, 1, 4, 0) else (1, 0, 0, 2))
      else
        if i < 76 then
          if i < 72 then
            (if i < 70 then (0, 2, 4, 0) else (if i < 71 then (6, 0, 0, 1) else (1, 2, 4, 0)))
          else
            if i < 74 then
              (if i < 73 then (0, 1, 0, 2) else (10, 0, 2, 0))
            else
              (if i < 75 then (0, 8, 0, 1) else (11, 0, 2, 0))
        else
          if i < 79 then
            (if i < 77 then (1, 8, 0, 1) else (if i < 78 then (2, 0, 4, 0) else (0, 9, 0, 1)))
          else
            if i < 81 then
              (if i < 80 then (12, 0, 2, 0) else (1, 9, 0, 1))
            else
              (if i < 82 then (0, 0, 5, 0) else (2, 9, 0, 1))
    else
      if i < 97 then
        if i < 90 then
          if i < 86 then
            if i < 84 then
              (1, 0, 5, 0)
            else
              (if i < 85 then (0, 10, 0, 1) else (13, 0, 2, 0))
          else
            if i < 88 then
              (if i < 87 then (1, 10, 0, 1) else (0, 1, 5, 0))
            else
              (if i < 89 then (7, 0, 0, 1) else (1, 1, 5, 0))
        else
          if i < 93 then
            (if i < 91 then (2, 0, 0, 2) else (if i < 92 then (0, 2, 5, 0) else (8, 0, 0, 1)))
          else
            if i < 95 then
              (if i < 94 then (1, 2, 5, 0) else (0, 0, 1, 2))
            else
              (if i < 96 then (3, 2, 0, 0) else (2, 0, 5, 0))
      else
        if i < 104 then
          if i < 100 then
            if i < 98 then
              (0, 11, 0, 1)
            else
              (if i < 99 then (14, 0, 2, 0) else (1, 11, 0, 1))
          else
            if i < 102 then
              (if i < 101 then (0, 0, 6, 0) else (2, 11, 0, 1))
            else
              (if i < 103 then (1, 0, 6, 0) else (0, 12, 0, 1))
        else
          if i < 107 then
            if i < 105 then
              (15, 0, 2, 0)
            else
              (if i < 106 then (1, 12, 0, 1) else (0, 1, 6, 0))
          else
            if i < 109 then
              (if i < 108 then (9, 0, 0, 1) else (1, 1, 6, 0))
            else
              (if i < 110 then (1, 1, 0, 2) else (2, 0, 6, 0))

private def baseVFun (i : ℕ) : V4 :=
  if i < 36 then
    if i < 18 then
      if i < 9 then
        if i < 4 then
          if i < 2 then
            (if i < 1 then (0, 13, 0, 1) else (16, 0, 2, 0))
          else
            (if i < 3 then (1, 13, 0, 1) else (0, 0, 7, 0))
        else
          if i < 6 then
            (if i < 5 then (2, 13, 0, 1) else (1, 0, 7, 0))
          else
            if i < 7 then
              (0, 14, 0, 1)
            else
              (if i < 8 then (17, 0, 2, 0) else (1, 14, 0, 1))
      else
        if i < 13 then
          if i < 11 then
            (if i < 10 then (0, 1, 7, 0) else (10, 0, 0, 1))
          else
            (if i < 12 then (1, 1, 7, 0) else (0, 0, 0, 3))
        else
          if i < 15 then
            (if i < 14 then (18, 0, 2, 0) else (0, 15, 0, 1))
          else
            if i < 16 then
              (19, 0, 2, 0)
            else
              (if i < 17 then (1, 15, 0, 1) else (2, 0, 7, 0))
    else
      if i < 27 then
        if i < 22 then
          if i < 20 then
            (if i < 19 then (0, 16, 0, 1) else (20, 0, 2, 0))
          else
            (if i < 21 then (1, 16, 0, 1) else (0, 0, 8, 0))
        else
          if i < 24 then
            (if i < 23 then (2, 16, 0, 1) else (1, 0, 8, 0))
          else
            if i < 25 then
              (0, 17, 0, 1)
            else
              (if i < 26 then (21, 0, 2, 0) else (1, 17, 0, 1))
      else
        if i < 31 then
          if i < 29 then
            (if i < 28 then (0, 1, 8, 0) else (11, 0, 0, 1))
          else
            (if i < 30 then (1, 1, 8, 0) else (1, 0, 0, 3))
        else
          if i < 33 then
            (if i < 32 then (0, 2, 8, 0) else (12, 0, 0, 1))
          else
            if i < 34 then
              (1, 2, 8, 0)
            else
              (if i < 35 then (0, 1, 0, 3) else (22, 0, 2, 0))
  else
    if i < 54 then
      if i < 45 then
        if i < 40 then
          if i < 38 then
            (if i < 37 then (0, 18, 0, 1) else (23, 0, 2, 0))
          else
            (if i < 39 then (1, 18, 0, 1) else (2, 0, 8, 0))
        else
          if i < 42 then
            (if i < 41 then (0, 19, 0, 1) else (24, 0, 2, 0))
          else
            if i < 43 then
              (1, 19, 0, 1)
            else
              (if i < 44 then (0, 0, 9, 0) else (2, 19, 0, 1))
      else
        if i < 49 then
          if i < 47 then
            (if i < 46 then (1, 0, 9, 0) else (0, 20, 0, 1))
          else
            (if i < 48 then (25, 0, 2, 0) else (1, 20, 0, 1))
        else
          if i < 51 then
            (if i < 50 then (0, 1, 9, 0) else (13, 0, 0, 1))
          else
            (if i < 52 then (1, 1, 9, 0) else (if i < 53 then (2, 0, 0, 3) else (0, 2, 9, 0)))
    else
      if i < 63 then
        if i < 58 then
          if i < 56 then
            (if i < 55 then (14, 0, 0, 1) else (1, 2, 9, 0))
          else
            (if i < 57 then (0, 0, 1, 3) else (4, 2, 0, 0))
        else
          if i < 60 then
            (if i < 59 then (2, 0, 9, 0) else (0, 21, 0, 1))
          else
            if i < 61 then
              (26, 0, 2, 0)
            else
              (if i < 62 then (1, 21, 0, 1) else (0, 0, 10, 0))
      else
        if i < 68 then
          if i < 65 then
            (if i < 64 then (2, 21, 0, 1) else (1, 0, 10, 0))
          else
            if i < 66 then
              (0, 22, 0, 1)
            else
              (if i < 67 then (27, 0, 2, 0) else (1, 22, 0, 1))
        else
          if i < 70 then
            (if i < 69 then (0, 1, 10, 0) else (15, 0, 0, 1))
          else
            if i < 71 then
              (1, 1, 10, 0)
            else
              (if i < 72 then (1, 1, 0, 3) else (2, 0, 10, 0))

private def stepVFun (i : ℕ) : V4 :=
  if i < 36 then
    if i < 18 then
      if i < 9 then
        if i < 4 then
          if i < 2 then
            (if i < 1 then (0, 10, 0, 0) else (12, 0, 0, 0))
          else
            (if i < 3 then (0, 10, 0, 0) else (0, 0, 4, 0))
        else
          if i < 6 then
            (if i < 5 then (0, 10, 0, 0) else (0, 0, 4, 0))
          else
            if i < 7 then
              (0, 10, 0, 0)
            else
              (if i < 8 then (12, 0, 0, 0) else (0, 10, 0, 0))
      else
        if i < 13 then
          if i < 11 then
            (if i < 10 then (0, 0, 4, 0) else (6, 0, 0, 0))
          else
            (if i < 12 then (0, 0, 4, 0) else (0, 0, 0, 1))
        else
          if i < 15 then
            (if i < 14 then (12, 0, 0, 0) else (0, 10, 0, 0))
          else
            if i < 16 then
              (12, 0, 0, 0)
            else
              (if i < 17 then (0, 10, 0, 0) else (0, 0, 4, 0))
    else
      if i < 27 then
        if i < 22 then
          if i < 20 then
            (if i < 19 then (0, 10, 0, 0) else (12, 0, 0, 0))
          else
            (if i < 21 then (0, 10, 0, 0) else (0, 0, 4, 0))
        else
          if i < 24 then
            (if i < 23 then (0, 10, 0, 0) else (0, 0, 4, 0))
          else
            if i < 25 then
              (0, 10, 0, 0)
            else
              (if i < 26 then (12, 0, 0, 0) else (0, 10, 0, 0))
      else
        if i < 31 then
          if i < 29 then
            (if i < 28 then (0, 0, 4, 0) else (6, 0, 0, 0))
          else
            (if i < 30 then (0, 0, 4, 0) else (0, 0, 0, 1))
        else
          if i < 33 then
            (if i < 32 then (0, 0, 4, 0) else (6, 0, 0, 0))
          else
            if i < 34 then
              (0, 0, 4, 0)
            else
              (if i < 35 then (0, 0, 0, 1) else (12, 0, 0, 0))
  else
    if i < 54 then
      if i < 45 then
        if i < 40 then
          if i < 38 then
            (if i < 37 then (0, 10, 0, 0) else (12, 0, 0, 0))
          else
            (if i < 39 then (0, 10, 0, 0) else (0, 0, 4, 0))
        else
          if i < 42 then
            (if i < 41 then (0, 10, 0, 0) else (12, 0, 0, 0))
          else
            if i < 43 then
              (0, 10, 0, 0)
            else
              (if i < 44 then (0, 0, 4, 0) else (0, 10, 0, 0))
      else
        if i < 49 then
          if i < 47 then
            (if i < 46 then (0, 0, 4, 0) else (0, 10, 0, 0))
          else
            (if i < 48 then (12, 0, 0, 0) else (0, 10, 0, 0))
        else
          if i < 51 then
            (if i < 50 then (0, 0, 4, 0) else (6, 0, 0, 0))
          else
            (if i < 52 then (0, 0, 4, 0) else (if i < 53 then (0, 0, 0, 1) else (0, 0, 4, 0)))
    else
      if i < 63 then
        if i < 58 then
          if i < 56 then
            (if i < 55 then (6, 0, 0, 0) else (0, 0, 4, 0))
          else
            (if i < 57 then (0, 0, 0, 1) else (1, 0, 0, 0))
        else
          if i < 60 then
            (if i < 59 then (0, 0, 4, 0) else (0, 10, 0, 0))
          else
            if i < 61 then
              (12, 0, 0, 0)
            else
              (if i < 62 then (0, 10, 0, 0) else (0, 0, 4, 0))
      else
        if i < 68 then
          if i < 65 then
            (if i < 64 then (0, 10, 0, 0) else (0, 0, 4, 0))
          else
            if i < 66 then
              (0, 10, 0, 0)
            else
              (if i < 67 then (12, 0, 0, 0) else (0, 10, 0, 0))
        else
          if i < 70 then
            (if i < 69 then (0, 0, 4, 0) else (6, 0, 0, 0))
          else
            (if i < 71 then (0, 0, 4, 0) else (if i < 72 then (0, 0, 0, 1) else (0, 0, 4, 0)))

private def initGFun (i : ℕ) : ℕ :=
  if i < 92 then
    if i < 46 then
      if i < 23 then
        if i < 11 then
          if i < 5 then
            if i < 2 then
              (if i < 1 then 0 else 0)
            else
              (if i < 3 then 0 else (if i < 4 then 1 else 2))
          else
            if i < 8 then
              (if i < 6 then 3 else (if i < 7 then 1 else 5))
            else
              (if i < 9 then 6 else (if i < 10 then 3 else 8))
        else
          if i < 17 then
            if i < 14 then
              (if i < 12 then 9 else (if i < 13 then 6 else 4))
            else
              (if i < 15 then 12 else (if i < 16 then 1 else 14))
          else
            if i < 20 then
              (if i < 18 then 15 else (if i < 19 then 12 else 17))
            else
              (if i < 21 then 18 else (if i < 22 then 15 else 10))
      else
        if i < 34 then
          if i < 28 then
            if i < 25 then
              (if i < 24 then 21 else 6)
            else
              (if i < 26 then 23 else (if i < 27 then 24 else 21))
          else
            if i < 31 then
              (if i < 29 then 26 else (if i < 30 then 27 else 24))
            else
              (if i < 32 then 19 else (if i < 33 then 30 else 15))
        else
          if i < 40 then
            if i < 37 then
              (if i < 35 then 11 else (if i < 36 then 33 else 9))
            else
              (if i < 38 then 28 else (if i < 39 then 27 else 37))
          else
            if i < 43 then
              (if i < 41 then 38 else (if i < 42 then 24 else 40))
            else
              (if i < 44 then 41 else (if i < 45 then 38 else 39))
    else
      if i < 69 then
        if i < 57 then
          if i < 51 then
            if i < 48 then
              (if i < 47 then 44 else 41)
            else
              (if i < 49 then 31 else (if i < 50 then 47 else 15))
          else
            if i < 54 then
              (if i < 52 then 45 else (if i < 53 then 44 else 51))
            else
              (if i < 55 then 52 else (if i < 56 then 41 else 52))
        else
          if i < 63 then
            if i < 60 then
              (if i < 58 then 53 else (if i < 59 then 56 else 41))
            else
              (if i < 61 then 58 else (if i < 62 then 59 else 56))
          else
            if i < 66 then
              (if i < 64 then 57 else (if i < 65 then 62 else 59))
            else
              (if i < 67 then 48 else (if i < 68 then 65 else 50))
      else
        if i < 80 then
          if i < 74 then
            if i < 71 then
              (if i < 70 then 65 else 66)
            else
              (if i < 72 then 69 else (if i < 73 then 50 else 63))
          else
            if i < 77 then
              (if i < 75 then 62 else (if i < 76 then 73 else 74))
            else
              (if i < 78 then 59 else (if i < 79 then 74 else 75))
        else
          if i < 86 then
            if i < 83 then
              (if i < 81 then 78 else (if i < 82 then 59 else 80))
            else
              (if i < 84 then 81 else (if i < 85 then 78 else 79))
          else
            if i < 89 then
              (if i < 87 then 84 else (if i < 88 then 81 else 70))
            else
              (if i < 90 then 87 else (if i < 91 then 50 else 87))
  else
    if i < 138 then
      if i < 115 then
        if i < 103 then
          if i < 97 then
            if i < 94 then
              (if i < 93 then 88 else 91)
            else
              (if i < 95 then 50 else (if i < 96 then 34 else 81))
          else
            if i < 100 then
              (if i < 98 then 84 else (if i < 99 then 85 else 97))
            else
              (if i < 101 then 81 else (if i < 102 then 99 else 100))
        else
          if i < 109 then
            if i < 106 then
              (if i < 104 then 97 else (if i < 105 then 98 else 103))
            else
              (if i < 107 then 100 else (if i < 108 then 92 else 106))
          else
            if i < 112 then
              (if i < 110 then 50 else (if i < 111 then 100 else 103))
            else
              (if i < 113 then 104 else (if i < 114 then 111 else 100))
      else
        if i < 126 then
          if i < 120 then
            if i < 117 then
              (if i < 116 then 113 else 114)
            else
              (if i < 118 then 111 else (if i < 119 then 112 else 117))
          else
            if i < 123 then
              (if i < 121 then 114 else (if i < 122 then 107 else 120))
            else
              (if i < 124 then 50 else (if i < 125 then 118 else 117))
        else
          if i < 132 then
            if i < 129 then
              (if i < 127 then 124 else (if i < 128 then 125 else 114))
            else
              (if i < 130 then 125 else (if i < 131 then 126 else 129))
          else
            if i < 135 then
              (if i < 133 then 114 else (if i < 134 then 131 else 132))
            else
              (if i < 136 then 129 else (if i < 137 then 130 else 135))
    else
      if i < 161 then
        if i < 149 then
          if i < 143 then
            if i < 140 then
              (if i < 139 then 132 else 121)
            else
              (if i < 141 then 138 else (if i < 142 then 123 else 138))
          else
            if i < 146 then
              (if i < 144 then 139 else (if i < 145 then 142 else 123))
            else
              (if i < 147 then 136 else (if i < 148 then 135 else 146))
        else
          if i < 155 then
            if i < 152 then
              (if i < 150 then 147 else (if i < 151 then 132 else 147))
            else
              (if i < 153 then 148 else (if i < 154 then 151 else 132))
          else
            if i < 158 then
              (if i < 156 then 153 else (if i < 157 then 154 else 151))
            else
              (if i < 159 then 152 else (if i < 160 then 157 else 154))
      else
        if i < 172 then
          if i < 166 then
            if i < 163 then
              (if i < 162 then 143 else 160)
            else
              (if i < 164 then 123 else (if i < 165 then 160 else 161))
          else
            if i < 169 then
              (if i < 167 then 164 else (if i < 168 then 123 else 95))
            else
              (if i < 170 then 154 else (if i < 171 then 157 else 158))
        else
          if i < 178 then
            if i < 175 then
              (if i < 173 then 170 else (if i < 174 then 154 else 172))
            else
              (if i < 176 then 173 else (if i < 177 then 170 else 171))
          else
            if i < 181 then
              (if i < 179 then 176 else (if i < 180 then 173 else 165))
            else
              (if i < 182 then 179 else (if i < 183 then 123 else 173))

private def initMFun (i : ℕ) : ℕ :=
  if i < 92 then
    if i < 46 then
      if i < 23 then
        if i < 11 then
          if i < 5 then
            if i < 2 then
              (if i < 1 then 0 else 1)
            else
              (if i < 3 then 1 else (if i < 4 then 3 else 2))
          else
            if i < 8 then
              (if i < 6 then 2 else (if i < 7 then 5 else 2))
            else
              (if i < 9 then 2 else (if i < 10 then 3 else 2))
        else
          if i < 17 then
            if i < 14 then
              (if i < 12 then 2 else (if i < 13 then 3 else 2))
            else
              (if i < 15 then 2 else (if i < 16 then 7 else 2))
          else
            if i < 20 then
              (if i < 18 then 2 else (if i < 19 then 3 else 2))
            else
              (if i < 21 then 2 else (if i < 22 then 3 else 2))
      else
        if i < 34 then
          if i < 28 then
            if i < 25 then
              (if i < 24 then 2 else 5)
            else
              (if i < 26 then 2 else (if i < 27 then 2 else 3))
          else
            if i < 31 then
              (if i < 29 then 2 else (if i < 30 then 2 else 3))
            else
              (if i < 32 then 2 else (if i < 33 then 2 else 5))
        else
          if i < 40 then
            if i < 37 then
              (if i < 35 then 2 else (if i < 36 then 2 else 3))
            else
              (if i < 38 then 2 else (if i < 39 then 3 else 2))
          else
            if i < 43 then
              (if i < 41 then 2 else (if i < 42 then 5 else 2))
            else
              (if i < 44 then 2 else (if i < 45 then 3 else 2))
    else
      if i < 69 then
        if i < 57 then
          if i < 51 then
            if i < 48 then
              (if i < 47 then 2 else 3)
            else
              (if i < 49 then 2 else (if i < 50 then 2 else 7))
          else
            if i < 54 then
              (if i < 52 then 2 else (if i < 53 then 3 else 2))
            else
              (if i < 55 then 2 else (if i < 56 then 4 else 3))
        else
          if i < 63 then
            if i < 60 then
              (if i < 58 then 2 else (if i < 59 then 2 else 5))
            else
              (if i < 61 then 2 else (if i < 62 then 2 else 3))
          else
            if i < 66 then
              (if i < 64 then 2 else (if i < 65 then 2 else 3))
            else
              (if i < 67 then 2 else (if i < 68 then 2 else 2))
      else
        if i < 80 then
          if i < 74 then
            if i < 71 then
              (if i < 70 then 3 else 2)
            else
              (if i < 72 then 2 else (if i < 73 then 3 else 2))
          else
            if i < 77 then
              (if i < 75 then 3 else (if i < 76 then 2 else 2))
            else
              (if i < 78 then 4 else (if i < 79 then 3 else 2))
        else
          if i < 86 then
            if i < 83 then
              (if i < 81 then 2 else (if i < 82 then 5 else 2))
            else
              (if i < 84 then 2 else (if i < 85 then 3 else 2))
          else
            if i < 89 then
              (if i < 87 then 2 else (if i < 88 then 3 else 2))
            else
              (if i < 90 then 2 else (if i < 91 then 4 else 3))
  else
    if i < 138 then
      if i < 115 then
        if i < 103 then
          if i < 97 then
            if i < 94 then
              (if i < 93 then 2 else 2)
            else
              (if i < 95 then 5 else (if i < 96 then 2 else 4))
          else
            if i < 100 then
              (if i < 98 then 3 else (if i < 99 then 2 else 2))
            else
              (if i < 101 then 5 else (if i < 102 then 2 else 2))
        else
          if i < 109 then
            if i < 106 then
              (if i < 104 then 3 else (if i < 105 then 2 else 2))
            else
              (if i < 107 then 3 else (if i < 108 then 2 else 2))
          else
            if i < 112 then
              (if i < 110 then 6 else (if i < 111 then 4 else 3))
            else
              (if i < 113 then 2 else (if i < 114 then 2 else 5))
      else
        if i < 126 then
          if i < 120 then
            if i < 117 then
              (if i < 116 then 2 else 2)
            else
              (if i < 118 then 3 else (if i < 119 then 2 else 2))
          else
            if i < 123 then
              (if i < 121 then 3 else (if i < 122 then 2 else 2))
            else
              (if i < 124 then 7 else (if i < 125 then 2 else 3))
        else
          if i < 132 then
            if i < 129 then
              (if i < 127 then 2 else (if i < 128 then 2 else 4))
            else
              (if i < 130 then 3 else (if i < 131 then 2 else 2))
          else
            if i < 135 then
              (if i < 133 then 5 else (if i < 134 then 2 else 2))
            else
              (if i < 136 then 3 else (if i < 137 then 2 else 2))
    else
      if i < 161 then
        if i < 149 then
          if i < 143 then
            if i < 140 then
              (if i < 139 then 3 else 2)
            else
              (if i < 141 then 2 else (if i < 142 then 2 else 3))
          else
            if i < 146 then
              (if i < 144 then 2 else (if i < 145 then 2 else 3))
            else
              (if i < 147 then 2 else (if i < 148 then 3 else 2))
        else
          if i < 155 then
            if i < 152 then
              (if i < 150 then 2 else (if i < 151 then 4 else 3))
            else
              (if i < 153 then 2 else (if i < 154 then 2 else 5))
          else
            if i < 158 then
              (if i < 156 then 2 else (if i < 157 then 2 else 3))
            else
              (if i < 159 then 2 else (if i < 160 then 2 else 3))
      else
        if i < 172 then
          if i < 166 then
            if i < 163 then
              (if i < 162 then 2 else 2)
            else
              (if i < 164 then 4 else (if i < 165 then 3 else 2))
          else
            if i < 169 then
              (if i < 167 then 2 else (if i < 168 then 5 else 2))
            else
              (if i < 170 then 4 else (if i < 171 then 3 else 2))
        else
          if i < 178 then
            if i < 175 then
              (if i < 173 then 2 else (if i < 174 then 5 else 2))
            else
              (if i < 176 then 2 else (if i < 177 then 3 else 2))
          else
            if i < 181 then
              (if i < 179 then 2 else (if i < 180 then 3 else 2))
            else
              (if i < 182 then 2 else (if i < 183 then 6 else 4))

private def initHFun (i : ℕ) : List ℕ :=
  if i < 92 then
    if i < 46 then
      if i < 23 then
        if i < 11 then
          if i < 5 then
            if i < 2 then
              (if i < 1 then [] else [])
            else
              (if i < 3 then [] else (if i < 4 then [1, 2] else [2]))
          else
            if i < 8 then
              (if i < 6 then [3] else (if i < 7 then [1, 2, 3, 4] else [5]))
            else
              (if i < 9 then [6] else (if i < 10 then [3, 5] else [8]))
        else
          if i < 17 then
            if i < 14 then
              (if i < 12 then [9] else (if i < 13 then [6, 8] else [4]))
            else
              (if i < 15 then [12] else (if i < 16 then [1, 2, 3, 4, 6, 5] else [14]))
          else
            if i < 20 then
              (if i < 18 then [15] else (if i < 19 then [12, 14] else [17]))
            else
              (if i < 21 then [18] else (if i < 22 then [15, 17] else [10]))
      else
        if i < 34 then
          if i < 28 then
            if i < 25 then
              (if i < 24 then [21] else [6, 8, 12, 10])
            else
              (if i < 26 then [23] else (if i < 27 then [24] else [21, 23]))
          else
            if i < 31 then
              (if i < 29 then [26] else (if i < 30 then [27] else [24, 26]))
            else
              (if i < 32 then [19] else (if i < 33 then [30] else [15, 17, 21, 19]))
        else
          if i < 40 then
            if i < 37 then
              (if i < 35 then [11] else (if i < 36 then [33] else [9, 11]))
            else
              (if i < 38 then [28] else (if i < 39 then [27, 29] else [37]))
          else
            if i < 43 then
              (if i < 41 then [38] else (if i < 42 then [24, 26, 30, 28] else [40]))
            else
              (if i < 44 then [41] else (if i < 45 then [38, 40] else [39]))
    else
      if i < 69 then
        if i < 57 then
          if i < 51 then
            if i < 48 then
              (if i < 47 then [44] else [41, 43])
            else
              (if i < 49 then [31] else (if i < 50 then [47] else [15, 17, 21, 19, 33, 23]))
          else
            if i < 54 then
              (if i < 52 then [45] else (if i < 53 then [44, 46] else [51]))
            else
              (if i < 55 then [52] else (if i < 56 then [41, 43, 47] else [52, 54]))
        else
          if i < 63 then
            if i < 60 then
              (if i < 58 then [53] else (if i < 59 then [56] else [41, 43, 47, 55]))
            else
              (if i < 61 then [58] else (if i < 62 then [59] else [56, 58]))
          else
            if i < 66 then
              (if i < 64 then [57] else (if i < 65 then [62] else [59, 61]))
            else
              (if i < 67 then [48] else (if i < 68 then [65] else [50]))
      else
        if i < 80 then
          if i < 74 then
            if i < 71 then
              (if i < 70 then [65, 67] else [66])
            else
              (if i < 72 then [69] else (if i < 73 then [50, 68] else [63]))
          else
            if i < 77 then
              (if i < 75 then [62, 64] else (if i < 76 then [73] else [74]))
            else
              (if i < 78 then [59, 61, 65] else (if i < 79 then [74, 76] else [75]))
        else
          if i < 86 then
            if i < 83 then
              (if i < 81 then [78] else (if i < 82 then [59, 61, 65, 77] else [80]))
            else
              (if i < 84 then [81] else (if i < 85 then [78, 80] else [79]))
          else
            if i < 89 then
              (if i < 87 then [84] else (if i < 88 then [81, 83] else [70]))
            else
              (if i < 90 then [87] else (if i < 91 then [50, 68, 72] else [87, 89]))
  else
    if i < 138 then
      if i < 115 then
        if i < 103 then
          if i < 97 then
            if i < 94 then
              (if i < 93 then [88] else [91])
            else
              (if i < 95 then [50, 68, 72, 90] else (if i < 96 then [34] else [81, 83, 87]))
          else
            if i < 100 then
              (if i < 98 then [84, 86] else (if i < 99 then [85] else [97]))
            else
              (if i < 101 then [81, 83, 87, 96] else (if i < 102 then [99] else [100]))
        else
          if i < 109 then
            if i < 106 then
              (if i < 104 then [97, 99] else (if i < 105 then [98] else [103]))
            else
              (if i < 107 then [100, 102] else (if i < 108 then [92] else [106]))
          else
            if i < 112 then
              if i < 110 then
                [50, 68, 72, 90, 94]
              else
                (if i < 111 then [100, 102, 106] else [103, 105])
            else
              (if i < 113 then [104] else (if i < 114 then [111] else [100, 102, 106, 110]))
      else
        if i < 126 then
          if i < 120 then
            if i < 117 then
              (if i < 116 then [113] else [114])
            else
              (if i < 118 then [111, 113] else (if i < 119 then [112] else [117]))
          else
            if i < 123 then
              (if i < 121 then [114, 116] else (if i < 122 then [107] else [120]))
            else
              if i < 124 then
                [50, 68, 72, 90, 94, 109]
              else
                (if i < 125 then [118] else [117, 119])
        else
          if i < 132 then
            if i < 129 then
              (if i < 127 then [124] else (if i < 128 then [125] else [114, 116, 120]))
            else
              (if i < 130 then [125, 127] else (if i < 131 then [126] else [129]))
          else
            if i < 135 then
              (if i < 133 then [114, 116, 120, 128] else (if i < 134 then [131] else [132]))
            else
              (if i < 136 then [129, 131] else (if i < 137 then [130] else [135]))
    else
      if i < 161 then
        if i < 149 then
          if i < 143 then
            if i < 140 then
              (if i < 139 then [132, 134] else [121])
            else
              (if i < 141 then [138] else (if i < 142 then [123] else [138, 140]))
          else
            if i < 146 then
              (if i < 144 then [139] else (if i < 145 then [142] else [123, 141]))
            else
              (if i < 147 then [136] else (if i < 148 then [135, 137] else [146]))
        else
          if i < 155 then
            if i < 152 then
              (if i < 150 then [147] else (if i < 151 then [132, 134, 138] else [147, 149]))
            else
              (if i < 153 then [148] else (if i < 154 then [151] else [132, 134, 138, 150]))
          else
            if i < 158 then
              (if i < 156 then [153] else (if i < 157 then [154] else [151, 153]))
            else
              (if i < 159 then [152] else (if i < 160 then [157] else [154, 156]))
      else
        if i < 172 then
          if i < 166 then
            if i < 163 then
              (if i < 162 then [143] else [160])
            else
              (if i < 164 then [123, 141, 145] else (if i < 165 then [160, 162] else [161]))
          else
            if i < 169 then
              (if i < 167 then [164] else (if i < 168 then [123, 141, 145, 163] else [95]))
            else
              (if i < 170 then [154, 156, 160] else (if i < 171 then [157, 159] else [158]))
        else
          if i < 178 then
            if i < 175 then
              (if i < 173 then [170] else (if i < 174 then [154, 156, 160, 169] else [172]))
            else
              (if i < 176 then [173] else (if i < 177 then [170, 172] else [171]))
          else
            if i < 181 then
              (if i < 179 then [176] else (if i < 180 then [173, 175] else [165]))
            else
              if i < 182 then
                [179]
              else
                (if i < 183 then [123, 141, 145, 163, 167] else [173, 175, 179])

private def perDFun (i : ℕ) : ℕ :=
  if i < 36 then
    if i < 18 then
      if i < 9 then
        if i < 4 then
          (if i < 2 then (if i < 1 then 8 else 8) else (if i < 3 then 2 else 14))
        else
          if i < 6 then
            (if i < 5 then 2 else 2)
          else
            (if i < 7 then 6 else (if i < 8 then 6 else 2))
      else
        if i < 13 then
          (if i < 11 then (if i < 10 then 6 else 14) else (if i < 12 then 2 else 73))
        else
          if i < 15 then
            (if i < 14 then 6 else 8)
          else
            (if i < 16 then 2 else (if i < 17 then 2 else 14))
    else
      if i < 27 then
        if i < 22 then
          (if i < 20 then (if i < 19 then 4 else 4) else (if i < 21 then 2 else 18))
        else
          if i < 24 then
            (if i < 23 then 2 else 2)
          else
            (if i < 25 then 6 else (if i < 26 then 6 else 2))
      else
        if i < 31 then
          (if i < 29 then (if i < 28 then 6 else 18) else (if i < 30 then 2 else 18))
        else
          if i < 33 then
            (if i < 32 then 4 else 4)
          else
            (if i < 34 then 2 else (if i < 35 then 22 else 10))
  else
    if i < 54 then
      if i < 45 then
        if i < 40 then
          (if i < 38 then (if i < 37 then 12 else 2) else (if i < 39 then 2 else 18))
        else
          if i < 42 then
            (if i < 41 then 4 else 4)
          else
            (if i < 43 then 2 else (if i < 44 then 22 else 2))
      else
        if i < 49 then
          (if i < 47 then (if i < 46 then 2 else 6) else (if i < 48 then 6 else 2))
        else
          if i < 51 then
            (if i < 50 then 6 else 18)
          else
            (if i < 52 then 2 else (if i < 53 then 40 else 4))
    else
      if i < 63 then
        if i < 58 then
          (if i < 56 then (if i < 55 then 4 else 2) else (if i < 57 then 44 else 73))
        else
          if i < 60 then
            (if i < 59 then 15 else 13)
          else
            (if i < 61 then 13 else (if i < 62 then 2 else 19))
      else
        if i < 68 then
          if i < 65 then
            (if i < 64 then 2 else 2)
          else
            (if i < 66 then 6 else (if i < 67 then 6 else 2))
        else
          if i < 70 then
            (if i < 69 then 6 else 15)
          else
            (if i < 71 then 2 else (if i < 72 then 59 else 10))

private def perMFun (i : ℕ) : ℕ :=
  if i < 36 then
    if i < 18 then
      if i < 9 then
        if i < 4 then
          (if i < 2 then (if i < 1 then 3 else 2) else (if i < 3 then 2 else 5))
        else
          if i < 6 then
            (if i < 5 then 2 else 2)
          else
            (if i < 7 then 3 else (if i < 8 then 2 else 2))
      else
        if i < 13 then
          (if i < 11 then (if i < 10 then 3 else 2) else (if i < 12 then 2 else 7))
        else
          if i < 15 then
            (if i < 14 then 2 else 3)
          else
            (if i < 16 then 2 else (if i < 17 then 2 else 4))
    else
      if i < 27 then
        if i < 22 then
          (if i < 20 then (if i < 19 then 3 else 2) else (if i < 21 then 2 else 5))
        else
          if i < 24 then
            (if i < 23 then 2 else 2)
          else
            (if i < 25 then 3 else (if i < 26 then 2 else 2))
      else
        if i < 31 then
          (if i < 29 then (if i < 28 then 3 else 2) else (if i < 30 then 2 else 2))
        else
          if i < 33 then
            (if i < 32 then 3 else 2)
          else
            (if i < 34 then 2 else (if i < 35 then 3 else 2))
  else
    if i < 54 then
      if i < 45 then
        if i < 40 then
          (if i < 38 then (if i < 37 then 3 else 2) else (if i < 39 then 2 else 4))
        else
          if i < 42 then
            (if i < 41 then 3 else 2)
          else
            (if i < 43 then 2 else (if i < 44 then 5 else 2))
      else
        if i < 49 then
          (if i < 47 then (if i < 46 then 2 else 3) else (if i < 48 then 2 else 2))
        else
          if i < 51 then
            (if i < 50 then 3 else 2)
          else
            (if i < 52 then 2 else (if i < 53 then 4 else 3))
    else
      if i < 63 then
        if i < 58 then
          (if i < 56 then (if i < 55 then 2 else 2) else (if i < 57 then 5 else 2))
        else
          if i < 60 then
            (if i < 59 then 4 else 3)
          else
            (if i < 61 then 2 else (if i < 62 then 2 else 5))
      else
        if i < 68 then
          if i < 65 then
            (if i < 64 then 2 else 2)
          else
            (if i < 66 then 3 else (if i < 67 then 2 else 2))
        else
          if i < 70 then
            (if i < 69 then 3 else 2)
          else
            (if i < 71 then 2 else (if i < 72 then 6 else 4))

private def perHFun (i : ℕ) : List ℕ :=
  if i < 36 then
    if i < 18 then
      if i < 9 then
        if i < 4 then
          if i < 2 then
            (if i < 1 then [8, 6] else [8])
          else
            (if i < 3 then [2] else [14, 12, 8, 4])
        else
          if i < 6 then
            (if i < 5 then [2] else [2])
          else
            (if i < 7 then [6, 4] else (if i < 8 then [6] else [2]))
      else
        if i < 13 then
          if i < 11 then
            (if i < 10 then [6, 4] else [14])
          else
            (if i < 12 then [2] else [73, 55, 51, 33, 29, 14])
        else
          if i < 15 then
            (if i < 14 then [6] else [8, 6])
          else
            (if i < 16 then [2] else (if i < 17 then [2] else [14, 12, 8]))
    else
      if i < 27 then
        if i < 22 then
          if i < 20 then
            (if i < 19 then [4, 2] else [4])
          else
            (if i < 21 then [2] else [18, 16, 12, 4])
        else
          if i < 24 then
            (if i < 23 then [2] else [2])
          else
            (if i < 25 then [6, 4] else (if i < 26 then [6] else [2]))
      else
        if i < 31 then
          if i < 29 then
            (if i < 28 then [6, 4] else [18])
          else
            (if i < 30 then [2] else [18])
        else
          if i < 33 then
            (if i < 32 then [4, 2] else [4])
          else
            (if i < 34 then [2] else (if i < 35 then [22, 4] else [10]))
  else
    if i < 54 then
      if i < 45 then
        if i < 40 then
          if i < 38 then
            (if i < 37 then [12, 10] else [2])
          else
            (if i < 39 then [2] else [18, 16, 12])
        else
          if i < 42 then
            (if i < 41 then [4, 2] else [4])
          else
            (if i < 43 then [2] else (if i < 44 then [22, 20, 16, 4] else [2]))
      else
        if i < 49 then
          if i < 47 then
            (if i < 46 then [2] else [6, 4])
          else
            (if i < 48 then [6] else [2])
        else
          if i < 51 then
            (if i < 50 then [6, 4] else [18])
          else
            (if i < 52 then [2] else (if i < 53 then [40, 22, 18] else [4, 2]))
    else
      if i < 63 then
        if i < 58 then
          if i < 56 then
            (if i < 55 then [4] else [2])
          else
            (if i < 57 then [44, 26, 22, 4] else [73])
        else
          if i < 60 then
            (if i < 59 then [15, 13, 9] else [13, 11])
          else
            (if i < 61 then [13] else (if i < 62 then [2] else [19, 17, 13, 4]))
      else
        if i < 68 then
          if i < 65 then
            (if i < 64 then [2] else [2])
          else
            (if i < 66 then [6, 4] else (if i < 67 then [6] else [2]))
        else
          if i < 70 then
            (if i < 69 then [6, 4] else [15])
          else
            (if i < 71 then [2] else (if i < 72 then [59, 41, 37, 19, 15] else [10, 8, 4]))

private def expVec (n : ℕ) : V4 :=
  if n < 111 then initVFun n
  else
    let m := (n - 111) / 73
    let r := (n - 111) % 73
    addMul (baseVFun r) m (stepVFun r)

private def E (n : ℕ) : ℕ :=
  eval7 (expVec n)

private def allPow2 (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => f lo
  | d + 1, lo => allPow2 f d lo && allPow2 f d (lo + 2 ^ d)

private lemma allPow2_sound (f : ℕ → Bool) (d lo : ℕ) (h : allPow2 f d lo = true) :
    ∀ x, lo ≤ x → x < lo + 2 ^ d → f x = true := by
  induction d generalizing lo with
  | zero =>
    intro x h1 h2
    have hx : x = lo := by omega
    rw [hx]; exact h
  | succ d ih =>
    intro x h1 h2
    simp only [allPow2, Bool.and_eq_true] at h
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    by_cases hlt : x < lo + 2 ^ d
    · exact ih lo h.1 x h1 hlt
    · exact ih (lo + 2 ^ d) h.2 x (by omega) (by omega)

/-! ### Part 1: Properties of `eval7`, injectivity, and coprimality -/

private lemma eval7_pos (v : V4) : 0 < eval7 v := by
  unfold eval7; positivity

private lemma eval7_smooth (v : V4) {p : ℕ} (hp : Nat.Prime p) (hd : p ∣ eval7 v) : p ≤ 7 := by
  unfold eval7 at hd
  rcases hp.dvd_mul.mp hd with h123 | h7
  · rcases hp.dvd_mul.mp h123 with h12 | h5
    · rcases hp.dvd_mul.mp h12 with h2 | h3
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h2); omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h3); omega
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h5); omega
  · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h7); omega

private lemma eval7_addMul (b : V4) (m : ℕ) (s : V4) :
    eval7 (addMul b m s) = eval7 b * (eval7 s) ^ m := by
  unfold eval7 addMul
  simp only [pow_add, pow_mul, mul_pow]
  ring

private lemma factor_eval7_2 (v : V4) : (eval7 v).factorization 2 = v.1 := by
  unfold eval7
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity)]
  simp [Nat.Prime.factorization (by decide : Nat.Prime 2),
    Nat.Prime.factorization (by decide : Nat.Prime 3),
    Nat.Prime.factorization (by decide : Nat.Prime 5),
    Nat.Prime.factorization (by decide : Nat.Prime 7)]

private lemma factor_eval7_3 (v : V4) : (eval7 v).factorization 3 = v.2.1 := by
  unfold eval7
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity)]
  simp [Nat.Prime.factorization (by decide : Nat.Prime 2),
    Nat.Prime.factorization (by decide : Nat.Prime 3),
    Nat.Prime.factorization (by decide : Nat.Prime 5),
    Nat.Prime.factorization (by decide : Nat.Prime 7)]

private lemma factor_eval7_5 (v : V4) : (eval7 v).factorization 5 = v.2.2.1 := by
  unfold eval7
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity)]
  simp [Nat.Prime.factorization (by decide : Nat.Prime 2),
    Nat.Prime.factorization (by decide : Nat.Prime 3),
    Nat.Prime.factorization (by decide : Nat.Prime 5),
    Nat.Prime.factorization (by decide : Nat.Prime 7)]

private lemma factor_eval7_7 (v : V4) : (eval7 v).factorization 7 = v.2.2.2 := by
  unfold eval7
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity)]
  simp [Nat.Prime.factorization (by decide : Nat.Prime 2),
    Nat.Prime.factorization (by decide : Nat.Prime 3),
    Nat.Prime.factorization (by decide : Nat.Prime 5),
    Nat.Prime.factorization (by decide : Nat.Prime 7)]

private lemma eval7_inj {v w : V4} (h : eval7 v = eval7 w) : v = w := by
  have h2 : v.1 = w.1 := by rw [← factor_eval7_2 v, ← factor_eval7_2 w, h]
  have h3 : v.2.1 = w.2.1 := by rw [← factor_eval7_3 v, ← factor_eval7_3 w, h]
  have h5 : v.2.2.1 = w.2.2.1 := by rw [← factor_eval7_5 v, ← factor_eval7_5 w, h]
  have h7 : v.2.2.2 = w.2.2.2 := by rw [← factor_eval7_7 v, ← factor_eval7_7 w, h]
  rcases v with ⟨a1, b1, c1, d1⟩
  rcases w with ⟨a2, b2, c2, d2⟩
  simp_all

private lemma dvd_eval7_2 {v : V4} : 2 ∣ eval7 v ↔ 1 ≤ v.1 := by
  rw [(by decide : Nat.Prime 2).dvd_iff_one_le_factorization (ne_of_gt (eval7_pos v)), factor_eval7_2]

private lemma dvd_eval7_3 {v : V4} : 3 ∣ eval7 v ↔ 1 ≤ v.2.1 := by
  rw [(by decide : Nat.Prime 3).dvd_iff_one_le_factorization (ne_of_gt (eval7_pos v)), factor_eval7_3]

private lemma dvd_eval7_5 {v : V4} : 5 ∣ eval7 v ↔ 1 ≤ v.2.2.1 := by
  rw [(by decide : Nat.Prime 5).dvd_iff_one_le_factorization (ne_of_gt (eval7_pos v)), factor_eval7_5]

private lemma dvd_eval7_7 {v : V4} : 7 ∣ eval7 v ↔ 1 ≤ v.2.2.2 := by
  rw [(by decide : Nat.Prime 7).dvd_iff_one_le_factorization (ne_of_gt (eval7_pos v)), factor_eval7_7]

private lemma coprime_eval7_iff (v w : V4) :
    Nat.Coprime (eval7 v) (eval7 w) ↔ copVec v w = true := by
  unfold copVec
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  constructor
  · intro h
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · by_contra hc; push Not at hc
      have h2 := Nat.dvd_gcd ((dvd_eval7_2 (v := v)).mpr (by omega)) ((dvd_eval7_2 (v := w)).mpr (by omega))
      rw [h.gcd_eq_one] at h2; omega
    · by_contra hc; push Not at hc
      have h3 := Nat.dvd_gcd ((dvd_eval7_3 (v := v)).mpr (by omega)) ((dvd_eval7_3 (v := w)).mpr (by omega))
      rw [h.gcd_eq_one] at h3; omega
    · by_contra hc; push Not at hc
      have h5 := Nat.dvd_gcd ((dvd_eval7_5 (v := v)).mpr (by omega)) ((dvd_eval7_5 (v := w)).mpr (by omega))
      rw [h.gcd_eq_one] at h5; omega
    · by_contra hc; push Not at hc
      have h7 := Nat.dvd_gcd ((dvd_eval7_7 (v := v)).mpr (by omega)) ((dvd_eval7_7 (v := w)).mpr (by omega))
      rw [h.gcd_eq_one] at h7; omega
  · rintro ⟨⟨⟨h2, h3⟩, h5⟩, h7⟩
    refine Nat.coprime_of_dvd fun p hp hpv hpw => ?_
    have hle := eval7_smooth v hp hpv
    interval_cases p
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · have := dvd_eval7_2.mp hpv; have := dvd_eval7_2.mp hpw; omega
    · have := dvd_eval7_3.mp hpv; have := dvd_eval7_3.mp hpw; omega
    · exact absurd hp (by decide)
    · have := dvd_eval7_5.mp hpv; have := dvd_eval7_5.mp hpw; omega
    · exact absurd hp (by decide)
    · have := dvd_eval7_7.mp hpv; have := dvd_eval7_7.mp hpw; omega

/-! ### Part 2: Finite ray disjointness and global injectivity of `E` -/

private def axisOf (s : V4) : ℕ :=
  if 0 < s.1 then 0
  else if 0 < s.2.1 then 1
  else if 0 < s.2.2.1 then 2
  else 3

private def getCoord (v : V4) : ℕ → ℕ
  | 0 => v.1
  | 1 => v.2.1
  | 2 => v.2.2.1
  | _ => v.2.2.2

private def isSingleAxis (s : V4) : Bool :=
  let a := axisOf s
  0 < getCoord s a &&
  (a == 0 || s.1 == 0) &&
  (a == 1 || s.2.1 == 0) &&
  (a == 2 || s.2.2.1 == 0) &&
  (a == 3 || s.2.2.2 == 0)

private def notOnRay (b s v : V4) : Bool :=
  let a := axisOf s
  let sa := getCoord s a
  let ba := getCoord b a
  let va := getCoord v a
  (a != 0 && v.1 != b.1) ||
  (a != 1 && v.2.1 != b.2.1) ||
  (a != 2 && v.2.2.1 != b.2.2.1) ||
  (a != 3 && v.2.2.2 != b.2.2.2) ||
  (va < ba) ||
  ((va - ba) % sa != 0)

private def raysDisjoint (b1 s1 b2 s2 : V4) : Bool :=
  let a1 := axisOf s1
  let a2 := axisOf s2
  if a1 == a2 then
    let g := Nat.gcd (getCoord s1 a1) (getCoord s2 a1)
    (a1 != 0 && b1.1 != b2.1) ||
    (a1 != 1 && b1.2.1 != b2.2.1) ||
    (a1 != 2 && b1.2.2.1 != b2.2.2.1) ||
    (a1 != 3 && b1.2.2.2 != b2.2.2.2) ||
    (getCoord b1 a1 % g != getCoord b2 a1 % g)
  else
    let s1a := getCoord s1 a1
    let s2a := getCoord s2 a2
    (a1 != 0 && a2 != 0 && b1.1 != b2.1) ||
    (a1 != 1 && a2 != 1 && b1.2.1 != b2.2.1) ||
    (a1 != 2 && a2 != 2 && b1.2.2.1 != b2.2.2.1) ||
    (a1 != 3 && a2 != 3 && b1.2.2.2 != b2.2.2.2) ||
    (getCoord b2 a1 < getCoord b1 a1) ||
    ((getCoord b2 a1 - getCoord b1 a1) % s1a != 0) ||
    (getCoord b1 a2 < getCoord b2 a2) ||
    ((getCoord b1 a2 - getCoord b2 a2) % s2a != 0)

private lemma addMul_getCoord_eq (b s : V4) (m : ℕ) (i : ℕ) (hi : i < 4) :
    getCoord (addMul b m s) i = getCoord b i + m * getCoord s i := by
  interval_cases i <;> rfl

private lemma singleAxis_coord_zero {s : V4} (hs : isSingleAxis s = true) {i : ℕ}
    (hi : i < 4) (hne : i ≠ axisOf s) : getCoord s i = 0 := by
  unfold isSingleAxis at hs
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hs
  rcases hs with ⟨⟨⟨⟨_, h0⟩, h1⟩, h2⟩, h3⟩
  interval_cases i
  · rcases h0 with h | h; exact absurd h.symm hne; exact h
  · rcases h1 with h | h; exact absurd h.symm hne; exact h
  · rcases h2 with h | h; exact absurd h.symm hne; exact h
  · rcases h3 with h | h; exact absurd h.symm hne; exact h

private lemma axisOf_lt (s : V4) : axisOf s < 4 := by
  unfold axisOf; split_ifs <;> omega

private lemma notOnRay_sound {b s v : V4} (hs : isSingleAxis s = true)
    (hdisj : notOnRay b s v = true) (m : ℕ) : v ≠ addMul b m s := by
  intro heq
  have ha_lt : axisOf s < 4 := axisOf_lt s
  have hcoord : ∀ i < 4, getCoord v i = getCoord b i + m * getCoord s i := fun i hi => by
    rw [heq, addMul_getCoord_eq b s m i hi]
  unfold notOnRay at hdisj
  simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hdisj
  rcases hdisj with (((((h0 | h1) | h2) | h3) | hlt) | hmod)
  · have hz := singleAxis_coord_zero hs (by omega : 0 < 4) (Ne.symm h0.1)
    have hc := hcoord 0 (by omega); rw [hz, mul_zero, add_zero] at hc; exact h0.2 hc
  · have hz := singleAxis_coord_zero hs (by omega : 1 < 4) (Ne.symm h1.1)
    have hc := hcoord 1 (by omega); rw [hz, mul_zero, add_zero] at hc; exact h1.2 hc
  · have hz := singleAxis_coord_zero hs (by omega : 2 < 4) (Ne.symm h2.1)
    have hc := hcoord 2 (by omega); rw [hz, mul_zero, add_zero] at hc; exact h2.2 hc
  · have hz := singleAxis_coord_zero hs (by omega : 3 < 4) (Ne.symm h3.1)
    have hc := hcoord 3 (by omega); rw [hz, mul_zero, add_zero] at hc; exact h3.2 hc
  · have hc := hcoord (axisOf s) ha_lt; omega
  · have hc := hcoord (axisOf s) ha_lt
    have hsub : getCoord v (axisOf s) - getCoord b (axisOf s) = m * getCoord s (axisOf s) := by omega
    rw [hsub, Nat.mul_mod_left] at hmod
    exact hmod rfl

private lemma raysDisjoint_sound {b1 s1 b2 s2 : V4}
    (hs1 : isSingleAxis s1 = true) (hs2 : isSingleAxis s2 = true)
    (hdisj : raysDisjoint b1 s1 b2 s2 = true) (m1 m2 : ℕ) :
    addMul b1 m1 s1 ≠ addMul b2 m2 s2 := by
  intro heq
  have ha1 : axisOf s1 < 4 := axisOf_lt s1
  have ha2 : axisOf s2 < 4 := axisOf_lt s2
  have hcoord : ∀ i < 4, getCoord b1 i + m1 * getCoord s1 i = getCoord b2 i + m2 * getCoord s2 i :=
    fun i hi => by
      have := congrArg (fun v => getCoord v i) heq
      rwa [addMul_getCoord_eq b1 s1 m1 i hi, addMul_getCoord_eq b2 s2 m2 i hi] at this
  unfold raysDisjoint at hdisj
  by_cases haeq : axisOf s1 = axisOf s2
  · simp only [haeq, beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne] at hdisj
    rcases hdisj with ((((h0 | h1) | h2) | h3) | hmod)
    · have z1 := singleAxis_coord_zero hs1 (by omega : 0 < 4) (by omega)
      have z2 := singleAxis_coord_zero hs2 (by omega : 0 < 4) (by omega)
      have hc := hcoord 0 (by omega); rw [z1, z2, mul_zero, mul_zero, add_zero, add_zero] at hc; exact h0.2 hc
    · have z1 := singleAxis_coord_zero hs1 (by omega : 1 < 4) (by omega)
      have z2 := singleAxis_coord_zero hs2 (by omega : 1 < 4) (by omega)
      have hc := hcoord 1 (by omega); rw [z1, z2, mul_zero, mul_zero, add_zero, add_zero] at hc; exact h1.2 hc
    · have z1 := singleAxis_coord_zero hs1 (by omega : 2 < 4) (by omega)
      have z2 := singleAxis_coord_zero hs2 (by omega : 2 < 4) (by omega)
      have hc := hcoord 2 (by omega); rw [z1, z2, mul_zero, mul_zero, add_zero, add_zero] at hc; exact h2.2 hc
    · have z1 := singleAxis_coord_zero hs1 (by omega : 3 < 4) (by omega)
      have z2 := singleAxis_coord_zero hs2 (by omega : 3 < 4) (by omega)
      have hc := hcoord 3 (by omega); rw [z1, z2, mul_zero, mul_zero, add_zero, add_zero] at hc; exact h3.2 hc
    · have hc := hcoord (axisOf s2) ha2
      set g := Nat.gcd (getCoord s1 (axisOf s2)) (getCoord s2 (axisOf s2))
      have hg1 : g ∣ getCoord s1 (axisOf s2) := Nat.gcd_dvd_left _ _
      have hg2 : g ∣ getCoord s2 (axisOf s2) := Nat.gcd_dvd_right _ _
      have h1 : (getCoord b1 (axisOf s2) + m1 * getCoord s1 (axisOf s2)) % g =
          getCoord b1 (axisOf s2) % g := by
        rcases hg1 with ⟨k, hk⟩
        rw [hk, show m1 * (g * k) = g * (m1 * k) by ring, Nat.add_mul_mod_self_left]
      have h2 : (getCoord b2 (axisOf s2) + m2 * getCoord s2 (axisOf s2)) % g =
          getCoord b2 (axisOf s2) % g := by
        rcases hg2 with ⟨k, hk⟩
        rw [hk, show m2 * (g * k) = g * (m2 * k) by ring, Nat.add_mul_mod_self_left]
      rw [← h1, hc, h2] at hmod
      exact hmod rfl
  · simp only [show (axisOf s1 == axisOf s2) = false from beq_false_of_ne haeq, Bool.false_eq_true,
      ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hdisj
    rcases hdisj with (((((((h0 | h1) | h2) | h3) | hlt1) | hm1) | hlt2) | hm2)
    · have z1 := singleAxis_coord_zero hs1 (by omega : 0 < 4) (Ne.symm h0.1.1)
      have z2 := singleAxis_coord_zero hs2 (by omega : 0 < 4) (Ne.symm h0.1.2)
      have hc := hcoord 0 (by omega); rw [z1, z2, mul_zero, mul_zero, add_zero, add_zero] at hc; exact h0.2 hc
    · have z1 := singleAxis_coord_zero hs1 (by omega : 1 < 4) (Ne.symm h1.1.1)
      have z2 := singleAxis_coord_zero hs2 (by omega : 1 < 4) (Ne.symm h1.1.2)
      have hc := hcoord 1 (by omega); rw [z1, z2, mul_zero, mul_zero, add_zero, add_zero] at hc; exact h1.2 hc
    · have z1 := singleAxis_coord_zero hs1 (by omega : 2 < 4) (Ne.symm h2.1.1)
      have z2 := singleAxis_coord_zero hs2 (by omega : 2 < 4) (Ne.symm h2.1.2)
      have hc := hcoord 2 (by omega); rw [z1, z2, mul_zero, mul_zero, add_zero, add_zero] at hc; exact h2.2 hc
    · have z1 := singleAxis_coord_zero hs1 (by omega : 3 < 4) (Ne.symm h3.1.1)
      have z2 := singleAxis_coord_zero hs2 (by omega : 3 < 4) (Ne.symm h3.1.2)
      have hc := hcoord 3 (by omega); rw [z1, z2, mul_zero, mul_zero, add_zero, add_zero] at hc; exact h3.2 hc
    · have z2 := singleAxis_coord_zero hs2 ha1 haeq
      have hc := hcoord (axisOf s1) ha1; rw [z2, mul_zero, add_zero] at hc; omega
    · have z2 := singleAxis_coord_zero hs2 ha1 haeq
      have hc := hcoord (axisOf s1) ha1; rw [z2, mul_zero, add_zero] at hc
      have hsub : getCoord b2 (axisOf s1) - getCoord b1 (axisOf s1) = m1 * getCoord s1 (axisOf s1) := by omega
      rw [hsub, Nat.mul_mod_left] at hm1; exact hm1 rfl
    · have z1 := singleAxis_coord_zero hs1 ha2 (Ne.symm haeq)
      have hc := hcoord (axisOf s2) ha2; rw [z1, mul_zero, add_zero] at hc; omega
    · have z1 := singleAxis_coord_zero hs1 ha2 (Ne.symm haeq)
      have hc := hcoord (axisOf s2) ha2; rw [z1, mul_zero, add_zero] at hc
      have hsub : getCoord b1 (axisOf s2) - getCoord b2 (axisOf s2) = m2 * getCoord s2 (axisOf s2) := by omega
      rw [hsub, Nat.mul_mod_left] at hm2; exact hm2 rfl

private lemma check_singleAxis_all :
    allPow2 (fun r => if 73 ≤ r then true else isSingleAxis (stepVFun r)) 7 0 = true := by decide

private lemma check_singleAxis (r : ℕ) (hr : r < 73) : isSingleAxis (stepVFun r) = true := by
  have h := allPow2_sound _ 7 0 check_singleAxis_all r (by omega) (by omega)
  simpa [show ¬ (73 ≤ r) by omega] using h

private lemma check_rad_const_all :
    allPow2 (fun r =>
      if 73 ≤ r then true else
      let b := baseVFun r
      let s := stepVFun r
      (s.1 == 0 || 0 < b.1) && (s.2.1 == 0 || 0 < b.2.1) &&
      (s.2.2.1 == 0 || 0 < b.2.2.1) && (s.2.2.2 == 0 || 0 < b.2.2.2)) 7 0 = true := by decide

private lemma check_init_inj_all :
    allPow2 (fun i =>
      if i == 0 || 111 ≤ i then true else
      allPow2 (fun j => if j ≤ i || 111 ≤ j then true else initVFun i != initVFun j) 7 0) 7 0 = true := by decide

private lemma check_init_ray_disj_all :
    allPow2 (fun i =>
      if i == 0 || 111 ≤ i then true else
      allPow2 (fun r => if 73 ≤ r then true else notOnRay (baseVFun r) (stepVFun r) (initVFun i)) 7 0) 7 0 = true := by decide

private lemma check_ray_ray_disj_all :
    allPow2 (fun r1 =>
      if 73 ≤ r1 then true else
      allPow2 (fun r2 =>
        if 73 ≤ r2 || r1 == r2 then true
        else raysDisjoint (baseVFun r1) (stepVFun r1) (baseVFun r2) (stepVFun r2)) 7 0) 7 0 = true := by decide

private lemma E_inj {i j : ℕ} (hi : 1 ≤ i) (hlt : i < j) : E i ≠ E j := by
  intro heq
  have hv : expVec i = expVec j := eval7_inj heq
  by_cases hi1 : i < 111
  · by_cases hj1 : j < 111
    · simp only [expVec, hi1, hj1, ↓reduceIte] at hv
      have h1 := allPow2_sound _ 7 0 check_init_inj_all i (by omega) (by omega)
      have h1' : allPow2 (fun j => if j ≤ i || 111 ≤ j then true else initVFun i != initVFun j) 7 0 = true := by
        simpa [show i ≠ 0 by omega, show ¬ (111 ≤ i) by omega] using h1
      have h2 := allPow2_sound _ 7 0 h1' j (by omega) (by omega)
      have hne : initVFun i ≠ initVFun j := by
        simpa [show ¬ (j ≤ i) by omega, show ¬ (111 ≤ j) by omega] using h2
      exact hne hv
    · simp only [expVec, hi1, hj1, ↓reduceIte] at hv
      set r := (j - 111) % 73
      have hr : r < 73 := Nat.mod_lt _ (by decide)
      have h1 := allPow2_sound _ 7 0 check_init_ray_disj_all i (by omega) (by omega)
      have h1' : allPow2 (fun r => if 73 ≤ r then true else notOnRay (baseVFun r) (stepVFun r) (initVFun i)) 7 0 = true := by
        simpa [show i ≠ 0 by omega, show ¬ (111 ≤ i) by omega] using h1
      have h2 := allPow2_sound _ 7 0 h1' r (by omega) (by omega)
      have hdisj : notOnRay (baseVFun r) (stepVFun r) (initVFun i) = true := by
        simpa [show ¬ (73 ≤ r) by omega] using h2
      exact notOnRay_sound (check_singleAxis r hr) hdisj ((j - 111) / 73) hv
  · have hj1 : ¬ (j < 111) := by omega
    simp only [expVec, hi1, hj1, ↓reduceIte] at hv
    set r1 := (i - 111) % 73
    set r2 := (j - 111) % 73
    have hr1 : r1 < 73 := Nat.mod_lt _ (by decide)
    have hr2 : r2 < 73 := Nat.mod_lt _ (by decide)
    by_cases hreq : r1 = r2
    · have hm : (i - 111) / 73 < (j - 111) / 73 := by omega
      rw [hreq] at hv
      have hs := check_singleAxis r2 hr2
      set s := stepVFun r2
      have ha : axisOf s < 4 := axisOf_lt s
      have hpos : 0 < getCoord s (axisOf s) := by
        unfold isSingleAxis at hs; simp only [Bool.and_eq_true, decide_eq_true_eq] at hs; exact hs.1.1.1.1
      have hc := congrArg (fun v => getCoord v (axisOf s)) hv
      rw [addMul_getCoord_eq _ _ _ _ ha, addMul_getCoord_eq _ _ _ _ ha] at hc
      have hlt_mul : (i - 111) / 73 * getCoord s (axisOf s) < (j - 111) / 73 * getCoord s (axisOf s) :=
        Nat.mul_lt_mul_of_pos_right hm hpos
      omega
    · have h1 := allPow2_sound _ 7 0 check_ray_ray_disj_all r1 (by omega) (by omega)
      have h1' : allPow2 (fun r2 =>
          if 73 ≤ r2 || r1 == r2 then true
          else raysDisjoint (baseVFun r1) (stepVFun r1) (baseVFun r2) (stepVFun r2)) 7 0 = true := by
        simpa [show ¬ (73 ≤ r1) by omega] using h1
      have h2 := allPow2_sound _ 7 0 h1' r2 (by omega) (by omega)
      have hdisj : raysDisjoint (baseVFun r1) (stepVFun r1) (baseVFun r2) (stepVFun r2) = true := by
        simpa [show ¬ (73 ≤ r2) by omega, hreq] using h2
      exact raysDisjoint_sound (check_singleAxis r1 hr1) (check_singleAxis r2 hr2)
        hdisj ((i - 111) / 73) ((j - 111) / 73) hv

private lemma bne_zero_add_mul (b s m : ℕ) (h : s = 0 ∨ 0 < b) :
    (b + m * s != 0) = (b != 0) := by
  rcases h with rfl | hb
  · simp
  · have h1 : b + m * s ≠ 0 := by omega
    have h2 : b ≠ 0 := by omega
    rw [bne_iff_ne.mpr h1, bne_iff_ne.mpr h2]

private lemma expVec_rad_eq_base (n : ℕ) (hn : 111 ≤ n) :
    radVec (expVec n) = radVec (baseVFun ((n - 111) % 73)) := by
  have hnot : ¬ (n < 111) := by omega
  simp only [expVec, hnot, ↓reduceIte]
  set r := (n - 111) % 73
  have hr : r < 73 := Nat.mod_lt _ (by decide)
  have hrc0 := allPow2_sound _ 7 0 check_rad_const_all r (by omega) (by omega)
  have hrc : ((stepVFun r).1 == 0 || 0 < (baseVFun r).1) &&
      ((stepVFun r).2.1 == 0 || 0 < (baseVFun r).2.1) &&
      ((stepVFun r).2.2.1 == 0 || 0 < (baseVFun r).2.2.1) &&
      ((stepVFun r).2.2.2 == 0 || 0 < (baseVFun r).2.2.2) = true := by
    simpa [show ¬ (73 ≤ r) by omega] using hrc0
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hrc
  rcases hrc with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  unfold radVec addMul
  rw [bne_zero_add_mul _ _ _ h1, bne_zero_add_mul _ _ _ h2,
    bne_zero_add_mul _ _ _ h3, bne_zero_add_mul _ _ _ h4]

private lemma copVec_of_radVec (v w : V4) :
    copVec v w =
      ((!(radVec v).1 || !(radVec w).1) &&
       (!(radVec v).2.1 || !(radVec w).2.1) &&
       (!(radVec v).2.2.1 || !(radVec w).2.2.1) &&
       (!(radVec v).2.2.2 || !(radVec w).2.2.2)) := by
  unfold copVec radVec
  simp [bne]

private lemma coprime_E_eq_base {i j : ℕ} (hi : 111 ≤ i) (hj : 111 ≤ j) :
    Nat.Coprime (E i) (E j) ↔
      copVec (baseVFun ((i - 111) % 73)) (baseVFun ((j - 111) % 73)) = true := by
  unfold E
  rw [coprime_eval7_iff, copVec_of_radVec, expVec_rad_eq_base i hi, expVec_rad_eq_base j hj,
    ← copVec_of_radVec]

private lemma coprime_E_init_base {i j : ℕ} (hi : i < 111) (hj : 111 ≤ j) :
    Nat.Coprime (E i) (E j) ↔
      copVec (initVFun i) (baseVFun ((j - 111) % 73)) = true := by
  unfold E
  rw [coprime_eval7_iff, copVec_of_radVec, expVec_rad_eq_base j hj, ← copVec_of_radVec]
  simp [expVec, hi]

/-! ### Part 3: Finite verification of initial steps (`n = 3..183`) and periodic step (`n >= 184`) -/

private def checkInitStep (n : ℕ) : Bool :=
  let gIdx := initGFun n
  let M := initMFun n
  let hs := initHFun n
  (1 ≤ gIdx) && (gIdx < n) &&
  copVec (expVec gIdx) (expVec (n - 1)) &&
  (allPow2 (fun j =>
    if j == 0 || n ≤ j then true
    else if copVec (expVec j) (expVec (n - 1)) then E j ≤ E gIdx else true) 8 0) &&
  (1 ≤ M) && (M ≤ 8) && (E n == M * E gIdx) && (hs.length == M - 1) &&
  (allPow2 (fun idx =>
    if M - 1 ≤ idx then true
    else
      let h := hs.getD idx 0
      (1 ≤ h) && (h < n) && ((idx + 1) * E gIdx == E h)) 3 0)

private lemma check_init_steps_all :
    allPow2 (fun n => if n < 3 || 184 ≤ n then true else checkInitStep n) 8 0 = true := by decide

private lemma check_init_steps (n : ℕ) (hn3 : 3 ≤ n) (hn184 : n < 184) :
    checkInitStep n = true := by
  have h := allPow2_sound _ 8 0 check_init_steps_all n (by omega) (by omega)
  simpa [show ¬ (n < 3) by omega, show ¬ (184 ≤ n) by omega] using h

private def Bval (r : ℕ) : ℕ := eval7 (baseVFun r)
private def Rval (r : ℕ) : ℕ := eval7 (stepVFun r)

private def checkPerStep (r : ℕ) : Bool :=
  let n1 := 184 + r
  let D := perDFun r
  let M := perMFun r
  let hs := perHFun r
  let gIdx := n1 - D
  let prevR := (r + 72) % 73
  let gR := (gIdx - 111) % 73
  (1 ≤ D) && (D ≤ 73) && (1 ≤ M) && (M ≤ 8) &&
  copVec (baseVFun gR) (baseVFun prevR) &&
  (allPow2 (fun j =>
    if j == 0 || 111 ≤ j then true
    else if copVec (initVFun j) (baseVFun prevR)
         then eval7 (initVFun j) ≤ E gIdx else true) 7 0) &&
  (allPow2 (fun s =>
    if 73 ≤ s then true
    else if copVec (baseVFun s) (baseVFun prevR) then
      let val_s := Bval s * (if s < r then Rval s else 1)
      (val_s ≤ E gIdx) && (Rval s ≤ Rval gR)
    else true) 7 0) &&
  (Rval gR == Rval r) && (E n1 == M * E gIdx) &&
  (hs.length == M - 1) &&
  (allPow2 (fun idx =>
    if M - 1 ≤ idx then true
    else
      let C := hs.getD idx 0
      let cIdx := n1 - C
      let cR := (cIdx - 111) % 73
      (1 ≤ C) && (C ≤ 73) && (Rval cR == Rval gR) && ((idx + 1) * E gIdx == E cIdx)) 3 0)

private lemma check_per_steps_all :
    allPow2 (fun r => if 73 ≤ r then true else checkPerStep r) 7 0 = true := by decide

private lemma check_per_steps (r : ℕ) (hr : r < 73) :
    checkPerStep r = true := by
  have h := allPow2_sound _ 7 0 check_per_steps_all r (by omega) (by omega)
  simpa [show ¬ (73 ≤ r) by omega] using h

private lemma E_periodic_scale (n : ℕ) (hn : 111 ≤ n) :
    E n = Bval ((n - 111) % 73) * (Rval ((n - 111) % 73)) ^ ((n - 111) / 73) := by
  unfold E Bval Rval
  have hnot : ¬ (n < 111) := by omega
  simp only [expVec, hnot, ↓reduceIte]
  exact eval7_addMul _ _ _

private lemma E_step (n : ℕ) (hn : 3 ≤ n) :
    ∃ gIdx M : ℕ,
      1 ≤ gIdx ∧ gIdx < n ∧
      Nat.Coprime (E gIdx) (E (n - 1)) ∧
      (∀ j, 1 ≤ j → j < n → Nat.Coprime (E j) (E (n - 1)) → E j ≤ E gIdx) ∧
      1 ≤ M ∧ E n = M * E gIdx ∧
      (∀ k, 1 ≤ k → k < M → ∃ hIdx, 1 ≤ hIdx ∧ hIdx < n ∧ k * E gIdx = E hIdx) := by
  by_cases hlt : n < 184
  · have hc := check_init_steps n hn hlt
    unfold checkInitStep at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨hg1, hgn⟩, hcop⟩, hallj⟩, hM1⟩, hM8⟩, hEn⟩, hlen⟩, hallk⟩
    refine ⟨initGFun n, initMFun n, hg1, hgn, (coprime_eval7_iff _ _).mpr hcop, ?_, hM1, hEn, ?_⟩
    · intro j hj1 hjn hjcop
      have hj := allPow2_sound _ 8 0 hallj j (by omega) (by omega)
      have h0 : (j == 0 || decide (n ≤ j)) = false := by
        simp [show j ≠ 0 by omega, show ¬ (n ≤ j) by omega]
      have hcv : copVec (expVec j) (expVec (n - 1)) = true := (coprime_eval7_iff _ _).mp hjcop
      simpa [h0, hcv] using hj
    · intro k hk1 hkM
      have hk := allPow2_sound _ 3 0 hallk (k - 1) (by omega) (by omega)
      have hnot : ¬ (initMFun n - 1 ≤ k - 1) := by omega
      simp only [hnot, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
        show k - 1 + 1 = k by omega] at hk
      exact ⟨(initHFun n).getD (k - 1) 0, hk.1.1, hk.1.2, hk.2⟩
  · set m := (n - 111) / 73
    set r := (n - 111) % 73
    have hm1 : 1 ≤ m := by omega
    have hr : r < 73 := Nat.mod_lt _ (by decide)
    have hn_eq : n = 111 + 73 * m + r := by omega
    have hc := check_per_steps r hr
    unfold checkPerStep at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hD1, hD73⟩, hM1⟩, hM8⟩, hcop⟩, hallInit⟩, hallPer⟩, hRg⟩, hEn1⟩, hlen⟩, hallk⟩
    set D := perDFun r
    set M := perMFun r
    set gIdx := n - D
    set g1 := 184 + r - D
    have hgIdx_ge : 111 ≤ gIdx := by omega
    have hg1_ge : 111 ≤ g1 := by omega
    have hprev_ge : 111 ≤ n - 1 := by omega
    have hg_mod : (gIdx - 111) % 73 = (g1 - 111) % 73 := by
      have : gIdx - 111 = g1 - 111 + 73 * (m - 1) := by omega
      rw [this, Nat.add_mul_mod_self_left]
    have hg_div : (gIdx - 111) / 73 = (g1 - 111) / 73 + (m - 1) := by omega
    have hprev_mod : (n - 1 - 111) % 73 = (r + 72) % 73 := by
      have : n - 1 - 111 = (r + 72) + 73 * (m - 1) := by omega
      rw [this, Nat.add_mul_mod_self_left]
    have hEg_scale : E gIdx = E g1 * (Rval ((g1 - 111) % 73)) ^ (m - 1) := by
      rw [E_periodic_scale gIdx hgIdx_ge, E_periodic_scale g1 hg1_ge, hg_mod, hg_div, pow_add, mul_assoc]
    have hEn_scale : E n = E (184 + r) * (Rval r) ^ (m - 1) := by
      rw [E_periodic_scale n (by omega), E_periodic_scale (184 + r) (by omega)]
      have hm_eq : (n - 111) / 73 = (184 + r - 111) / 73 + (m - 1) := by omega
      have hr_eq : (184 + r - 111) % 73 = r := by omega
      rw [hr_eq, hm_eq, pow_add, mul_assoc]
    have hRg_pos : 1 ≤ Rval ((g1 - 111) % 73) := eval7_pos _
    refine ⟨gIdx, M, by omega, by omega, ?_, ?_, hM1, ?_, ?_⟩
    · rw [coprime_E_eq_base hgIdx_ge hprev_ge, hg_mod, hprev_mod]
      exact hcop
    · intro j hj1 hjn hjcop
      by_cases hj111 : j < 111
      · rw [coprime_E_init_base hj111 hprev_ge, hprev_mod] at hjcop
        have h1 := allPow2_sound _ 7 0 hallInit j (by omega) (by omega)
        have h0 : (j == 0 || decide (111 ≤ j)) = false := by
          simp [show j ≠ 0 by omega, show ¬ (111 ≤ j) by omega]
        have hle1 : E j ≤ E g1 := by
          have h1b : eval7 (initVFun j) ≤ E g1 := by simpa [h0, hjcop] using h1
          simpa [E, expVec, hj111] using h1b
        have hpow1 : 1 ≤ (Rval ((g1 - 111) % 73)) ^ (m - 1) := Nat.one_le_pow _ _ hRg_pos
        rw [hEg_scale]
        exact le_trans hle1 (Nat.le_mul_of_pos_right _ hpow1)
      · have hj_ge : 111 ≤ j := by omega
        set s := (j - 111) % 73
        set mj := (j - 111) / 73
        have hs : s < 73 := Nat.mod_lt _ (by decide)
        rw [coprime_E_eq_base hj_ge hprev_ge, hprev_mod] at hjcop
        change copVec (baseVFun s) (baseVFun ((r + 72) % 73)) = true at hjcop
        have hper := allPow2_sound _ 7 0 hallPer s (by omega) (by omega)
        have hsnot : ¬ (73 ≤ s) := by omega
        rw [if_neg hsnot, if_pos hjcop] at hper
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hper
        rcases hper with ⟨hle1, hRle⟩
        rw [E_periodic_scale j hj_ge, hEg_scale]
        change Bval s * Rval s ^ mj ≤ E g1 * Rval ((g1 - 111) % 73) ^ (m - 1)
        have hRs_pos : 1 ≤ Rval s := eval7_pos _
        by_cases hsr : s < r
        · have hmj_le : mj ≤ m := by omega
          simp only [hsr, ↓reduceIte] at hle1
          have hstep1 : Bval s * Rval s ^ mj ≤ Bval s * Rval s ^ m :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hRs_pos hmj_le)
          have hpow_split : Bval s * Rval s ^ m = (Bval s * Rval s) * Rval s ^ (m - 1) := by
            conv_lhs => rw [show m = 1 + (m - 1) by omega]
            rw [pow_add, pow_one, mul_assoc]
          have hstep2 : (Bval s * Rval s) * Rval s ^ (m - 1) ≤
              E g1 * Rval ((g1 - 111) % 73) ^ (m - 1) :=
            Nat.mul_le_mul hle1 (Nat.pow_le_pow_left hRle _)
          rw [hpow_split] at hstep1
          exact le_trans hstep1 hstep2
        · have hmj_le : mj ≤ m - 1 := by omega
          simp only [hsr, ↓reduceIte, mul_one] at hle1
          have hstep1 : Bval s * Rval s ^ mj ≤ Bval s * Rval s ^ (m - 1) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hRs_pos hmj_le)
          have hstep2 : Bval s * Rval s ^ (m - 1) ≤
              E g1 * Rval ((g1 - 111) % 73) ^ (m - 1) :=
            Nat.mul_le_mul hle1 (Nat.pow_le_pow_left hRle _)
          exact le_trans hstep1 hstep2
    · rw [hEn_scale, hEg_scale, hEn1, hRg]
      ring
    · intro k hk1 hkM
      have hk := allPow2_sound _ 3 0 hallk (k - 1) (by omega) (by omega)
      have hnot : ¬ (M - 1 ≤ k - 1) := by omega
      simp only [hnot, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
        show k - 1 + 1 = k by omega] at hk
      rcases hk with ⟨⟨⟨hC1, hC73⟩, hRc⟩, hEk⟩
      set C := (perHFun r).getD (k - 1) 0
      set cIdx := n - C
      set c1 := 184 + r - C
      have hcIdx_ge : 111 ≤ cIdx := by omega
      have hc1_ge : 111 ≤ c1 := by omega
      have hc_mod : (cIdx - 111) % 73 = (c1 - 111) % 73 := by
        have : cIdx - 111 = c1 - 111 + 73 * (m - 1) := by omega
        rw [this, Nat.add_mul_mod_self_left]
      have hc_div : (cIdx - 111) / 73 = (c1 - 111) / 73 + (m - 1) := by omega
      have hEc_scale : E cIdx = E c1 * (Rval ((c1 - 111) % 73)) ^ (m - 1) := by
        rw [E_periodic_scale cIdx hcIdx_ge, E_periodic_scale c1 hc1_ge, hc_mod, hc_div, pow_add, mul_assoc]
      refine ⟨cIdx, by omega, by omega, ?_⟩
      rw [hEg_scale, hEc_scale, hRc, ← mul_assoc, hEk]

/-! ### Part 4: Connect `a365536Rev` to `E` and conclude 7-smoothness -/

private lemma foldl_max_ge (l : List ℕ) (acc : ℕ) : acc ≤ l.foldl max acc := by
  induction l generalizing acc with
  | nil => exact le_rfl
  | cons x xs ih =>
    exact le_trans (le_max_left acc x) (ih (max acc x))

private lemma foldl_max_le_of_le (l : List ℕ) (acc g : ℕ)
    (hacc : acc ≤ g) (hle : ∀ x ∈ l, x ≤ g) : l.foldl max acc ≤ g := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
    exact ih (max acc x) (max_le hacc (hle x (by simp))) (fun y hy => hle y (by simp [hy]))

private lemma foldl_max_ge_of_mem (l : List ℕ) (acc g : ℕ) (hg : g ∈ l) :
    g ≤ l.foldl max acc := by
  induction l generalizing acc with
  | nil => simp at hg
  | cons x xs ih =>
    rcases List.mem_cons.mp hg with rfl | hmem
    · exact le_trans (le_max_right acc g) (foldl_max_ge xs (max acc g))
    · exact ih (max acc x) hmem

private lemma foldl_max_eq (l : List ℕ) (g : ℕ) (hg : g ∈ l) (hle : ∀ x ∈ l, x ≤ g) :
    l.foldl max 0 = g :=
  le_antisymm (foldl_max_le_of_le l 0 g (Nat.zero_le g) hle) (foldl_max_ge_of_mem l 0 g hg)

private lemma find?_map_range_succ (p : ℕ → Bool) (N M : ℕ)
    (hM1 : 1 ≤ M) (hMN : M ≤ N) (hpM : p M = true)
    (hprev : ∀ k, 1 ≤ k → k < M → p k = false) :
    ((List.range N).map (· + 1)).find? p = some M := by
  have haux : ∀ a b : ℕ, a + 1 ≤ M → M ≤ a + b →
      ((List.range b).map (fun i => a + i + 1)).find? p = some M := by
    intro a b
    induction b generalizing a with
    | zero => intro h1 h2; omega
    | succ b ih =>
      intro h1 h2
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.find?_cons]
      simp only [add_zero]
      by_cases heq : a + 1 = M
      · rw [heq, hpM]
      · have hpf : p (a + 1) = false := hprev (a + 1) (by omega) (by omega)
        rw [hpf]
        have hmap : (List.map ((fun i => a + i + 1) ∘ Nat.succ) (List.range b)) =
            (List.range b).map (fun i => (a + 1) + i + 1) := by
          apply List.map_congr_left
          intro i _; dsimp [Function.comp_def]; omega
        rw [hmap]
        exact ih (a + 1) (by omega) (by omega)
  have h0 := haux 0 N (by omega) (by omega)
  have hmap0 : (List.range N).map (fun i => 0 + i + 1) = (List.range N).map (· + 1) := by
    apply List.map_congr_left; intro i _; omega
  rwa [hmap0] at h0

private lemma leastNovelMult_eq (L : List ℕ) (g M : ℕ) (hg : 1 ≤ g)
    (hM1 : 1 ≤ M) (hM_not : M * g ∉ L) (hprev : ∀ k, 1 ≤ k → k < M → k * g ∈ L) :
    leastNovelMult L g = M := by
  have hMle : M ≤ L.length + 1 := by
    have hcard : ((Finset.Ico 1 M).image (· * g)).card ≤ L.toFinset.card := by
      apply Finset.card_le_card
      intro x hx
      simp only [Finset.mem_image, Finset.mem_Ico] at hx
      rcases hx with ⟨k, ⟨hk1, hkM⟩, rfl⟩
      exact List.mem_toFinset.mpr (hprev k hk1 hkM)
    have hinj : Set.InjOn (· * g) (Finset.Ico 1 M : Set ℕ) := by
      intro x _ y _ hxy
      exact Nat.eq_of_mul_eq_mul_right hg hxy
    rw [Finset.card_image_of_injOn hinj, Nat.card_Ico] at hcard
    have hlen : L.toFinset.card ≤ L.length := List.toFinset_card_le L
    omega
  unfold leastNovelMult
  rw [find?_map_range_succ _ (L.length + 1) M hM1 hMle
    (by simp [hM_not]) (fun k hk1 hkM => by simp [hprev k hk1 hkM])]
  rfl

private def expectedRev (n : ℕ) : List ℕ :=
  (List.range n).map (fun i => E (n - i))

private lemma mem_expectedRev_iff (n x : ℕ) :
    x ∈ expectedRev n ↔ ∃ j, 1 ≤ j ∧ j ≤ n ∧ E j = x := by
  unfold expectedRev
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨n - i, by omega, by omega, rfl⟩
  · rintro ⟨j, hj1, hjn, rfl⟩; exact ⟨n - j, by omega, by congr 1; omega⟩

private lemma expectedRev_succ (n : ℕ) :
    expectedRev (n + 1) = E (n + 1) :: expectedRev n := by
  unfold expectedRev
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  dsimp [Function.comp_def]
  congr 1; omega

private lemma a365536Rev_eq (n : ℕ) : a365536Rev n = expectedRev n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero =>
      change [1] = expectedRev 1
      decide
    | succ n =>
      cases n with
      | zero =>
        change [2, 1] = expectedRev 2
        decide
      | succ n =>
        rw [expectedRev_succ]
        change (let L := a365536Rev (n + 2)
                let prev := L.headD 0
                let g := (L.filter (fun x => decide (Nat.Coprime x prev))).foldl max 0
                let k := leastNovelMult L g
                (k * g) :: L) = E (n + 3) :: expectedRev (n + 2)
        dsimp only
        rw [ih]
        congr 1
        have hhead : (expectedRev (n + 2)).headD 0 = E (n + 2) := by
          rw [expectedRev_succ]; rfl
        rw [hhead]
        rcases E_step (n + 3) (by omega) with
          ⟨gIdx, M, hg1, hgn, hcop, hallj, hM1, hEn, hallk⟩
        have hprev_eq : n + 3 - 1 = n + 2 := by omega
        rw [hprev_eq] at hcop hallj
        have hg_eq : ((expectedRev (n + 2)).filter
            (fun x => decide (Nat.Coprime x (E (n + 2))))).foldl max 0 = E gIdx := by
          apply foldl_max_eq
          · rw [List.mem_filter, mem_expectedRev_iff, decide_eq_true_eq]
            exact ⟨⟨gIdx, hg1, by omega, rfl⟩, hcop⟩
          · intro x hx
            rw [List.mem_filter, mem_expectedRev_iff, decide_eq_true_eq] at hx
            rcases hx with ⟨⟨j, hj1, hjn, rfl⟩, hjcop⟩
            exact hallj j hj1 (by omega) hjcop
        rw [hg_eq]
        have hM_not : M * E gIdx ∉ expectedRev (n + 2) := by
          rw [← hEn, mem_expectedRev_iff]
          rintro ⟨j, hj1, hjn, hj_eq⟩
          exact E_inj hj1 (by omega : j < n + 3) hj_eq
        have hM_prev : ∀ k, 1 ≤ k → k < M → k * E gIdx ∈ expectedRev (n + 2) := by
          intro k hk1 hkM
          rcases hallk k hk1 hkM with ⟨hIdx, hh1, hhn, hkeq⟩
          rw [mem_expectedRev_iff]
          exact ⟨hIdx, hh1, by omega, hkeq.symm⟩
        rw [leastNovelMult_eq _ (E gIdx) M (eval7_pos _) hM1 hM_not hM_prev, ← hEn]

theorem main_proof :
    ∀ n : ℕ, 1 ≤ n → 0 < a365536 n ∧ ∀ p : ℕ, Nat.Prime p → p ∣ a365536 n → p ≤ 7 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hval : a365536 (m + 1) = E (m + 1) := by
    unfold a365536
    rw [a365536Rev_eq, expectedRev_succ]
    rfl
  rw [hval]
  exact ⟨eval7_pos _, fun p hp hd => eval7_smooth _ hp hd⟩

end OMA.A365536Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a365536.main :=
  OMA.A365536Proof.main_proof
