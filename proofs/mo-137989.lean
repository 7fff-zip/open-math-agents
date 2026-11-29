import OMAStatements.S_mo_137989

-- The (p,n) = (3,1) witness is from the merged proof by @rexmhall09.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_137989.main) :=
  fun h => absurd (h 3 1 (by decide) (by decide)) (by decide)
