module

public import N23.Main

/-!
# Solution: quantum membership of the Gazi et al. equality box (OQM N23)

The theorems `N23.threshold` and `N23.outsideQuantum` of `Challenge.lean` are proved in
`N23/Main.lean`, from the definitions of `N23/Defs.lean`, which are those of `Challenge.lean`.
Comparator checks that the two statements and the definitions they use agree, and that the proofs
use no axioms other than `propext`, `Quot.sound` and `Classical.choice`.
-/
