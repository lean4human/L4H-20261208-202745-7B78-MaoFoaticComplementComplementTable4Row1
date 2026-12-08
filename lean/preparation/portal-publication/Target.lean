import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fin.Rev

/-- Start each cycle at its maximum, order the cycles by increasing maxima,
and erase the parentheses. Fixed points contribute singleton cycles. -/
def MaoTable4Row1.foataWord {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) : List (Fin (n + 1)) :=
  let maxima := (Finset.univ.filter fun x => ∀ y, p.SameCycle x y → y ≤ x).sort (· ≤ ·)
  maxima.flatMap fun x => if p x = x then [x] else p.toList x

/-- Complement the Foata word's values, invert the Foata map on that word,
and complement the resulting permutation's values. -/
noncomputable def MaoTable4Row1.complementComplement {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) :
    Equiv.Perm (Fin (n + 1)) :=
  let complemented := (foataWord p).map Fin.rev
  (Function.invFun foataWord complemented).trans Fin.revPerm

/-- The integer indicator of a fixed point. -/
def MaoTable4Row1.fix {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) : ℤ :=
  if p i = i then 1 else 0

/-- Peter Mao, Foatic Homomesy, Table 4 row 1. Paper labels 1 and N
are represented by 0 and Fin.last n, with N = n + 1. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (p : Equiv.Perm (Fin (n + 1))),
    MaoTable4Row1.fix p 0 - MaoTable4Row1.fix p (Fin.last n) =
      MaoTable4Row1.fix p 0 - MaoTable4Row1.fix (MaoTable4Row1.complementComplement p) 0
