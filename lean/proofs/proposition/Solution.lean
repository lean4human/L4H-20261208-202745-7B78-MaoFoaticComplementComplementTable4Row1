-- trureturing-ref: 0f32282effa807a75103fd2a4049cebab2bf2f71
import Target
import D5.S3.Combinatorics.FundamentalBijection.MaoFoatic

open D5.S3.Combinatorics.FundamentalBijection

private theorem foataWord_eq {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) :
    MaoTable4Row1.foataWord p = List.ofFn (fun i => MaoFoatic.foataForward p i) := by
  have hmax :
      (Finset.univ.filter fun x => ∀ y, p.SameCycle x y → y ≤ x) =
        Finset.univ.filter (MaoFoatic.IsCycleMax p) := by
    ext x
    simp [MaoFoatic.IsCycleMax]
  have hword : MaoTable4Row1.foataWord p = MaoFoatic.canonicalWord p := by
    unfold MaoTable4Row1.foataWord MaoFoatic.canonicalWord MaoFoatic.cycleMaxima
    rw [hmax]
    rfl
  rw [hword]
  apply List.ext_getElem
  · simp [MaoFoatic.length_canonicalWord]
  · intro i hi hj
    rw [List.getElem_ofFn]
    rfl

private theorem foataWord_injective {n : ℕ} :
    Function.Injective (@MaoTable4Row1.foataWord n) := by
  intro p q h
  rw [foataWord_eq, foataWord_eq, List.ofFn_inj] at h
  exact MaoFoatic.foata.injective (Equiv.ext (congrFun h))

private theorem complementComplement_eq {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) :
    MaoTable4Row1.complementComplement p = MaoFoatic.complementComplement p := by
  let q := MaoFoatic.foataInverse (MaoFoatic.complement (MaoFoatic.foataForward p))
  have hword : (MaoTable4Row1.foataWord p).map Fin.rev = MaoTable4Row1.foataWord q := by
    rw [foataWord_eq p, foataWord_eq q, List.map_ofFn]
    simp only [q, MaoFoatic.foataForward_foataInverse]
    rfl
  change (Function.invFun MaoTable4Row1.foataWord
    ((MaoTable4Row1.foataWord p).map Fin.rev)).trans Fin.revPerm = _
  rw [hword, Function.leftInverse_invFun foataWord_injective q]
  rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro n p
  rw [complementComplement_eq]
  exact MaoFoatic.table4_row1 p
