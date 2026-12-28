import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.RefinedRoot
/-! # Composing successive numerical primitive refinements

An earlier expanded primitive is evaluated on a selected tail of
its numerical saturated flag. A further saturation of those actual
anchors retains all of the original scales, dependent rows, ordinary
coordinates and original reference indices. Source:
`02-flags.tex:94–130`, `04-calculus.tex:1107–1137`,
`05-elimination.tex:593–605,636–649`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint.FlagSaturation

open Filter Set

variable {m n k : ℕ} {F : FlagSignature m k} {A : OrdinaryFlag F n}
  (S : FlagSaturation A) {B : OrdinaryFlag S.signature S.ordinaryCount}
  (t : ℕ → ℕ) (ht : StrictMono t)
  (scales : ∀ a i, B.sequence.scale a i = S.flag.sequence.scale (t a) i)
  (ordinary : ∀ a i, B.ordinary a i = S.flag.ordinary (t a) i)
  (W : FlagSaturation B)

/-- The composite saturation reads the exact original indices through
the selected earlier primitive. Every retained triangular row stays
unchanged, including its zero coefficients at both new sets of nodes. -/
def composeAlong : FlagSaturation A where
  scaleCount := W.scaleCount
  freeCount := W.freeCount
  ordinaryCount := W.ordinaryCount
  signature := W.signature
  flag := W.flag
  subsequence := S.subsequence ∘ t ∘ W.subsequence
  strictMono := S.strictMono.comp (ht.comp W.strictMono)
  oldNode := S.oldNode.comp W.oldNode
  old_scale q i := (W.old_scale q (S.oldNode i)).trans
    ((scales (W.subsequence q) (S.oldNode i)).trans (S.old_scale (t (W.subsequence q)) i))
  old_dependent i dep := W.old_dependent (S.oldNode i) (S.old_dependent i dep)
  old_background q i dep := by
    have firstDep := S.old_dependent i dep
    have left := B.sequence.exact_dependency (W.subsequence q) (S.oldNode i) firstDep
    have right := S.flag.sequence.exact_dependency (t (W.subsequence q)) (S.oldNode i) firstDep
    simp only [scales] at left
    have same : B.sequence.background (W.subsequence q) (S.oldNode i) =
        S.flag.sequence.background (t (W.subsequence q)) (S.oldNode i) := by linarith
    exact (W.old_background q (S.oldNode i) firstDep).trans
      (same.trans (S.old_background (t (W.subsequence q)) i dep))
  old_coefficient i dep j := (W.old_coefficient (S.oldNode i) (S.old_dependent i dep) (S.oldNode j)).trans
    (S.old_coefficient i dep j)
  no_new_old_terms i dep j fresh := by
    by_cases kept : j ∈ range W.oldNode
    · obtain ⟨v,rfl⟩ := kept
      have notOld : v ∉ range S.oldNode := by
        rintro ⟨u,rfl⟩
        exact fresh ⟨u,rfl⟩
      exact (W.old_coefficient (S.oldNode i) (S.old_dependent i dep) v).trans
        (S.no_new_old_terms i dep v notOld)
    · exact W.no_new_old_terms (S.oldNode i) (S.old_dependent i dep) j kept
  saturated := W.saturated
  retainedOrdinary := S.retainedOrdinary.trans W.retainedOrdinary
  retained_values q i := (W.retained_values q (S.retainedOrdinary i)).trans
    ((ordinary (W.subsequence q) (S.retainedOrdinary i)).trans
      (S.retained_values (t (W.subsequence q)) i))

/-- The original free embedding of both refinements is the one
retained free embedding of the composite saturation. -/
theorem composeAlong_preserves_free (free : Fin k ↪o Fin S.freeCount)
    (next : Fin S.freeCount ↪o Fin W.freeCount)
    (keep : ∀ i, S.oldNode (F.freeNode i) = S.signature.freeNode (free i))
    (keep' : ∀ j, W.oldNode (S.signature.freeNode j) = W.signature.freeNode (next j)) :
    ∀ i, (S.composeAlong t ht scales ordinary W).oldNode (F.freeNode i) =
      W.signature.freeNode ((free.comp next) i) := by
  intro i
  change W.oldNode (S.oldNode (F.freeNode i)) = W.signature.freeNode (next (free i))
  rw [keep,keep']

#print axioms composeAlong
#print axioms composeAlong_preserves_free

end Hilbert16.Blueprint.FlagSaturation
