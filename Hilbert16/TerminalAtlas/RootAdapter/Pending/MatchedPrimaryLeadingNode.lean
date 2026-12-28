import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.Pending.RetestPrimaryClock
import Hilbert16.Retest.FlagInsertion
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MatchedMixedGeometryNodes
/-! # The leading node of a retested primary clock

The first nonzero primary coefficient retains its node and its value
under passive insertions. This identifies the leading node in either
one-rate construction from the same clock row.
Source: `04-calculus.tex:1107–1124`, `07-regular.tex:16–22,433–459`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open private first_positive_retained from
  Hilbert16.TerminalAtlas.RootAdapter.Pending.MatchedMixedGeometryNodes

variable {m n k M N L a : ℕ} {F : FlagSignature m k} {F' : FlagSignature M L}
  {b : Space n} {b' : Space N} {D : RealFlagCoordinates F n b} {D' : RealFlagCoordinates F' N b'}
  {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {A : PrimitiveFlagMap model D} {A' : PrimitiveFlagMap model D'}

/-- The chosen leading node and the leading coefficient of the selected
primary row are retained after a passive retest. -/
theorem retest_primary_leading (R : PrimitiveRetest A A') (c : Fin 2)
    {r : Fin A.primaryCount} {r' : Fin A'.primaryCount}
    (old : A.clockExpression c = .primary r) (new : A'.clockExpression c = .primary r') :
    let i := (A.primary r).positive_leading.choose
    let j := (A'.primary r').positive_leading.choose
    j = R.oldNode i ∧ (A'.primary r').coefficient j = (A.primary r).coefficient i := by
  intro i j
  let oldRow := (A.primary r).coefficient
  let newRow := (A'.primary r').coefficient
  have eq := (retest_primary_clock R c old new).1
  have kept (l : Fin m) : newRow (R.oldNode l) = oldRow l :=
    (congrFun eq _).trans (R.exponent_coordinates oldRow l)
  have inserted (l : Fin M) (outside : l ∉ range R.oldNode) : newRow l = 0 :=
    (congrFun eq _).trans (R.exponent_zero_elsewhere oldRow l outside)
  have hOld := (A.primary r).positive_leading.choose_spec
  have hNew := (A'.primary r').positive_leading.choose_spec
  have lead : j = R.oldNode i :=
    first_positive_retained R.oldNode oldRow newRow i j kept inserted
      hOld.1 hOld.2 hNew.1 hNew.2
  exact ⟨lead, (congrArg newRow lead).trans (kept i)⟩

#print axioms retest_primary_leading

end Hilbert16.OneRateLayers
