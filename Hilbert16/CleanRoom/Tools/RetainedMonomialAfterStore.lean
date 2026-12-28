import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketLateralCentralFormula
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Operations
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorTree
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The formal monomial after a change of real room

The successive exponential terms read the same background atlas after
restricting the real room or adding a stored name. Thus the literal
monomial has the same two signed arrays.
Source: `04-calculus.tex:315–354,1121–1133`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Filter Hilbert16.Blueprint Hilbert16.ExponentialMonomial
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C D U W : PacketCore Tag F n b}

private theorem labelTerms_of_same_background (same : C.backgroundAtlas = D.backgroundAtlas)
    (γ : Space m) (sign : Bool) (d : ℕ) (hd : d ≤ m) (α : Space d) :
    labelTerms C γ sign d hd α = labelTerms D γ sign d hd α := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [labelTerms,labelTerms,ih (Nat.le_of_succ_le hd)]
    have kids : (fun M => coreChildren C sign d hd M) = fun M => coreChildren D sign d hd M := by
      funext M
      unfold coreChildren
      simp only [same]
    have shift : coreKidShift C sign d hd = coreKidShift D sign d hd := by
      funext τ
      simp only [coreKidShift,termLower,atlasChildLower,same]
    rw [kids,shift]

/-- The arrays of a calculated monomial depend on the background atlas
and its fixed exponent. -/
theorem exponential_same_background (same : C.backgroundAtlas = D.backgroundAtlas)
    (γ : Space m) (old : exponential C γ U) (new : exponential D γ W) :
    W.tree.array = U.tree.array := by
  rw [new.2,old.2]
  funext sign
  apply Retest.CoefficientArray.ext
  funext ν
  change leafGerm D sign (labelTerms D γ sign m le_rfl (exponentCoordinates m ν)) =
    leafGerm C sign (labelTerms C γ sign m le_rfl (exponentCoordinates m ν))
  rw [← labelTerms_of_same_background same]
  let terms := labelTerms C γ sign m le_rfl (exponentCoordinates m ν)
  let value (atlas : Fin m → PacketAtlas Tag F n b) (t : Space n) : ℂ :=
    let z := fun j => (t j : ℂ)
    (terms.map fun τ =>
      τ.coeff * (τ.factors.map fun f => ((atlas f.1).coefficient sign f.2).value z).prod *
        Complex.exp (∑ l, (τ.background l : ℂ) * ((atlas l).coefficient sign 0).value z)).sum
  apply Subtype.ext
  change (↑(value D.backgroundAtlas) : Germ (nhds b) ℂ) = ↑(value C.backgroundAtlas)
  rw [same]

/-- An operation on either of two real restrictions of the common
background agrees formally on the same literal monomial. -/
theorem exponential_of_common_restriction {Q : PacketCore Tag F n b}
    (oldRoom : PacketRestriction Q C) (newRoom : PacketRestriction Q D)
    (γ : Space m) (old : exponential C γ U) (new : exponential D γ W) :
    W.tree.array = U.tree.array :=
  exponential_same_background (oldRoom.backgroundAtlas.trans newRoom.backgroundAtlas.symm) γ old new

#print axioms exponential_same_background
#print axioms exponential_of_common_restriction

end Hilbert16.CleanRoom.Calculation
