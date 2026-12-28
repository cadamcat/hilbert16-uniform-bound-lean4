import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BandTerms
import Hilbert16.CleanRoom.DerivativeTerms
import Hilbert16.CleanRoom.RawTerms
import Hilbert16.CleanRoom.TailTerms
import Hilbert16.CleanRoom.TaylorTerms
import Hilbert16.CleanRoom.TransferAlgebra
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedRawInput
import Hilbert16.ExponentialMonomial.DisplayedTail
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.ExponentialMonomial.TaylorTree
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.Pending.PreparedSubtreeTail
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.BandMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.LateralMonomial
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RecursiveScales
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedMonomials
/-! # The later monomial in a retained scale -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Hilbert16.OwningSymbols Hilbert16.RetestCompatibility.DerivativePassive

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore T F n b} {sign : Bool} {j : Fin (m + 1)}

theorem HasTerms.ordinary {z : ComplexOrdinaryGerm b} (A : OrdinaryCoefficient n b z) :
    HasTerms C sign j (ordinaryLifted T k A) := by
  refine ⟨[],fun _ _ c _ _ r => ?_⟩
  exact ⟨⟨c,r.contains,rfl⟩,EventuallyEq.rfl⟩

/-- At positive depth, the displayed shift uses an ordinary leaf,
a current monomial or the Taylor list of the requested label.
Source: `04-calculus.tex:315–354`. -/
theorem HasTerms.displayed (C : PacketCore T F n b) (γ : Space m)
    (coeff : Bool → (l : Fin m) → LaterRate l → ComplexOrdinaryGerm b)
    (rep : ∀ s l i, OrdinaryCoefficient n b (coeff s l i))
    (sign : Bool) (α : PacketLabel m) (pos : 0 < α.1.val) :
    HasTerms C sign α.1 (displayedRaw F C γ coeff rep sign α) := by
  unfold displayedRaw
  cases displayedSpec γ α with
  | root h => exact (pos.ne' h).elim
  | leaf h => exact HasTerms.ordinary _
  | tail h hm agree => exact HasTerms.monomial C sign (labelBand α hm) _
  | offPath h hm different => exact HasTerms.taylor C sign (labelBand α hm) _

/-- Restricting to the later prefix excludes the symmetric
first-band root before transporting the Taylor representatives.
Source: `04-calculus.tex:315–354,362–365`. -/
theorem CoefficientTerms.monomial (C : PacketCore T F n b) (D : PacketData C)
    (p : Fin m) (hp : 0 < p.val) (γ : Space m)
    (hγ : ∀ l : Fin m, l.val < p.val → γ l = 0) :
    CoefficientTerms (retainedMonomialCoef C D p hp γ hγ) := by
  classical
  change AtlasTerms C (retainedMonomialCore C D p hp γ hγ).atlas
  rw [retainedMonomialCore_atlas, (retainedMonomialTail_exists C D p hp γ hγ).choose_spec.2.1]
  intro s d α
  let info := monomialScaleData C γ
  change HasTerms C s d (if UnderPrefix p 0 ⟨d,α⟩ then
    displayedRaw F C γ info.choose info.choose_spec.choose s ⟨d,α⟩ else liftedConstant T (n+k) 0)
  split
  · rename_i h
    obtain ⟨le,_⟩ := h
    exact HasTerms.displayed C γ _ _ s ⟨d,α⟩ (hp.trans_le le)
  · exact HasTerms.constant 0

#print axioms HasTerms.displayed
#print axioms CoefficientTerms.monomial

end Hilbert16.CleanRoom.Calculation
