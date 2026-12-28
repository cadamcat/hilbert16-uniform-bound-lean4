import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BandTerms
import Hilbert16.CleanRoom.DerivativeTerms
import Hilbert16.CleanRoom.GraftTerms
import Hilbert16.CleanRoom.LeafTerms
import Hilbert16.CleanRoom.RawTerms
import Hilbert16.CleanRoom.SeriesTerms
import Hilbert16.CleanRoom.TailTerms
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.ExpBackgroundDefs
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RecursiveExponential
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedExponential
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedLastExp
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSeries
/-! # Descent through the exponential of a background -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus
open Hilbert16.RetestCompatibility.DerivativePassive

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore T F n b) (D : PacketData C)

/-- The product formula uses the two operands at the chosen band and
the estimates of their actual convolution.
Source: 04-calculus.tex:315–354,362–385,407–429. -/
theorem AtlasTerms.exponential_step (p : Fin m) (hp : p.val + 1 < m)
    (hp0 : 0 < p.val) (l : Fin m) (v : CoefTail C D (nextBand p hp) 0)
    (control : ExpBackgroundProductControl C D p hp l v)
    (hv : v.fn = fun sign => liftedExp (C.background sign (nextBand p hp) l))
    (terms : CoefficientTerms v) :
    AtlasTerms C (retainedExpStep C D p hp hp0 l v control hv).atlas := by
  have series : SeriesTerms (retainedExpSeries C D p hp l v control) :=
    (SeriesTerms.later (i := p) (hi := hp) terms).mul
      ((SeriesTerms.background C D p hp l).posPart.exp (TailSeries.posPart_positive _)
        (expBackgroundPowerControl C D p hp l)) control
  exact series.graft (expBackgroundBandData C D p hp hp0 l v control)
    (fun sign => (HasTerms.band_background C sign p l).exp)

/-- Each step multiplies the later exponential by the power
series of the strictly positive increment of this background.
Source: `04-calculus.tex:315–354,362–385`. -/
theorem CoefficientTerms.exponential (p : Fin m) (hp : 0 < p.val) (l : Fin m) :
    CoefficientTerms (retainedExpCoef C D p hp l) := by
  change AtlasTerms C (retainedExpCoef C D p hp l).tail.atlas
  by_cases last : p.val + 1 = m
  · rw [retainedExpCoef_last_atlas C D p hp last l]
    exact AtlasTerms.last_exponential C D p hp last l
  · have next : p.val + 1 < m := by have := p.isLt; omega
    rw [retainedExpCoef_step_tail C D p hp next l]
    exact AtlasTerms.exponential_step C D p next hp l
      (retainedExpCoef C D (nextBand p next) (Nat.succ_pos _) l)
      (expBackgroundProductControl_of_source C D p next l _
        (retainedExpCoef_sources C D (nextBand p next) (Nat.succ_pos _) l)) rfl
      (CoefficientTerms.exponential (nextBand p next) (Nat.succ_pos _) l)
termination_by m - p.val

#print axioms CoefficientTerms.exponential

end Hilbert16.CleanRoom.Calculation
