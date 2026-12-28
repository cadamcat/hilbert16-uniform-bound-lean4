import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketLateralCentralFormula
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Operations
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.MonomialPacket
import Hilbert16.ExponentialMonomial.TaylorTree
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.Retest.FormalArray
/-! # The current monomial on the original real product -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.ExponentialMonomial

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

namespace Calculation

variable (C : PacketCore T F n b)

/-- The bounded part of a later dependent scale is formed on
the coefficient domain of its own background. Source:
`04-calculus.tex:315–354`. -/
def scaleValue (sign : Bool) (i : Fin m) (z : ComplexSpace n) : ℂ :=
  Complex.exp (((C.backgroundAtlas i).coefficient sign 0).value z)

theorem scaleAnalytic (sign : Bool) (i : Fin m) :
    AnalyticOnNhd ℂ (scaleValue C sign i) ((C.backgroundAtlas i).coefficient sign 0).domain :=
  fun _ hz => analyticAt_cexp.comp (((C.backgroundAtlas i).coefficient sign 0).analytic _ hz)

def scaleGerm (sign : Bool) (i : Fin m) : ComplexOrdinaryGerm b :=
  let real := fun t : Space n => fun j => (t j : ℂ)
  have analytic : AnalyticAt ℝ real b :=
    AnalyticAt.pi fun j => (Complex.ofRealCLM.analyticAt _).comp
      ((ContinuousLinearMap.proj j : Space n →L[ℝ] ℝ).analyticAt b)
  let coeff := (C.backgroundAtlas i).coefficient sign 0
  have analytic' : AnalyticAt ℝ (scaleValue C sign i) (real b) :=
    (scaleAnalytic C sign i _ coeff.contains_germ).restrictScalars
  ComplexOrdinaryGerm.ofFun (scaleValue C sign i ∘ real) (analytic'.comp analytic)

def scaleRepresentative (sign : Bool) (i : Fin m) : OrdinaryCoefficient n b (scaleGerm C sign i) :=
  let coeff := (C.backgroundAtlas i).coefficient sign 0
  ⟨coeff.domain, coeff.domain_open, coeff.contains_germ, scaleValue C sign i,
    scaleAnalytic C sign i, rfl⟩

/-- All representatives, including those for the mixed later
rates, are determined by the current background atlas.
Source: `04-calculus.tex:315–354`. -/
def currentCore (γ : Space m) : PacketCore T F n b :=
  displayedCore F C γ (fun sign _ i => scaleGerm C sign i.val)
    (fun sign _ i => scaleRepresentative C sign i.val)

theorem current_core_spec (γ : Space m) :
    exponential C γ (currentCore C γ) ∧ PacketRestriction C (currentCore C γ) :=
  ⟨⟨⟨displayedLateralCentralFormula F C γ (fun sign _ i => scaleGerm C sign i.val)
      (fun sign _ i => scaleRepresentative C sign i.val)⟩, rfl⟩,
    displayedRestriction F C γ (fun sign _ i => scaleGerm C sign i.val)
      (fun sign _ i => scaleRepresentative C sign i.val)⟩

theorem current_core_value (P : RealPacketField T F n b) (γ : Space m)
    (x : Space (n + k)) (hx : x ∈ (currentCore P.core γ).realDomain) :
    (currentCore P.core γ).realFunction x = (Real.exp (-(∑ i, γ i * P.scale x i)) : ℂ) := by
  have inside := (current_core_spec P.core γ).2.real_subset hx
  have eq : P.scale x = P.core.realScaleFunction x := by
    funext j
    rw [RealPacketField.scale, dite_eq_left inside, P.core.realScale_identity x inside j]
  rw [eq]
  rfl


#print axioms current_core_spec

end Calculation
end Hilbert16.CleanRoom
