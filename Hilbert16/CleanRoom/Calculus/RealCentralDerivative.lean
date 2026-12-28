import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.OrdinaryTerminal
import Hilbert16.TerminalModels.RealFactorCharts
/-! # The real directional derivative of an actual central representative -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.TerminalModels
open scoped Topology ContDiff

/-- An independent real column of an original complex representative
is the complexification of the derivative of its real reading.
Source: `04-calculus.tex:90–109,356–402`. -/
theorem realDirectionalJet_of_germ {d : ℕ} {f : ComplexSpace d → ℂ} {g : Space d → ℝ}
    {x : Space d} (hf : DifferentiableAt ℝ f (complexifyLinear d x))
    (hg : DifferentiableAt ℝ g x) (aligned : f ∘ complexifyLinear d =ᶠ[𝓝 x] Complex.ofReal ∘ g)
    (j : Fin d) :
    complexIndependentJet [(j, false)] f (complexifyLinear d x) =
      (fderiv ℝ g x (Pi.single j 1) : ℂ) := by
  let L := complexifyLinear d
  let h₁ := (hf.hasFDerivAt.comp x L.hasFDerivAt).fderiv
  let h₂ := (Complex.ofRealCLM.hasFDerivAt.comp x hg.hasFDerivAt).fderiv
  have eq := aligned.fderiv_eq (𝕜 := ℝ)
  change fderiv ℝ (f ∘ complexifyLinear d) x = fderiv ℝ (⇑Complex.ofRealCLM ∘ g) x at eq
  rw [h₁, h₂] at eq
  have basis : L (Pi.single j (1 : ℝ)) = Pi.single j (1 : ℂ) := by
    funext l
    by_cases h : l = j <;> simp [L, complexifyLinear_apply, complexify, h]
  have atBasis := congrArg (fun D : Space d →L[ℝ] ℂ => D (Pi.single j (1 : ℝ))) eq
  change fderiv ℝ f (complexifyLinear d x) (L (Pi.single j 1)) = _ at atBasis
  rw [basis] at atBasis
  exact atBasis

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The fixed actual central representative gives the real independent
derivative at this point, with the original free input still independent.
Source: `04-calculus.tex:90–109,356–402`. -/
theorem realCentralJet_actual (P : RealPacketField Tag F n b)
    {x : Space (n + k)} (hx : x ∈ P.core.realDomain)
    (r : RepresentativeAt P.core.central (P.core.realLift x) (complexifyLinear (n + k) x))
    (j : Fin (n + k)) :
    complexIndependentJet [(j, false)] (P.core.central.value r.representative) (complexifyLinear (n + k) x) =
      (fderiv ℝ P.value x (Pi.single j 1) : ℂ) := by
  obtain ⟨U, openU, hit, read⟩ := P.core.realLift_locally_fixed x hx
  have nearCentral := (complexifyLinear (n + k)).continuous.continuousAt.eventually
    ((P.core.central.domain_open r.representative).mem_nhds r.contains)
  have aligned : (P.core.central.value r.representative) ∘ complexifyLinear (n + k) =ᶠ[𝓝 x]
      Complex.ofReal ∘ P.value := by
    filter_upwards [openU.mem_nhds hit, nearCentral] with y hyU central
    obtain ⟨hy, lift⟩ := read y hyU
    let s := P.core.realCentral y hy
    have same := P.core.central.overlap r.representative s.representative
      (r.same_lift.trans (lift.symm.trans s.same_lift.symm)) ⟨central, s.contains⟩
    exact same.trans (P.actual y hy)
  exact realDirectionalJet_of_germ
    ((P.core.central_holomorphic _ _ r.contains).differentiableAt.restrictScalars (𝕜 := ℝ))
    ((P.analytic _ hx).differentiableAt) aligned j

/-- The selected differentiated core evaluates the exact real
independent partial on every point of the original real chart.
Source: `04-calculus.tex:90–109,356–402`. -/
theorem derivativePacket_realValue (P : RealPacketField Tag F n b)
    {S : OwningDerivativeSymbols P.core} {j : Fin (n + k)}
    (J : IndependentDerivativePacket P.core S (j, false))
    {x : Space (n + k)} (hx : x ∈ J.core.realDomain) :
    J.core.realFunction x = (fderiv ℝ P.value x (Pi.single j 1) : ℂ) := by
  let s := J.core.realCentral x hx
  obtain ⟨W, rep, _, inW, _, tag, domain, aligned⟩ := J.actual s.representative _ s.contains
  let r : RepresentativeAt P.core.central (P.core.realLift x) (complexifyLinear (n + k) x) :=
    ⟨rep, domain inW, tag.trans (s.same_lift.trans (congrFun J.restriction.lift x))⟩
  rw [← J.core.realFunction_identity x hx]
  exact (aligned inW).trans (realCentralJet_actual P (J.restriction.real_subset hx) r j)

/-- The actual independent derivative packet gives a real field on
its original real domain. Source: `04-calculus.tex:90–109,356–402`. -/
def derivativeRealField (P : RealPacketField Tag F n b)
    {S : OwningDerivativeSymbols P.core} {j : Fin (n + k)}
    (J : IndependentDerivativePacket P.core S (j, false)) : RealPacketField Tag F n b where
  core := J.core
  data := J.data
  path_supply := J.path_supply
  value := fun x => (J.core.realFunction x).re
  analytic := fun x hx => (Complex.reCLM.analyticAt _).comp (J.core.realFunction_analytic x hx)
  actual := by
    intro x hx
    rw [J.core.realFunction_identity, derivativePacket_realValue P J hx, Complex.ofReal_re]

theorem derivativeRealField_value (P : RealPacketField Tag F n b)
    {S : OwningDerivativeSymbols P.core} {j : Fin (n + k)}
    (J : IndependentDerivativePacket P.core S (j, false)) {x : Space (n + k)}
    (hx : x ∈ J.core.realDomain) :
    (derivativeRealField P J).value x = fderiv ℝ P.value x (Pi.single j 1) := by
  change (J.core.realFunction x).re = _
  rw [derivativePacket_realValue P J hx, Complex.ofReal_re]

#print axioms derivativeRealField
#print axioms derivativePacket_realValue
#print axioms realDirectionalJet_of_germ
#print axioms realCentralJet_actual

end Hilbert16.CleanRoom
