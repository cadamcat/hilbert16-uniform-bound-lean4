import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RetargetedSourceEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.DerivativeConstruction
import Hilbert16.CleanRoom.DerivativeSample
import Hilbert16.CleanRoom.DerivativeTerms
import Hilbert16.CleanRoom.FactorAtoms
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.TransferAlgebra
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.ForwardResponse
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.LiftSamples
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.RetainedLiftEvaluation
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
/-! # Actual coverage of the selected derivative on a continued path -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.IndependentDerivatives
open Hilbert16.InversePackets.DatumEstimates

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore T F n b} {D : PacketData C} {R : PacketRequest m n k b}
  {ι : Type} {A : ControlledPacketTests F b (D.plan R).working ι}
  {E : ∀ i, PacketEvaluation C (A.test i)} {atoms : List (PacketAtom C)}
  {points : ι → ℂ} {K : ComplexPathLiftControl}
  (law : ComplexDatumLaw C) (i : ComplexDerivativeSlot (n+k))
  (L : ComplexPacketLiftFamily A E atoms points K) (q : ι)

/-- The selected source lift contains the required derivative raw
at this exact sample. Its comparison with all representatives on
the target mark follows from overlap on that mark.
Source: `04-calculus.tex:95–109,223–241,356–402,692–705`. -/
theorem derivative_coverage (sign : Bool) (α : PacketLabel m)
    (listed : ∀ a ∈ derivativeAtoms C law i sign α, a ∈ atoms) :
    DerivativeSelectedRawCoverage D (derivativeConstruction C law i)
      (E q) (L.evaluation q) sign α (points q) := by
  intro B W h U old cut sample input _ oldTag
  let J := derivativeConstruction C law i
  have move := derivative_transfer L q law i sign α listed
  rw [(derivative_captured C law i).2] at move
  have oldInput : U.input (points q) = (A.test q).input (points q) :=
    input.symm.trans (L.input q)
  have newTag : ((derivativeLiftEvaluation J h (L.evaluation q)).raw sign α).lift =
      ((L.evaluation q).raw sign α).lift :=
    derivativeLiftEvaluation_atom_lift J cut h (L.evaluation q) (.raw sign α)
  rw [← oldInput,← oldTag,← newTag] at move
  constructor
  · intro _
    obtain ⟨r,_⟩ := (old.raw sign α).sample_representative sample
    obtain ⟨s,_⟩ := move r
    exact ⟨⟨s.representative,input.symm ▸ s.contains,s.same_lift⟩⟩
  · intro r s
    obtain ⟨v,hv⟩ := move r
    exact hv.trans (v.same_germ ⟨s.representative,input ▸ s.contains,s.same_lift⟩)

#print axioms derivative_coverage

end Hilbert16.CleanRoom.Calculation
