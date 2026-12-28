import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.GrowthTransportShape
import Hilbert16.Blueprint.Pending.LabelGrowthShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ConstantFamilies
import Hilbert16.CleanRoom.ConstantPlan
import Hilbert16.CleanRoom.PolynomialCore
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolyAssemblyBase
import Hilbert16.PacketCalculus.PolyAvailability
import Hilbert16.PacketCalculus.PolyBounds
import Hilbert16.PacketCalculus.PolyRawInput
import Hilbert16.PacketCalculus.PolynomialNextRequest
import Hilbert16.PacketCalculus.SourceDemand.CanonicalRequests
import Hilbert16.PacketCalculus.SourceDemand.CapSensitivity
import Hilbert16.PacketCalculus.SourceDemand.Pending.RestrictCapsGrowthExtension
import Hilbert16.PacketCalculus.SourceDemand.Pending.UniformCapsGrowthExtension
import Hilbert16.PacketCalculus.SourceDemand.PolynomialRequests
/-! # The constant polynomial on the selected source response -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation.Constant

open Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.PacketCalculus
open Hilbert16.PacketCalculus.SourceDemand Hilbert16.InversePackets.DatumEstimates

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore T F n b) (law : ComplexDatumLaw C) (r : ℝ)
  (R : PacketRequest m n k b) {ι : Type}
  {A : ControlledPacketTests F b (sourcePlan C law r R).working ι}
  {seed : ∀ q, PacketFlagEvaluation C (A.test q)}
  (O : FlagPacketResponse A seed)

def HasGrowth : Prop :=
  ∀ L, L.GrowthExtension (demand C law r R) →
    PacketLabelGrowth O.family O.evaluation L (law.choose.uniform_forward_anchors.growthBound L)

/-- Restore the growth shape of the original request after
restricting the numerical caps at the captured source.
Source: `03-separation.tex:91–112`, `04-calculus.tex:245–313`. -/
theorem source_growth (g : HasGrowth C law r R O)
    {U : PacketRequest m n k b}
    (ext : U.GrowthExtension (polyBaseDemandCapture (inputs C) (maps C)
      (.constant r) law.choose R)) :
    PacketLabelGrowth O.family O.evaluation U (law.choose.uniform_forward_anchors.growthBound U) := by
  let J := restrictCaps U R.maximumJoinEpsilon R.maximumJoinEpsilon_positive
  have grow := g J (restrictCaps_growthExtension ext R.maximumJoinEpsilon
    R.maximumJoinEpsilon_positive)
  rw [law.choose.uniform_forward_anchors.growthBound_sameShape J U ⟨rfl,rfl,rfl,rfl⟩] at grow
  exact PacketLabelGrowth.of_sameShape (L := U) (L' := J) ⟨rfl,rfl,rfl,rfl⟩ grow

theorem response_growth (g : HasGrowth C law r R O)
    (X : PacketRequest m n k b) (h : X.GrowthExtension R) :
    PacketLabelGrowth (O.family.weaken (to_source C law r R) rfl)
      (fun q => evaluate C law r R (O.evaluation q)) X
      ((datum C law r).uniform_forward_anchors.growthBound X) := by
  let U := withUniformCaps R 1 zero_lt_one
  let Y := withUniformCaps X 1 zero_lt_one
  let M := mapping C r
  let S := raised C law r R
  have ext : Y.GrowthExtension S := (withUniformCaps_growthExtension h 1 zero_lt_one).trans
    (polyRaised_growthExtension (A := inputs C) (evalMap := maps C) (p := .constant r)
      (D := law.choose) U)
  have pay : (M.prepare Y).GrowthExtension
      (polyBaseDemandCapture (inputs C) (maps C) (.constant r) law.choose R) := by
    have le := M.prepare_growthExtension Y S ext
    unfold M mapping S raised at le
    rw [polyRaisedPrep_eq] at le
    exact le
  have growth := M.growthOfBase ι S _ (prepared C law r R) O.family O.evaluation Y
    (law.choose.uniform_forward_anchors.growthBound (M.prepare Y)) ext
    (source_growth C law r R O g pay)
  have same := PacketRequest.transport_sameShape M.growthControlInvariant
    law.choose.uniform_forward_anchors.growthBound_sameShape Y X ⟨rfl,rfl,rfl,rfl⟩
  rw [same] at growth
  exact PacketLabelGrowth.of_sameShape (L := X) (L' := Y) ⟨rfl,rfl,rfl,rfl⟩ growth

/-- Both cuts come from the corresponding fixed plans. The
original response supplies all background bounds even at the
zero and constant labels. Source: `03-separation.tex:132–147`,
`04-calculus.tex:95–109,245–313`. -/
theorem response_bounds (g : HasGrowth C law r R O) (cuts : PlannedCuts (sourcePlan C law r R) O) :
    ∃ B : DifferentiatedPacketBounds (O.family.weaken (to_source C law r R) rfl)
      (fun q => evaluate C law r R (O.evaluation q)),
      (∀ t ht, (B.transition t ht).truncation = (plan C law r R).truncation t ht) ∧
      ∀ l s j t ht matchAt, (B.background_transition l s j t ht matchAt).truncation =
        (plan C law r R).backgroundTruncation l s j t ht matchAt := by
  let U := withUniformCaps R 1 zero_lt_one
  let M := mapping C r
  let S := raised C law r R
  let K := law.choose.uniform_forward_anchors.growthBound
    (polyPrep (inputs C) (maps C) (.constant r) law.choose U)
  have enough : PacketLabelGrowth O.family O.evaluation (M.prepare S) K := by
    unfold M mapping S raised
    rw [polyRaisedPrep_eq]
    exact PacketLabelGrowth.raiseSideWeight
      (source_growth C law r R O g
        (polyPrepared_growthExtension_base (inputs C) (maps C) (.constant r) law.choose U))
  have side : M.sideNeed S K ≤ S.minimumSideWeight := by
    change M.sideNeed ((polySrc (inputs C) (.constant r) law.choose U).raiseSideWeight
      (polyRaise (inputs C) (maps C) (.constant r) law.choose U)) K ≤
      max _ (polyRaise (inputs C) (maps C) (.constant r) law.choose U)
    rw [M.sideNeed_raiseSideWeight]
    exact le_max_right _ _
  let pay := prepared C law r R
  let data := Classical.choice (polyRawInput_exists (polySourceTuple (inputs C) (maps C))
    (.constant r) pay ι O.family O.evaluation O.bounds K enough side)
  refine ⟨polyDifferentiatedBoundsOfBase (inputs C) (maps C) (.constant r) pay ι
    O.family O.evaluation O.bounds data,fun _ _ => rfl,?_⟩
  intro l s j t ht matchAt
  exact cuts.2 l s j t ((to_source C law r R).2.2.2.2.2.2.1 t ht) matchAt

#print axioms response_growth
#print axioms response_bounds

end Hilbert16.CleanRoom.Calculation.Constant
