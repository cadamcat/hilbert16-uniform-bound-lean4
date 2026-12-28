import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.ChartFrameRealized
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.ChartFrameLibraryPlannedSeeds
import Hilbert16.Blueprint.PrimitiveControlledFamilyEstimates
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationCenterPackages.Pending.JointFrameRegisteredData
import Hilbert16.EliminationCenterPackages.Pending.NativeRetainedResponseStates
import Hilbert16.EliminationCenterPackages.Pending.PlannedStartRestrictionInstallation
import Hilbert16.EliminationCenterPackages.Pending.RetainedChartPacketPlanTrace
import Hilbert16.EliminationCenterPackages.Pending.RetainedChartPacketSources
import Hilbert16.EliminationCenterPackages.Pending.RetainedChartSourceResponses
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.ConcreteRawRetagging
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.ControlledResponse.PlannedCuts
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreePacketData
import Hilbert16.OneRateLayers.Pending.ChartBoundsOfRaw
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Plan
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Transport
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
import Hilbert16.RawPackets.ChartFrameRawSource
import Hilbert16.RawPackets.ConcreteChartDispersalPlanSources
import Hilbert16.RawPackets.FrameCohortResponseInstallation
import Hilbert16.RawPackets.JointCohortFramePacket
import Hilbert16.RawPackets.JointFrameAdmission
import Hilbert16.RawPackets.JointFrameCore
import Hilbert16.RawPackets.JointFrameLists
import Hilbert16.RawPackets.JointFramePlanRoomProvenance
import Hilbert16.RawPackets.Pending.JointFramePlannedSeeds
/-! # Forward family estimates of primitive chart packets -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.LocalElimination.PrimitiveSource

open Blueprint Blueprint.Elimination OneRateLayers OneRateLayers.PathSupply
open InversePackets.DatumEstimates RawPackets Set Filter

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}

/-- With no additional members, the joint frame retains the original packet.
This gives the single-packet case of the controlled family construction.
Source: `04-calculus.tex:34–39,110–122`. -/
private theorem jointFrameCore_empty (Q : PacketCore (FlagLift F) F n b)
    (M : Empty → PacketCore (FlagLift F) F n b) :
    (letI := Fintype.ofFinite Empty; jointFrameCore Q M) = Q := by
  letI := Fintype.ofFinite Empty
  change jointFrameCore Q M = Q
  have transition : jointTransitionDomains Q M = Q.transitionDomains := by
    funext t
    simp [jointTransitionDomains]
  have label : jointLabelDomains Q M = Q.labelDomains := by
    funext j
    simp [jointLabelDomains]
  have use : jointUseDomains Q M = Q.useDomains := by
    funext u
    simp [jointUseDomains]
  cases Q
  simp only [jointFrameCore, transition, label, use]

/-- The independent input of a primitive test is holomorphic on the actual
angular rooms. Source: `04-calculus.tex:40–42,123–127`. -/
private theorem primitiveInput_analyticOnNhd {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (sign : Bool) (j : Fin m) :
    AnalyticOnNhd ℂ T.input (T.geometry.room sign j).domain := by
  rw [analyticOnNhd_pi_iff]
  intro i
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · simpa only [PacketTest.input, Fin.append_left] using
      ((analyticOnNhd_pi_iff.mp T.ordinary.holomorphic l).mono
        (fun z hz => (T.room_ordinary_range hz).1))
  · simpa only [PacketTest.input, Fin.append_right] using
      ((analyticOnNhd_pi_iff.mp T.path.freeLog_analytic l).cexp.mono
        (fun _ hz => T.geometry.path_domain sign j hz))

/-- A start restriction retains the chart context when its test
already has one. Source: `03-separation.tex:91–112`, `04-calculus.tex:46–77,110–127`. -/
private theorem context_of_determination_heq {E : FlagChartExtension C}
    {P Q : FreePath F} {f g : ℂ → ComplexSpace n}
    {D : Bool → Fin m → BandDetermination P} {D' : Bool → Fin m → BandDetermination Q}
    (path : P = Q) (value : f = g) (det : HEq D D')
    (X : ChartPathContext E P f)
    (formula : ∀ sign j, D sign j = chartDetermination E P f X.region X.region_open X.analytic) :
    ∃ Y : ChartPathContext E Q g, ∀ sign j,
      D' sign j = chartDetermination E Q g Y.region Y.region_open Y.analytic := by
  subst Q
  subst g
  cases eq_of_heq det
  exact ⟨X, formula⟩

/-- The native response gives forward estimates for the actual chart test
predicate, with the original packet core and a common forward plan.
Source: `03-separation.tex:91–112,1211–1287`; `04-calculus.tex:46–77,110–127`. -/
private theorem primitiveChartFamilyLaw_of_native {E₀ E : FlagChartExtension C} {V : Set (Space k)}
    {X : ChartDispersal A word array E₀}
    (Q : ChartFramePacket A word E V) (trace : ChartFrameCohortPlanTrace X Q)
    (retained : RetainedChartFrameCohortResponses Q.regular Q.core
      Q.data.plan Q.data.familyRooms Q.growthBound) :
    PrimitiveControlledFamilyEstimates Q := by
  let members : Empty → FrameAtom Q.core := fun i => nomatch i
  obtain ⟨P, _, _, _, _, core, _, _, _, plan, _,
      ⟨_, _, _, response⟩, _, restrictions⟩ :=
    jointChartFramePacket_of_retainedSource_with_registeredHistory Q trace.source retained
      Q.comparisons Q.states members (fun i => nomatch i) (fun i => nomatch i)
  let rooms := jointFrame_familyRooms_iff_chartRooms Q trace.source
    (fun i => (members i).core) P core plan
  have same : P.core = Q.core := core.trans (jointFrameCore_empty Q.core _)
  have supply : PrimitiveControlledFamilyEstimates P := by
    refine ⟨P.data, fun R => ⟨R, (P.data.plan R).refines, ?_⟩⟩
    intro ι tests seed covers _ chart taylor
    have inChart (i : ι) := (chart i).1
    have admission := (rooms R ι tests).2 inChart
    obtain ⟨start, anchor, restriction⟩ := restrictions R ι tests covers admission seed
    obtain ⟨_, _, background, _⟩ := response.context R ι tests covers admission seed
    obtain ⟨out, selected, newTaylor, ordinary, main, other, _, _, receipts, _⟩ :=
      chartFramePacket_controlled_response_planned_receipt P rooms R ι tests seed covers inChart taylor
        True (fun _ => ⟨start, anchor, restriction, background⟩)
    refine ⟨out, ?_, newTaylor, ordinary,
      fun i => primitiveInput_analyticOnNhd (out.family.test i), main, other⟩
    intro i
    obtain ⟨path, det, _⟩ := receipts trivial i
    obtain ⟨ctx, formula⟩ := (chart i).2
    exact ⟨selected i, context_of_determination_heq path.symm
      (congrArg OrdinaryTest.value (ordinary i)).symm det.symm ctx formula⟩
  unfold PrimitiveControlledFamilyEstimates at supply ⊢
  exact same ▸ supply

/-- A concrete primitive dispersal realizes its estimated array on the
same chart; the original estimates register its later finite responses.
Source: `04-calculus.tex:46–77,110–127`; `08-mixed.tex:1428–1438`. -/
theorem primitiveArrayControlledFamilyEstimates_of_origin
    {E : FlagChartExtension C} {X : ChartDispersal A word array E}
    (origin : ConcreteChartDispersalOrigin X) : PrimitiveArrayControlledFamilyEstimates A word array := by
  obtain ⟨P, trace, _, metadata⟩ := origin.exists_chartFramePacket_inside_with_retainedCohortPlanTrace
    (show E.Inside E from ⟨le_rfl, subset_rfl, fun _ _ => rfl⟩)
    X.freeDomain_open subset_rfl X.reference_free
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, canonical, transitions, labels, uses, _, _, _, _, _, _, _,
    retained, _⟩ := metadata
  exact ⟨E, X.freeDomain, P, canonical, primitiveChartFamilyLaw_of_native P trace retained⟩

/-- A concrete plan source supplies the controlled responses of its
original primitive chart and array.
Source: `04-calculus.tex:46–77,110–127`; `08-mixed.tex:1428–1438`. -/
theorem primitiveArrayControlledFamilyEstimates_of_concretePlan
    (source : ChartFramedWithConcretePlanSource A word array) :
    PrimitiveArrayControlledFamilyEstimates A word array := by
  obtain ⟨_, _, origin, _⟩ := source
  exact primitiveArrayControlledFamilyEstimates_of_origin origin

#print axioms primitiveArrayControlledFamilyEstimates_of_origin

end Hilbert16.LocalElimination.PrimitiveSource
