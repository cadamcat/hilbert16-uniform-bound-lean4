import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.Source.Pending.ChartReplay.InitialCore.Laws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.Availability
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ChartPlanning
import Hilbert16.TerminalAtlas.Pending.InitialChartData.PlannedResponse
import Hilbert16.TerminalAtlas.Pending.InitialChartData.UniformBounds
/-! # Forward data of the initial chart

The constant chart has no numerical source losses and its angular
rooms already start at the requested backsteps. The remaining estimate
is readiness of the fitted bounds under a rate and gap threshold.
Source: `04-calculus.tex:46–77,110–122,663–694`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.TerminalAtlas
open Hilbert16.TerminalAtlas.InitialChartData Hilbert16.OneRateLayers
open Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers.PathSupply
open Set

open private initialChartRoomPathSupply from
  Hilbert16.LocalElimination.Source.Pending.ChartReplay.InitialCore.Laws

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The exact numerical readiness needed by the initial chart's fitted
response at every ready target. Source: `04-calculus.tex:46–77,110–122`. -/
def InitialChartRateBounds (C : RealFlagCoordinates F n b)
    (hm : 0 < m) (E : FlagChartExtension C) : Prop :=
  let D := initialChartRoomData C hm E
  ∀ (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (D.plan R).working ι)
    (covers : A.Covers (D.plan R).comparisons) (rooms : D.familyRooms R ι A)
    (seed : ∀ i, PacketFlagEvaluation (initialChartCore C hm E C.freeDomain C.free_open subset_rfl)
      (A.test i)),
    FamilyCapControl A.test → Nonempty (OrdinaryTaylorControl A (D.plan R).working.taylorOrder) →
    ∃ far : RateThreshold m, CommonFar A far ∧
      ∀ i z, ForwardTarget A far i z →
        (D.planned_response R ι A covers rooms seed).bounds.threshold.Ready (A.test i).path z.re

/-- The fitted bounds retain only logarithmic comparisons, so their own bound
threshold can be used on the entire forward domain. -/
theorem initialChartRateBounds (C : RealFlagCoordinates F n b)
    (hm : 0 < m) (E : FlagChartExtension C) : InitialChartRateBounds C hm E := by
  intro R ι A covers rooms seed _ _
  let far := (fittedResponse C hm E C.free_open subset_rfl R A seed).bounds.threshold
  refine ⟨far, ?_, fun i z h => h.2.2⟩
  intro e he
  exact Or.inl (fittedUniformBounds_threshold_logarithmic C hm E C.free_open subset_rfl R A seed e he)

/-- At the stock fitted datum, the rate and gap readiness of the differentiated
bounds implies the full forward law on that same datum. -/
theorem initialChartRoomData_fullForward (C : RealFlagCoordinates F n b)
    (hm : 0 < m) (E : FlagChartExtension C) (rate : InitialChartRateBounds C hm E) :
    FullForwardData (initialChartRoomData C hm E) := by
  refine ⟨?_,?_⟩
  · intro R e he
    change e ∈ ([] : List (RateExpression m)) at he
    exact (List.not_mem_nil he).elim
  · intro R ι A covers rooms seed cap taylor
    obtain ⟨far,common,ready⟩ := rate R ι A covers rooms seed cap taylor
    let response := fittedResponse C hm E C.free_open subset_rfl R A seed
    change ∃ far, CommonFar A far ∧ ResponseAtTargets response far ∧ ResponseSourceLosses response
    refine ⟨far,common,?_,?_⟩
    · intro i z target
      refine ⟨?_,ready i z target⟩
      intro past sign j
      change ((A.test i).geometry.room sign j).start < z.re
      rw [(A.test i).geometry.common_start sign j,(A.test i).geometry_backstep]
      exact past
    · intro ε _
      have noSource (src : PacketSourceIndex response.bounds.toUniformPacketBounds) : False := by
        have count := response.bounds.source_count src.member src.sign src.band src.atom
          src.requested src.word src.word_requested src.direction
        have empty : response.bounds.sourceCount = 0 := rfl
        rw [empty] at count
        exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_le src.index.isLt count)
      exact ⟨0,⟨[]⟩,le_rfl,fun _ h => (List.not_mem_nil h).elim,⟨
        fun src => (noSource src).elim,
        fun src => (noSource src).elim,
        fun src => (noSource src).elim,
        fun src => (noSource src).elim,
        fun src => (noSource src).elim,
        fun src => (noSource src).elim,
        fun src => (noSource src).elim,
        fun src => (noSource src).elim,
        fun src => (noSource src).elim,
        fun src => (noSource src).elim⟩⟩

/-- The selected angular-family construction provides the other complex
law fields on the same initial chart datum used by the forward estimate. -/
theorem initialChartCore_uniform_of_angularFamily_and_rateBounds
    (C : RealFlagCoordinates F n b) (hm : 0 < m) (E : FlagChartExtension C)
    (angular : initialChartSelectedAngularFamily C hm E)
    (rate : InitialChartRateBounds C hm E) :
    UniformDatumLaw (initialChartCore C hm E C.freeDomain C.free_open subset_rfl) := by
  exact ⟨initialChartRoomData C hm E,
    ⟨initialChartRoomPathSupply C hm E angular⟩,
    initialChartRoomData_startRestrictions C hm E,
    initialChartRoomData_rebaseDomains C hm E,
    fittedAvailability_growth C hm E C.free_open subset_rfl,
    initialChartRoomData_fullForward C hm E rate⟩

/-- The selected angular-family property supplies the remaining continuation law. -/
theorem initialChartCore_uniform_of_angularFamily
    (C : RealFlagCoordinates F n b) (hm : 0 < m) (E : FlagChartExtension C)
    (angular : initialChartSelectedAngularFamily C hm E) :
    UniformDatumLaw (initialChartCore C hm E C.freeDomain C.free_open subset_rfl) :=
  initialChartCore_uniform_of_angularFamily_and_rateBounds C hm E angular (initialChartRateBounds C hm E)

#print axioms initialChartRateBounds
#print axioms initialChartRoomData_fullForward
#print axioms initialChartCore_uniform_of_angularFamily

end Hilbert16.CleanRoom
