import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ActualJetBounds
import Hilbert16.TerminalAtlas.Pending.InitialChartData.Availability
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ChartPlanning
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ProfiledBoundedFamily
import Hilbert16.TerminalAtlas.Pending.InitialChartData.RequestGrowth
/-! # Profiled independent anchor families and their actual selected histories -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The ordinary-subspace anchor production is realized by the same bounded
independent tests, scalar profiles and selected histories, with the common
request-level growth constants on both the family and its states. -/
theorem profiledAnchorHistories_exists (C : RealFlagCoordinates F n b) (hm : 0 < m)
    (E : FlagChartExtension C) {V : Set (Space k)} (hV : IsOpen V)
    (hVsub : V ⊆ C.freeDomain) (p : ℕ) (M : Fin p → Fin n → ℝ)
    (R : PacketRequest m n k b)
    (T : PacketTargets (initialChartCore C hm E V hV hVsub)
      (initialChartFittedPlan C E hm hV hVsub R).working)
    (hT : ∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ))) :
    ∃ I : IndependentAnchorTests T (initialChartFittedPlan C E hm hV hVsub R).comparisons,
      Nonempty (OrdinaryAnchorProfileData I) ∧
      (∀ q z, OrdinaryConstraint b M ((I.family.test q).ordinary.value z)) ∧
      Nonempty (DifferentiatedPacketBounds I.family I.evaluation) ∧
      Nonempty (UniformAnchorGeometry I) ∧ I.family.UniformForwardThresholds ∧
      (∀ q (i : Fin m) (u : ℝ), (I.family.test q).geometry.commonStart < u →
        (I.family.test q).path.referenceLog i u ≤ 2 * (I.family.test q).path.rate i u) ∧
      (∀ L : PacketRequest m n k b, L.GrowthExtension R →
        PacketLabelGrowth I.family I.evaluation L (requestGrowthBound E L)) ∧
      ∃ history : ℕ → (fittedAvailability C hm E hV hVsub).History, ∀ q,
        ((fittedAvailability C hm E hV hVsub).state (history q)).request =
          (initialChartFittedPlan C E hm hV hVsub R).working ∧
        HEq (((fittedAvailability C hm E hV hVsub).state (history q)).family.test ())
          (I.family.test q) ∧
        (((fittedAvailability C hm E hV hVsub).state (history q)).evaluation ()).lift =
          (I.evaluation q).lift ∧
        ∀ L : PacketRequest m n k b, L.GrowthExtension R →
          PacketLabelGrowth ((fittedAvailability C hm E hV hVsub).state (history q)).family
            ((fittedAvailability C hm E hV hVsub).state (history q)).evaluation L
            (requestGrowthBound E L) := by
  obtain ⟨I, hProfile, ⟨B⟩, hG, hF, hRate, hOrd, hSup, hRooms⟩ :=
    profiledBoundedFamily_exists C hm E hV hVsub p M R T hT
  let s := fun q => chartMemberState I.family I.evaluation B q
  have good : ∀ q, FittedSelectedState C hm E hV hVsub (s q) :=
    fun q => ⟨hSup q, hRooms q, R, rfl⟩
  let history : ℕ → (fittedAvailability C hm E hV hVsub).History := fun q => ⟨s q, good q⟩
  refine ⟨I, hProfile, hOrd, ⟨B⟩, hG, hF, hRate,
    initialChartUniformAnchorLabelGrowth C hm E hV hVsub R T I, history, ?_⟩
  intro q
  refine ⟨rfl, HEq.rfl, rfl, fun L hL => ?_⟩
  exact (fittedAvailability_growth C hm E hV hVsub).planned (history q) R rfl L hL

end Hilbert16.TerminalAtlas.InitialChartData
