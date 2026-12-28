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
import Hilbert16.OneRateLayers.PathSupply.Pending.AnchorGeometrySameFamily
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.BoundedSeedFamily
import Hilbert16.TerminalAtlas.Pending.InitialChartData.CanonicalEvaluation
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ChartPlanning
import Hilbert16.TerminalAtlas.Pending.InitialChartData.DifferentiatedBounds
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ProfiledSeedFamily
/-! # Scalar profiles and differentiated bounds on one independent family -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Canonical evaluation retains the independent seed tests and their scalar
profiles while giving actual differentiated bounds on that same family. -/
theorem profiledBoundedFamily_exists (C : RealFlagCoordinates F n b) (hm : 0 < m)
    (E : FlagChartExtension C) {V : Set (Space k)} (hV : IsOpen V)
    (hVsub : V ⊆ C.freeDomain) (p : ℕ) (M : Fin p → Fin n → ℝ)
    (R : PacketRequest m n k b)
    (T : PacketTargets (initialChartCore C hm E V hV hVsub)
      (initialChartFittedPlan C E hm hV hVsub R).working)
    (hT : ∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ))) :
    ∃ I : IndependentAnchorTests T (initialChartFittedPlan C E hm hV hVsub R).comparisons,
      Nonempty (OrdinaryAnchorProfileData I) ∧
      Nonempty (DifferentiatedPacketBounds I.family I.evaluation) ∧
      Nonempty (UniformAnchorGeometry I) ∧ I.family.UniformForwardThresholds ∧
      (∀ q (i : Fin m) (u : ℝ), (I.family.test q).geometry.commonStart < u →
        (I.family.test q).path.referenceLog i u ≤ 2 * (I.family.test q).path.rate i u) ∧
      (∀ q z, OrdinaryConstraint b M ((I.family.test q).ordinary.value z)) ∧
      (∀ q, SuppliedTest E (I.family.test q) (I.evaluation q).lift) ∧
      (∀ q, ChartTestRooms E (I.family.test q)) := by
  obtain ⟨I, ⟨profile⟩, hG, hF, hRate, hOrd, hSup, hRooms⟩ :=
    profiledSeedFamily_exists C hm E hV hVsub p M R T hT
  let Ev := fun q => canonicalEvaluation (I.family.test q)
    (initialChartFittedPlan_chart C E hm hV hVsub R) (I.evaluation q).flag
  let B := fittedDifferentiatedBounds C hm E hV hVsub R I.family (fun q => (I.evaluation q).flag)
  let I' : IndependentAnchorTests T (initialChartFittedPlan C E hm hV hVsub R).comparisons :=
    { I with
      evaluation := Ev
      coverage := ⟨B.threshold, B.threshold_expressions, B.coverage⟩
      anchor_lift := fun q sign => I.anchor_lift q sign }
  refine ⟨I', ?_, ⟨B⟩, ?_, hF, hRate, hOrd, hSup, hRooms⟩
  · exact ⟨{
      scalar := profile.scalar
      domain := profile.domain
      start := profile.start
      anchor := profile.anchor
      range := profile.range
      values := profile.values
      control := profile.control
      scalar_taylor := profile.scalar_taylor
      scalar_complex_jets := profile.scalar_complex_jets
      scalar_deriv := profile.scalar_deriv }⟩
  · obtain ⟨G⟩ := hG
    exact UniformAnchorGeometry.ofFamilyEq (I := I') (I₀ := I) rfl G

end Hilbert16.TerminalAtlas.InitialChartData
