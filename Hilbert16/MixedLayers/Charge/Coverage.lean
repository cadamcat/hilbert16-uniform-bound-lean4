import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.ChartBounds
import Hilbert16.MixedLayers.Charge.InnerBox
import Hilbert16.MixedLayers.Charge.Pending.Coverage
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.Rooms
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.PresentationArgumentSmall
import Hilbert16.OneRateLayers.PlanRoom
/-!
# Coverage of a charge chart

Up to the leading node the test inputs of far chart-room tests lie in the central domain; after it
the evaluation points of the requested charge presentations lie in their rooms, since the late
arguments are strict-small at large gaps and clocks.

Source: `08-mixed.tex:100–208`; `04-calculus.tex:90–158`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedChargeChart

variable (X : MixedChargeChart G c₀ word A) (array : PairedArray m n b)

theorem plan_room (R' : PacketRequest m n k b) (T : PacketTest F n b (X.plan array R').working) (sign : Bool)
    (j : Fin m) (z : ℂ) (hz : z ∈ (T.geometry.room sign j).domain) :
    T.ordinary.value z ∈ X.planRoom array
      (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest.working :=
  fitPlanRoom_inside _ _ (X.isOpen_planRoom array _) (X.germ_mem_planRoom array _)
    ((T.room_ordinary_range hz).2)

/-- Up to the leading node the test inputs of far chart-room tests lie in the central domain. -/
theorem central_coverage (R' : PacketRequest m n k b) (M : ℝ) (p : ℕ) (ε : VanishingModulus) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b (X.plan array R').working, ChartTestRooms X.extension T → T.geometry.constant ≤ M →
        T.geometry.bufferPower ≤ p → T.geometry.polylogPower ≤ p →
        (∀ u, T.geometry.error.value u ≤ ε.value u) →
        ∀ sign (j : Fin m) z, j.val ≤ (mixedLeadNode A).val →
          z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
          T.input z ∈ mixedCentralDomain X.passage X.data := by
  obtain ⟨H, hHc, hH⟩ := X.central_cover (X.plan array R').working (X.extra_sideWeight array R') M p ε
  exact ⟨H, hHc, fun T hT hM hb hp hε sign j z hj hz hR =>
    hH T (fun sign j z hz => (X.plan_room array R' T sign j z hz).1) hT hM hb hp hε sign j z hj hz hR⟩

/-- After the leading node the test inputs of far chart-room tests lie in the extraction domain of the
presentation of every requested charge. -/
theorem presentation_coverage (R' : PacketRequest m n k b) (ν : ℝ) (hν : 0 ≤ ν)
    (hlab : ∃ l : Bool × PacketLabel m,
      (X.plan array R').working.RequestedMainLabel l.1 l.2 ∧ mixedLeadCharge A l.2.2 = ν)
    (M : ℝ) (p : ℕ) (ε : VanishingModulus) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b (X.plan array R').working, ChartTestRooms X.extension T → T.geometry.constant ≤ M →
        T.geometry.bufferPower ≤ p → T.geometry.polylogPower ≤ p →
        (∀ u, T.geometry.error.value u ≤ ε.value u) →
        ∀ sign (j : Fin m) z, z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
          T.input z ∈ (X.rawPres ν hν).extractDomain j.val := by
  obtain ⟨δ, hδ, hdom⟩ := X.extract_small ν hν
  obtain ⟨K₁, hK₁⟩ := X.exists_factor_bound ν hν
  obtain ⟨l, hl, hlν⟩ := hlab
  have hop : ∀ (T : PacketTest F n b (X.plan array R').working) z,
      complexOrdinaryPart (T.input z) = T.ordinary.value z := fun T z => by
    funext l
    simp [complexOrdinaryPart, PacketTest.input]
  have hsw := X.requested_sideWeight array R' hl
  have hlw : X.labelWeight l = (X.pres ν hν).sideWeight := by
    subst hlν
    simp only [labelWeight, dif_pos hν]
  rw [hlw] at hsw
  have hball : ∀ (T : PacketTest F n b (X.plan array R').working) sign (j : Fin m) z,
      z ∈ (T.geometry.room sign j).domain →
        T.ordinary.value z ∈ Metric.ball (fun i => (b i : ℂ)) (3 / 2 * X.radius) := fun T sign j z hz =>
    Metric.ball_subset_ball (by linarith [X.radius_pos]) (X.boxRoom_sub (X.plan_room array R' T sign j z hz).1).1.2
  obtain ⟨H, hHc, hH⟩ := presentation_argument_small (X.rawPres ν hν) (X.plan array R').working K₁
    (fun T sign j z hz t => hK₁ _ (hball T sign j z hz) t)
    (fun t h => (FlagPresentation.le_sideWeight (X.pres ν hν) t h).trans hsw)
    M p ε hδ
  refine ⟨H, hHc, fun T hT hM hb hp hε sign j z hz hR => ?_⟩
  refine hdom j.val _ ?_ (fun t ht => hH T hT hM hb hp hε sign j z hz hR t ht)
  rw [hop]
  exact (X.plan_room array R' T sign j z hz).1

/-- The rooms of far chart-room tests of the plans lie in the domains of the requested raw functions. -/
theorem coverage : ChartCoverage (X.jet array) X.nodes_pos (X.plan array) :=
  X.rawJet_coverage array (X.central_coverage array)
    (fun R' ν hν hlab => X.presentation_coverage array R' ν hν hlab)

end MixedChargeChart

end Hilbert16.MixedLayers
