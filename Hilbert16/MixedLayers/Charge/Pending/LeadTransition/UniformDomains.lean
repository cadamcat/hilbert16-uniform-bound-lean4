import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.InnerBox
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.Charge.TransitionDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.PacketCalculus.CanonicalRoom
/-! # Uniform ordinary margins and finite extraction tolerances -/

noncomputable section

namespace Hilbert16.MixedLayers.ChargeLeadTransition

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- The ordinary projection of a ball of the canonical slack stays in the chart box. -/
theorem ordinary_ball_inside (X : MixedChargeChart G c₀ word A) (x : ComplexSpace (n + k))
    (hx : complexOrdinaryPart x ∈ X.innerBox) :
    ∀ y ∈ Metric.ball x X.innerOrdinaryRoom.slack, complexOrdinaryPart y ∈ X.boxRoom := by
  intro y hy
  have hsub : X.innerOrdinaryRoom.larger ⊆ X.boxRoom :=
    PacketCalculus.canonicalRoom_larger_subset X.boxRoom X.boxRoom_open X.germ_mem_boxRoom
  apply hsub
  apply X.innerOrdinaryRoom.slack_ball _ (subset_closure hx)
  change dist (complexOrdinaryPart y) (complexOrdinaryPart x) < X.innerOrdinaryRoom.slack
  change dist y x < X.innerOrdinaryRoom.slack at hy
  apply lt_of_le_of_lt _ hy
  exact (dist_pi_le_iff dist_nonneg).2 fun j =>
    dist_le_pi_dist y x (Fin.castAdd k j)

/-- Every centre in a planned larger room has the same positive ordinary margin into the box. -/
theorem planned_ordinary_ball_inside (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (R' : PacketRequest m n k b) (x : ComplexSpace (n + k))
    (hx : complexOrdinaryPart x ∈ (X.plan array R').working.ordinary.larger) :
    ∀ y ∈ Metric.ball x X.innerOrdinaryRoom.slack, complexOrdinaryPart y ∈ X.boxRoom := by
  have hxplan : complexOrdinaryPart x ∈ X.planRoom array
      (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest.working :=
    fitPlanRoom_inside _ _ (X.isOpen_planRoom array _) (X.germ_mem_planRoom array _) hx
  exact ordinary_ball_inside X x hxplan.2.2

/-- A finite charge list has one positive small-argument tolerance, valid at every band. -/
theorem finite_extract_small (X : MixedChargeChart G c₀ word A) (charges : Finset ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ν ∈ charges, ∀ hν : 0 ≤ ν, ∀ (j : ℕ) (x : ComplexSpace (n + k)),
      complexOrdinaryPart x ∈ X.boxRoom →
      (∀ s, ¬ (X.pres ν hν).Early j s → ‖(X.pres ν hν).argument s x‖ ≤ δ) →
      x ∈ (X.rawPres ν hν).extractDomain j := by
  classical
  let tolerance : ℝ → ℝ := fun ν =>
    if hν : 0 ≤ ν then (X.extract_small ν hν).choose else 1
  have htolerance : ∀ ν, 0 < tolerance ν := by
    intro ν
    dsimp only [tolerance]
    split_ifs with hν
    · exact (X.extract_small ν hν).choose_spec.1
    · exact zero_lt_one
  let nonemptyCharges := insert 0 charges
  have hne : nonemptyCharges.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  let δ := nonemptyCharges.inf' hne tolerance
  have hδ : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun ν _ => htolerance ν
  refine ⟨δ, hδ, ?_⟩
  intro ν hνmem hν j x hx hargs
  have hδle : δ ≤ tolerance ν :=
    Finset.inf'_le _ (Finset.mem_insert_of_mem hνmem)
  have hνtol : tolerance ν = (X.extract_small ν hν).choose := by
    dsimp only [tolerance]
    rw [dif_pos hν]
  rw [hνtol] at hδle
  exact (X.extract_small ν hν).choose_spec.2 j x hx fun s hs => (hargs s hs).trans hδle

end Hilbert16.MixedLayers.ChargeLeadTransition
