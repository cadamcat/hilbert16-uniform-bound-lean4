import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.CanonicalEvaluation
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ChartPlanning
import Hilbert16.TerminalAtlas.Pending.InitialChartData.DifferentiatedBounds
/-! # Planned responses on the same constant chart family -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The fixed constant atlas responds on every controlled family in the fitted
ordinary room, preserving its paths, anchors, geometry and retained flag lifts.
See 04-calculus.tex:46–77,95–109,141–158. -/
def fittedResponse (C : RealFlagCoordinates F n b) (hm : 0 < m)
    (E : FlagChartExtension C) {V : Set (Space k)} (hV : IsOpen V)
    (hVsub : V ⊆ C.freeDomain) (R : PacketRequest m n k b) {ι : Type}
    (A : ControlledPacketTests F b (initialChartFittedPlan C E hm hV hVsub R).working ι)
    (seed : ∀ i, PacketFlagEvaluation (initialChartCore C hm E V hV hVsub) (A.test i)) :
    FlagPacketResponse A seed where
  family := A
  evaluation := fun i => canonicalEvaluation (A.test i)
    (initialChartFittedPlan_chart C E hm hV hVsub R) (seed i)
  bounds := fittedDifferentiatedBounds C hm E hV hVsub R A seed
  same_inputs := fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  domain_subset := fun _ _ _ => subset_rfl
  side_weight := fun _ => rfl
  side_power := fun _ => rfl
  epsilon := fun _ _ => ⟨le_rfl, fun _ => rfl⟩
  contours := fun _ _ _ _ _ _ => ⟨⟨le_rfl, fun _ => rfl⟩, rfl⟩
  side_defining := fun _ _ _ _ _ => rfl
  cutoff_overlap := fun _ c => Empty.elim c
  threshold := ⟨[]⟩
  seed_coverage := fun i _ _ => ⟨fun _ _ _ => mem_univ _, fun v _ l _ _ hz =>
    canonicalEvaluation_backgroundRaw_domain (A.test i)
      (initialChartFittedPlan_chart C E hm hV hVsub R) (seed i)
      l v.sign v.label v.sign v.owner ((A.test i).ownerRegion_subset_domain _ _ _ hz)⟩
  threshold_expressions := by intro e he; cases he
  retained_threshold_expressions := fun e he => ⟨e, he, rfl⟩
  family_threshold_expressions := fun e he => ⟨e, he, rfl⟩
  family_ready := fun _ _ h => h
  family_logarithm := fun _ _ _ _ _ => rfl
  full_forward_ray := by
    intro i u hu _ sign
    exact (A.test i).geometry.root_ray (initialChartCore C hm E V hV hVsub).firstBand
      (initialChartCore C hm E V hV hVsub).firstBand_zero sign u
      (by rw [(A.test i).geometry.common_start, (A.test i).geometry_backstep]; exact hu)
  lifts := fun _ _ _ => rfl

/-- Every main transition retains the request's preselected truncation. -/
theorem fittedResponse_transition (C : RealFlagCoordinates F n b) (hm : 0 < m)
    (E : FlagChartExtension C) {V : Set (Space k)} (hV : IsOpen V)
    (hVsub : V ⊆ C.freeDomain) (R : PacketRequest m n k b) {ι : Type}
    (A : ControlledPacketTests F b (initialChartFittedPlan C E hm hV hVsub R).working ι)
    (seed : ∀ i, PacketFlagEvaluation (initialChartCore C hm E V hV hVsub) (A.test i))
    (t : TransitionRequest m) (ht : t ∈ (initialChartFittedPlan C E hm hV hVsub R).working.transitions) :
    ((fittedResponse C hm E hV hVsub R A seed).bounds.transition t ht).truncation =
      (initialChartFittedPlan C E hm hV hVsub R).truncation t ht := rfl

/-- Every zero-prefix background transition keeps its preselected truncation.
See 03-separation.tex:115–147 and 04-calculus.tex:141–158. -/
theorem fittedResponse_background (C : RealFlagCoordinates F n b) (hm : 0 < m)
    (E : FlagChartExtension C) {V : Set (Space k)} (hV : IsOpen V)
    (hVsub : V ⊆ C.freeDomain) (R : PacketRequest m n k b) {ι : Type}
    (A : ControlledPacketTests F b (initialChartFittedPlan C E hm hV hVsub R).working ι)
    (seed : ∀ i, PacketFlagEvaluation (initialChartCore C hm E V hV hVsub) (A.test i))
    (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m)
    (ht : t ∈ (initialChartFittedPlan C E hm hV hVsub R).working.transitions)
    (matchAt : t.Matches sign j 0) :
    ((fittedResponse C hm E hV hVsub R A seed).bounds.background_transition l sign j t ht matchAt).truncation =
      (initialChartFittedPlan C E hm hV hVsub R).backgroundTruncation l sign j t ht matchAt := rfl

end Hilbert16.TerminalAtlas.InitialChartData
