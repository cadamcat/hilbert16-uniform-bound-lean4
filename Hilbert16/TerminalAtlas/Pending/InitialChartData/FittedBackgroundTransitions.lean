import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AffineSourceTransitions
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.BackgroundTransitions
import Hilbert16.TerminalAtlas.Pending.InitialChartData.CanonicalEvaluation
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ChartPlanning
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ExactTransitions
/-! # The selected background transitions on fitted chart requests -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The positive zero-prefix background transition uses the plan's own
truncation, and retains the same ordinary jets as the next band.
Source: 04-calculus.tex:46–77,101–109,141–158. -/
def fittedBackgroundTransition (C : RealFlagCoordinates F n b) (hm : 0 < m)
    (E : FlagChartExtension C) {V : Set (Space k)} (hV : IsOpen V)
    (hVsub : V ⊆ C.freeDomain) (R : PacketRequest m n k b) {ι : Type}
    (A : ControlledPacketTests F b (initialChartFittedPlan C E hm hV hVsub R).working ι)
    (seed : ∀ i, PacketFlagEvaluation (initialChartCore C hm E V hV hVsub) (A.test i))
    (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m)
    (ht : t ∈ (initialChartFittedPlan C E hm hV hVsub R).working.transitions)
    (matchAt : t.Matches sign j 0) (H : RateThreshold m) (K : ℝ) (hK : 0 ≤ K) :
    UniformBackgroundTransition A (fun i => canonicalEvaluation (A.test i)
      (initialChartFittedPlan_chart C E hm hV hVsub R) (seed i)) l sign j t.budget H K := by
  let P := initialChartFittedPlan C E hm hV hVsub R
  let Q := P.backgroundTruncation l sign j t ht matchAt
  have hpos : 0 < Q.cutoff := by
    change 0 < max 0 t.budget + 1
    positivity
  have hterms : Q.terms = {0} := constantTree_truncation_terms Q hpos
  let data := fun i => backgroundTransitionFormula (A.test i)
    (initialChartFittedPlan_chart C E hm hV hVsub R) (seed i) l sign j t.budget Q hterms
  refine
    { truncation := Q
      cutoff_positive := hpos
      truncation_terms := P.backgroundTruncation_terms l sign j t ht matchAt
      evaluation := fun i => (data i).choose.restrict (fun _ hz => hz.1)
      estimate := ?_
      zero_child := ?_ }
  · intro i word hw z hz
    change ‖(data i).choose.jet word z‖ ≤ _
    rw [(data i).choose_spec word z, norm_zero]
    exact mul_nonneg hK (Real.exp_pos _).le
  · intro i hj word hw z hz
    rw [canonicalEvaluation_backgroundRaw, canonicalEvaluation_background]
    have hprefix : (PacketLabel.child j 0 0).2 = 0 :=
      (PacketLabel.child_prefix_zero j 0 0).mpr ⟨rfl, rfl⟩
    rw [if_pos hprefix]

/-- Background labels at nonzero prefixes have exact zero remainders.
See 03-separation.tex:115–147 and 04-calculus.tex:141–158. -/
def fittedBackgroundLabelTransition (C : RealFlagCoordinates F n b) (hm : 0 < m)
    (E : FlagChartExtension C) {V : Set (Space k)} (hV : IsOpen V)
    (hVsub : V ⊆ C.freeDomain) (R : PacketRequest m n k b) {ι : Type}
    (A : ControlledPacketTests F b (initialChartFittedPlan C E hm hV hVsub R).working ι)
    (seed : ∀ i, PacketFlagEvaluation (initialChartCore C hm E V hV hVsub) (A.test i))
    (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val) (hα : α ≠ 0) (M : ℝ)
    (H : RateThreshold m) (K : ℝ) (hK : 0 ≤ K) :
    UniformBackgroundLabelTransition A (fun i => canonicalEvaluation (A.test i)
      (initialChartFittedPlan_chart C E hm hV hVsub R) (seed i)) l sign j α M H K := by
  let Q := sourcePrefixTruncation
    ((initialChartCore C hm E V hV hVsub).backgroundAtlas l).tree sign j α M
  have hpos : 0 < Q.cutoff := sourcePrefixTruncation_positive _ _ _ _ _
  have hterms : Q.terms = {0} := constantTree_truncation_terms Q hpos
  let data := fun i => backgroundLabelTransitionFormula (A.test i)
    (initialChartFittedPlan_chart C E hm hV hVsub R) (seed i) l sign j α hα M Q hterms
  refine
    { truncation := Q
      truncation_terms := ?_
      evaluation := fun i => (data i).choose.restrict (fun _ hz => hz.1)
      estimate := ?_ }
  · intro a ha
    exact (Q.exact_terms a).mp ha |>.2
  · intro i word hw z hz
    change ‖(data i).choose.jet word z‖ ≤ _
    rw [(data i).choose_spec word z, norm_zero]
    exact mul_nonneg hK (Real.exp_pos _).le

end Hilbert16.TerminalAtlas.InitialChartData
