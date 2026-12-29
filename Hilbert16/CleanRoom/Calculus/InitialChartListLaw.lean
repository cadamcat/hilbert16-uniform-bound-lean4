import Hilbert16.CleanRoom.Calculus.PlannedRequests
import Hilbert16.CleanRoom.Calculus.RootWideFrame
import Hilbert16.TerminalAtlas.InitialChartDataOf
/-! # The constant scalar of a chart has the law of a list

On every chart, with any number of scales, the constant scalar with its constant atlas has the estimates of
the law on every controlled family of its fitted requests, evaluated on the family itself. All columns are
good. The bounds have no sources, so no loss is asked.
Source: `03-separation.tex:91–205,1107–1115,1211–1254`; `04-calculus.tex:34–77,90–134,223–241`. -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.TerminalAtlas Hilbert16.TerminalAtlas.InitialChartData Hilbert16.OneRateLayers

section Chart

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : RealFlagCoordinates F n b) (hm : 0 < m) (E : FlagChartExtension C)
  {V : Set (Space k)} (hV : IsOpen V) (hVsub : V ⊆ C.freeDomain)

section Family

variable (R : PacketRequest m n k b) {ι : Type}
  (A : ControlledPacketTests F b (initialChartFittedPlan C E hm hV hVsub R).working ι)
  (seed : ∀ i, PacketFlagEvaluation (initialChartCore C hm E V hV hVsub) (A.test i))

/-- The constant atlas has no source terms. -/
private theorem noSource (src : PacketSourceIndex
    (fittedDifferentiatedBounds C hm E hV hVsub R A seed).toUniformPacketBounds) : False := by
  have count := (fittedDifferentiatedBounds C hm E hV hVsub R A seed).source_count src.member src.sign src.band
    src.atom src.requested src.word src.word_requested src.direction
  have empty : (fittedDifferentiatedBounds C hm E hV hVsub R A seed).sourceCount = 0 := rfl
  rw [empty] at count
  exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_le src.index.isLt count)

/-- Every column of the constant atlas is safe. -/
private theorem everyColumn (i : ι) (u : ℝ) :
    SafeColumn (canonicalEvaluation (A.test i) (initialChartFittedPlan_chart C E hm hV hVsub R) (seed i))
      (fittedDifferentiatedBounds C hm E hV hVsub R A seed).threshold
      (fittedDifferentiatedBounds C hm E hV hVsub R A seed).constant u := by
  have bound := (exists_fitted_background_jet_bound C hm E hV hVsub R).choose_spec
  have large := (logarithmic_scale_large A).choose_spec.2.2 (logarithmic_scale_large A).choose (fun _ h => h)
  exact canonical_safe_column (A.test i) (initialChartFittedPlan_chart C E hm hV hVsub R) (seed i)
    (zero_le_one.trans bound.1) bound.2 (logarithmic_scale_large A).choose u (large.1 i) (large.2 i)

end Family

end Chart

end Hilbert16.CleanRoom.JointGrowth
