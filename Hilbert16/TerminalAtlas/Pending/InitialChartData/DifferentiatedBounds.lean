import Hilbert16.Blueprint.Controls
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
import Hilbert16.PacketCalculus.BandFormulaEvaluation
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.CanonicalEvaluation
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ChartPlanning
import Hilbert16.TerminalAtlas.Pending.InitialChartData.FittedBackgroundTransitions
import Hilbert16.TerminalAtlas.Pending.InitialChartData.UniformBounds
/-! # Differentiated bounds and numerical source losses on the fixed atlas -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The fitted chart response has all differentiated bounds with its original
source witness. Exact vanishing leaves no numerical source losses to pay.
See 04-calculus.tex:46–77,95–109. -/
def fittedDifferentiatedBounds (C : RealFlagCoordinates F n b) (hm : 0 < m)
    (E : FlagChartExtension C) {V : Set (Space k)} (hV : IsOpen V)
    (hVsub : V ⊆ C.freeDomain) (R : PacketRequest m n k b) {ι : Type}
    (A : ControlledPacketTests F b (initialChartFittedPlan C E hm hV hVsub R).working ι)
    (seed : ∀ i, PacketFlagEvaluation (initialChartCore C hm E V hV hVsub) (A.test i)) :
    DifferentiatedPacketBounds A (fun i => canonicalEvaluation (A.test i)
      (initialChartFittedPlan_chart C E hm hV hVsub R) (seed i)) := by
  let Ev := fun i => canonicalEvaluation (A.test i)
    (initialChartFittedPlan_chart C E hm hV hVsub R) (seed i)
  let B := fittedUniformBounds C hm E hV hVsub R A seed
  have noSource : ∀ s : PacketSourceIndex B, False := by
    intro s
    have hc := B.source_count s.member s.sign s.band s.atom s.requested s.word
      s.word_requested s.direction
    have hz : B.sourceCount = 0 := rfl
    rw [hz] at hc
    exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_le s.index.isLt hc)
  let D : FixedSourceLossData A Ev B :=
    { normalization := by
        intro i sign r hr
        simpa only [neg_neg] using Hilbert16.PacketCalculus.bandMonomialFormulaEvaluation
          (Ev i) sign r.band (fun l => -r.exponent l)
      joinWeight := 0
      joinWeight_nonnegative := le_rfl
      joinReserve := 1 / 2
      joinReserve_positive := one_half_pos
      joinReserve_lt_one := one_half_lt_one
      join_precision_room := fun s => (noSource s).elim }
  refine
    { toUniformPacketBounds := B
      fixedSourceLossData := D
      sourceLossEvent := ?_
      background_transition := fun l sign j t ht matchAt => fittedBackgroundTransition C hm E hV hVsub
        R A seed l sign j t ht matchAt B.threshold B.constant B.constant_positive.le
      background_label_transition := fun l sign j α t ht hα hl =>
        fittedBackgroundLabelTransition C hm E hV hVsub R A seed l sign j α hα
          t.budget B.threshold B.constant B.constant_positive.le
      differentiated_background_join := ?_ }
  · intro epsilon hepsilon
    refine ⟨0, ⟨[]⟩, ?_, ?_⟩
    · intro e he
      cases he
    · intro K H hK hH
      refine ⟨hK, fun hbaseline => ?_⟩
      exact
        { cost_large := fun s => (noSource s).elim
          cutoff_raw_loss := fun s => (noSource s).elim
          cutoff_background_raw_loss := fun s => (noSource s).elim
          cutoff_background_loss := fun s => (noSource s).elim
          cutoff_rule_loss := fun s => (noSource s).elim
          cutoff_normalization_loss := fun s => (noSource s).elim
          cutoff_scale_loss := fun s => (noSource s).elim
          join_normalization_loss := fun s => (noSource s).elim
          later_join_normalization_loss := fun s => (noSource s).elim
          join_factor_loss := fun s => (noSource s).elim }
  · intro i sign j hj l word hw z hz hr
    change ‖((canonicalEvaluation _ _ _).background _ _ _).jet word z -
      ((canonicalEvaluation _ _ _).background _ _ _).jet word z‖ ≤ _
    rw [canonicalEvaluation_background, canonicalEvaluation_background, sub_self, norm_zero]
    exact mul_nonneg B.constant_positive.le (Real.exp_pos _).le

end Hilbert16.TerminalAtlas.InitialChartData
