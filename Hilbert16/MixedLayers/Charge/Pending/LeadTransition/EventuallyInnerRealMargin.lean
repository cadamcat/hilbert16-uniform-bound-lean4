import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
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
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.EventuallyRealClockValues
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.OriginalRoomDetuning
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.VerticalGain
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.VerticalRoom
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.GapComparisons
/-! # A common absolute inner real-detuning margin on leading fringes -/

noncomputable section

namespace Hilbert16.MixedLayers.ChargeLeadTransition

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
  Hilbert16.Separation

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- The inner real-detuning margin exceeds any fixed motion cost beyond a common threshold
of a controlled family. The side constant bounds the detuning by half the allowed
multiple of the first clock, whose real part tends uniformly to infinity.
Source: 08-mixed.tex:217–262. -/
theorem eventually_leading_inner_real_margin (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (R : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R).working ι)
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i))
    (t : TransitionRequest m) (ht : t ∈ (X.plan array R).working.transitions)
    (hpres : ¬ labelAbsent (X.jet array).tree t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : t.band = mixedLeadNode A) (B : ℝ) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ q ∈ T.threshold.comparisons, e.1 = q.1) ∧
      ∀ i z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe →
        H.Ready (T.test i).path z.re →
        B < X.passage.ratioRadius * ((X.data.point ((T.test i).input z)).1.1).re -
          |((X.data.point ((T.test i).input z)).1.2 -
            (c₀ : ℂ) * (X.data.point ((T.test i).input z)).1.1).re| := by
  let ρ := X.passage.ratioRadius
  have pos : 0 < ρ := X.passage.ratioRadius_positive
  let L₀ := max 0 (2 * B / ρ + 1)
  obtain ⟨H, expr, clocks⟩ :=
    eventually_real_clock_values X array R T E' t ht hj 0 0 L₀
  refine ⟨H, expr, ?_⟩
  intro i z hz ready
  obtain ⟨large, _, detune, _⟩ :=
    clocks i z hz ready ((T.test i).input z) (by simp) (by simp)
  have nonneg := (le_max_left 0 (2 * B / ρ + 1)).trans large
  have high := lt_of_lt_of_le (lt_add_one (2 * B / ρ))
    ((le_max_right 0 (2 * B / ρ + 1)).trans large)
  have bound : X.detuningRadius t ≤ ρ / 2 := min_le_right _ _
  have small := detune.trans (mul_le_mul_of_nonneg_right bound nonneg)
  have gain := (div_lt_iff₀ pos).mp high
  dsimp only [ρ] at small gain
  linarith only [small, gain]

/-- The absolute margin persists under any fixed bounds on the motions of the real first
clock and real detuning. -/
theorem eventually_leading_inner_real_detuning_after_motion (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (R : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (X.plan array R).working ι)
    (seed E' : ∀ i, PacketEvaluation ((X.jet array).toCore X.nodes_pos) (T.test i))
    (hE : ∀ i, ChartReevaluation (X.jet array) X.nodes_pos (T.test i) (seed i) (E' i))
    (t : TransitionRequest m) (ht : t ∈ (X.plan array R).working.transitions)
    (hpres : ¬ labelAbsent (X.jet array).tree t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : t.band = mixedLeadNode A) (rL rH : ℝ) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ q ∈ T.threshold.comparisons, e.1 = q.1) ∧
      ∀ i z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe →
        H.Ready (T.test i).path z.re → ∀ x : ComplexSpace (n + k),
        |((X.data.point x).1.1).re - ((X.data.point ((T.test i).input z)).1.1).re| ≤ rL →
        |((X.data.point x).1.2 - (c₀ : ℂ) * (X.data.point x).1.1).re -
          ((X.data.point ((T.test i).input z)).1.2 -
            (c₀ : ℂ) * (X.data.point ((T.test i).input z)).1.1).re| ≤ rH →
        |((X.data.point x).1.2 - (c₀ : ℂ) * (X.data.point x).1.1).re| <
          X.passage.ratioRadius * ((X.data.point x).1.1).re := by
  obtain ⟨H, hH, hmargin⟩ := eventually_leading_inner_real_margin X array R T seed E' hE
    t ht hpres hj (X.passage.ratioRadius * rL + rH)
  refine ⟨H, hH, ?_⟩
  intro i z hz hready x hL hdet
  exact real_detuning_of_margin _ _ _ _ _ _ _ X.passage.ratioRadius_positive.le
    (hmargin i z hz hready) hL hdet

end Hilbert16.MixedLayers.ChargeLeadTransition
