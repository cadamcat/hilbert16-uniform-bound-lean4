import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus
import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus.DependentPrefix
import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus.FirstChild
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-! # The leading modulus and the scales of a weighted prefix -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/- Proof sketch. Glue the chart logarithms through the consecutive rooms and integrate their
vertical real speeds from the real ray. The exact leading row transfers the resulting
height-times-rate errors to the earlier leading logarithm. When its reference value is at
most the square of the room logarithm, the real gap-speed bound pays those errors by half
the reference gap. In the complementary range the positive row, whole-room side dominance
and retained buffer give exponential domination. All thresholds depend on the fixed family
and δ before the member or room point varies.
Source: `07-regular.tex:519–522`; `02-flags.tex:636–697`; `04-calculus.tex:474–477`. -/
/-- The current scale on a weighted prefix room is smaller than any fixed positive multiple
of the leading modulus beyond a family threshold.
Source: `07-regular.tex:519–522`; `04-calculus.tex:474–477`. -/
theorem stable_prefix_lead_modulus_small (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (stableRequestPlan X C hC A word R').working ι)
    (hrooms : ∀ i, ChartTestRooms (stableChartExtension A) (T.test i))
    (δ : ℝ) (hδ : 0 < δ) :
    EventuallyInThreshold T fun _K H => ∀ i (sign : Bool) (j : Fin m) (z : ℂ),
      (stableLeadNode A).val < j.val → j.val ≤ stableInverseIndex A →
      z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
      (((T.test i).geometry.determination sign j).scale j z).re ≤
        δ * ‖flagScales (stableChartExtension A) ((T.test i).input z) (stableLeadNode A)‖ := by
  have hdep : stableLeadNode A ∉ Set.range F.freeNode :=
    (stablePrimary A).primary_logs _ (stableLeadCoeff_pos A).ne'
  obtain ⟨s, hs, _, ha, hzero⟩ := PrefixLeadModulus.first_child_index _ hdep
  obtain ⟨K₀, H₀, hH₀, hsmall⟩ := PrefixLeadModulus.dependent_prefix_small
    (stableChartExtension A) T hrooms (stableLeadNode A) s hdep ha hzero δ hδ
  refine ⟨K₀, H₀, hH₀, ?_⟩
  intro K' H hK hH i sign j z hlead hj hz hready
  apply hsmall K' H hK hH i sign j z (Fin.lt_def.mpr hlead) ?_ hz hready
  change j.val ≤ s.val
  rw [← hs]
  exact hj

end Hilbert16.OneRateLayers
