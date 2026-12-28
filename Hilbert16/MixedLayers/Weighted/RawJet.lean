import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.Pending.MixedRawFacts
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.CentralIndependent
import Hilbert16.MixedLayers.Weighted.Pending.PrefixIndependent
import Hilbert16.MixedLayers.Weighted.Raw
import Hilbert16.MixedLayers.Weighted.RawDefs
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# The raw jet of a weighted charge chart

Source: `08-mixed.tex:1138–1225`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedWeightedChart

variable (X : MixedWeightedChart word A)

/-- The raw jet of a weighted charge chart with a prescribed terminal array: tree from the formal
support of the array and the monoid of the presentation exponents; central jets up to the leading node,
bin-weighted extractions after it; the auxiliary coordinate rules as cutoff rules. -/
def jet (array : PairedArray m n b) : FlagRawJet A word array X.extension where
  tree := supportPacketTree array X.monoid X.monoid_finite
  raw := mixedRaw X.centralLifted (supportPacketTree array X.monoid X.monoid_finite) X.prefixRaw
  raw_independent := mixedRaw_independent _ X.centralLifted_independent _ _ X.prefixRaw_independent
  central := X.centralLifted
  central_holomorphic := fun _ => X.central_analytic
  root_coverage := by
    intro sign r x hx
    revert r
    simp only [mixedRaw, if_pos (rfl : (PacketLabel.root m).1 = 0)]
    intro r hx
    exact ⟨⟨r, hx, rfl⟩⟩
  root_identity := by
    intro sign lift x r s
    revert r
    simp only [mixedRaw, if_pos (rfl : (PacketLabel.root m).1 = 0)]
    intro r
    rfl
  coefficient := fun sign ν => flagCoefficient _
  terminal_identity := by
    intro sign ν r x hx _
    exact mixedRaw_leaf_value X.nodes_pos _ _ _ sign ν r x hx
  absent_raw := by
    intro sign j α c hc r x _
    exact mixedRaw_absent_value _ _ _ sign j α c hc r x
  tree_array := supportPacketTree_array _ _ _
  freeDomain := X.freeDomain
  freeDomain_open := X.freeDomain_open
  freeDomain_inside := X.freeDomain_inside
  reference_free := X.reference
  realCentral := fun x hx => ⟨none, X.real_central x hx, rfl⟩
  realRawRoot := by
    intro sign x hx
    simp only [mixedRaw, if_pos (rfl : (PacketLabel.root m).1 = 0)]
    exact ⟨⟨none, X.real_central x hx, rfl⟩⟩
  actual_jet := fun x hx => X.central_real x hx
  Cutoff := Fin (n + k)
  cutoff := X.rule
  cutoff_real := fun c _ x _ => by
    change (coordinateRule c x).im = 0 ∧ 0 ≤ (coordinateRule c x).re ∧ (coordinateRule c x).re ≤ 1
    simp only [coordinateRule, Complex.ofReal_im, Complex.ofReal_re, true_and]
    have h1 := Real.neg_pi_div_two_lt_arctan (x c).re
    have h2 := Real.arctan_lt_pi_div_two (x c).re
    have hπ := Real.pi_pos
    constructor
    · have : -(1 / 2 : ℝ) < Real.arctan (x c).re / Real.pi := by
        rw [lt_div_iff₀ hπ]; linarith
      linarith
    · have : Real.arctan (x c).re / Real.pi < 1 / 2 := by
        rw [div_lt_iff₀ hπ]; linarith
      linarith

end MixedWeightedChart

end Hilbert16.MixedLayers
