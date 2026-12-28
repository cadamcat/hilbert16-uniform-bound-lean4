import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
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
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Pending.RawFacts
import Hilbert16.MixedLayers.Charge.Raw
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.Pending.MixedCentralFacts
import Hilbert16.MixedLayers.Pending.MixedRawFacts
import Hilbert16.MixedLayers.Pending.MixedRawJetFacts
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# The raw jet of a charge chart

Source: `08-mixed.tex:438–517,1138–1225`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedChargeChart

variable (X : MixedChargeChart G c₀ word A)

/-- The raw jet of a charge chart with a prescribed terminal array: tree from the formal support of the
array and the monoid of the presentation exponents; central jets up to the leading node, extractions after
it; no cutoff rules. -/
def jet (array : PairedArray m n b) : FlagRawJet A word array X.extension where
  tree := supportPacketTree array X.monoid X.monoid_finite
  raw := mixedRaw (mixedCentral X.passage X.data word) (supportPacketTree array X.monoid X.monoid_finite) X.prefixRaw
  raw_independent := mixedRaw_independent _ (mixedCentral_independent X.passage X.data word) _ _
    X.prefixRaw_independent
  central := mixedCentral X.passage X.data word
  central_holomorphic := fun _ => analyticOnNhd_mixedCentral X.passage X.data word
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
  freeDomain := mixedFreeDomain X.passage X.data
  freeDomain_open := isOpen_interior
  freeDomain_inside := fun s hs => (interior_subset hs).1
  reference_free := X.reference
  realCentral := fun x hx => ⟨none, complexify_mem_mixedCentralDomain X.passage X.data hx, rfl⟩
  realRawRoot := by
    intro sign x hx
    simp only [mixedRaw, if_pos (rfl : (PacketLabel.root m).1 = 0)]
    exact ⟨⟨none, complexify_mem_mixedCentralDomain X.passage X.data hx, rfl⟩⟩
  actual_jet := fun x hx => mixedCentral_real X.passage X.data word hx
  Cutoff := Empty
  cutoff := fun c => c.elim
  cutoff_real := fun c => c.elim

end MixedChargeChart

end Hilbert16.MixedLayers
