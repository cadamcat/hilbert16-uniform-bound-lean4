import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteField
/-! # A bounded shifted-clock source at the actual old interior center -/

noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a}

/-- The old interior center and the full independent normalized source are
chosen before the cut. Every coefficient copy is retained in its limit. -/
structure MixedBoundaryFiniteSource (D : MixedBoundaryClockData C sequence) (limit : Space a) where
  second : ℝ
  second_nonnegative : 0 ≤ second
  second_limit : Tendsto (fun n => (D.arguments (sequence (D.subsequence n))).2.1) atTop (𝓝 second)
  interior : MixedUndampedInteriorCenter C (sequence ∘ D.subsequence)
  fieldRoom : MixedBoundedWFieldRoom D.spec interior.center (mixedBoundedWParameter D.spec second
    (C.layout limit).2.2.1 (C.layout limit).2.2.2.1 (C.layout limit).2.2.2.2.2)
  normalization : MixedChargeNormalization D.spec
  source : MixedIntegerSource fieldRoom normalization
  parameters_limit : Tendsto (fun n => D.parameters (sequence (D.subsequence n))) atTop
    (𝓝 (mixedBoundedWParameter D.spec second (C.layout limit).2.2.1
      (C.layout limit).2.2.2.1 (C.layout limit).2.2.2.2.2))

namespace MixedBoundaryFiniteSource

variable {D : MixedBoundaryClockData C sequence} {limit : Space a}
  (F : MixedBoundaryFiniteSource D limit)

def index (n : ℕ) : ℕ := D.subsequence (F.interior.subsequence n)

theorem index_strictMono : StrictMono F.index := D.strictMono.comp F.interior.strictMono

def clock (x : Space a) : ℝ := F.normalization.clock (C.layout x).1

def shift (A : ℝ) (x : Space a) : ℝ := A/F.clock x

def arguments (A : ℝ) (x : Space a) : Hilbert16.TerminalAnnuli.LayerPoint (F.fieldRoom.integerSpec F.normalization) :=
  (Hilbert16.TerminalAnnuli.layerEquiv F.normalization.left.count F.normalization.right.count
    (mixedIntegerOrdinaryCount D.spec)).symm
    (F.clock x-2*A,
      layerProfiles F.normalization.left A 1 (mixedPositiveAmplitudes D.spec.left (C.layout x).2.2.1),
      layerProfiles F.normalization.right A 1 (mixedPositiveAmplitudes D.spec.right (C.layout x).2.2.2.1),
      K.solution x (F.shift A x)-F.interior.center,
      mixedIntegerParameter (F.shift A x) (D.parameters x))

/-- All profiles on the original independent domain obey the same fixed
cut estimate in the normalized integer charges. -/
theorem profiles_bound (A : ℝ) (hA : 0 ≤ A) {x : Space a} (hx : x ∈ K.domain) :
    ‖layerProfiles F.normalization.left A 1 (mixedPositiveAmplitudes D.spec.left (C.layout x).2.2.1)‖ ≤
      C.amplitude*Real.exp (-A) ∧
    ‖layerProfiles F.normalization.right A 1 (mixedPositiveAmplitudes D.spec.right (C.layout x).2.2.2.1)‖ ≤
      C.amplitude*Real.exp (-A) := by
  obtain ⟨_,_,_,_,_,_,_,he,hd,_,_⟩ := (C.admitted x).mp hx
  exact ⟨(layerProfiles_norm_le_exponential _ _ _ hA).trans
    (mul_le_mul_of_nonneg_right ((mixedPositiveAmplitudes_norm _ _).trans he.le) (Real.exp_nonneg _)),
    (layerProfiles_norm_le_exponential _ _ _ hA).trans
    (mul_le_mul_of_nonneg_right ((mixedPositiveAmplitudes_norm _ _).trans hd.le) (Real.exp_nonneg _))⟩

end MixedBoundaryFiniteSource
end Hilbert16.RawPackets
