import Hilbert16.Blueprint.Controls
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FarStart
import Hilbert16.Blueprint.Pending.CompleteInterpolationAllScales
import Hilbert16.ImplicitRoots.InterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.OriginalTrialData
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.InterpolantRange
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.InterpolationReady
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.EntireFreePath
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.StripBackgrounds
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.UniversalInterpolantModulus
import Hilbert16.OneRateLayers.PathSupply.Pending.ChartBackgroundDefect
/-! # Selected chart paths retaining their original interpolation certificate -/

noncomputable section
namespace Hilbert16.InversePackets.DatumEstimates
open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The selected ordinary functions retain the original samples, source jets,
adaptive scales, completions and affine equations simultaneously.
Source: 04-calculus.tex:695–745,751–786. -/
structure OriginalSelectedCertificate {Q : OrdinaryInterpolationRequest n b}
    (S : OrdinaryInterpolationScheme Q) {ι : Type} {N : ℕ}
    (old : ι → OrdinaryTest n b N) (inputs : OrdinaryInterpolationFamilyInput S ι)
    (U : ControlledOrdinaryInterpolants inputs) (points : ι → ℂ) : Prop where
  anchor : ∀ i, (inputs.datum i).anchor = (points i).re
  height : ∀ i, (inputs.datum i).height = (points i).im
  sourceJets : ∀ i a, (inputs.datum i).jet a = (old i).sourceJet a (points i).re
  target : ∀ i, (inputs.datum i).target = (old i).value (points i)
  adaptive : inputs.bumpScale = fun i => trialBumpScale S (inputs.datum i)
  amplitude_bound : ∃ modulus : VanishingModulus, ∀ i,
    interpolationAmplitude (inputs.datum i) (inputs.bumpScale i) ≤ modulus.value (points i).re
  equivalent : ∀ i N, OrdinaryTestsJetEquivalentAt Q.lowerOrder
    (U.completeTest i N) (old i) (points i)
  complete : ∀ N, ∃ V : ControlledFamily ι n b N, ∃ bound : ℝ, 0 < bound ∧
    (∀ i, V.test i = U.completeTest i N) ∧
    ∀ i j a, a ≤ N → ∀ u : ℝ,
      ‖realJet a (fun v => ((V.test i).real_reference v j : ℂ)) u‖ ≤ bound
  constraints : ∀ i (p : ℕ) (M : Fin p → Fin n → ℝ),
    (∀ z, OrdinaryConstraint b M ((old i).value z)) →
      ∀ N z, OrdinaryConstraint b M ((U.completeTest i N).value z)
  formula : ∀ i N, (U.completeTest i N).value =
    canonicalInterpolationValue (inputs.datum i) S.scale (inputs.bumpScale i)

end Hilbert16.InversePackets.DatumEstimates
