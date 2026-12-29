import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveACompositionDomain
/-! # Original middle and endpoint controls construct the full open formula -/

noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}

def AdditiveAFullCompositionAt (C : AdditiveACertificate K S)
    {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Q : AdditiveAMiddleSource (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))
    (A : ℝ) (sequence : ℕ → Space a) : Prop :=
  ∃ P : Bool → AdditiveAEndpointPiece S, (∀ right, (P right).Realizes C A right sequence) ∧
    IsOpen (additiveACompositionDomain C Q A P) ∧
    AnalyticOnNhd ℝ (additiveAComposedEntry C A P) (additiveACompositionDomain C Q A P) ∧
    AnalyticOnNhd ℝ (additiveAComposedMiddleArguments C Q A P) (additiveACompositionDomain C Q A P) ∧
    AnalyticOnNhd ℝ (additiveAComposedMiddle C Q A P) (additiveACompositionDomain C Q A P) ∧
    AnalyticOnNhd ℝ (additiveAComposedTransfer C Q A P) (additiveACompositionDomain C Q A P) ∧
    (∀ᶠ n in atTop, sequence n ∈ additiveACompositionDomain C Q A P) ∧
    (∀ x ∈ additiveACompositionDomain C Q A P,
      additiveAComposedEntry C A P x = additiveAMiddleInput C A x ∧
      additiveAComposedMiddleArguments C Q A P x = additiveAMiddleArguments C Q A x (additiveAMiddleInput C A x) ∧
      additiveAComposedMiddle C Q A P x = additiveAMiddleOutput C A x ∧
      additiveAComposedTransfer C Q A P x = K.transfer x) ∧
    ∀ word : List (Fin a), ∀ x ∈ additiveACompositionDomain C Q A P,
      independentJet word (additiveAComposedTransfer C Q A P) x = independentJet word K.transfer x

end Hilbert16.RawPackets
