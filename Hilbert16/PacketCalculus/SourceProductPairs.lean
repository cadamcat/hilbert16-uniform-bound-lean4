import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.SourceChildEvaluations
/-! # Finite weighted jets and prefactors for pairs of source children -/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceAlgebra

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The finite Leibniz sum for one combined weight and two coefficient jets.
Source: 04-calculus.tex:299–309. -/
def polySourceWeightedPairJet {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation C T) (sign : Bool) (j : Fin m) (c : ℝ)
    (left right : List (ComplexDerivativeSlot (n + k)) → ℂ)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ :=
  ((wordSplits word).map fun uv =>
    ((wordSplits uv.2).map fun vw =>
      transitionWeightJet E sign j c uv.1 z * (left vw.1 * right vw.2)).sum).sum

/-- The explicit finite prefactor for a weighted pair whose coefficient
product has bound D. All derivative allocations retain their multiplicity.
Source: 04-calculus.tex:299–309. -/
def polySourcePairJetFactor (F : FlagSignature m k) (j : Fin m)
    (c B D : ℝ) (word : List (ComplexDerivativeSlot (n + k))) : ℝ :=
  ((wordSplits word).map fun uv =>
    ((wordSplits uv.2).map fun _ =>
      transitionWeightJetFactor F j uv.1 c B (((m : ℝ) + 1) * Real.exp 1) * D).sum).sum

end Hilbert16.PacketCalculus.SourceAlgebra
