import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveCleanedCut
import Hilbert16.CleanRoom.Calculus.PositiveNegativeWeight
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ActualInputs.CleanupCorrection
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.Pending.WordPairExchange
/-! # Removing a transition weight with all its derivatives

Convolution with the weight of the opposite exponent cancels the
weight of the selected child. This uses all splits of a word at
once, so the loss in the exponent need not be iterated.
Source: `04-calculus.tex:291–313,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.InversePackets.DatumEstimates
open Hilbert16.PacketCalculus.SourceAlgebra

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {T : PacketTest F n b R} {z : ℂ}

theorem unshiftChildJet (E : PacketEvaluation C T) (t : TransitionRequest m) (a : ℝ)
    (w : List (ComplexDerivativeSlot (n + k))) (hit : z ∈ (T.geometry.room t.sign t.band).domain) :
    ((wordSplits w).map fun uv =>
      Hilbert16.ExponentialMonomial.transitionWeightJet E t.sign t.band (-a) uv.1 z *
        transitionChildJet E t a uv.2 z).sum =
      (E.raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet w z := by
  let L := List (ComplexDerivativeSlot (n + k))
  let weight (c : ℝ) (u : L) := Hilbert16.ExponentialMonomial.transitionWeightJet E t.sign t.band c u z
  let jet (u : L) := (E.raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet u z
  let mul (f g : L → ℂ) (u : L) := ((wordSplits u).map fun v => f v.1 * g v.2).sum
  have add (c d : ℝ) : mul (weight c) (weight d) = weight (c + d) :=
    funext fun u => (transitionWeightJet_add E t.sign t.band c d u hit).symm
  have zero : mul (weight 0) jet = jet :=
    funext fun u => wordSplits_transitionWeightJet_zero E t.sign t.band u z jet
  have swap : mul (mul (weight (-a)) (weight 0)) (mul (weight a) jet) w =
      mul (mul (weight (-a)) (weight a)) (mul (weight 0) jet) w :=
    wordSplits_weight_pair_exchange w _ _ _ _
  rw [add, add_zero, add, neg_add_cancel, zero, zero] at swap
  simp only [← explicitChildJet_eq E t a _ hit]
  exact swap

#print axioms unshiftChildJet

end Hilbert16.CleanRoom.Route
