import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AffineSourceBandEvaluation
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.OneScaleSelectedStates
import Hilbert16.Blueprint.FlagCalculus.OneScaleSourceBounds
import Hilbert16.Blueprint.FlagCalculus.PathEstimateWitness
import Hilbert16.Blueprint.FlagCalculus.TailAtlasWitness
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.EvaluationWindow
/-! # Actual source evaluations and bounds on every selected state -/

noncomputable section

namespace Hilbert16.Blueprint

variable {C : PacketCore Unit singleFreeSignature 1 (0 : Space 1)}

/-- Original raw and logarithmic coverage evaluates the actual selected
functions at every state, including all original terminal-depth lifts.
Source: 04-calculus.tex:95–173,663–674. -/
def OneScaleSelectedState.evaluation (H : OneScaleSelectedState C)
    (raw_coverage : ∀ sign α x, Nonempty (RepresentativeAt (C.raw sign α) () x))
    (background_zero : ∀ l, (C.backgroundAtlas l).asLaterTail =
      zeroLaterTailAtlas Unit singleFreeSignature 1 0 0)
    (logarithm_coverage : ∀ sign j l x, x (Fin.natAdd 1 (0 : Fin 1)) ∈ Complex.slitPlane →
      Nonempty (RepresentativeAt (C.logarithm sign j l) () x))
    (logarithm_value : ∀ sign j l r x, x ∈ (C.logarithm sign j l).domain r →
      (C.logarithm sign j l).value r x = Complex.log (x (Fin.natAdd 1 (0 : Fin 1))))
    (nocutoffs : IsEmpty C.Cutoff) (u : Unit) : PacketEvaluation C (H.controlled.test u) :=
  (affineSourceBandEvaluation_covered C raw_coverage background_zero logarithm_coverage
    logarithm_value nocutoffs (H.controlled.test u)
    (by rw [H.controlled_test]; exact H.background)).choose

/-- Every selected state has the full actual numerical bounds associated
with the source plan chosen BEFORE that state. No Data or estimate output
is an input. Source: 03-separation.tex:91–205; 04-calculus.tex:95–158. -/
def OneScaleSelectedState.packetState (H : OneScaleSelectedState C)
    (raw_coverage : ∀ sign α x, Nonempty (RepresentativeAt (C.raw sign α) () x))
    (raw_actual : ∀ sign α r x, x ∈ (C.raw sign α).domain r →
      (C.raw sign α).value r x = if α.2 = 0 then x (Fin.castAdd 1 (0 : Fin 1)) else 0)
    (background_zero : ∀ l, (C.backgroundAtlas l).asLaterTail =
      zeroLaterTailAtlas Unit singleFreeSignature 1 0 0)
    (logarithm_coverage : ∀ sign j l x, x (Fin.natAdd 1 (0 : Fin 1)) ∈ Complex.slitPlane →
      Nonempty (RepresentativeAt (C.logarithm sign j l) () x))
    (logarithm_value : ∀ sign j l r x, x ∈ (C.logarithm sign j l).domain r →
      (C.logarithm sign j l).value r x = Complex.log (x (Fin.natAdd 1 (0 : Fin 1))))
    (nocutoffs : IsEmpty C.Cutoff) : PacketPathState C :=
  { request := (buildInitialSourcePlan C H.request).working
    family := H.controlled
    evaluation := H.evaluation raw_coverage background_zero logarithm_coverage logarithm_value nocutoffs
    bounds := oneScaleAffinePointwiseBounds C 0 raw_coverage raw_actual background_zero
      (buildInitialSourcePlan C H.request) H.controlled
      (H.evaluation raw_coverage background_zero logarithm_coverage logarithm_value nocutoffs)
      (fun u => (affineSourceBandEvaluation_covered C raw_coverage background_zero
        logarithm_coverage logarithm_value nocutoffs (H.controlled.test u)
        (by rw [H.controlled_test]; exact H.background)).choose_spec) }

#print axioms OneScaleSelectedState.evaluation
#print axioms OneScaleSelectedState.packetState

end Hilbert16.Blueprint
