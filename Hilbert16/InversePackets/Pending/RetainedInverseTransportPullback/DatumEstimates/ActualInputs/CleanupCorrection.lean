import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Cleanup.CleanedTransitionFormula
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OrdinaryProducers.SectionTransition
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.PacketCalculus.OutputEstimates
/-! # Differentiated correction for removing negative children -/

noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Set Filter Hilbert16.Blueprint Hilbert16.OrdinaryProducers Hilbert16.PacketCalculus
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The exponential factor for one transition child, on its owning band. -/
def transitionWeightJet {Q : PacketRequest m n k b} {T : PacketTest F n b Q}
    (E : PacketEvaluation C T) (t : TransitionRequest m) (a : ℝ)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ :=
  (bandMonomialEvaluation E t.sign t.band (Pi.single t.band a)).jet word z

/-- The weighted jet of a transition child uses only the actual independent
jets of that child and of the current owning logarithm. -/
def transitionChildJet {Q : PacketRequest m n k b} {T : PacketTest F n b Q}
    (E : PacketEvaluation C T) (t : TransitionRequest m) (a : ℝ)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) : ℂ :=
  ((wordSplits word).map fun (weightWord, childWord) =>
    transitionWeightJet E t a weightWord z *
      (E.raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet childWord z).sum

theorem transitionChildJet_zero_of_raw {Q : PacketRequest m n k b} {T : PacketTest F n b Q}
    (E : PacketEvaluation C T) (t : TransitionRequest m) (a : ℝ)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
    (hraw : ∀ w, w.Sublist word →
      (E.raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet w z = 0) :
    transitionChildJet E t a word z = 0 := by
  unfold transitionChildJet
  apply List.sum_eq_zero
  intro q hq
  obtain ⟨split, hsplit, rfl⟩ := List.mem_map.mp hq
  change transitionWeightJet E t a split.1 z *
    (E.raw t.sign (PacketLabel.child t.band t.prefixValues a)).jet split.2 z = 0
  rw [hraw _ (wordSplits_sublist word split hsplit).2, mul_zero]

theorem transitionWeightValue {sign : Bool} {band : Fin m}
    (room : CurrentRoom C sign band) (a : ℝ) (x : ComplexSpace (n + k)) :
    room.monomialValue (Pi.single band a) x = Complex.exp (-(a : ℂ) * room.scaleValue band x) := by
  unfold CurrentRoom.monomialValue
  congr 1
  rw [Finset.sum_eq_single band]
  · rw [Pi.single_eq_same, neg_mul]
    rfl
  · intro c _ hc
    rw [Pi.single_eq_of_ne hc, Complex.ofReal_zero, zero_mul]
  · exact fun hb => (hb (Finset.mem_univ _)).elim

end Hilbert16.InversePackets.DatumEstimates
