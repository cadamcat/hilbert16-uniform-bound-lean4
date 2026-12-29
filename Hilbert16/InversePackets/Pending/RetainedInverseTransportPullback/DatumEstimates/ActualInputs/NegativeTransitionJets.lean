import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ActualInputs.CleanupCorrection
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
/-! # Differentiated sums for the negative children of one transition -/

noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus
open Hilbert16.PacketCalculus.SourceAlgebra

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- The singleton band monomial has the explicit transition weight jets at
every owning band. Source: 04-calculus.tex:301–309,356–367. -/
theorem transitionWeightJet_eq_explicit (E : PacketEvaluation C T) (t : TransitionRequest m)
    (a : ℝ) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ)
    (hz : z ∈ (T.geometry.room t.sign t.band).domain) :
    transitionWeightJet E t a word z =
      Hilbert16.ExponentialMonomial.transitionWeightJet E t.sign t.band a word z := by
  let γ : Space m := Pi.single t.band a
  obtain ⟨W, room, _, hzW, htag, hcover⟩ :=
    bandMonomial_local_coverage E t.sign t.band γ z hz
  change CurrentRoom C t.sign t.band at room
  have hx : T.input z ∈ room.domain := hcover z ⟨hzW, hz⟩
  have hevaluation := evaluation_jet_at_representative (bandMonomialEvaluation E t.sign t.band γ)
    hz ⟨room, hx, htag⟩ word
  change transitionWeightJet E t a word z =
    complexIndependentJet word (room.monomialValue γ) (T.input z) at hevaluation
  rw [hevaluation, funext (transitionWeightValue room a)]
  exact Hilbert16.ExponentialMonomial.transitionWeightJet_eq_complexIndependentJet
    E t.sign t.band a word hz room hx htag

end Hilbert16.InversePackets.DatumEstimates
