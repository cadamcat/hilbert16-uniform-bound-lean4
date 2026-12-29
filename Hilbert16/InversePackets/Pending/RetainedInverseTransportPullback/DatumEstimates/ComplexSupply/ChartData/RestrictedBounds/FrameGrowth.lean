import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.ControlledResponse.FrameBackgrounds
/-! # Frame growth for full evaluations at retained band lifts -/

noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open Hilbert16.PacketCalculus

private theorem jet_eq_at_same_lift {Tag : Type} {d : ℕ} {g : LiftedFunction Tag d}
    {D D' : Set ℂ} {input : ℂ → ComplexSpace d}
    (E : LiftedEvaluation g D input) (E' : LiftedEvaluation g D' input)
    (hlift : E.lift = E'.lift) {z : ℂ} (hz : z ∈ D) (hz' : z ∈ D')
    (word : List (ComplexDerivativeSlot d)) : E.jet word z = E'.jet word z := by
  obtain ⟨r, hr⟩ := E.sample_representative hz
  let r' : RepresentativeAt g E'.lift (input z) :=
    ⟨r.representative, r.contains, r.same_lift.trans hlift⟩
  exact (hr word).trans (evaluation_jet_at_representative E' hz' r' word).symm

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {Q : PacketRequest m n k b} {ι : Type}

end Hilbert16.InversePackets.DatumEstimates
