import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.ForwardResponse
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SeriesAdd
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotonePlan
import Hilbert16.IndependentDerivatives.SourceControls.BandSourceFactors
import Hilbert16.IndependentDerivatives.SourceControls.SymbolBandRoot
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.RestrictedDifferentiatedBounds
import Hilbert16.IndependentDerivatives.SourceControls.FreeTailTransport
import Hilbert16.OwningSymbols.Pending.BandNonneg
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.RootSources
/-! # Bounds for the actual source-restricted response

Source: 03-separation.tex:91–112; 04-calculus.tex:95–127,223–241.
-/

noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Set Hilbert16.Blueprint Hilbert16.IndependentDerivatives Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C}
  {slot : ComplexDerivativeSlot (n + k)}

/-- The background-domain certificate retained by the concrete construction. -/
def DerivativeBackgroundDomains (K : DerivativeConstruction C S slot) : Prop :=
  ∀ R O h A E l sign α, (K.evaluationMap.evaluateOn R O h A E).backgroundRawDomain l sign α =
    E.backgroundRawDomain l sign α

private theorem derivativeResponse_mem_sum {Q : PacketCore Tag F n b}
    (a : PacketAtom Q) (fs : List (PacketFormula Q)) :
    a ∈ (PacketFormula.sum fs).atoms ↔ ∃ f ∈ fs, a ∈ f.atoms := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.atoms]
  | cons f fs ih =>
    change a ∈ f.atoms ++ (PacketFormula.sum fs).atoms ↔ _
    simp only [List.mem_append, ih, List.mem_cons]
    aesop

theorem derivativeResponse_raw_transition {Q : PacketCore Tag F n b}
    (sign s : Bool) (j : Fin m) (α : Space j.val) (β : PacketLabel m) (terms : List ℝ) :
    PacketAtom.raw s β ∈ (PacketFormula.transition (C := Q) sign j α terms).atoms ↔
      (s = sign ∧ β = ⟨j.castSucc, α⟩) ∨
        ∃ a ∈ terms, s = sign ∧ β = PacketLabel.child j α a := by
  simp [PacketFormula.transition, PacketFormula.sub, PacketFormula.neg,
    PacketFormula.atoms, derivativeResponse_mem_sum]

end Hilbert16.InversePackets.DatumEstimates
