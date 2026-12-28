import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # The actual current-room scales agree with their band determination -/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {sign : Bool} {j : Fin m}

/-- Use the EXISTING evaluation_jet_at_representative for bandScaleEvaluation
with the SAME room and empty word. Then use EXISTING
bandScaleEvaluation_zeroth. Preserve the original input, band lift and
domain; no independently chosen Taylor valuation is introduced.
Source: 04-calculus.tex:95–109,315–336. -/
theorem CurrentRoom.scaleValue_at_input
    {Q : PacketRequest m n k b} {T : PacketTest F n b Q}
    (E : PacketEvaluation C T) (R : CurrentRoom C sign j)
    (hR : R.lift = E.lift sign j) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) (hx : T.input z ∈ R.domain)
    (i : Fin m) :
    R.scaleValue i (T.input z) = (T.geometry.determination sign j).scale i z := by
  have hs := evaluation_jet_at_representative (bandScaleEvaluation E sign j i) hz ⟨R, hx, hR⟩ []
  exact hs.symm.trans (bandScaleEvaluation_zeroth E sign j i z hz)

end Hilbert16.PacketCalculus
