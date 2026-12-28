import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.LiftedEvaluation
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-! # Current-room scale and background values on the original input -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- Compare the given current room with bandScaleEvaluation and the original
background evaluations using evaluation_jet_at_representative at the empty
word. bandScaleEvaluation_zeroth and E.background_identity give exactly the
geometry's original scale and background values, with the same band lift.
Source: 02-flags.tex:33–49; 04-calculus.tex:95–109,315–367,407–452. -/
theorem currentRoom_inputValues {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {Q : PacketRequest m n k b} {T : PacketTest F n b Q}
    (E : PacketEvaluation C T) (sign : Bool) (band : Fin m)
    (S : CurrentRoom C sign band) (hlift : S.lift = E.lift sign band)
    {z : ℂ} (hz : z ∈ (T.geometry.room sign band).domain) (hS : T.input z ∈ S.domain) :
    (∀ l : Fin m, S.scaleValue l (T.input z) =
      (T.geometry.determination sign band).scale l z) ∧
      ∀ l : Fin m, (C.background sign band l).value (S.background l) (T.input z) =
        (T.geometry.determination sign band).background z l := by
  refine ⟨fun l => ?_, fun l => ?_⟩
  · have hs := evaluation_jet_at_representative
      (bandScaleEvaluation E sign band l) hz ⟨S, hS, hlift⟩ []
    change (bandScaleEvaluation E sign band l).jet [] z =
      S.scaleValue l (T.input z) at hs
    exact hs.symm.trans (bandScaleEvaluation_zeroth E sign band l z hz)
  · have hb := evaluation_jet_at_representative (E.background sign band l) hz
      ⟨S.background l, ((S.mem_domain _).mp hS).2 l,
        (S.background_lift l).trans
          (hlift.trans (E.background_lift sign band l).symm)⟩ []
    change (E.background sign band l).jet [] z =
      (C.background sign band l).value (S.background l) (T.input z) at hb
    exact hb.symm.trans (E.background_identity sign band l z hz)

end Hilbert16.ExponentialMonomial
