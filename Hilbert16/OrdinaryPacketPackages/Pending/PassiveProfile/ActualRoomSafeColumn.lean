import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ActualRoomTests
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {T : PacketTest F n b R} {ι : Type} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (A.test i)}

/-- A finite safe-column estimate retains its same column and constants
when only the actual ordinary room is reassigned.
Source: 03-separation.tex:149–172;04-calculus.tex:46–77. -/
/- Copy the four growth and entering estimates from the supplied column.
The family request differs only in its ordinary room; labels, uses, words,
collar windows, paths, angular domains and actual evaluation jets are copied.
No new column or threshold is chosen. -/
theorem passiveActualRoom_safeColumn (O : OrdinaryRoom n b)
    (hv : ∀ sign j z, z ∈ (T.geometry.room sign j).domain → T.ordinary.value z ∈ O.larger)
    {Et : PacketEvaluation C T} {H : RateThreshold m} {K u : ℝ}
    (S : SafeColumn Et H K u) :
    SafeColumn (passiveEvaluationWithOrdinaryRoom O hv Et) H K u := by
  exact {
    growth := S.growth
    entering := S.entering
    background_growth := S.background_growth
    background_entering := S.background_entering
  }

end Hilbert16.OrdinaryPacketPackages
