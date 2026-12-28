import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PairedRootBounds
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SolveFrozen
import Hilbert16.CleanRoom.TrialBlock
import Hilbert16.CleanRoom.TrialGeometry
import Hilbert16.CleanRoom.TrialToTube
/-! # The common coordinates of a pair of square solves

Extending the selection by the identity on the unknown block gives
the projection before solving. On the two graphs the selected inputs
then agree at every position outside the unknown block.
Source: `05-elimination.tex:241–245,319–332,528–573`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {TU : Type} {MU NU KU dU q : ℕ} {GU : FlagSignature MU KU} {bU : Space NU}
  {u : Space q} {YU : Fin (dU + 1) → RealPacketField TU GU (NU + q) (Fin.append bU u)}
  {BU : PacketRegimeWitness (YU 0).core}
  {TW : Type} {MW NW KW dW : ℕ} {GW : FlagSignature MW KW} {bW : Space NW}
  {YW : Fin (dW + 1) → RealPacketField TW GW (NW + q) (Fin.append bW u)}
  {BW : PacketRegimeWitness (YW 0).core}

namespace StageHistory

variable (HU : StageHistory source YU BU) (HW : StageHistory source YW BW)

def selectionWithUnknown (σ : Fin NU ↪ Fin NW) (count : NW = NU + e)
    (base : ∀ i, bW (σ i) = bU i) (free : KW = KU) :
    CommonInputs HU.endpoint HW.endpoint e where
  ordinary := ⟨passiveSigma σ q, passiveSigma_injective σ.injective q⟩
  count := by change NW + q = NU + q + e; omega
  base := by
    intro i
    change Fin (NU + q) at i
    change Fin.append bW u (passiveSigma σ q i) = Fin.append bU u i
    induction i using Fin.addCases <;>
      simp only [passiveSigma, Fin.addCases_left, Fin.addCases_right, Fin.append_left,
        Fin.append_right, base]
  free := free

theorem selectionWithUnknown_retains (σ : Fin NU ↪ Fin NW) (count : NW = NU + e)
    (base : ∀ i, bW (σ i) = bU i) (free : KW = KU)
    (retained : ∀ j, (σ j).val = e + j.val) :
    (HU.selectionWithUnknown HW σ count base free).retains := by
  intro i
  change Fin (NU + q) at i
  change (passiveSigma σ q i).val = e + i.val
  induction i using Fin.addCases <;>
    simp only [passiveSigma, Fin.addCases_left, Fin.addCases_right, Fin.val_castAdd,
      Fin.val_natAdd, retained] <;> omega

theorem graph_off_axis (σ : Fin NU → Fin NW) (τ : Fin KU → Fin KW)
    (y : Space (NW + KW)) (v v' : Space q)
    (j : Fin ((NU + q) + KU)) (off : j ∉ range (HU.endpoint.axis (l := NU) (q := q) rfl)) :
    select (passiveSigma σ q) τ (realOrdinaryGraphInput y v') j =
      realOrdinaryGraphInput (select σ τ y) v j := by
  rw [select_graphInput]
  induction j using Fin.addCases with
  | left i =>
    induction i using Fin.addCases with
    | left i => simp only [realOrdinaryGraphInput, Fin.append_left]
    | right i => exact False.elim (off ⟨i, rfl⟩)
  | right j => simp only [realOrdinaryGraphInput, Fin.append_right]

#print axioms selectionWithUnknown
#print axioms selectionWithUnknown_retains
#print axioms graph_off_axis

end StageHistory
end Hilbert16.CleanRoom
