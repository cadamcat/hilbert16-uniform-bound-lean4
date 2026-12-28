import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.GraphSelection
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PassivePosition
import Hilbert16.CleanRoom.Root
/-! # The common coordinates of a block before solving

A retained selection on the two spaces with the same
unknown block is forced to be the identity on the unknowns.
Its earlier part is the retained selection of source inputs.
Source: `05-elimination.tex:241–245,264–269,319–332,528–573`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageHistory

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

theorem split_unknown (HU : StageHistory source YU BU) (HW : StageHistory source YW BW)
    (p : CommonInputs HU.endpoint HW.endpoint e) (keep : p.retains) :
    ∃ (σ : Fin NU ↪ Fin NW) (count : NW = NU + e) (base : ∀ i, bW (σ i) = bU i)
      (free : KW = KU), (∀ i, (σ i).val = e + i.val) ∧
        p = HU.selectionWithUnknown HW σ count base free := by
  have count : NW = NU + e := by
    have size : NW + q = NU + q + e := p.count
    omega
  let σ : Fin NU ↪ Fin NW := ⟨fun i => ⟨e + i.val, by omega⟩, by
    intro i j h
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
  have retained (i) : (σ i).val = e + i.val := rfl
  have base (i) : bW (σ i) = bU i := by
    have eq : p.ordinary (Fin.castAdd q i) = Fin.castAdd q (σ i) := Fin.ext (keep _)
    have agree : Fin.append bW u (p.ordinary (Fin.castAdd q i)) = Fin.append bU u (Fin.castAdd q i) :=
      p.base _
    rw [eq, Fin.append_left, Fin.append_left] at agree
    exact agree
  exact ⟨σ, count, base, p.free, retained, p.unique_of_retains _ keep
    (HU.selectionWithUnknown_retains HW σ count base p.free retained)⟩

#print axioms split_unknown

end Hilbert16.CleanRoom.StageHistory
