import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCarried
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySlot
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledStoragePair
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Root
/-! # The named fields after a matched storage operation -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledStoragePair

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source} {R : ScheduledReplayPair D E}
  {f : PacketFormula (D.d + 1) D.n D.m D.k} (S : ScheduledStoragePair R f)
  {used : Set (Space D.m)}

/-- Both the positive fields and the factored reciprocals retain
their form through the storage cut.
Source: `05-elimination.tex:264–281,307–332`. -/
def names (oldNames : R.Names used) : S.after.Names used where
  slot := Fin.snoc (fun i => (oldNames.slot i).castSucc) (Fin.last (E.d + 1))
  agrees := by
    intro i
    change Fin (D.d + 1 + 1) at i
    change S.after.slots i = .base (Fin.snoc (α := fun _ => Fin (E.d + 1 + 1)) (fun j => (oldNames.slot j).castSucc)
      (Fin.last (E.d + 1)) i)
    induction i using Fin.lastCases with
    | last => rw [S.last_slot, Fin.snoc_last]
    | cast i => rw [S.previous_slot, Fin.snoc_castSucc, oldNames.agrees]; rfl
  power := by
    intro γ hγ
    obtain ⟨v, eq⟩ := oldNames.power γ hγ
    change ∃ v : ScheduledCarried (E.d + 1 + 1) E.m,
      (R.powers γ).map Fin.castSucc id id id = v.formula
    rw [eq]
    cases v with
    | slot i => exact ⟨.slot i.castSucc, rfl⟩
    | reciprocal i δ => exact ⟨.reciprocal i.castSucc δ, rfl⟩

#print axioms names

end Hilbert16.CleanRoom.Route.ScheduledStoragePair
