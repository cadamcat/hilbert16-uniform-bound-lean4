import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.FormationPreparedJoint
import Hilbert16.CleanRoom.Calculus.DerivativeListRule
import Hilbert16.Blueprint.Elimination.ProductRestriction.MemRealDomain
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
/-! # The retained product of a prepared formula calculation -/

noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b}

/-- A prefix of the formula calculation retains the original slot values
and the original anchor points on a literal tail. Its visible fields form
a prepared raw library on the actual current product.
Source: `04-calculus.tex:185–241,407–432,623–652,1068–1105`. -/
structure PreparedState (LaterWords : PacketRequest m n k b → PacketRequest m n k b → Prop)
    (Y : Fin (d + 1) → RealPacketField Tag F n b) (A : PacketRegimeWitness (Y 0).core) where
  count : ℕ
  fields : Fin (count + 1) → RealPacketField Tag F n b
  regime : PacketRegimeWitness (fields 0).core
  ready : PreparedRawReady LaterWords fields
  original : Fin (d + 1) → Fin (count + 1)
  first : original 0 = 0
  context : PacketRestriction (Y 0).core (fields 0).core
  original_core : ∀ i,
    ∃ h : Inside (Y i).core (fields (original i)).core.ordinaryDomain (fields (original i)).core.freeDomain,
      (fields (original i)).core = recut (Y i).core _ _ h
  value : ∀ i, EqOn (fields (original i)).value (Y i).value (fields 0).core.realDomain
  skipped : ℕ
  anchors : ∀ a, regime.point a = A.point (a + skipped)

namespace PreparedState

variable {LaterWords : PacketRequest m n k b → PacketRequest m n k b → Prop}
  {A : PacketRegimeWitness (Y 0).core}

/-- The initial prefix reads its own slots and its own anchors. -/
def initial (ready : PreparedRawReady LaterWords Y) : PreparedState LaterWords Y A :=
  ⟨d, Y, A, ready, id, rfl, ready.2.2.1 0,
    fun _ => ⟨inside_self _, (recut_self _ _).symm⟩, fun _ _ _ => rfl, 0, fun _ => rfl⟩

variable (state : PreparedState LaterWords Y A)

end PreparedState

end Hilbert16.CleanRoom.PacketFormula
