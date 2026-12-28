import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.MapProperties
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Transport
/-! # Exact retention of the original free anchors -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag₀ Tag : Type} {m₀ k₀ m k n₀ n d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n} {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

theorem Move.free_sample {l : ℕ} {c : Space l} (M : Move b c) (x : ℕ → Space (n + k))
    (a : ℕ) (i : Fin k) : M.sample k x a (Fin.natAdd l i) = x a (Fin.natAdd n i) := by
  cases M <;> simp [sample, remove, passiveInputInsert]

/-- Every input originally free has exactly its specified value,
even at a projected center or after adjusting a new promotion residual.
Source: `04-calculus.tex:1121–1135`, `05-elimination.tex:138–155,334–378,387–400`. -/
theorem StageChain.original_free {free : Fin k₀ ↪o Fin k}
    (H : StageChain source free Y B) (i : Fin k₀) (a : ℕ) :
    B.point a (Fin.natAdd n (free i)) = A.point (H.index a) (Fin.natAdd n₀ i) := by
  induction H generalizing a with
  | start O eq =>
    subst free
    exact ((StageHistory.start O).free_input _ i).symm.trans
      (congrFun (O.hit a) (Fin.natAdd n₀ i))
  | @absorb _ _ _ _ Y B H r f _ ok _ can ih =>
    exact ih (a + (Stage.store_tail Y B f ok r can).choose)
  | @move _ _ l _ _ _ Y B H M ok points ih =>
    rw [points.choose_spec, M.free_sample]
    exact ih a
  | implicit H _ _ _ _ s _ along ih =>
    rw [along.choose_spec]
    simp only [eraseGraphState, Fin.append_right]
    exact ih (s a)
  | adjust H offset _ fixed ok ih =>
    rw [ok.choose_spec]
    simp only [Pi.add_apply, fixed, add_zero]
    exact ih a
  | narrow _ _ _ _ _ ih => exact ih a
  | subsequence _ s _ ih => exact ih (s a)

theorem StageHistory.original_free (H : StageHistory source Y B) (i : Fin k₀) (a : ℕ) :
    B.point a (Fin.natAdd n (H.oldFree i)) = A.point (H.index a) (Fin.natAdd n₀ i) :=
  H.chain.original_free i a

#print axioms StageHistory.original_free

end Hilbert16.CleanRoom
