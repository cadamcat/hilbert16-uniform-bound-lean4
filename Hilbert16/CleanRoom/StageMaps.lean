import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Transport
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # Maps and original indices of a finite chart -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageChain

open Set Filter
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag₀ Tag : Type} {m₀ k₀ m k n₀ n d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n} {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

variable {free : Fin k₀ ↪o Fin k}

/-- Read the original inputs at a point of the current stage.
Source: `05-elimination.tex:48–58,256–262,319–332,710–728`. -/
def input : {Tag : Type} → {n d : ℕ} → {b : Space n} →
    {Y : Fin (d + 1) → RealPacketField Tag F n b} → {B : PacketRegimeWitness (Y 0).core} →
    StageChain source free Y B → Space (n + k) → Space (n₀ + k₀)
  | _, _, _, _, _, _, .start O _ => O.input
  | _, _, _, _, _, _, .absorb H _ _ _ _ _ _ => H.input
  | _, _, _, _, _, _, .move H M _ _ => H.input ∘ M.input k
  | _, _, _, _, _, _, .implicit (Y := Y) (B := B) H idx r reg ok _ _ _ =>
      H.input ∘ ((Stage.solveWithRaws Y B idx r reg).get ok).input
  | _, _, _, _, _, _, .adjust H _ _ _ _ => H.input
  | _, _, _, _, _, _, .narrow H _ _ _ _ => H.input
  | _, _, _, _, _, _, .subsequence H _ _ => H.input

/-- All scales and free inputs of the initial chart remain represented.
Source: `05-elimination.tex:35–48,256–262,623–626`. -/
def placement : {Tag : Type} → {n d : ℕ} → {b : Space n} →
    {Y : Fin (d + 1) → RealPacketField Tag F n b} → {B : PacketRegimeWitness (Y 0).core} →
    StageChain source free Y B → (Fin m₀ ↪o Fin m) × (ℕ → ℕ)
  | _, _, _, _, _, _, .start O _ => (O.oldNode, O.index)
  | _, _, _, _, _, _, .absorb (Y := Y) (B := B) H ready f _ ok _ can =>
      let p := H.placement
      (p.1, fun a => p.2 (a + (Stage.store_tail Y B f ok ready can).choose))
  | _, _, _, _, _, _, .move H _ _ _ => H.placement
  | _, _, _, _, _, _, .implicit H _ _ _ _ s _ _ =>
      let p := H.placement
      (p.1, p.2 ∘ s)
  | _, _, _, _, _, _, .adjust H _ _ _ _ => H.placement
  | _, _, _, _, _, _, .narrow H _ _ _ _ => H.placement
  | _, _, _, _, _, _, .subsequence H s _ =>
      let p := H.placement
      (p.1, p.2 ∘ s)

def oldNode (H : StageChain source free Y B) := H.placement.1
def oldFree (_H : StageChain source free Y B) := free
def index (H : StageChain source free Y B) := H.placement.2

theorem strict (H : StageChain source free Y B) : StrictMono H.index := by
  induction H with
  | start O _ => exact O.strict
  | @absorb _ _ _ _ Y B H ready f _ ok _ can ih =>
    exact ih.comp (show StrictMono (fun a : ℕ => a + (Stage.store_tail Y B f ok ready can).choose)
      from fun _ _ hab => Nat.add_lt_add_right hab _)
  | move _ _ _ _ ih | adjust _ _ _ _ _ ih | narrow _ _ _ _ _ ih => exact ih
  | implicit _ _ _ _ _ _ hs _ ih | subsequence _ _ hs ih => exact ih.comp hs

theorem free_node (H : StageChain source free Y B) (i : Fin k₀) :
    H.oldNode (F₀.freeNode i) = F.freeNode (H.oldFree i) := by
  induction H with
  | start O eq =>
    subst free
    cases O with
    | initial _ _ => rfl
    | expanded _ _ _ keep _ => exact keep.1 i
  | absorb _ _ _ _ _ _ _ ih | move _ _ _ _ ih | adjust _ _ _ _ _ ih
  | narrow _ _ _ _ _ ih | implicit _ _ _ _ _ _ _ _ ih | subsequence _ _ _ ih => exact ih

#print axioms strict
#print axioms free_node

end Hilbert16.CleanRoom.StageChain

namespace Hilbert16.CleanRoom.StageHistory

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination


variable {Tag₀ Tag : Type} {m₀ k₀ m k n₀ n d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n} {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

def input (H : StageHistory source Y B) := H.chain.input
def oldNode (H : StageHistory source Y B) := H.chain.oldNode
def index (H : StageHistory source Y B) := H.chain.index

theorem strict (H : StageHistory source Y B) : StrictMono H.index := H.chain.strict
theorem free_node (H : StageHistory source Y B) (i : Fin k₀) :
    H.oldNode (F₀.freeNode i) = F.freeNode (H.oldFree i) := H.chain.free_node i

end Hilbert16.CleanRoom.StageHistory
