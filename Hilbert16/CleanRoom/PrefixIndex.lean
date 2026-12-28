import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreeInputs
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.FrozenInto
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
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
/-! # The initial index and free coordinates of a transported hit

Every chronological prefix reads its anchors at the same original time
as the final chart. The prefix image of a corrected hit therefore agrees
with the indexed prefix anchor on the original free inputs, even when
the other free inputs have moved.
Source: `05-elimination.tex:43–48,387–400,623–626,1009–1010`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag₀ Tag : Type} {m₀ k₀ m k n₀ n d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n} {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Position

def SameTime {N : ℕ} (ps : List (Position source N)) (t : ℕ → ℕ) : Prop :=
  ∀ p ∈ ps, t = p.before.index ∘ p.index

theorem SameTime.append {N : ℕ} (E : Endpoint source) (old : SameTime E.path E.index)
    (i : Instruction) (f : Space N → Space (E.n + E.k)) (s : ℕ → ℕ) :
    SameTime (Position.append E E.path i f s) (E.index ∘ s) := by
  intro p hp
  rcases List.mem_append.mp hp with prev | last
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp prev
    exact congrArg (· ∘ s) (old q hq)
  · obtain rfl := List.mem_singleton.mp last
    rfl

end Position

theorem StageChain.sameTime {Y : Fin (d + 1) → RealPacketField Tag F n b}
    {B : PacketRegimeWitness (Y 0).core} {free : Fin k₀ ↪o Fin k}
    (H : StageChain source free Y B) : Position.SameTime H.path H.index := by
  induction H with
  | start O _ => intro p hp; simp [path] at hp
  | @absorb _ _ _ _ Y B H r f _ ok _ can ih =>
    exact Position.SameTime.append H.endpoint ih (.absorb f) id
      (fun a => a + (Stage.store_tail Y B f ok r can).choose)
  | move H M _ _ ih =>
    exact Position.SameTime.append H.endpoint ih M.instruction (M.input k) id
  | @implicit _ _ _ _ b u Y B H idx r reg ok s _ _ ih =>
    exact Position.SameTime.append H.endpoint ih (.solve b u idx)
      ((Stage.solveWithRaws Y B idx r reg).get ok).input s
  | adjust H _ _ _ _ ih =>
    exact Position.SameTime.append H.endpoint ih .adjust id id
  | narrow H U W _ _ ih =>
    exact Position.SameTime.append H.endpoint ih (.narrow U W) id id
  | subsequence H s _ ih =>
    exact Position.SameTime.append H.endpoint ih .select id s

namespace Endpoint

variable {D E : Endpoint source}

theorem Earlier.index_eq (h : D.Earlier E) : E.index = D.index ∘ D.indexAt E h := by
  rcases h with rfl | ⟨p, hp, rfl⟩
  · simp [indexAt]
  · rw [indexAt_before hp]
    exact E.history.chain.sameTime p hp

theorem Earlier.anchor_original_free (h : D.Earlier E) (i : ℕ) (j : Fin k₀) :
    D.anchors.point (D.indexAt E h i) (Fin.natAdd D.n (D.oldFree j)) =
      E.anchors.point i (Fin.natAdd E.n (E.oldFree j)) := by
  refine (D.history.original_free j _).trans (Eq.trans ?_ (E.history.original_free j i).symm)
  exact congrArg (fun t => A.point t (Fin.natAdd n₀ j)) (congrFun h.index_eq i).symm

theorem Earlier.input_original_free (h : D.Earlier E) (x : Space (E.n + E.k)) (j : Fin k₀) :
    D.inputAt E h x (Fin.natAdd D.n (D.oldFree j)) = x (Fin.natAdd E.n (E.oldFree j)) := by
  obtain ⟨hk, flow⟩ := inputAt_free h
  obtain ⟨_, same⟩ := h.oldFree
  have back : D.oldFree j = Fin.cast hk.symm (E.oldFree j) := by
    rw [← same j, Fin.cast_cast, Fin.cast_eq_self]
  rw [back, flow]

theorem Earlier.transported_fixed (h : D.Earlier E) (i : ℕ) (j : Fin k₀) :
    D.inputAt E h (E.anchors.point i) (Fin.natAdd D.n (D.oldFree j)) =
      D.anchors.point (D.indexAt E h i) (Fin.natAdd D.n (D.oldFree j)) :=
  (h.input_original_free _ j).trans (h.anchor_original_free i j).symm

end Endpoint

#print axioms StageChain.sameTime
#print axioms Endpoint.Earlier.index_eq
#print axioms Endpoint.Earlier.anchor_original_free
#print axioms Endpoint.Earlier.input_original_free
#print axioms Endpoint.Earlier.transported_fixed

end Hilbert16.CleanRoom
