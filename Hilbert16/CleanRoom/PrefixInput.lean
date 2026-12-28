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
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Through
import Hilbert16.CleanRoom.Transport
/-! # Exact hits preserve the original input map

The map from a chart to the root factors through each chronological
prefix. An exact selection on the suffix therefore retains the original
hit at the composed index.
Source: `05-elimination.tex:35–58,623–626,723–726`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag₀ Tag : Type} {m₀ k₀ m k n₀ n d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n} {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Position

def SameInput {N : ℕ} (ps : List (Position source N)) (t : Space N → Space (n₀ + k₀)) : Prop :=
  ∀ p ∈ ps, t = p.before.input ∘ p.input

theorem SameInput.append {N : ℕ} (E : Endpoint source) (old : SameInput E.path E.input)
    (i : Instruction) (f : Space N → Space (E.n + E.k)) (s : ℕ → ℕ) :
    SameInput (Position.append E E.path i f s) (E.input ∘ f) := by
  intro p hp
  rcases List.mem_append.mp hp with prev | last
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp prev
    exact congrArg (· ∘ f) (old q hq)
  · obtain rfl := List.mem_singleton.mp last
    rfl

end Position

theorem StageChain.sameInput {Y : Fin (d + 1) → RealPacketField Tag F n b}
    {B : PacketRegimeWitness (Y 0).core} {free : Fin k₀ ↪o Fin k}
    (H : StageChain source free Y B) : Position.SameInput H.path H.input := by
  induction H with
  | start O _ => intro p hp; simp [path] at hp
  | @absorb _ _ _ _ Y B H r f _ ok _ can ih =>
    exact Position.SameInput.append H.endpoint ih (.absorb f) id
      (fun a => a + (Stage.store_tail Y B f ok r can).choose)
  | move H M _ _ ih =>
    exact Position.SameInput.append H.endpoint ih M.instruction (M.input k) id
  | @implicit _ _ _ _ b u Y B H idx r reg ok s _ _ ih =>
    exact Position.SameInput.append H.endpoint ih (.solve b u idx)
      ((Stage.solveWithRaws Y B idx r reg).get ok).input s
  | adjust H _ _ _ _ ih =>
    exact Position.SameInput.append H.endpoint ih .adjust id id
  | narrow H U W _ _ ih =>
    exact Position.SameInput.append H.endpoint ih (.narrow U W) id id
  | subsequence H s _ ih =>
    exact Position.SameInput.append H.endpoint ih .select id s

namespace Endpoint

variable {D E : Endpoint source}

theorem Earlier.input_eq (h : D.Earlier E) : E.input = D.input ∘ D.inputAt E h := by
  rcases h with rfl | ⟨p, hp, rfl⟩
  · simp [inputAt]
  · rw [inputAt_before hp]
    exact E.history.chain.sameInput p hp

end Endpoint

theorem Segment.Plain.through_hits {D E : Endpoint source} {C : Segment D D E}
    (plain : C.Plain) (hits : C.Hits) (through : D.history.Through) : E.history.Through := by
  intro a
  change E.input (E.anchors.point a) = A.point (E.index a)
  have eq := hits.exact_hit a
  rw [plain.input, plain.index] at eq
  rw [C.earlier.input_eq, C.earlier.index_eq, Function.comp_apply, Function.comp_apply]
  exact (congrArg D.input eq).trans (through _)

#print axioms StageChain.sameInput
#print axioms Endpoint.Earlier.input_eq
#print axioms Segment.Plain.through_hits

end Hilbert16.CleanRoom
