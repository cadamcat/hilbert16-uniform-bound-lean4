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
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Transport
/-! # Composition of prefix maps along one history -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag₀ Tag : Type} {m₀ k₀ m k n₀ n d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n} {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

namespace Position

variable {N : ℕ}

/-- Every position of an earlier stage reappears in the list with its
input and index composed with those of that stage. -/
def Composed (ps : List (Position source N)) : Prop :=
  ∀ p ∈ ps, ∀ q ∈ p.before.path,
    (⟨q.before, q.instruction, q.input ∘ p.input, q.index ∘ p.index⟩ : Position source N) ∈ ps

theorem Composed.append {E : Endpoint source}
    (composed : Composed E.path) (change : Instruction) (f : Space N → Space (E.n + E.k))
    (s : ℕ → ℕ) : Composed (Position.append E E.path change f s) := by
  intro p hp q hq
  rw [Position.append]
  rcases List.mem_append.mp hp with old | last
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp old
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_, composed r hr q hq, rfl⟩)
  · obtain rfl := List.mem_singleton.mp last
    exact List.mem_append_left _ (List.mem_map.mpr ⟨q, hq, rfl⟩)

end Position

theorem StageChain.composed {free : Fin k₀ ↪o Fin k} (H : StageChain source free Y B) :
    Position.Composed H.path := by
  induction H with
  | start _ _ => intro p hp; simp [path] at hp
  | @absorb _ _ _ _ Y B H r f _ ok _ can ih =>
    exact Position.Composed.append (E := H.endpoint) ih (.absorb f) id
      (fun a => a + (Stage.store_tail Y B f ok r can).choose)
  | move H M _ _ ih =>
    exact Position.Composed.append (E := H.endpoint) ih M.instruction (M.input k) id
  | @implicit _ _ _ _ b u Y B H idx r reg ok s _ _ ih =>
    exact Position.Composed.append (E := H.endpoint) ih (.solve b u idx)
      ((Stage.solveWithRaws Y B idx r reg).get ok).input s
  | adjust H _ _ _ _ ih => exact Position.Composed.append (E := H.endpoint) ih .adjust id id
  | narrow H U W _ _ ih => exact Position.Composed.append (E := H.endpoint) ih (.narrow U W) id id
  | subsequence H s _ ih => exact Position.Composed.append (E := H.endpoint) ih .select id s

namespace Endpoint

theorem composed (E : Endpoint source) : Position.Composed E.path :=
  E.history.chain.composed

theorem inputAt_refl {X : Endpoint source} (h : X.Earlier X) : X.inputAt X h = id := by
  simp [Endpoint.inputAt]

theorem indexAt_refl {X : Endpoint source} (h : X.Earlier X) : X.indexAt X h = id := by
  simp [Endpoint.indexAt]

/-- The input of an earlier prefix is read through every intermediate
prefix of the same calculation. Source: `05-elimination.tex:256–262,319–332,653–673`. -/
theorem inputAt_trans {D E Z : Endpoint source} (h : D.Earlier E) (g : E.Earlier Z) :
    D.inputAt Z (h.trans g) = D.inputAt E h ∘ E.inputAt Z g := by
  rcases g with rfl | ⟨p, hp, rfl⟩
  · funext x
    exact congrArg (D.inputAt E h) (congrFun (inputAt_refl (X := E) (Or.inl rfl)) x).symm
  rcases h with rfl | ⟨q, hq, rfl⟩
  · funext x
    exact (congrFun (inputAt_refl (X := p.before) (Or.inl rfl))
      (p.before.inputAt Z (before_earlier hp) x)).symm
  have hr : (⟨q.before, q.instruction, q.input ∘ p.input, q.index ∘ p.index⟩ :
      Position source (Z.n + Z.k)) ∈ Z.path := Z.composed p hp q hq
  calc q.before.inputAt Z _ = q.input ∘ p.input := inputAt_before hr
    _ = _ := by rw [inputAt_before hq, inputAt_before hp]

/-- The anchor index of an earlier prefix is read through every intermediate
prefix of the same calculation. Source: `05-elimination.tex:256–262,653–673`. -/
theorem indexAt_trans {D E Z : Endpoint source} (h : D.Earlier E) (g : E.Earlier Z) :
    D.indexAt Z (h.trans g) = D.indexAt E h ∘ E.indexAt Z g := by
  rcases g with rfl | ⟨p, hp, rfl⟩
  · funext x
    exact congrArg (D.indexAt E h) (congrFun (indexAt_refl (X := E) (Or.inl rfl)) x).symm
  rcases h with rfl | ⟨q, hq, rfl⟩
  · funext x
    exact (congrFun (indexAt_refl (X := p.before) (Or.inl rfl))
      (p.before.indexAt Z (before_earlier hp) x)).symm
  have hr : (⟨q.before, q.instruction, q.input ∘ p.input, q.index ∘ p.index⟩ :
      Position source (Z.n + Z.k)) ∈ Z.path := Z.composed p hp q hq
  calc q.before.indexAt Z _ = q.index ∘ p.index := indexAt_before hr
    _ = _ := by rw [indexAt_before hq, indexAt_before hp]

#print axioms inputAt_trans
#print axioms indexAt_trans

end Endpoint

end Hilbert16.CleanRoom
