import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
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
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RoomNear
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Transport
/-! # Prefix maps keep the free inputs

Every step map of a history changes only ordinary coordinates, so each
input of an earlier prefix carries the same free inputs. Hence the free
domain of an earlier prefix contains that of a later one.
Source: `04-calculus.tex:95–127,1068–1105`, `05-elimination.tex:256–262,319–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag₀ Tag : Type} {m₀ k₀ m k n₀ n d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n} {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

theorem Move.input_free {l : ℕ} {c : Space l} (M : Move b c) (x : Space (l + k)) (j : Fin k) :
    M.input k x (Fin.natAdd n j) = x (Fin.natAdd l j) := by
  cases M with
  | affine b c L => exact affinePacketInput_free b c L x j
  | passive b r u conv =>
    simp only [Move.input, passiveInputProjection, coordinateSelector_apply, passiveInputIndex,
      Fin.addCases_right]
  | «section» n => simp only [Move.input, Move.insert, Fin.append_right]

theorem Stage.Solution.input_free {q : ℕ} {u : Space q}
    {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
    {indices : Fin q → Fin (d + 1)} {ready : Stage.SolverReady Y} {reg : Stage.Regular Y indices}
    (J : Stage.Solution Y indices ready reg) (y : Space (n + k)) (j : Fin k) :
    J.input y (Fin.natAdd (n + q) j) = y (Fin.natAdd n j) := by
  simp only [Stage.Solution.input, realOrdinaryGraphInput, Fin.append_right, packetFreeInput]

namespace Position

/-- Every input of the list keeps the free inputs. -/
def FreeKept {n k : ℕ} (ps : List (Position source (n + k))) : Prop :=
  ∀ p ∈ ps, ∃ hk : p.before.k = k, ∀ (x : Space (n + k)) (j : Fin k),
    p.input x (Fin.natAdd p.before.n (Fin.cast hk.symm j)) = x (Fin.natAdd n j)

theorem FreeKept.append {n k : ℕ} (E : Endpoint source) (hE : E.k = k)
    (kept : FreeKept (n := E.n) (k := E.k) E.path) (i : Instruction)
    (f : Space (n + k) → Space (E.n + E.k)) (s : ℕ → ℕ)
    (hf : ∀ x j, f x (Fin.natAdd E.n (Fin.cast hE.symm j)) = x (Fin.natAdd n j)) :
    FreeKept (n := n) (k := k) (Position.append E E.path i f s) := by
  intro p hp
  rcases List.mem_append.mp hp with old | last
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp old
    obtain ⟨hk, eq⟩ := kept q hq
    refine ⟨hk.trans hE, fun x j => ?_⟩
    have step := eq (f x) (Fin.cast hE.symm j)
    simp only [Fin.cast_cast] at step
    simp only [Function.comp_apply]
    rw [step, hf]
  · obtain rfl := List.mem_singleton.mp last
    exact ⟨hE, hf⟩

end Position

theorem StageChain.freeKept {Y : Fin (d + 1) → RealPacketField Tag F n b}
    {B : PacketRegimeWitness (Y 0).core} {free : Fin k₀ ↪o Fin k}
    (H : StageChain source free Y B) : Position.FreeKept (n := n) (k := k) H.path := by
  induction H with
  | start _ _ => intro p hp; simp [path] at hp
  | @absorb _ _ _ _ Y B H r f _ ok _ can ih =>
    exact Position.FreeKept.append (E := H.endpoint) rfl ih (.absorb f) id
      (fun a => a + (Stage.store_tail Y B f ok r can).choose) (fun x j => rfl)
  | move H M _ _ ih =>
    exact Position.FreeKept.append (E := H.endpoint) rfl ih M.instruction (M.input _) id
      (fun x j => M.input_free x j)
  | @implicit _ _ _ _ b u Y B H idx r reg ok s _ _ ih =>
    exact Position.FreeKept.append (E := H.endpoint) rfl ih (.solve b u idx)
      ((Stage.solveWithRaws Y B idx r reg).get ok).input s
      (fun x j => Stage.Solution.input_free _ x j)
  | adjust H _ _ _ _ ih =>
    exact Position.FreeKept.append (E := H.endpoint) rfl ih .adjust id id (fun x j => rfl)
  | narrow H U W _ _ ih =>
    exact Position.FreeKept.append (E := H.endpoint) rfl ih (.narrow U W) id id (fun x j => rfl)
  | subsequence H s _ ih =>
    exact Position.FreeKept.append (E := H.endpoint) rfl ih .select id s (fun x j => rfl)

namespace Endpoint

variable {D E : Endpoint source}

/-- The input at an earlier prefix carries the same free inputs. -/
theorem inputAt_free (h : D.Earlier E) :
    ∃ hk : D.k = E.k, ∀ (x : Space (E.n + E.k)) (j : Fin E.k),
      D.inputAt E h x (Fin.natAdd D.n (Fin.cast hk.symm j)) = x (Fin.natAdd E.n j) := by
  rcases h with rfl | ⟨p, hp, rfl⟩
  · refine ⟨rfl, fun x j => ?_⟩
    simp [inputAt]
  · obtain ⟨hk, eq⟩ := E.history.chain.freeKept p hp
    exact ⟨hk, fun x j => by rw [inputAt_before hp]; exact eq x j⟩

/-- The free domain of an earlier prefix contains that of a later one. -/
theorem Earlier.free_subset (h : D.Earlier E) :
    ∃ hk : D.k = E.k, ∀ v ∈ E.field.core.freeDomain,
      (fun j : Fin D.k => v (Fin.cast hk j)) ∈ D.field.core.freeDomain := by
  obtain ⟨hk, eq⟩ := inputAt_free h
  refine ⟨hk, fun v hv => ?_⟩
  let y : Space (E.n + E.k) := Fin.append E.b v
  have hy : y ∈ E.field.core.realDomain := by
    refine (E.field.core.real_domain_product _).mpr ⟨?_, ?_⟩
    · simpa only [y, Fin.append_left] using E.field.core.ordinary_contains
    · simpa only [y, Fin.append_right] using hv
  have inside := ((D.field.core.real_domain_product _).mp (h.inside y hy)).2
  convert inside using 1
  funext j
  have e := eq y (Fin.cast hk j)
  simp only [Fin.cast_cast, Fin.cast_eq_self] at e
  rw [e]
  simp only [y, Fin.append_right]

end Endpoint

#print axioms Move.input_free
#print axioms Stage.Solution.input_free
#print axioms StageChain.freeKept
#print axioms Endpoint.inputAt_free
#print axioms Endpoint.Earlier.free_subset

end Hilbert16.CleanRoom
