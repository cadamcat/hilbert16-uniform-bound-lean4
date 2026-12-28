import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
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
/-! # The place of an earlier chart in a finite calculation -/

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

/-- An instruction's ordinal is the length of the construction which
precedes it. Source: `05-elimination.tex:256–262,653–673`. -/
def Ordered (ps : List (Position source N)) : Prop :=
  ∀ (i : ℕ) (p : Position source N), ps[i]? = some p → p.before.path.length = i

theorem Ordered.append {E : Endpoint source}
    (ordered : Ordered E.path) (change : Instruction) (f : Space N → Space (E.n + E.k))
    (s : ℕ → ℕ) : Ordered (Position.append E E.path change f s) := by
  intro i p at_i
  unfold Position.append at at_i
  by_cases lt : i < E.path.length
  · rw [List.getElem?_append_left (by simpa only [List.length_map] using lt),
      List.getElem?_map] at at_i
    obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp at_i
    exact ordered _ _ hq
  · rw [List.getElem?_append_right (by simpa only [List.length_map] using le_of_not_gt lt),
      List.length_map] at at_i
    have h := (List.getElem?_eq_some_iff.mp at_i).choose
    rw [List.length_singleton] at h
    have same : i = E.path.length := by omega
    subst i
    rw [Nat.sub_self] at at_i
    have eq := Option.some.inj
      (show some (⟨E,change,f,s⟩ : Position source N) = some p from at_i)
    subst p
    rfl

theorem Ordered.length_before {ps : List (Position source N)} (h : Ordered ps)
    {p : Position source N} (hp : p ∈ ps) : p.before.path.length < ps.length := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hp
  rw [h _ _ hi]
  exact (List.getElem?_eq_some_iff.mp hi).choose

theorem Ordered.unique {ps : List (Position source N)} (h : Ordered ps)
    {p q : Position source N} (hp : p ∈ ps) (hq : q ∈ ps) (eq : p.before = q.before) :
    p = q := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hp
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hq
  have ij := (h i p hi).symm.trans ((congrArg (fun E => E.path.length) eq).trans (h j q hj))
  subst j
  exact Option.some.inj (hi.symm.trans hj)

end Position

theorem StageChain.ordered {free : Fin k₀ ↪o Fin k} (H : StageChain source free Y B) :
    Position.Ordered H.path := by
  induction H with
  | start _ _ => intro i p h; simp [path] at h
  | @absorb _ _ _ _ Y B H r f _ ok _ can ih =>
    exact Position.Ordered.append (E := H.endpoint) ih (.absorb f) id
      (fun a => a + (Stage.store_tail Y B f ok r can).choose)
  | move H M _ _ ih =>
    exact Position.Ordered.append (E := H.endpoint) ih M.instruction (M.input k) id
  | @implicit _ _ _ _ b u Y B H idx r reg ok s _ _ ih =>
    exact Position.Ordered.append (E := H.endpoint) ih (.solve b u idx)
      ((Stage.solveWithRaws Y B idx r reg).get ok).input s
  | adjust H _ _ _ _ ih => exact Position.Ordered.append (E := H.endpoint) ih .adjust id id
  | narrow H U W _ _ ih => exact Position.Ordered.append (E := H.endpoint) ih (.narrow U W) id id
  | subsequence H s _ ih => exact Position.Ordered.append (E := H.endpoint) ih .select id s

theorem Endpoint.ordered (E : Endpoint source) : Position.Ordered E.path :=
  E.history.chain.ordered

theorem Endpoint.before_ne {E : Endpoint source} {p : Position source (E.n + E.k)}
    (hp : p ∈ E.path) : p.before ≠ E := by
  have lt := E.ordered.length_before hp
  intro eq
  rw [eq] at lt
  exact lt_irrefl _ lt

#print axioms StageChain.ordered
#print axioms Position.Ordered.unique

end Hilbert16.CleanRoom
