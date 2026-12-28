import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Ancestry
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReorderNear
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RoomNear
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionInput
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Transport
/-! # Rooms across the restriction to the zero section

The restriction to the zero section reads its room through the inserted
zero, so a point lies in the room of the section chart exactly when its
input in the augmented chart lies in that room. Points near the anchors
are mapped into a fixed open set by any 1-Lipschitz map which carries the
anchors to a limit inside it. Source: `05-elimination.tex:233–245,495–506`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- A room is kept under enlarging the set. -/
theorem RoomIn.mono {N : ℕ} {a : ℕ → Space N} {ρ : ℕ → ℝ} {pw : ℕ}
    {slice : ℕ → Set (Space N)} {U U' : Set (Space N)} (room : RoomIn a ρ pw slice U)
    (sub : U ⊆ U') : RoomIn a ρ pw slice U' := by
  obtain ⟨c, hc, ev⟩ := room
  exact ⟨c, hc, ev.mono fun _ hi => hi.trans sub⟩

/-- The cut balls about the anchors are mapped into an open set by a
1-Lipschitz map carrying the anchors to a limit in it. -/
theorem RoomIn.of_lipschitz_open {M N : ℕ} {a : ℕ → Space M} {ρ : ℕ → ℝ} {pw : ℕ}
    {slice : ℕ → Set (Space M)} {O : Set (Space N)} (g : Space M → Space N)
    (lip : ∀ x y, dist (g x) (g y) ≤ dist x y) (hO : IsOpen O) {c₀ : Space N} (hc₀ : c₀ ∈ O)
    (conv : Tendsto (fun i => g (a i)) atTop (𝓝 c₀)) (unit : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1) :
    RoomIn a ρ pw slice (g ⁻¹' O) := by
  obtain ⟨r, hr, ball⟩ := Metric.isOpen_iff.mp hO c₀ hc₀
  refine ⟨r / 2, half_pos hr, ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp conv (r / 2) (half_pos hr), unit] with i hi hu x hx
  apply ball
  have d : dist x (a i) < r / 2 * ρ i ^ pw := hx.1
  have s1 : ρ i ^ pw ≤ 1 := pow_le_one₀ hu.1 hu.2
  have near : dist (g x) (g (a i)) ≤ r / 2 :=
    (lip x (a i)).trans (d.le.trans (mul_le_of_le_one_right (by positivity) s1))
  rw [Metric.mem_ball]
  calc dist (g x) c₀ ≤ dist (g x) (g (a i)) + dist (g (a i)) c₀ := dist_triangle _ _ _
    _ < r / 2 + r / 2 := add_lt_add_of_le_of_lt near hi
    _ = r := by ring

variable {Tag₀ : Type} {m₀ k₀ n₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField Tag₀ F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- If the last instruction of a chain restricts to the zero section,
its room is read through the input map of its last step. -/
theorem StageChain.restrict_room {Tag : Type} {m k n d : ℕ} {F : FlagSignature m k}
    {b : Space n} {Y : Fin (d + 1) → RealPacketField Tag F n b}
    {B : PacketRegimeWitness (Y 0).core} {free : Fin k₀ ↪o Fin k}
    (H : StageChain source free Y B) (a : ℕ) :
    ∀ (ps : List (Position source (n + k))) (p : Position source (n + k)),
      H.path = ps ++ [p] → p.instruction = .restrict a →
      ∀ x, x ∈ (Y 0).core.realDomain ↔ p.input x ∈ p.before.field.core.realDomain := by
  induction H with
  | start _ _ =>
    intro ps p h
    simp [StageChain.path] at h
  | absorb H r f _ ok _ can _ =>
    intro ps p h hi
    obtain rfl := Position.append_last h
    cases hi
  | move H M ok points _ =>
    intro ps p h hi
    obtain rfl := Position.append_last h
    exact fun x => Move.room_iff M _ ok 0 x
  | implicit H idx r reg ok s _ _ _ =>
    intro ps p h hi
    obtain rfl := Position.append_last h
    cases hi
  | adjust H _ _ _ _ _ =>
    intro ps p h hi
    obtain rfl := Position.append_last h
    cases hi
  | narrow H U W _ _ _ =>
    intro ps p h hi
    obtain rfl := Position.append_last h
    cases hi
  | subsequence H s _ _ =>
    intro ps p h hi
    obtain rfl := Position.append_last h
    cases hi

/-- Across a final restriction to the zero section, a point lies in the
room of the later chart exactly when its input lies in the room of the
earlier one. -/
theorem Endpoint.restrict_room {I J : Endpoint source} (h : I.Earlier J) {a : ℕ}
    (instr : J.instructions = I.instructions ++ [.restrict a]) (x : Space (J.n + J.k)) :
    x ∈ J.field.core.realDomain ↔ I.inputAt J h x ∈ I.field.core.realDomain := by
  rcases h with rfl | ⟨p, hp, rfl⟩
  · have len := congrArg List.length instr
    simp at len
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
    have ord := J.ordered i p hi
    have len := congrArg List.length instr
    simp only [Endpoint.instructions, List.length_map, List.length_append,
      List.length_singleton] at len
    have hlt : i < J.path.length := by omega
    have hp' : J.path[i] = p := (List.getElem?_eq_some_iff.mp hi).2
    have hd : J.path.drop i = [p] := by
      rw [List.drop_eq_getElem_cons hlt, hp', List.drop_eq_nil_of_le (by omega)]
    have last : J.path = J.path.take i ++ [p] := by
      rw [← hd, List.take_append_drop]
    have hinst : p.instruction = .restrict a := by
      have e : J.instructions[i]? = some p.instruction := by
        simp only [Endpoint.instructions, List.getElem?_map, hi, Option.map_some]
      rw [instr, List.getElem?_append_right
        (by simp only [Endpoint.instructions, List.length_map]; omega)] at e
      simp only [Endpoint.instructions, List.length_map, ord, Nat.sub_self,
        List.getElem?_cons_zero, Option.some.injEq] at e
      exact e.symm
    rw [Endpoint.inputAt_before hp]
    exact J.history.chain.restrict_room a _ p last hinst x

#print axioms RoomIn.mono
#print axioms RoomIn.of_lipschitz_open
#print axioms StageChain.restrict_room
#print axioms Endpoint.restrict_room

end Hilbert16.CleanRoom
