import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FreePath
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Transport
/-! # Frozen points read at an earlier prefix

Every prefix of one calculation has the same old free inputs. The input
map at an earlier prefix keeps every free input, so when it keeps the
anchors it carries the frozen points of the later chart to the frozen
points of the earlier one. Source: `05-elimination.tex:96–98,256–262,495–506`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag₀ Tag : Type} {m₀ k₀ m k n₀ n d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n} {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Position

/-- Every prefix of the list has the given old free inputs. -/
def OldFreeKept {N k : ℕ} (free : Fin k₀ → Fin k) (ps : List (Position source N)) : Prop :=
  ∀ p ∈ ps, ∃ hk : p.before.k = k, ∀ j, Fin.cast hk (p.before.oldFree j) = free j

theorem OldFreeKept.append {N k : ℕ} (free : Fin k₀ → Fin k) (E : Endpoint source)
    (hE : E.k = k) (old : ∀ j, Fin.cast hE (E.oldFree j) = free j)
    (kept : OldFreeKept (k := E.k) (fun j => E.oldFree j) E.path) (i : Instruction)
    (f : Space N → Space (E.n + E.k)) (s : ℕ → ℕ) :
    OldFreeKept free (Position.append E E.path i f s) := by
  intro p hp
  rcases List.mem_append.mp hp with prior | last
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp prior
    obtain ⟨hk, eq⟩ := kept q hq
    refine ⟨hk.trans hE, fun j => ?_⟩
    have e : Fin.cast hk (q.before.oldFree j) = E.oldFree j := eq j
    show Fin.cast (hk.trans hE) (q.before.oldFree j) = free j
    rw [← old j, ← e, Fin.cast_cast]
  · obtain rfl := List.mem_singleton.mp last
    exact ⟨hE, old⟩

end Position

theorem StageChain.oldFreeKept {Y : Fin (d + 1) → RealPacketField Tag F n b}
    {B : PacketRegimeWitness (Y 0).core} {free : Fin k₀ ↪o Fin k}
    (H : StageChain source free Y B) : Position.OldFreeKept (fun j => free j) H.path := by
  induction H with
  | start _ _ => intro p hp; simp [StageChain.path] at hp
  | absorb H _ f _ ok _ _ ih =>
    exact Position.OldFreeKept.append _ (StageHistory.mk _ H).endpoint rfl (fun _ => rfl) ih _ _ _
  | move H M _ _ ih =>
    exact Position.OldFreeKept.append _ (StageHistory.mk _ H).endpoint rfl (fun _ => rfl) ih _ _ _
  | implicit H idx _ reg ok s _ _ ih =>
    exact Position.OldFreeKept.append _ (StageHistory.mk _ H).endpoint rfl (fun _ => rfl) ih _ _ _
  | adjust H _ _ _ _ ih =>
    exact Position.OldFreeKept.append _ (StageHistory.mk _ H).endpoint rfl (fun _ => rfl) ih _ _ _
  | narrow H U W _ _ ih =>
    exact Position.OldFreeKept.append _ (StageHistory.mk _ H).endpoint rfl (fun _ => rfl) ih _ _ _
  | subsequence H s _ ih =>
    exact Position.OldFreeKept.append _ (StageHistory.mk _ H).endpoint rfl (fun _ => rfl) ih _ _ _

namespace Endpoint

variable {D E : Endpoint source}

/-- An earlier prefix has the same old free inputs. -/
theorem Earlier.oldFree (h : D.Earlier E) :
    ∃ hk : D.k = E.k, ∀ j, Fin.cast hk (D.oldFree j) = E.oldFree j := by
  rcases h with rfl | ⟨p, hp, rfl⟩
  · exact ⟨rfl, fun _ => rfl⟩
  · exact E.history.chain.oldFreeKept p hp

/-- The input at an earlier prefix that keeps the anchors carries frozen
points to frozen points. -/
theorem frozen_into (h : D.Earlier E) (kept : D.AnchorsKept E h) :
    ∀ᶠ i in atTop, ∀ x ∈ frozenSlice E.oldFree E.anchors.point i,
      D.inputAt E h x ∈ frozenSlice D.oldFree D.anchors.point (D.indexAt E h i) := by
  obtain ⟨hk, keep⟩ := inputAt_free h
  obtain ⟨hk', same⟩ := h.oldFree
  have back : ∀ j, D.oldFree j = Fin.cast hk.symm (E.oldFree j) := fun j => by
    rw [← same j, Fin.cast_cast, Fin.cast_eq_self]
  filter_upwards [kept] with i hi x hx j
  show D.inputAt E h x (Fin.natAdd D.n (D.oldFree j)) =
    D.anchors.point (D.indexAt E h i) (Fin.natAdd D.n (D.oldFree j))
  rw [← hi, back j, keep, keep]
  exact hx j

end Endpoint

#print axioms Position.OldFreeKept.append
#print axioms StageChain.oldFreeKept
#print axioms Endpoint.Earlier.oldFree
#print axioms Endpoint.frozen_into

end Hilbert16.CleanRoom
