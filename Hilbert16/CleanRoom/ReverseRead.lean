import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OpeningSides
import Hilbert16.CleanRoom.OpeningSlots
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.ReversePullback
import Hilbert16.CleanRoom.Root
/-! # Reading the stored reverse Taylor expressions at later inputs

A stored expression remains available through every subsequent change
at the same slot number. Its value is the original expression on the
actual input map. Consequently the reverse Taylor comparison at the
transported hit applies to the stored slot.
Source: `05-elimination.tex:48–58,254–281,307–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint.Earlier

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n r k' : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {I U W : Endpoint source}

/-- One stored formula of an earlier chart, read on the current room. -/
def Stores (h : I.Earlier W) (f : PacketFormula (I.d + 1) I.n I.m I.k) : Prop :=
  ∃ j : Fin (W.d + 1), ∀ x ∈ W.field.core.realDomain,
    (W.slots j).value x = I.history.value f (I.inputAt W h x)

theorem Stores.extend {h : I.Earlier U} {f : PacketFormula (I.d + 1) I.n I.m I.k}
    (stored : h.Stores f) (g : U.Earlier W) : (h.trans g).Stores f := by
  obtain ⟨j, value⟩ := stored
  refine ⟨Fin.castLE (Nat.succ_le_succ g.d_le) j, fun x hx => ?_⟩
  rw [g.slot j _ rfl x hx, Endpoint.inputAt_trans h g, Function.comp_apply]
  exact value _ (g.inside x hx)

/-- The slot assigned to an expression before the first change. -/
def StoresAt (h : I.Earlier W) (slot : ℕ) (f : PacketFormula (I.d + 1) I.n I.m I.k) : Prop :=
  ∃ j : Fin (W.d + 1), j.val = slot ∧ ∀ x ∈ W.field.core.realDomain,
    (W.slots j).value x = I.history.value f (I.inputAt W h x)

theorem StoresAt.stores {h : I.Earlier W} {slot : ℕ} {f : PacketFormula (I.d + 1) I.n I.m I.k}
    (stored : h.StoresAt slot f) : h.Stores f := by
  obtain ⟨j, _, read⟩ := stored
  exact ⟨j, read⟩

theorem StoresAt.extend {h : I.Earlier U} {slot : ℕ} {f : PacketFormula (I.d + 1) I.n I.m I.k}
    (stored : h.StoresAt slot f) (g : U.Earlier W) : (h.trans g).StoresAt slot f := by
  obtain ⟨j, count, value⟩ := stored
  refine ⟨Fin.castLE (Nat.succ_le_succ g.d_le) j, count, fun x hx => ?_⟩
  rw [g.slot j _ rfl x hx, Endpoint.inputAt_trans h g, Function.comp_apply]
  exact value _ (g.inside x hx)

/-- The base slots and selected current monomials are recorded
in order. Retain the actual monomial instructions as well as
their values for subsequent operand comparisons.
Source: `05-elimination.tex:254–281,307–332`. -/
def ReverseList (h : I.Earlier W) (w : Fin I.n) (J : ℕ) (γ : Fin r → Space I.m) : Prop :=
  (∀ j : Fin (I.d + 1), h.StoresAt (I.d + 1 + j.val) ((PacketFormula.base j).reverseTaylor w J)) ∧
  (∀ t : Fin r, h.StoresAt (I.d + (I.d + 1) + 1 + t.val)
    ((PacketFormula.monomial (γ t)).reverseTaylor w J)) ∧
  ∀ t : Fin r, W.instructions[I.instructions.length + (I.d + 1) + t.val]? =
    some (.absorb ((PacketFormula.monomial (γ t) :
      PacketFormula (I.d + (I.d + 1) + 1 + t.val) I.n I.m I.k).reverseTaylor w J))

theorem ReverseList.extend {h : I.Earlier U} {w : Fin I.n} {J : ℕ} {γ : Fin r → Space I.m}
    (stored : h.ReverseList w J γ) (g : U.Earlier W) :
    (h.trans g).ReverseList w J γ := by
  refine ⟨fun j => (stored.1 j).extend g, fun t => (stored.2.1 t).extend g, fun t => ?_⟩
  have read := stored.2.2 t
  have lt : I.instructions.length + (I.d + 1) + t.val < U.path.length := by
    simpa only [instructions, List.length_map] using (List.getElem?_eq_some_iff.mp read).choose
  rwa [← g.instructions_eq, List.getElem?_take_of_lt lt] at read

#print axioms StoresAt.stores
#print axioms StoresAt.extend

theorem Stores.reverse_near {h : I.Earlier W}
    {f : PacketFormula (I.d + 1) I.n I.m I.k} {w : Fin I.n} {J : ℕ}
    (stored : h.Stores (f.reverseTaylor w J)) (ok : (I.history.packet f).isSome)
    (pos : ((I.history.packet f).get ok).Positive) (center : I.b w = 0)
    (order requested cost : ℕ) (hc : 1 ≤ cost)
    (one : 1 ≤ order) (depth : order < J) (accuracy : cost * requested + order ≤ J)
    {ρ : ℕ → ℝ} {pw : ℕ} (hpower : 1 ≤ pw) (lim : Tendsto ρ atTop (𝓝 0))
    (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) (free : Fin k' → Fin W.k)
    (room : RoomIn W.anchors.point ρ pw (frozenSlice free W.anchors.point) W.field.core.realDomain)
    (transverse : ∃ C : ℝ, ∀ᶠ i in atTop,
      |I.inputAt W h (W.anchors.point i) (Fin.castAdd I.k w)| ^ cost ≤ C * ρ i) :
    ∃ j : Fin (W.d + 1), NearIn W.anchors.point ρ pw (frozenSlice free W.anchors.point) order requested
      (fun _ => (W.slots j).value)
      (fun _ x => I.history.value f (transverseCenter (Fin.castAdd I.k w) (I.inputAt W h x))) := by
  obtain ⟨j, read⟩ := stored
  have cmp := h.reverse_pullback f ok pos w center J order requested cost hc one depth accuracy
    hpower lim unit free room transverse
  exact ⟨j, NearIn.of_room cmp room W.field.core.realDomain_open
    (fun _ x hx => (read x hx).symm) (fun _ _ _ => rfl) (unit.mono fun _ h => h.1.le)⟩

#print axioms Stores.extend
#print axioms ReverseList.extend
#print axioms Stores.reverse_near

end Hilbert16.CleanRoom.Endpoint.Earlier
