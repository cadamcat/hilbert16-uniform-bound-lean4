import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchoredMap
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.PassiveHistory
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Through
/-! # The single chart step of adjoining a calculated positive scalar -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag₀ Tag : Type} {m₀ k₀ m k n₀ n d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n} {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

theorem Position.append_instructions {E : Endpoint source} {N : ℕ}
    (i : Instruction) (g : Space N → Space (E.n + E.k)) (s : ℕ → ℕ) :
    (Position.append E E.path i g s).map Position.instruction = E.instructions ++ [i] := by
  simp [Position.append, Endpoint.instructions, Function.comp_def]

namespace StageHistory

variable (H : StageHistory source Y B)
  (f : PacketFormula (d + 1) n m k) (adm : Stage.wellFormed Y B f)
  (ok : (H.packet f).isSome) (pos : ((H.packet f).get ok).Positive)
  (stored : Stage.canStore Y B f ok)

theorem absorb_path :
    (H.absorb f adm ok pos stored).endpoint.path =
      Position.append H.endpoint H.path (.absorb f) id
        (fun a => a + (Stage.store_tail Y B f ok H.ready stored).choose) := rfl

theorem absorb_instructions :
    (H.absorb f adm ok pos stored).endpoint.instructions =
      H.endpoint.instructions ++ [.absorb f] := by
  rw [Endpoint.instructions, absorb_path]
  exact Position.append_instructions (E := H.endpoint) (.absorb f) id
    (fun a => a + (Stage.store_tail Y B f ok H.ready stored).choose)

/-- Adding a slot does not change independent coordinates. The
clock is the actual tail cut out by the calculation.
Source: `04-calculus.tex:223–241`, `05-elimination.tex:48–58,687–705`. -/
def storeSegment : Segment H.endpoint H.endpoint (H.absorb f adm ok pos stored).endpoint where
  retention := Retention.identity H.endpoint
  clock := id
  initial := Or.inl ⟨rfl, HEq.rfl, rfl⟩
  earlier := (Endpoint.at_last_step (H.absorb_path f adm ok pos stored)).choose
  sameFlag := rfl
  sameFree := rfl
  changes := [.store f]
  expands := (H.absorb_instructions f adm ok pos stored).symm

theorem storeSegment_input : (H.storeSegment f adm ok pos stored).input = id := by
  funext x
  have eq := (Endpoint.at_last_step (H.absorb_path f adm ok pos stored)).choose_spec.1
  unfold Segment.input Segment.atStart
  erw [eq]
  exact Retention.identity_project H.endpoint _

theorem storeSegment_index :
    (H.storeSegment f adm ok pos stored).index =
      fun a => a + (Stage.store_tail Y B f ok H.ready stored).choose := by
  exact (Endpoint.at_last_step (H.absorb_path f adm ok pos stored)).choose_spec.2

theorem storeSegment_hits : (H.storeSegment f adm ok pos stored).Hits where
  slots := Nat.le_succ _
  analytic := by rw [H.storeSegment_input]; exact analyticOnNhd_id
  inside := by
    rw [H.storeSegment_input]
    exact fun _ hx => (Stage.store_restriction Y B f ok H.ready stored).real_subset hx
  current := by
    intro x hx i
    rw [H.storeSegment_input]
    exact congrFun (scale_on_cut (X := Y 0) (Z := Stage.store Y B f ok stored 0)
      (Stage.store_restriction Y B f ok H.ready stored) hx) i
  explicit := by intro x _ i; rw [H.storeSegment_input]; rfl
  values := by
    intro i x _
    rw [H.storeSegment_input]
    change Fin (d + 1) at i
    exact congrArg (fun Q => Q.value x)
      (Fin.snoc_castSucc (α := fun _ => RealPacketField Tag F n b) ((H.packet f).get ok) Y i)
  strict := by
    rw [H.storeSegment_index]
    exact fun _ _ h => Nat.add_lt_add_right h _
  exact_hit := by
    intro a
    rw [H.storeSegment_input, H.storeSegment_index]
    exact Stage.store_point Y B f ok H.ready stored a

theorem absorb_through (through : H.Through) : (H.absorb f adm ok pos stored).Through := by
  intro a
  change H.input ((Stage.storeAnchors Y B f ok H.ready stored).point a) = _
  exact through (a + (Stage.store_tail Y B f ok H.ready stored).choose)

#print axioms storeSegment_hits
#print axioms absorb_through

end StageHistory
end Hilbert16.CleanRoom
