import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.Tools.CompletedHistoryMove
import Hilbert16.CleanRoom.Tools.FreshPrimitiveStore
import Hilbert16.CleanRoom.Tools.SelectedHistoryIdentity
import Hilbert16.CleanRoom.Tools.StageCommonAlong
import Hilbert16.CleanRoom.Tools.StageCommonAlongSteps
/-! # Exact sampled references of a fresh corresponding calculation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Endpoint

/-- The fresh field list has the same independent coordinates and
flag, but may have distinct tags and independently tested rooms.
Its actual reference points, root clock, and common real comparison
are prescribed. -/
def ComparedFieldsAt (U V : Endpoint source) (x : ℕ → Space (U.n+U.k)) (t : ℕ → ℕ) : Prop :=
  ∃ (Tag' : Type) (Z : Fin (U.d+1) → RealPacketField Tag' U.F U.n U.b)
    (B' : PacketRegimeWitness (Z 0).core) (H' : StageHistory source Z B'),
    H'.endpoint = V ∧ H'.oldFree = U.oldFree ∧ B'.point = x ∧ V.index = U.index ∘ t ∧
      Stage.CommonAlong U.slots Z

/-- A corresponding actual step with the same literal instruction
and the same total input map, on a cofinal selection of the
prescribed output reference points. -/
def ComparedStep (U V : Endpoint source) (i : Instruction) : Prop :=
  ∀ (h : U.Earlier V) (t : ℕ → ℕ) (W : PacketRegimeWitness V.field.core)
    (W₀ : PacketRegimeWitness U.field.core) (read : W₀.point = U.inputAt V h ∘ W.point) (U' : Endpoint source),
    ComparedFieldsAt U U' W₀.point (U.indexAt V h ∘ t) →
    ∃ (V' : Endpoint source) (g : U'.Earlier V') (v : ℕ → ℕ), StrictMono v ∧
      ComparedFieldsAt V V' (W.point ∘ v) (t ∘ v) ∧ V'.instructions = U'.instructions ++ [i] ∧
      HEq (U'.inputAt V' g) (U.inputAt V h) ∧ U'.indexAt V' g = v

end Endpoint

namespace StageHistory

variable {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d+1) → RealPacketField Tag G N c} {B : PacketRegimeWitness (Y 0).core}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The fresh corresponding store has the actual old completed
reference points on its own selected tail. It stores the identical
formula, has the identity input map and preserves the common real
comparison at the corresponding field list. -/
theorem compared_store (H : StageHistory source Y B) (calculus : Packages.FormulaPacketClosure source)
    (f : PacketFormula (d+1) N M K) (adm : Stage.wellFormed Y B f)
    (ok : (H.packet f).isSome) (pos : ((H.packet f).get ok).Positive)
    (can : Stage.canStore Y B f ok) :
    Endpoint.ComparedStep H.endpoint (H.absorb f adm ok pos can).endpoint (.absorb f) := by
  intro h t W W₀ read U' replay
  obtain ⟨Tag',Z,B',H',rfl,free,points,clock,common⟩ := replay
  let E := H.absorb f adm ok pos can
  have pEq : W₀.point = W.point := by
    change W₀.point = H.endpoint.inputAt E.endpoint h ∘ W.point at read
    rwa [H.absorb_inputAt f adm ok pos can h,Function.id_comp] at read
  have select : B'.point = W₀.point ∘ id := by rwa [Function.comp_id]
  obtain ⟨r,hr,room⟩ := common.anchor_ball W₀ B' select
  have cmp : ∃ r : ℝ, 0 < r ∧ ∀ᶠ q in atTop, ∀ t ∈ Metric.ball c r,
      ∀ᶠ x in 𝓝 (Fin.append t (fun j => B'.point q (Fin.natAdd N j))),
        (∀ i, (Y i).value x = (Z i).value x) ∧ (Y 0).scale x = (Z 0).scale x :=
    ⟨r,hr,room⟩
  obtain ⟨adm',ok',pos',can',_⟩ := H.store_on_common_room H' calculus W₀ strictMono_id select cmp f adm ok pos
  let E' := H'.absorb f adm' ok' pos' can'
  let N₁ := (Stage.store_tail Z B' f ok' H'.ready can').choose
  let v (a : ℕ) := a+N₁
  have hv : StrictMono v := fun _ _ h => Nat.add_lt_add_right h _
  let g := (Endpoint.at_last_step (H'.absorb_path f adm' ok' pos' can')).choose
  have tick : H'.endpoint.indexAt E'.endpoint g = v := H'.absorb_indexAt f adm' ok' pos' can' g
  have ref : E.endpoint.ComparedFieldsAt E'.endpoint (W.point ∘ v) (t ∘ v) := by
    refine ⟨Tag',Stage.store Z B' f ok' can',E'.endpoint.anchors,E',rfl,free,?_,?_,?_⟩
    · change B'.point ∘ v = W.point ∘ v
      rw [points,pEq]
    · exact Endpoint.selected_step_clock h g t v clock tick
    · exact H.store_common_along H' common f adm ok pos can adm' ok' pos' can'
  refine ⟨E'.endpoint,g,v,hv,ref,H'.absorb_instructions f adm' ok' pos' can',?_,tick⟩
  rw [H'.absorb_inputAt f adm' ok' pos' can' g,H.absorb_inputAt f adm ok pos can h]

#print axioms compared_store

end StageHistory
end Hilbert16.CleanRoom
