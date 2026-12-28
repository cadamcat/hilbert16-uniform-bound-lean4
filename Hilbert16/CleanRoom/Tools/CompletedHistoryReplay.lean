import Hilbert16.Blueprint.Elimination.PacketCharts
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
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.Tools.CompletedPullbackRegimes
import Hilbert16.CleanRoom.Tools.RegimeIndependentAdmissibility
import Hilbert16.CleanRoom.Tools.RegimeIndependentCalculation
import Hilbert16.CleanRoom.Tools.RegimeIndependentStore
import Hilbert16.CleanRoom.Tools.SelectedHistoryIdentity
import Hilbert16.CleanRoom.Tools.SelectedHistorySuffix
/-! # Replaying at the completed reference points -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace Endpoint

/-- The same literal fields and original free embedding, at a
prescribed admitted point sequence and its given root clock. -/
def FieldsAt (U V : Endpoint source) (x : ℕ → Space (U.n+U.k)) (t : ℕ → ℕ) : Prop :=
  ∃ (B' : PacketRegimeWitness U.field.core) (H' : StageHistory source U.slots B'),
    H'.endpoint = V ∧ H'.oldFree = U.oldFree ∧ B'.point = x ∧ V.index = U.index ∘ t

/-- The new start hits the actual pullback of a prescribed regime on
the old output fields. The replay performs the same instruction and
uses its same input map, with exact new output points on a further
selection. -/
def CompletedStep (U V : Endpoint source) (i : Instruction) : Prop :=
  ∀ (h : U.Earlier V) (t : ℕ → ℕ) (B : PacketRegimeWitness V.field.core) (U' : Endpoint source),
    FieldsAt U U' (U.inputAt V h ∘ B.point) (U.indexAt V h ∘ t) →
    ∃ (V' : Endpoint source) (g : U'.Earlier V') (v : ℕ → ℕ), StrictMono v ∧
      FieldsAt V V' (B.point ∘ v) (t ∘ v) ∧ V'.instructions = U'.instructions ++ [i] ∧
      HEq (U'.inputAt V' g) (U.inputAt V h) ∧ U'.indexAt V' g = v

variable {U V : Endpoint source}

theorem FieldsAt.space_eq {x : ℕ → Space (U.n+U.k)} {t : ℕ → ℕ} (h : U.FieldsAt V x t) :
    Space (U.n+U.k) = Space (V.n+V.k) := by
  obtain ⟨_,H,rfl,_,_,_⟩ := h
  rfl

end Endpoint

namespace StageHistory

variable {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y Z : Fin (d+1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core} {B' : PacketRegimeWitness (Z 0).core}

/-- Record a same-field continuation at its prescribed sequence. -/
theorem fieldsAt (H : StageHistory source Y B) (H' : StageHistory source Z B')
    (fields : Z = Y) (free : H'.oldFree = H.oldFree) (x : ℕ → Space (N+K)) (t : ℕ → ℕ)
    (points : B'.point = x) (clock : H'.endpoint.index = H.endpoint.index ∘ t) :
    H.endpoint.FieldsAt H'.endpoint x t := by
  subst Z
  exact ⟨B',H',rfl,free,points,clock⟩

set_option backward.isDefEq.respectTransparency false in
/-- Store the same result at the actual pulled completed reference.
The admissible raw arguments remain admissible on its regime. -/
theorem completed_store (H : StageHistory source Y B) (calculus : Packages.FormulaPacketClosure source)
    (f : PacketFormula (d+1) N M K) (adm : Stage.wellFormed Y B f)
    (ok : (H.packet f).isSome) (pos : ((H.packet f).get ok).Positive)
    (can : Stage.canStore Y B f ok) :
    Endpoint.CompletedStep H.endpoint (H.absorb f adm ok pos can).endpoint (.absorb f) := by
  intro h t W U' replay
  obtain ⟨B',H',rfl,free,points,clock⟩ := replay
  let E := H.absorb f adm ok pos can
  have pEq : B'.point = W.point := by
    change B'.point = H.endpoint.inputAt E.endpoint h ∘ W.point at points
    rwa [H.absorb_inputAt f adm ok pos can h,Function.id_comp] at points
  have adm' : Stage.wellFormed Y B' f := H.admissible_reanchor calculus B' f adm
  have ok' : (H'.packet f).isSome := by
    change (f.interpret Y B').isSome
    rw [← PacketFormula.interpret_regime_irrel Y B B' f]
    exact ok
  have pos' : ((H'.packet f).get ok').Positive := by
    change ((f.interpret Y B').get ok').Positive
    rw [← Stage.interpreted_regime_irrel Y B B' f ok ok']
    exact pos
  let can' := (Stage.canStore_regime_irrel Y B B' f ok ok').mp can
  let E' := H'.absorb f adm' ok' pos' can'
  let N₁ := (Stage.store_tail Y B' f ok' H'.ready can').choose
  let v (a : ℕ) := a+N₁
  have hv : StrictMono v := fun _ _ h => Nat.add_lt_add_right h _
  let g := (Endpoint.at_last_step (H'.absorb_path f adm' ok' pos' can')).choose
  have gIdx : H'.endpoint.indexAt E'.endpoint g = v := H'.absorb_indexAt f adm' ok' pos' can' g
  refine ⟨E'.endpoint,g,v,hv,?_,H'.absorb_instructions f adm' ok' pos' can',?_,gIdx⟩
  · apply fieldsAt E E' (Stage.store_regime_irrel Y B' B f ok' ok can' can) free (W.point ∘ v) (t ∘ v)
    · funext q
      change B'.point (v q) = W.point (v q)
      rw [pEq]
    · exact Endpoint.selected_step_clock h g t v clock gIdx
  · rw [H'.absorb_inputAt f adm' ok' pos' can' g,H.absorb_inputAt f adm ok pos can h]

end StageHistory

#print axioms StageHistory.fieldsAt
#print axioms StageHistory.completed_store

end Hilbert16.CleanRoom
