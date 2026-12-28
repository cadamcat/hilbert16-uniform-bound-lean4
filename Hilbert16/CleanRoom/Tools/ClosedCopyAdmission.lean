import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.ResidualPartials
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ComparedHistorySolve
import Hilbert16.CleanRoom.Tools.ComparedHistoryStore
import Hilbert16.CleanRoom.Tools.CompletedChangeStages
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.CompletedReferenceValidChange
import Hilbert16.CleanRoom.Tools.CompletedSameFieldsComparison
import Hilbert16.CleanRoom.Tools.PhysicalPairedAdmission
import Hilbert16.CleanRoom.Tools.PhysicalPairedPromotionAdmission
import Hilbert16.CleanRoom.Tools.PhysicalPairedValidChange
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.Retest.PrefixSupport
/-! # The admission of a copy of a calculation with the same fields

A calculation copied on a start with the same fields and tracking anchors keeps
every change admission. Only one fact of the original calculation is read beyond
its own admission: at a first promotion with a free residual, the background
partials of the dependent nodes in the residual direction vanish along the
regimes of its stage.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:100–131,233–269,383–401`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X X' I I' E E' : Endpoint source}

/-- At every promotion of structural index zero with a free residual, the
background partials of the dependent nodes in the residual direction vanish
along every regime of the stage before it.
Source: `05-elimination.tex:100–131,233–269`. -/
def FreeResidualsFixed (B : Segment X I E) : Prop :=
  ∀ (j d l : ℕ) (b₀ : Space l) (p : Promotion l I.m I.k) (v : Option (PacketFormula d (l+1) I.m I.k)),
    B.changes[j]? = some (.promotion d b₀ p v) → B.structuralIndex j = 0 →
    ∀ ξ : Fin ((B.stage j).n+(B.stage j).k), HEq ξ p.directSlot → (∃ i, p.residual = .free i) →
    ∀ W : PacketRegimeWitness (B.stage j).field.core, ∀ᶠ a in atTop, ∀ i, i ∉ range (B.stage j).F.freeNode →
      Target.backgroundPartial (B.stage j).field.core (W.point a) (Pi.single ξ 1) i = 0

variable {B : Segment X I E} {C : Segment X' I' E'}

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A copy with the same fields and tracking anchors keeps every change
admission, given the vanishing free residual partials of the original. An actual
new center-scale witness is required at scaling changes.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:100–131,233–269,383–401`. -/
theorem valid_on_copied_references (fixed : B.FreeResidualsFixed)
    (valid : ∀ j c, B.changes[j]? = some c → B.validChange j c)
    (calculus : Packages.FormulaPacketClosure source)
    {q : ℕ → ℕ} (physical : X.SelectedFields X' q)
    {x : ℕ → Space (I.n+I.k)} {t : ℕ → ℕ} (ref : I.FieldsAt I' x t)
    (changes : HEq C.changes B.changes)
    (node : HEq C.retention.node B.retention.node)
    (free : HEq C.retention.free B.retention.free)
    (position : HEq C.retention.position B.retention.position)
    (stages : ∀ j ≤ (E.instructions.drop I.path.length).length, ∃ s : ℕ → ℕ, StrictMono s ∧
        (E.atStep (I.path.length+j)).FieldsAt (E'.atStep (I'.path.length+j))
          ((E.atStep (I.path.length+j)).inputAt E (E.atStep_earlier _) ∘ E.anchors.point ∘ s)
          ((E.atStep (I.path.length+j)).indexAt E (E.atStep_earlier _) ∘ s) ∧
          ∃ (old : I.Earlier (E.atStep (I.path.length+j))) (new : I'.Earlier (E'.atStep (I'.path.length+j))),
            HEq (I'.inputAt _ new) (I.inputAt _ old))
    (scale : ∀ j d l (b : Space l) (u : Space 1) (γ : Space I'.m) (strict : 0 < exponentOfCoordinates I'.m γ)
      p positive (v : Option (PacketFormula d (l+1) I'.m I'.k)),
      C.changes[j]? = some (.scaling d b u γ strict p positive v) →
      C.ReferenceAdmission j (.scaling d b u γ strict p positive v)) :
    ∀ j c, C.changes[j]? = some c → C.validChange j c := by
  have grouped := completed_same_change_stages_tracking ref changes stages
  have literal := completed_change_stages ref changes stages
  have initial := ref
  obtain ⟨BI,HI,rfl,_,_,_⟩ := initial
  have list := eq_of_heq changes
  have priorList : HEq (C.changes.take B.changes.length) B.changes := by
    rw [list]
    exact heq_of_eq (show B.changes.take B.changes.length = B.changes by simp)
  intro j c read
  have readOld : B.changes[j]? = some c := by rwa [list] at read
  have bound : j ≤ B.changes.length := (List.getElem?_eq_some_iff.mp readOld).1.le
  obtain ⟨y,u,cmp,regime,strict,track,_⟩ := grouped j bound
  obtain ⟨y₀,u₀,sameFields,_,_,_⟩ := literal j bound
  have room : ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ a in atTop, ∀ x ∈ (C.stage j).field.core.realDomain,
      dist x ((C.stage j).anchors.point a) < ρ → cast cmp.space_eq x ∈ (B.stage j).field.core.realDomain := by
    have same := sameFields.common_room
    exact same
  have adm : C.ReferenceAdmission j c := by
    cases c <;> try exact True.intro
    case scaling d b u ν strict l positive v => exact scale j d _ b u ν strict l positive v (by rwa [list])
    case promotion d b p v =>
      by_cases first : B.structuralIndex j = 0
      · have zero (ξ : Fin ((B.stage j).n+(B.stage j).k)) (slot : HEq ξ p.directSlot)
            (freeCase : ∃ i, p.residual = .free i) :
            ∀ᶠ a in atTop, ∀ i, i ∉ range (B.stage j).F.freeNode →
              Target.backgroundPartial (B.stage j).field.core (y a) (Pi.single ξ 1) i = 0 := by
          obtain ⟨W, eq⟩ := regime
          have along := fixed j d _ b p v readOld first ξ slot freeCase W
          rwa [eq] at along
        exact referenceAdmission_promotion_on_paired j physical readOld (valid j _ readOld) HEq.rfl HEq.rfl
          calculus ref.compared priorList node free cmp regime strict track zero room
      · have listTake : C.changes.take j = B.changes.take j := by
          have eq := congrArg (List.take j) (eq_of_heq priorList)
          rwa [List.take_take, Nat.min_eq_left bound] at eq
        intro w ξ z eqWidth eqξ eqz regular atFirst
        apply False.elim
        apply first
        unfold structuralIndex at atFirst ⊢
        rwa [listTake] at atFirst
  exact validChange_on_paired_fields j physical (valid j c readOld) HEq.rfl bound calculus ref.compared priorList
    position cmp regime adm

#print axioms valid_on_copied_references

end Hilbert16.CleanRoom.Segment
