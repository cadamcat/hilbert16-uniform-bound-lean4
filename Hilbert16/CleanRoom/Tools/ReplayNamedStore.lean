import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestPositive
import Hilbert16.CleanRoom.Calculus.RetestStoredRight
import Hilbert16.CleanRoom.Calculus.RetestStoredSeries
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.RetainedBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.Tools.ClosedFront
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedFrontStore
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ClosedStore
import Hilbert16.CleanRoom.Tools.EmbeddedFreeSteps
import Hilbert16.CleanRoom.Tools.EmbeddedMatchedStore
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionFreeStore
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetestAlongPrefix
import Hilbert16.CleanRoom.Tools.RetestBackgroundSeries
import Hilbert16.CleanRoom.Tools.RetestMatchedStoreOnNamedPrefix
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.RoomHistory
/-! # Replaying the next store on a named prefix

Source: `04-calculus.tex:223–241,1107–1137`, `05-elimination.tex:870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open private Hilbert16.CleanRoom.Retention.storeBoth from Hilbert16.CleanRoom.Calculus.RetestStoredSeries
open private Hilbert16.CleanRoom.Retention.newOnset from Hilbert16.CleanRoom.Calculus.RetestStoredSeries

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D J : Endpoint source} {p : Retention E D}

set_option maxHeartbeats 4500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected next store appends the two actual new names while
keeping the earlier input identities and retained reference values. -/
theorem replay_named_store [flag : Retention.StoreFlag] (calculus : Packages.FormulaPacketClosure source)
    (f : PacketFormula (E.d+1) E.n E.m E.k) (adm : Stage.wellFormed E.slots E.anchors f)
    (old : (E.history.packet f).isSome) (pos : ((E.history.packet f).get old).Positive)
    (can : Stage.canStore E.slots E.anchors f old)
    {t track : ℕ → ℕ} (ht : StrictMono t) :
    let tail := (E.history.storeSegment f adm old pos can).index
    ∀ (same : p.SameStage (tail ∘ t)) (passive : p.Passive)
    (embedded : p.EmbeddedFreeSteps (tail ∘ t))
    (before : p.MatchesAlongFree) (bg : p.BackgroundSeries)
    (hit : ∀ a, p.project (D.anchors.point a) = E.anchors.point (tail (t a)))
    (keep : p.KeepsAddedAt J track)
    (cuts : D.history.chain.cutsAdmit (fun x : Space D.k => x ∘ p.free ∈ E.field.core.freeDomain)),
    Reached source fun V => V.first = D.first ∧
      ∃ (out : Retention (E.history.absorb f adm old pos can).endpoint V) (w : ℕ → ℕ),
        StrictMono w ∧ out.sameInsertion p ∧ (∃ j, p.StepRecord out (.absorb f) j) ∧
        out.Passive ∧ out.SameStage (t ∘ w) ∧
        out.MatchesAlongFree ∧ out.BackgroundSeries ∧ out.EmbeddedFreeSteps (t ∘ w) ∧
        (∀ a, out.project (V.anchors.point a) = (E.history.absorb f adm old pos can).endpoint.anchors.point (t (w a))) ∧
        out.KeepsAddedAt J (track ∘ w) ∧
        V.history.chain.cutsAdmit (fun x : Space V.k =>
          x ∘ out.free ∈ (E.history.absorb f adm old pos can).endpoint.field.core.freeDomain) ∧
        p.ClosesTo out (tail ∘ t) (t ∘ w) ∧
        ∃ g : D.Earlier V, D.indexAt V g = w := by
  intro tail same passive embedded before bg hit keep cuts
  have chronology : p.Chronological (tail ∘ t) := ⟨same,passive,Or.inr (embedded.at_anchors same)⟩
  have admD := same.admissible f adm
  obtain ⟨new,_,_⟩ := (calculus.1 D).1 (p.raise f) admD
  let built := same.retested_positive f old pos new
  let V := (D.history.absorb (p.raise f) admD new built.1 built.2.1).endpoint
  let out := p.storeBoth same f adm old pos can new
  let w (a : ℕ) := a + p.newOnset same f old pos new
  have hw : StrictMono w := fun _ _ h => Nat.add_lt_add_right h _
  have clock : tail = fun a => a + (Stage.store_tail E.slots E.anchors f old E.history.ready can).choose :=
    E.history.storeSegment_index f adm old pos can
  have aligned : ∀ᶠ a in atTop, (tail ∘ t) (a + p.newOnset same f old pos new) =
      (t ∘ w) a + (Stage.store_tail E.slots E.anchors f old E.history.ready can).choose :=
    Eventually.of_forall fun a => congrFun clock (t (w a))
  obtain ⟨next,background⟩ := p.storeBoth_general_of_background chronology bg f adm old pos can new
    (ht.comp hw) aligned
  have stepMap := EmbeddedFreeSteps.storeBoth p f adm old pos can new same passive embedded aligned
  have comparison := MatchesAlongFree.absorb_named p before f adm admD old new pos built.1 can built.2.1
    out rfl rfl rfl
  have first := rightStored_first (D := D) (p.raise f) admD new built.1 built.2.1
  have oldNames (x : Fin (E.d+1)) : ∃ y : Fin (E.d+1+1), y.val = x.val ∧
      ((appendSlots p.slot) y).val = (p.slot x).val :=
    ⟨x.castSucc,rfl,by rw [appendSlots_cast]; rfl⟩
  have newNames (y : Fin (E.d+1+1)) (hy : E.d < y.val) :
      ((appendSlots p.slot) y).val = D.d + (y.val - E.d) := by
    have last : y = Fin.last (E.d+1) := Fin.ext (by have := y.isLt; simp only [Fin.val_last]; omega)
    subst last
    rw [appendSlots_last]
    simp
  refine V.reached _ ⟨first,out,w,hw,⟨HEq.rfl,HEq.rfl,passive,rfl⟩,
    ⟨.absorb (p.raise f),Or.inl ⟨f,rfl,rfl⟩,ActualStep.absorb D (p.raise f) admD new built.1 built.2.1,
      ⟨HEq.rfl,HEq.rfl,passive,rfl⟩,passive,oldNames,newNames,by
        intro o n
        have inE : E.inputAt (E.history.absorb f adm old pos can).endpoint o = id :=
          E.history.absorb_inputAt f adm old pos can o
        have inD : D.inputAt V n = id := D.history.absorb_inputAt (p.raise f) admD new built.1 built.2.1 n
        rw [inE,inD]
        exact fun _ => Eventually.of_forall fun _ _ => Eventually.of_forall fun x => rfl⟩,
    passive,next.1,comparison,background,stepMap,?_,?_,?_,?_,?_⟩
  · intro a
    change p.project (D.anchors.point (w a)) = E.anchors.point
      (t (w a) + (Stage.store_tail E.slots E.anchors f old E.history.ready can).choose)
    rw [← congrFun clock (t (w a))]
    exact hit (w a)
  · intro a
    exact keep (w a)
  · let Q := (E.history.absorb f adm old pos can).endpoint
    change D.history.chain.cutsAdmit (fun x : Space D.k => x ∘ p.free ∈ Q.field.core.freeDomain)
    refine D.history.chain.cutsAdmit_mono cuts (fun x hx => ?_)
    let y : Space (E.n+E.k) := Fin.append E.b (x ∘ p.free)
    have ordinary : Q.field.ordinaryInput y = E.b := funext fun _ => Fin.append_left _ _ _
    have free : Q.field.freeInput y = x ∘ p.free := funext fun _ => Fin.append_right _ _ _
    have here : y ∈ Q.field.core.realDomain := by
      apply (Q.field.core.real_domain_product y).mpr
      change Q.field.ordinaryInput y ∈ Q.field.core.ordinaryDomain ∧
        Q.field.freeInput y ∈ Q.field.core.freeDomain
      rw [ordinary,free]
      exact ⟨Q.field.core.ordinary_contains,hx⟩
    have oldRoom := (Stage.store_restriction E.slots E.anchors f old E.history.ready can).real_subset here
    have oldFree := ((E.field.core.real_domain_product y).mp oldRoom).2
    change (fun j => y (Fin.natAdd E.n j)) ∈ _ at oldFree
    rwa [show (fun j => y (Fin.natAdd E.n j)) = x ∘ p.free from free] at oldFree

  · refine ⟨fun _ closed => ?_, fun _ closed => ?_⟩
    · exact closed.advance (E.history.storeSegment f adm old pos can).earlier
        (D.history.storeSegment (p.raise f) admD new built.1 built.2.1).earlier
        ⟨HEq.rfl,HEq.rfl,passive,rfl⟩ next.1 passive comparison (fun _ => FrontRoomAt.absorbed out)
        (fun pairs c r nm => ClosedPairs.storeBoth p f adm old pos can new same passive pairs c r nm aligned)
    · exact closed.advance (E.history.storeSegment f adm old pos can).earlier
        (D.history.storeSegment (p.raise f) admD new built.1 built.2.1).earlier
        ⟨HEq.rfl,HEq.rfl,passive,rfl⟩ next.1 passive comparison (fun _ => FrontRoomAt.absorbed out)
        (fun pairs c r nm => ClosedPairsFront.storeBoth p f adm old pos can new same passive pairs c r nm aligned)
  · let g := (D.history.storeSegment (p.raise f) admD new built.1 built.2.1).earlier
    exact ⟨g,D.history.absorb_indexAt (p.raise f) admD new built.1 built.2.1 g⟩

#print axioms replay_named_store

end Hilbert16.CleanRoom.Retention
