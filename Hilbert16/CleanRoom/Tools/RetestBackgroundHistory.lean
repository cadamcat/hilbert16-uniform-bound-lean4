import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionMovePair
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionScalarCounts
import Hilbert16.CleanRoom.Tools.RestrictionStageInduction
import Hilbert16.CleanRoom.Tools.RetestBackgroundBase
import Hilbert16.CleanRoom.Tools.RetestBackgroundSeries
import Hilbert16.CleanRoom.Tools.RetestMoveOrdinaryMap
import Hilbert16.CleanRoom.Tools.RetestMovedBackgrounds
import Hilbert16.CleanRoom.Transport
import Hilbert16.CleanRoom.WidthSlots
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Background coefficients through the actual matched history -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

private def motion : Instruction → Prop
  | .affine .. => True
  | .passive .. => True
  | .restrict .. => True
  | _ => False

private theorem move_motion {n l : ℕ} {b : Space n} {c : Space l} (M : Move b c) :
    motion M.instruction := by cases M <;> trivial

private theorem same_motion {E D : Endpoint source} (p : Retention E D) {i j : Instruction}
    (h : p.step i j) : motion i ↔ motion j := by
  rcases h with ⟨_,rfl,rfl⟩ | ⟨_,_,_,_,rfl,rfl,_⟩ | ⟨_,_,rfl,rfl⟩ |
    ⟨_,_,_,_,rfl,rfl,_⟩ | ⟨_,_,_,_,_,_,_,_,_,rfl,rfl,_⟩ |
    ⟨_,_,_,_,rfl,rfl,_,_⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl

open private Hilbert16.CleanRoom.Retention.narrow from Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing

/-- The selected implicit background substitution retains the formal
background coefficients whenever the actual input series are retained. -/
def ImplicitBackgroundSeries (source : RootCertificate P A) : Prop :=
  ∀ {U V U' V' : Endpoint source} {i j : Instruction}
    (p : Retention U V) (out : Retention U' V') (s : ℕ → ℕ),
    p.SameStage s → p.Passive → p.sameInsertion out → ActualStep U U' i →
    ActualStep V V' j → p.step i j → i.solves → p.BackgroundSeries → U.d = V.d → out.BackgroundSeries

set_option maxHeartbeats 5000000 in
set_option backward.isDefEq.respectTransparency false in
/-- All operations other than implicit substitution already transport
the retained background coefficients by their actual chart maps. -/
theorem adjacent_backgroundSeries (solve : ImplicitBackgroundSeries source)
    {U V U' V' : Endpoint source} {i j : Instruction}
    (p : Retention U V) (out : Retention U' V') (s : ℕ → ℕ)
    (stage : p.SameStage s) (hp : p.Passive) (ins : p.sameInsertion out) (count : U.d = V.d)
    (left : ActualStep U U' i) (right : ActualStep V V' j) (step : p.step i j)
    (bg : p.BackgroundSeries) : out.BackgroundSeries := by
  by_cases solved : i.solves
  · exact solve p out s stage hp ins left right step solved bg count
  have move := same_motion p step
  cases left <;> cases right
  all_goals try (simp only [move_motion] at move)
  all_goals try (simp [motion] at move)
  all_goals try (simp [Retention.step] at step)
  case absorb.absorb =>
    rename_i fE admE okE posE canE fD admD okD posD canD
    subst fD
    let ret : Retention (U.history.absorb fE admE okE posE canE).endpoint
        (V.history.absorb (p.raise fE) admD okD posD canD).endpoint :=
      ⟨p.node,p.free,p.ordinary,appendSlots p.slot,p.appendSlots_zero,p.base,p.original,
        p.oldFree,p.freeNode,p.dependent,p.coefficients,p.unused⟩
    have same : out = ret := eq_of_embeddings (eq_of_heq ins.1) (eq_of_heq ins.2.1)
      (by ext i; exact (ins.2.2.1.1 i).trans (hp.1 i).symm) (congrArg Nat.succ count)
    rw [same]
    intro i dep sign
    have readE := (Stage.store_restriction U.slots U.anchors fE okE U.history.ready canE).backgroundAtlas
    have readD := (Stage.store_restriction V.slots V.anchors (p.raise fE) okD V.history.ready canD).backgroundAtlas
    change (((Stage.store V.slots V.anchors (p.raise fE) okD canD 0).core.backgroundAtlas (p.node i)).tree.array sign).toHahnSeries =
      p.reindexSeries (((Stage.store U.slots U.anchors fE okE canE 0).core.backgroundAtlas i).tree.array sign).toHahnSeries
    rw [readD,readE]
    exact bg i dep sign
  case move.move =>
    rename_i l c M okE pointsE l' c' N okD pointsD
    let ret := p.moved M N okE okD pointsE pointsD out.ordinary out.base
    have same : out = ret := eq_of_embeddings (eq_of_heq ins.1) (eq_of_heq ins.2.1) rfl count
    have after : ret.Passive := same ▸ ins.2.2.1
    have action : p.step M.instruction N.instruction := by simpa [Retention.step] using step
    have maps := moved_map p M N okE okD pointsE pointsD out.ordinary out.base hp after action
    rw [same]
    exact p.moved_backgroundSeries M N okE okD pointsE pointsD out.ordinary out.base bg
      N.ordinary_tendsto (p.moved_ordinaryMap M N okE okD pointsE pointsD out.ordinary out.base maps)
  case solve.solve => exact (solved True.intro).elim
  case adjust.adjust =>
    rename_i offE smallE fixedE okE offD smallD fixedD okD
    let ret := p.adjustCoordinates smallE smallD fixedE fixedD okE okD
    have same : out = ret := eq_of_embeddings (eq_of_heq ins.1) (eq_of_heq ins.2.1)
      (by ext i; exact (ins.2.2.1.1 i).trans (hp.1 i).symm) count
    rw [same]
    exact bg
  case narrow.narrow =>
    rename_i UE WE cutE ptsE UD WD cutD ptsD
    let ret := p.narrow cutE cutD ptsE ptsD
    have same : out = ret := eq_of_embeddings (eq_of_heq ins.1) (eq_of_heq ins.2.1)
      (by ext i; exact (ins.2.2.1.1 i).trans (hp.1 i).symm) count
    rw [same]
    exact bg
  case select.select =>
    rename_i sE strictE sD strictD
    let ret := p.selectAnchors strictE strictD
    have same : out = ret := eq_of_embeddings (eq_of_heq ins.1) (eq_of_heq ins.2.1)
      (by ext i; exact (ins.2.2.1.1 i).trans (hp.1 i).symm) count
    rw [same]
    exact bg

/-- The same finite position induction as for the retained real maps
transports the background series from the primitive chart. -/
theorem chronological.backgroundSeries_of_implicit {E D : Endpoint source} {p : Retention E D}
    {sub : ℕ → ℕ} (chron : p.chronological sub) (solve : ImplicitBackgroundSeries source) : p.BackgroundSeries := by
  have total := chron.count
  obtain ⟨stage,pass,skip,bound,selected,steps⟩ := chron
  have receipts : p.StageReceipts skip := by
    apply List.Forall₂.imp _ steps
    rintro old new ⟨q,t,stage,ins,step,_,_⟩
    exact ⟨q,t,stage,ins,step⟩
  have len : D.path.length = E.path.length + skip := by
    have eq := steps.length_eq
    rw [List.length_drop] at eq
    by_cases hs : skip ≤ D.path.length
    · omega
    · have hskip : skip = 1 := by omega
      have first := selected hskip
      have lt := (List.getElem?_eq_some_iff.mp first).choose
      simp [Endpoint.instructions] at lt
      omega
  have base : ∀ q : Retention (E.atStep 0) (D.atStep (0+skip)), p.sameInsertion q → q.BackgroundSeries := by
    intro q keep
    have h := initial_ordinaryBackgrounds (E := E) (D := D) bound selected
    by_cases empty : E.path.length = 0
    · have sameE : E.atStep 0 = E := by rw [← empty,E.atStep_length]
      have sameD : D.atStep (0+skip) = D := by
        have hlen : 0+skip = D.path.length := by omega
        rw [hlen,D.atStep_length]
      have old : E.OrdinaryBackgrounds := sameE ▸ h.1
      have new : D.OrdinaryBackgrounds := by rw [← sameD,Nat.zero_add]; exact h.2
      have result := p.backgroundSeries_of_ordinary stage old new
      revert q keep
      rw [sameE,sameD]
      intro q keep
      rw [← eq_of_sameInsertion pass keep total]
      exact result
    · obtain ⟨g,s,i,j,st,ins,_,_,_⟩ := receipts.adjacent (by omega : 0 < E.path.length)
      have same : g.sameInsertion q := ⟨keep.1.trans ins.1.symm,keep.2.1.trans ins.2.1.symm,
        keep.2.2.1,keep.2.2.2.trans ins.2.2.2.symm⟩
      rw [← eq_of_sameInsertion ins.2.2.1 same (initial_slot_count E D bound selected)]
      exact g.backgroundSeries_of_ordinary st h.1 (by simpa only [Nat.zero_add] using h.2)
  have counts := receipts.count_at bound selected
  have all : ∀ a ≤ E.path.length, ∀ q : Retention (E.atStep a) (D.atStep (a+skip)),
      p.sameInsertion q → q.BackgroundSeries := by
    intro a
    induction a with
    | zero => intro _ q ins; exact base q ins
    | succ a ih =>
      intro ha q ins
      obtain ⟨g,s,i,j,stage,keep,step,old,new⟩ := receipts.adjacent (by omega : a < E.path.length)
      have compare := ih (by omega) g keep
      have same : g.sameInsertion q :=
        ⟨ins.1.trans keep.1.symm,ins.2.1.trans keep.2.1.symm,ins.2.2.1,
          ins.2.2.2.trans keep.2.2.2.symm⟩
      exact adjacent_backgroundSeries solve g q s stage keep.2.2.1 same (counts a) old new step compare
  have final := all E.path.length le_rfl
  rw [← len,E.atStep_length,D.atStep_length] at final
  exact final p ⟨HEq.rfl,HEq.rfl,pass,rfl⟩

#print axioms adjacent_backgroundSeries
#print axioms chronological.backgroundSeries_of_implicit

end Hilbert16.CleanRoom.Retention
