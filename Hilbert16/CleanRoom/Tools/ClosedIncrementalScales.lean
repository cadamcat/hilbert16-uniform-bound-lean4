import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.ClosedFreeResiduals
import Hilbert16.CleanRoom.Tools.ClosedLiftParent
import Hilbert16.CleanRoom.Tools.ClosedSectionParent
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.MemberSectionParents
import Hilbert16.CleanRoom.Tools.PromotionCorrectionFields
import Hilbert16.CleanRoom.Tools.PromotionIncrementalPhysicalScales
import Hilbert16.CleanRoom.Tools.PromotionPhysicalPoints
import Hilbert16.CleanRoom.Tools.PromotionPhysicalRetainedScales
import Hilbert16.CleanRoom.Tools.PromotionSectionParentUnique
import Hilbert16.CleanRoom.Tools.PromotionSectionReconstruction
import Hilbert16.CleanRoom.Tools.RealizationSelectTail
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.StageStart
/-! # The retained physical scales over a closed realization

The parent before the zero section of a chart is paired with the parent before
the zero section of a realization of it by a strict closed comparison, when the
realization is a strict closed start without quiet stores and its chart ends
with selections after its last restriction. The retained scale identities of
the comparison refer to the actual physical parents, and every operation of the
new parent keeps the inserted ordinary block.
Source: `04-calculus.tex:1121–1137`, `05-elimination.tex:383–401,838–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {I J U K U' K' G D G' D' : Endpoint source} (p : Retention I J) {s : ℕ → ℕ}

private theorem read_scale' {U G : Endpoint source} (same : U.SameCalculatedFields G)
    {x : Space (U.n+U.k)} {y : Space (G.n+G.k)} (points : HEq y x)
    (i : Fin U.m) (j : Fin G.m) (eq : i.val = j.val) :
    G.field.scale y j = U.field.scale x i := by
  obtain ⟨_,_,rfl⟩ := same
  have point : y = x := eq_of_heq points
  rw [point,← Fin.ext eq]
  rfl

/-- Every operation of the new chart of a closed start keeps the inserted
ordinary block. -/
theorem Closed.keeps {X D : Endpoint source} {q : Retention X D} {t : ℕ → ℕ} {strict : Bool}
    (h : q.Closed t strict) : ∀ y ∈ D.path, KeepsFirst (D.n - X.n) y.instruction := by
  cases h with
  | unchanged _ =>
    intro y _
    rw [Nat.sub_self]
    cases y.instruction <;> simp [KeepsFirst]
  | stage _ pairs => exact pairs.keeps

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5500000 in
/-- The parent before the zero section of the realization is the actual
earlier parent of the physical member; the retained scales of the strict closed
comparison of the parents compare the selected physical points exactly. -/
theorem closed_incremental_physical_scales (closed : p.Closed s) (quiet : p.NoQuietStores)
    (tailJ : Instruction.SelectTail I.instructions → Instruction.SelectTail J.instructions)
    (old : SectionOf U K) (pick : K.Earlier I) (tail : List Instruction)
    (steps : I.instructions = K.instructions ++ tail) (only : ∀ i ∈ tail, i = .select)
    (new : SectionOf U' K') (pick' : K'.Earlier J) (tail' : List Instruction)
    (steps' : J.instructions = K'.instructions ++ tail') (only' : ∀ i ∈ tail', i = .select)
    (physicalOld : SectionOf G D) (sameOld : U.SameCalculatedFields G)
    (physicalNew : SectionOf G' D') (sameNew : U'.SameCalculatedFields G')
    {v a u : ℕ → ℕ} (hv : StrictMono v) (ha : StrictMono a) (hu : StrictMono u)
    (oldFields : I.SelectedFields D v) (newFields : J.SelectedFields D' u)
    (clock : v ∘ a = s ∘ u)
    {w : ℕ → ℝ} (small : Tendsto w atTop (𝓝 0))
    (oldWidth : ∀ i, G.anchors.point i physicalOld.transverseIndex = w i)
    (newWidth : ∀ i, G'.anchors.point i physicalNew.transverseIndex = w (a i)) :
    ∃ (q : Retention U U') (t : ℕ → ℕ), q.Closed t ∧ U.d = U'.d ∧ p.sameInsertion q ∧
      (∀ y ∈ U'.path, KeepsFirst (U'.n - U.n) y.instruction) ∧
      ∀ᶠ i in atTop, ∀ (z : Fin U.m) (oldNode : Fin G.m) (newNode : Fin G'.m),
        oldNode.val = z.val → newNode.val = (q.node z).val →
        G'.field.scale (G'.anchors.point i) newNode = G.field.scale (G.anchors.point (a i)) oldNode := by
  obtain ⟨N,L,before,q,t,sec,qclosed,ins,_,names,pos,matchClock,_,rest,restSteps,restFront⟩ :=
    closed.parent_before_section quiet old pick tail steps only
  have tailI : Instruction.SelectTail I.instructions :=
    ⟨U.instructions, tail, K.n, by rw [steps, old.2.2.2.2], only⟩
  have restOnly : ∀ i ∈ rest, i = .select :=
    (tailJ tailI).rest_selects (pre := N.instructions) (l := L.n) (by rw [restSteps, sec.2.2.2.2]) restFront
  obtain ⟨sameParent,sameSection⟩ := sec.selected_parent_unique new before pick' rest tail' restSteps steps' restOnly only'
  subst N
  subst L
  let iOld := U.indexAt I (old.2.2.2.1.trans pick) ∘ v ∘ a
  let iNew := U'.indexAt J (new.2.2.2.1.trans pick') ∘ u
  have hOld : StrictMono iOld := (Endpoint.indexAt_strictMono _).comp (hv.comp ha)
  have hNew : StrictMono iNew := (Endpoint.indexAt_strictMono _).comp hu
  have sync : ∀ᶠ i in atTop, t (iNew i) = iOld i := by
    filter_upwards [hu.tendsto_atTop.eventually matchClock] with i hi
    have read := congrFun clock i
    change v (a i) = s (u i) at read
    change t (U'.indexAt J (new.2.2.2.1.trans pick') (u i)) =
      U.indexAt I (old.2.2.2.1.trans pick) (s (u i)) at hi
    exact hi.trans (congrArg (U.indexAt I (old.2.2.2.1.trans pick)) read.symm)
  let j := Fin.cast old.1.symm (Fin.last K.n)
  have zero : U.b j = 0 := by rw [old.zero_parent_base]; rfl
  have lim : Tendsto (w ∘ a) atTop (𝓝 (U.b j)) := by rw [zero]; exact small.comp ha.tendsto_atTop
  have newPos : Fin.castAdd U'.k (q.ordinary j) = new.transverseIndex := Fin.ext pos
  have scales := q.matched_ordinary_physical_scales qclosed.sameStage hOld hNew sync j lim
  have oldPoint := old.reference_point_of_selected_section physicalOld sameOld pick tail steps only oldFields oldWidth
  have newPoint := new.reference_point_of_selected_section physicalNew sameNew pick' tail' steps' only' newFields newWidth
  refine ⟨q,t,qclosed,names,ins,qclosed.keeps,?_⟩
  filter_upwards [scales] with i hi z oldNode newNode ho hn
  have left := oldPoint (a i)
  have right := newPoint i
  have oldRead := read_scale' sameOld left z oldNode ho.symm
  have newRead := read_scale' sameNew right (q.node z) newNode hn.symm
  rw [← newPos] at newRead
  exact newRead.trans ((hi z).trans oldRead.symm)

#print axioms Closed.keeps
#print axioms closed_incremental_physical_scales

end Hilbert16.CleanRoom.Retention
