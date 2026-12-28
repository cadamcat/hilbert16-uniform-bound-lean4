import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestAncestorClock
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PrefixInput
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.MatchedCutWidth
import Hilbert16.CleanRoom.Tools.RestrictionTailRoom
/-! # The retained stage after a selected product cut

The product restriction keeps the matched state on the original
cofinal clock. Its local comparison uses the intersection of the
retained product room and the smaller admitted real domain. Source:
`04-calculus.tex:1121–1137`, `05-elimination.tex:635–649`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X K : Endpoint source} {p : Retention X K} {s t : ℕ → ℕ} (ht : StrictMono t)
  {O : Set (Space K.n)} {V : Set (Space K.k)}
  (cut : Stage.cuttable K.slots O V) (keep : ∀ a, K.anchors.point (t a) ∈ productSet O V)

set_option backward.isDefEq.respectTransparency false in
/-- The selected cut retains all real input and paired array receipts
at the corresponding points of the chosen smaller product. -/
theorem SameStage.readingCut (old : p.SameStage s) : (p.readingCut ht cut keep).SameStage (s ∘ t) := by
  let E := (K.selectedCut ht cut keep).endpoint
  let S := K.readingSegment ht cut keep
  have sub : ∀ a, E.anchors.point a = K.anchors.point (t a) := fun _ => rfl
  have index : ∀ a, E.index a = K.index (t a) := by
    intro a
    have read := congrFun (Endpoint.ancestor_clock S.earlier).2 a
    rw [(K.readingSegment_maps ht cut keep).2] at read
    exact read.symm
  have input : E.input = K.input := by
    rw [S.earlier.input_eq]
    change K.input ∘ S.atStart = K.input
    rw [(K.readingSegment_maps ht cut keep).1,Function.comp_id]
  have scales (x : Space (E.n+E.k)) (hx : x ∈ E.field.core.realDomain) (i : Fin E.m) :
      E.field.scale x i = K.field.scale x i := by
    have read := (K.readingSegment_hits ht cut keep).current x hx i
    rw [K.readingSegment_input ht cut keep] at read
    exact read
  obtain ⟨hs,anchors,indices,⟨r,hr,room⟩,arrays⟩ := old
  obtain ⟨r',hr',ball⟩ := Metric.isOpen_iff.mp E.field.core.ordinaryDomain_open E.b E.field.core.ordinary_contains
  refine ⟨hs.comp ht,?_,?_,⟨min r r',lt_min hr hr',?_⟩,arrays⟩
  · exact ht.tendsto_atTop.eventually anchors
  · filter_upwards [ht.tendsto_atTop.eventually indices] with a ha
    exact (index a).trans ha
  · filter_upwards [ht.tendsto_atTop.eventually room] with a ha
    obtain ⟨ε,hε,agreement⟩ := ha
    have fr : E.field.freeInput (E.anchors.point a) ∈ E.field.core.freeDomain :=
      ((E.field.core.real_domain_product _).mp (E.anchors.admissible a)).2
    obtain ⟨η,hη,free⟩ := Metric.isOpen_iff.mp E.field.core.freeDomain_open _ fr
    refine ⟨min ε η,lt_min hε hη,?_⟩
    intro x ord near
    have admitted : x ∈ E.field.core.realDomain := (E.field.core.real_domain_product _).mpr
      ⟨ball (mem_ball.mpr (ord.trans_le (min_le_right _ _))),
        free (mem_ball.mpr (near.trans_le (min_le_right _ _)))⟩
    have compare := agreement x (ord.trans_le (min_le_left _ _)) (near.trans_le (min_le_left _ _))
    refine ⟨admitted,compare.2.1,?_,?_,compare.2.2.2.2⟩
    · rw [show (K.selectedCut ht cut keep).endpoint.input = K.input from input]
      exact compare.2.2.1
    · intro i
      exact (scales x admitted (p.node i)).trans (compare.2.2.2.1 i)

#print axioms SameStage.readingCut

end Hilbert16.CleanRoom.Retention
