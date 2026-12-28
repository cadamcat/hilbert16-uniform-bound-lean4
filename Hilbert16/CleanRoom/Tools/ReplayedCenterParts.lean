import Hilbert16.Blueprint.Elimination.CommonDomains.SourceBlock
import Hilbert16.Blueprint.Elimination.CommonDomains.UnknownBlock
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ConsumedRecordAssignment
import Hilbert16.CleanRoom.Tools.LiftedRetestedAdmission
import Hilbert16.CleanRoom.Tools.LiftedRetestedChanges
import Hilbert16.CleanRoom.Tools.PairedCorrectionSuffix
import Hilbert16.CleanRoom.Tools.ReplayedCenterBounds
import Hilbert16.CleanRoom.Tools.ReplayedCutMemberNear
import Hilbert16.CleanRoom.Tools.ReplayedMemberRegular
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.Retest.PrefixSupport
/-! # The parts of a replayed center read off the replay

A regular block with power bounds in the size of its distinguished scalar,
replayed on an admitted strict closed realization of its start with one added
ordinary input and cut at the end, gives a member which keeps the active changes
of the block, is regular, consumes its records, places its records through the
realization and has the added input as its one exogenous input, hits, keeps its
exogenous input at its anchors, and has the bounds of a center at every record
accuracy in the width of the realization, with powers fixed before the
accuracy, once a fixed power of that width stays below the size of the scalar.
The relations of the member with the block at its anchors are kept for the
remaining parts.
Source: `05-elimination.tex:84–118,184–229,233–269,636–673,818–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- Charges moderate in one width are moderate in any width of which a fixed
power stays below it. -/
theorem Segment.chargesAtHits_of_pow_le {X I E : Endpoint source} (C : Segment X I E) {η ω : ℕ → ℝ} {N : ℕ}
    (h : C.chargesAtHits η) (le : ∀ᶠ c in atTop, 0 ≤ ω c ∧ ω c ^ N ≤ η c) : C.chargesAtHits ω := by
  intro γ mem
  obtain ⟨K, ev⟩ := h γ mem
  refine ⟨N * K, ?_⟩
  have late := (Endpoint.indexAt_strictMono C.earlier).tendsto_atTop
  filter_upwards [ev, late.eventually le] with a ha hl
  have key : C.hitScale ω a ^ (N * K) ≤ C.hitScale η a ^ K := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hl.1 N) hl.2 K
  exact ⟨key.trans ha.1, key.trans ha.2⟩

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The parts of the replayed center of a regular block with power bounds. -/
theorem Segment.replayed_center_parts (solved : SolvedRoomCofinal source)
    (calculus : Packages.FormulaPacketClosure source) (arrays : PureSelectedGraphArrays source)
    {X I V J : Endpoint source} (B : Segment X I V) {r : ℕ} (L : Layout B 0 r) (reg : L.Regular)
    (stores : B.StoresRecords) (closed : B.retention.Closed B.clock)
    (paired : Instruction.SelectsBeforeCorrections (V.instructions.drop I.path.length))
    (noRestrict : ∀ c ∈ B.changes, ∀ i ∈ c.instructions, ∀ l, i ≠ .restrict l)
    {p : Retention I J} {v : ℕ → ℕ} (hv : StrictMono v) (h : p.Admitted (I.indexAt V B.earlier ∘ v))
    (through : p.ClosedThrough (I.indexAt V B.earlier ∘ v) true) (count : I.d = J.d)
    (hJ : J.n = I.n + 1) (hJk : J.k = I.k) (w : StageWidth J)
    {σ : ℕ → ℝ} {order N : ℕ} {old : Powers} (bounds : L.Bounds (B.hitScale σ) order old none)
    (unitσ : ∀ᶠ b in atTop, 0 < B.hitScale σ b ∧ B.hitScale σ b ≤ 1) (charged : B.chargesAtHits σ)
    (ωsmall : Tendsto (w.current J ∘ J.anchors.point) atTop (𝓝 0)) (hN : 1 ≤ N)
    (scale : ∀ᶠ c in atTop, 0 < (w.current J ∘ J.anchors.point) c ∧ (w.current J ∘ J.anchors.point) c ≤ 1 ∧
      (w.current J ∘ J.anchors.point) c ^ N ≤ B.hitScale σ (v c)) :
    Reached source fun E => ∃ (K : Endpoint source) (C : Segment X J K) (out : Retention V K)
      (S : Segment V K E) (M : Layout (C.extend S.suffix) 1 r) (u t : ℕ → ℕ),
      StrictMono u ∧ out.Admitted (v ∘ u) ∧ out.sameInsertion p ∧ out.KeepsAddedAt J u ∧
      C.retention = B.retention.compose p ∧ J.indexAt K C.earlier = u ∧
      List.Forall₂ (LiftedReplay source (K.n - V.n) p.free) B.changes C.changes ∧
      S.retention = out ∧ S.Hits ∧ StrictMono t ∧ S.index = (v ∘ u) ∘ t ∧
      (∃ (O : Set (Space K.n)) (F : Set (Space K.k)), S.changes = [.select, .narrow O F]) ∧
      (C.extend S.suffix).index = B.index ∘ S.index ∧
      (∀ x ∈ E.field.core.realDomain, (C.extend S.suffix).input x = B.input (S.input x)) ∧
      (∀ a, ∀ z ∈ M.domain a, M.output a z = L.output (S.index a) (Elimination.sourceBlock z)) ∧
      (∀ᶠ a in atTop, Elimination.sourceBlock (M.anchor a) = L.anchor (S.index a)) ∧
      (∀ a z, out.project (S.atStart (M.assemble a z)) = L.assemble (S.index a) (Elimination.sourceBlock z)) ∧
      J.indexAt E (C.extend S.suffix).earlier = u ∘ t ∧
      (∀ (j : Fin (X.d+1)) (hj : X.d ≤ E.d), V.UnitAt (B.outputSlot j reg.1.slots) →
        E.UnitAt ((C.extend S.suffix).outputSlot j hj)) ∧
      (∀ᶠ a in atTop, p.project ((C.extend S.suffix).atStart (E.anchors.point a)) =
        I.inputAt V B.earlier (V.anchors.point (S.index a))) ∧
      (∀ i, (M.exogenous i).val = 0) ∧
      ∃ ok : M.Regular,
        KeepsActive B [] p (I.indexAt V B.earlier ∘ v) w (C.extend S.suffix) ∧
        M.consumes ∧
        (∀ i, M.records i = p.position (L.records i)) ∧
        (∀ j, j ∈ range M.exogenous ↔ j ∉ range p.position) ∧
        (C.extend S.suffix).Hits ∧ (C.extend S.suffix).chargesAtHits (w.current J ∘ J.anchors.point) ∧
        (∀ accuracy : Option ℕ, M.Bounds ((C.extend S.suffix).hitScale (w.current J ∘ J.anchors.point)) order
          (centerPowers order N old) accuracy) ∧
        M.ExogenousAnchorsKept := by
  have hits : B.Hits := reg.1
  have valid : ∀ i c, B.changes[i]? = some c → B.validChange i c := reg.2.2.1
  have scaleRoom : ∀ᶠ c in atTop, 0 ≤ (w.current J ∘ J.anchors.point) c ∧
      (w.current J ∘ J.anchors.point) c ^ N ≤ B.hitScale σ (v c) ∧ B.hitScale σ (v c) ≤ 1 := by
    filter_upwards [scale, hv.tendsto_atTop.eventually unitσ] with c hc hb
    exact ⟨hc.1.le, hc.2.2, hb.2⟩
  have blockRoom := L.blockRoom_along hits bounds hv scaleRoom
  have one : 1 ≤ N * (old.availableSource + 1) := by
    simpa using Nat.mul_le_mul hN (Nat.le_add_left 1 old.availableSource)
  apply Reached.elim (Segment.replayed_cut_member_near solved calculus arrays B L hits stores closed paired
    noRestrict hv h through count valid hJ hJk w ωsmall one blockRoom)
  rintro E ⟨K,C,out,S,M,u,t,hu,adm,ins,added,ret,_,time,lifted,Sret,_,Shits,_,_,ht,Sindex,⟨O,F,Schanges⟩,
    keeps,fullHits,fullIndex,fullMap,recs,exo,validM,jacobian,squareEq,outputEq,anchorEq,projected,indexE,roomE,
    exoKept,chargesM,unitE,correctedE⟩
  have jacL : L.JacobianBound id L.anchor (B.hitScale σ) old.inverseJacobian := by
    obtain ⟨_, _, _, K', _, _, _, hK', ev⟩ := bounds
    exact ⟨K', hK', by filter_upwards [ev] with a ha using ⟨ha.2.2.2.1, ha.2.2.2.2.1⟩⟩
  have whole := Segment.replayed_cut_noRestriction lifted noRestrict Schanges
  have countM : r = ((C.extend S.suffix).changes.filter Change.isPromotion).length :=
    reg.2.2.2.1.trans ((congrArg List.length (List.filter_congr (fun c _ => by cases c <;> rfl))).trans
      (Segment.replayed_cut_promotions lifted Schanges))
  have ok : M.Regular := Layout.regular_of_pieces M fullHits whole validM countM (jacobian unitσ jacL)
  have index : ∀ a, v (J.indexAt E (C.extend S.suffix).earlier a) = S.index a := fun a => by
    simp only [indexE, Sindex, Function.comp_apply]
  have boundsM := Layout.replayed_center_bounds L M fullHits Shits.strict.tendsto_atTop index bounds unitσ
    ωsmall scale jacobian squareEq outputEq anchorEq roomE
  have widthη : ∀ a, B.hitScale σ (S.index a) = (C.extend S.suffix).hitScale (B.hitScale σ ∘ v) a := fun a => by
    show B.hitScale σ (S.index a) = (B.hitScale σ ∘ v) (J.indexAt E (C.extend S.suffix).earlier a)
    simp only [indexE, Sindex, Function.comp_apply]
  have chargesW : (C.extend S.suffix).chargesAtHits (w.current J ∘ J.anchors.point) :=
    (C.extend S.suffix).chargesAtHits_of_pow_le (chargesM charged widthη)
      (by filter_upwards [scale] with c hc using ⟨hc.1.le, hc.2.2⟩)
  exact E.reached _ ⟨K,C,out,S,M,u,t,hu,adm,ins,added,ret,time,lifted,Sret,Shits,ht,Sindex,⟨O,F,Schanges⟩,
    fullIndex,fullMap,outputEq,anchorEq,projected,indexE,unitE,correctedE,exo,ok,keeps,M.consumes_of_regular ok,recs,
    Retention.added_iff_not_position p h.passive hJ hJk M.exogenous exo,fullHits,chargesW,boundsM,exoKept⟩

#print axioms Segment.replayed_center_parts

end Hilbert16.CleanRoom
