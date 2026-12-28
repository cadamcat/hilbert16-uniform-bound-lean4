import Hilbert16.Blueprint.Elimination.CommonDomains.SourceBlock
import Hilbert16.Blueprint.Elimination.CommonDomains.UnknownBlock
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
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
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedCoordinates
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
import Hilbert16.CleanRoom.Tools.LiftedMemberLayoutAt
import Hilbert16.CleanRoom.Tools.LiftedRetestedAdmission
import Hilbert16.CleanRoom.Tools.LiftedRetestedChanges
import Hilbert16.CleanRoom.Tools.MeasuredCenterNear
import Hilbert16.CleanRoom.Tools.OutputNear
import Hilbert16.CleanRoom.Tools.OutputNearUnit
import Hilbert16.CleanRoom.Tools.PairedCorrectionSuffix
import Hilbert16.CleanRoom.Tools.ReplayedCenterBounds
import Hilbert16.CleanRoom.Tools.ReplayedCenterParts
import Hilbert16.CleanRoom.Tools.ReplayedCutMemberNearAt
import Hilbert16.CleanRoom.Tools.ReplayedMeasuredCenter
import Hilbert16.CleanRoom.Tools.ReplayedMemberRegular
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.CleanRoom.WidthScale
import Hilbert16.Retest.PrefixSupport
/-! # The measured center of a replayed block, on a realization with one added input of either kind

The parts and the measured center of the replayed block, as for one added
ordinary input, when the realization adds one input of either kind: the input
which the realization misses is the exogenous input of the member, and the floor
of the width at the corrected hits is read with that input of the anchors of
the realization. Over a block anchored at its completed hits a point of the
realization over a corrected hit with that input of an anchor is the anchor.
Source: `05-elimination.tex:84–118,184–229,233–269,383–401,636–673,818–869,984–1015`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The one exogenous input at the missed input of a comparison which adds one
input is the input outside its positions. -/
theorem Retention.added_iff_not_position_at {I J : Endpoint source} (p : Retention I J)
    (addedJ : J.n + J.k = I.n + I.k + 1) {cJ : Fin (J.n + J.k)} (hcJ : cJ ∉ range p.position)
    (ex : Fin 1 ↪ Fin (J.n + J.k)) (hex : ∀ i, ex i = cJ) :
    ∀ j, j ∈ range ex ↔ j ∉ range p.position := by
  obtain ⟨c, _, uniq⟩ := p.missing_unique addedJ
  intro j
  constructor
  · rintro ⟨i, rfl⟩
    rw [hex i]
    exact hcJ
  · intro hj
    exact ⟨0, by rw [hex 0, (uniq j hj).trans (uniq cJ hcJ).symm]⟩

/-- A point of a comparison which adds one input is fixed by its projection and
its missed input. -/
theorem Retention.point_eq_of_project_at {I J : Endpoint source} (p : Retention I J)
    (addedJ : J.n + J.k = I.n + I.k + 1) {cJ : Fin (J.n + J.k)} (hcJ : cJ ∉ range p.position)
    {y z : Space (J.n + J.k)} (proj : p.project y = p.project z) (added : y cJ = z cJ) : y = z := by
  obtain ⟨c, _, uniq⟩ := p.missing_unique addedJ
  funext l
  by_cases hl : l ∈ range p.position
  · obtain ⟨i, rfl⟩ := hl
    have e := congrFun proj i
    rw [p.project_eq, coordinateSelector_apply, coordinateSelector_apply] at e
    exact e
  · rw [(uniq l hl).trans (uniq cJ hcJ).symm]
    exact added

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The parts of the replayed center of a regular block with power bounds. -/
theorem Segment.replayed_center_parts_at (solved : SolvedRoomCofinal source)
    (calculus : Packages.FormulaPacketClosure source) (arrays : PureSelectedGraphArrays source)
    {X I V J : Endpoint source} (B : Segment X I V) {r : ℕ} (L : Layout B 0 r) (reg : L.Regular)
    (stores : B.StoresRecords) (closed : B.retention.Closed B.clock)
    (paired : Instruction.SelectsBeforeCorrections (V.instructions.drop I.path.length))
    (noRestrict : ∀ c ∈ B.changes, ∀ i ∈ c.instructions, ∀ l, i ≠ .restrict l)
    {p : Retention I J} {v : ℕ → ℕ} (hv : StrictMono v) (h : p.Admitted (I.indexAt V B.earlier ∘ v))
    (through : p.ClosedThrough (I.indexAt V B.earlier ∘ v) true) (count : I.d = J.d)
    (addedJ : J.n + J.k = I.n + I.k + 1) {cJ : Fin (J.n + J.k)} (hcJ : cJ ∉ range p.position)
    (w : StageWidth J)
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
      (∀ i, M.exogenous i = cJ) ∧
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
  apply Reached.elim (Segment.replayed_cut_member_near_at solved calculus arrays B L hits stores closed paired
    noRestrict hv h through count valid addedJ hcJ w ωsmall one blockRoom)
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
    Retention.added_iff_not_position_at p addedJ hcJ M.exogenous exo,fullHits,chargesW,boundsM,exoKept⟩

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The replayed center of a regular block with power bounds is a measured
center, given a floor of the width at the corrected hits of the block, the
and the smallness of the scalar of the block against it. -/
theorem Segment.replayed_measured_center_at (solved : SolvedRoomCofinal source)
    (calculus : Packages.FormulaPacketClosure source) (arrays : PureSelectedGraphArrays source)
    {X I V J : Endpoint source} (B : Segment X I V) {r : ℕ} (L : Layout B 0 r) (reg : L.Regular)
    (stores : B.StoresRecords) (closed : B.retention.Closed B.clock)
    (paired : Instruction.SelectsBeforeCorrections (V.instructions.drop I.path.length))
    (noRestrict : ∀ c ∈ B.changes, ∀ i ∈ c.instructions, ∀ l, i ≠ .restrict l)
    {p : Retention I J} {v : ℕ → ℕ} (hv : StrictMono v) (h : p.Admitted (I.indexAt V B.earlier ∘ v))
    (through : p.ClosedThrough (I.indexAt V B.earlier ∘ v) true) (count : I.d = J.d)
    (addedJ : J.n + J.k = I.n + I.k + 1) {cJ : Fin (J.n + J.k)} (hcJ : cJ ∉ range p.position)
    (w : StageWidth J) (wreg : w.Regular J)
    {σ : ℕ → ℝ} {order N : ℕ} {old : Powers} (bounds : L.Bounds (B.hitScale σ) order old none)
    (unitσ : ∀ᶠ b in atTop, 0 < B.hitScale σ b ∧ B.hitScale σ b ≤ 1) (charged : B.chargesAtHits σ)
    (ωsmall : Tendsto (w.current J ∘ J.anchors.point) atTop (𝓝 0)) (hN : 1 ≤ N)
    (scale : ∀ᶠ c in atTop, 0 < (w.current J ∘ J.anchors.point) c ∧ (w.current J ∘ J.anchors.point) c ≤ 1 ∧
      (w.current J ∘ J.anchors.point) c ^ N ≤ B.hitScale σ (v c))
    (i : Fin (X.d+1)) (unitV : V.UnitAt (B.outputSlot i reg.1.slots))
    {e : ℕ} {δ : ℕ → ℝ} (δpos : ∀ c, 0 < δ c)
    (floor : ∀ᶠ c in atTop, ∀ y : Space (J.n + J.k),
      p.project y = I.inputAt V B.earlier (V.anchors.point (v c)) →
      y cJ = J.anchors.point c cJ →
      δ c ≤ w.current J y)
    (ratio : Tendsto (fun c => |X.samples i (B.index (v c))| / δ c ^ e) atTop (𝓝 0))
    (accuracy : ℕ) :
    Reached source fun E => ∃ (C : Segment X J E) (M : Layout C 1 r),
      MeasuredCenterNear i B [] L.records p (I.indexAt V B.earlier ∘ v) v w e order accuracy
        (centerPowers order N old) C M := by
  apply Reached.elim (Segment.replayed_center_parts_at solved calculus arrays B L reg stores closed paired noRestrict
    hv h through count addedJ hcJ w bounds unitσ charged ωsmall hN scale)
  rintro E ⟨K,C,out,S,M,u,t,hu,_,_,_,_,_,_,_,_,ht,Sindex,_,fullIndex,_,_,_,_,indexE,unitE,correctedE,exo,ok,
    keeps,consume,recs,exoRange,fullHits,chargesW,boundsM,exoKept⟩
  have late : Tendsto (u ∘ t) atTop atTop := (hu.comp ht).tendsto_atTop
  have hS : ∀ a, S.index a = v (u (t a)) := fun a => by simp only [Sindex, Function.comp_apply]
  have hI : ∀ a, J.indexAt E (C.extend S.suffix).earlier a = u (t a) := fun a => by
    simp only [indexE, Function.comp_apply]
  -- the added input of the corrected hit is that of the anchor
  have zero : M.exogenous 0 = cJ := exo 0
  have addedAt : ∀ᶠ a in atTop, (C.extend S.suffix).atStart (E.anchors.point a) cJ =
      J.anchors.point (u (t a)) cJ := by
    filter_upwards [exoKept] with a ha
    have h0 := ha 0
    rw [zero, hI] at h0
    exact h0
  -- the floor at the corrected hits of the member
  have floor' : ∀ᶠ a in atTop, ∀ y : Space (J.n + J.k),
      p.project y = I.inputAt V B.earlier (V.anchors.point (v (u (t a)))) →
      y cJ = J.anchors.point (u (t a)) cJ →
      δ (u (t a)) ≤ w.current J y := late.eventually floor
  have floorAt : ∀ᶠ a in atTop, δ (u (t a)) ≤ w.current J ((C.extend S.suffix).atStart (E.anchors.point a)) := by
    filter_upwards [floor', correctedE, addedAt] with a hf hc hz
    exact hf _ (by rw [hc, hS]) hz
  have samplesAt : ∀ a, E.samples ((C.extend S.suffix).outputSlot i ok.1.slots) a =
      X.samples i (B.index (v (u (t a)))) := by
    intro a
    change (E.slots _).value (E.anchors.point a) = (X.slots i).value (X.anchors.point _)
    rw [fullHits.values i _ (E.anchors.admissible a), fullHits.exact_hit a, fullIndex, Function.comp_apply, hS]
  have outputNear : (C.extend S.suffix).OutputNear ((C.extend S.suffix).outputSlot i ok.1.slots) w e := by
    apply Segment.outputNear_of_unit calculus (C.extend S.suffix) _ (unitE i ok.1.slots unitV) w wreg e
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (ratio.comp late) ?_ ?_
    · filter_upwards [floorAt] with a hf
      exact div_nonneg (abs_nonneg _) (pow_nonneg ((δpos _).le.trans hf) _)
    · filter_upwards [floorAt] with a hf
      rw [samplesAt a]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos (δpos _) _) (pow_le_pow_left₀ (δpos _).le hf e)
  -- the records of the member at its hits are those of the block at its completed hits
  have positive := wreg.vanishes.1
  have error : M.RecordError ((C.extend S.suffix).hitScale (w.current J ∘ J.anchors.point))
      (fun a j => I.inputAt V B.earlier (V.anchors.point (v (J.indexAt E (C.extend S.suffix).earlier a)))
        (L.records j)) accuracy := by
    refine ⟨1, one_pos, ?_⟩
    filter_upwards [correctedE, late.eventually positive] with a hc hpos
    have zeroErr : M.record (E.anchors.point a) -
        (fun j => I.inputAt V B.earlier (V.anchors.point (v (J.indexAt E (C.extend S.suffix).earlier a)))
          (L.records j)) = 0 := by
      funext j
      simp only [Pi.sub_apply, Pi.zero_apply, Layout.record, recs j]
      apply sub_eq_zero.mpr
      have atRec := congrFun hc (L.records j)
      rw [p.project_eq, coordinateSelector_apply] at atRec
      rw [atRec, hI, hS]
    rw [zeroErr, norm_zero, one_mul]
    exact pow_nonneg (le_of_lt (by simpa [Segment.hitScale, hI] using hpos)) accuracy
  exact E.reached _ ⟨C.extend S.suffix, M, ok, keeps, consume, recs, exoRange, outputNear, fullHits, chargesW,
    boundsM (some accuracy), exoKept, error⟩

#print axioms Retention.added_iff_not_position_at
#print axioms Retention.point_eq_of_project_at
#print axioms Segment.replayed_center_parts_at
#print axioms Segment.replayed_measured_center_at

end Hilbert16.CleanRoom
