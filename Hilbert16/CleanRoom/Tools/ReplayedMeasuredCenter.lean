import Hilbert16.Blueprint.Elimination.CommonDomains.SourceBlock
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AmbientProjection
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.LiftedRetestedAdmission
import Hilbert16.CleanRoom.Tools.MeasuredCenterNear
import Hilbert16.CleanRoom.Tools.OutputNear
import Hilbert16.CleanRoom.Tools.OutputNearUnit
import Hilbert16.CleanRoom.Tools.PairedCorrectionSuffix
import Hilbert16.CleanRoom.Tools.ReplayedCenterBounds
import Hilbert16.CleanRoom.Tools.ReplayedCenterParts
import Hilbert16.CleanRoom.Tools.ReplayedMemberRegular
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.CleanRoom.WidthScale
/-! # The measured center of a replayed block

The replayed center of a regular block with power bounds is a measured center
once the width of the realization has a floor at the corrected hits of the
block, read with the added input of the anchors of the realization, against
which the distinguished scalar of the block is small, and once the block keeps
its records at its hits. The output is a unit at the end of the member, read
off the unit of the block through the replay and the final cut, and its size is
the size of the scalar of the block at the composed hits, so it is bounded by a
power of the width near the anchors. The records of the member at its hits are
the records of the block at its corrected hits, which are its references.
Source: `05-elimination.tex:383–401,636–673,818–869,984–1015`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The replayed center of a regular block with power bounds is a measured
center, given a floor of the width at the corrected hits of the block, the
and the smallness of the scalar of the block against it. -/
theorem Segment.replayed_measured_center (solved : SolvedRoomCofinal source)
    (calculus : Packages.FormulaPacketClosure source) (arrays : PureSelectedGraphArrays source)
    {X I V J : Endpoint source} (B : Segment X I V) {r : ℕ} (L : Layout B 0 r) (reg : L.Regular)
    (stores : B.StoresRecords) (closed : B.retention.Closed B.clock)
    (paired : Instruction.SelectsBeforeCorrections (V.instructions.drop I.path.length))
    (noRestrict : ∀ c ∈ B.changes, ∀ i ∈ c.instructions, ∀ l, i ≠ .restrict l)
    {p : Retention I J} {v : ℕ → ℕ} (hv : StrictMono v) (h : p.Admitted (I.indexAt V B.earlier ∘ v))
    (through : p.ClosedThrough (I.indexAt V B.earlier ∘ v) true) (count : I.d = J.d)
    (hJ : J.n = I.n + 1) (hJk : J.k = I.k) (w : StageWidth J) (wreg : w.Regular J)
    {σ : ℕ → ℝ} {order N : ℕ} {old : Powers} (bounds : L.Bounds (B.hitScale σ) order old none)
    (unitσ : ∀ᶠ b in atTop, 0 < B.hitScale σ b ∧ B.hitScale σ b ≤ 1) (charged : B.chargesAtHits σ)
    (ωsmall : Tendsto (w.current J ∘ J.anchors.point) atTop (𝓝 0)) (hN : 1 ≤ N)
    (scale : ∀ᶠ c in atTop, 0 < (w.current J ∘ J.anchors.point) c ∧ (w.current J ∘ J.anchors.point) c ≤ 1 ∧
      (w.current J ∘ J.anchors.point) c ^ N ≤ B.hitScale σ (v c))
    (i : Fin (X.d+1)) (unitV : V.UnitAt (B.outputSlot i reg.1.slots))
    {e : ℕ} {δ : ℕ → ℝ} (δpos : ∀ c, 0 < δ c)
    (floor : ∀ᶠ c in atTop, ∀ y : Space (J.n + J.k),
      p.project y = I.inputAt V B.earlier (V.anchors.point (v c)) →
      y (Fin.castAdd J.k ⟨0, by omega⟩) = J.anchors.point c (Fin.castAdd J.k ⟨0, by omega⟩) →
      δ c ≤ w.current J y)
    (ratio : Tendsto (fun c => |X.samples i (B.index (v c))| / δ c ^ e) atTop (𝓝 0))
    (accuracy : ℕ) :
    Reached source fun E => ∃ (C : Segment X J E) (M : Layout C 1 r),
      MeasuredCenterNear i B [] L.records p (I.indexAt V B.earlier ∘ v) v w e order accuracy
        (centerPowers order N old) C M := by
  apply Reached.elim (Segment.replayed_center_parts solved calculus arrays B L reg stores closed paired noRestrict
    hv h through count hJ hJk w bounds unitσ charged ωsmall hN scale)
  rintro E ⟨K,C,out,S,M,u,t,hu,_,_,_,_,_,_,_,_,ht,Sindex,_,fullIndex,_,_,_,_,indexE,unitE,correctedE,exo,ok,
    keeps,consume,recs,exoRange,fullHits,chargesW,boundsM,exoKept⟩
  have late : Tendsto (u ∘ t) atTop atTop := (hu.comp ht).tendsto_atTop
  have hS : ∀ a, S.index a = v (u (t a)) := fun a => by simp only [Sindex, Function.comp_apply]
  have hI : ∀ a, J.indexAt E (C.extend S.suffix).earlier a = u (t a) := fun a => by
    simp only [indexE, Function.comp_apply]
  -- the added input of the corrected hit is that of the anchor
  have zero : M.exogenous 0 = Fin.castAdd J.k ⟨0, by omega⟩ := Fin.ext (exo 0)
  have addedAt : ∀ᶠ a in atTop, (C.extend S.suffix).atStart (E.anchors.point a) (Fin.castAdd J.k ⟨0, by omega⟩) =
      J.anchors.point (u (t a)) (Fin.castAdd J.k ⟨0, by omega⟩) := by
    filter_upwards [exoKept] with a ha
    have h0 := ha 0
    rw [zero, hI] at h0
    exact h0
  -- the floor at the corrected hits of the member
  have floor' : ∀ᶠ a in atTop, ∀ y : Space (J.n + J.k),
      p.project y = I.inputAt V B.earlier (V.anchors.point (v (u (t a)))) →
      y (Fin.castAdd J.k ⟨0, by omega⟩) = J.anchors.point (u (t a)) (Fin.castAdd J.k ⟨0, by omega⟩) →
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

/-- A block whose records are kept at its hits is reference aligned: the
retained coordinates of a corrected hit are those of the start anchor, since
both project to the same hit of the center, and the other coordinates are the
records. -/
theorem Segment.referenceAligned_of_records_kept {X I V : Endpoint source} (B : Segment X I V) {r : ℕ}
    (L : Layout B 0 r) (hits : B.Hits) (starts : B.retention.Starts B.clock)
    (kept : ∀ᶠ c in atTop, ∀ j, I.inputAt V B.earlier (V.anchors.point c) (L.records j) =
      I.anchors.point (I.indexAt V B.earlier c) (L.records j)) :
    B.ReferenceAligned := by
  have late := (Endpoint.indexAt_strictMono B.earlier).tendsto_atTop
  filter_upwards [kept, late.eventually starts.project_anchors] with c hk hs
  funext l
  by_cases hl : l ∈ range B.retention.position
  · obtain ⟨y, rfl⟩ := hl
    have e1 := congrFun (hits.exact_hit c) y
    have e2 := congrFun hs y
    rw [Segment.input, B.retention.project_eq, coordinateSelector_apply] at e1
    rw [B.retention.project_eq, coordinateSelector_apply] at e2
    show B.atStart (V.anchors.point c) (B.retention.position y) = _
    exact e1.trans e2.symm
  · rcases (L.added l).mpr hl with ⟨j, rfl⟩ | ⟨j, _⟩
    · exact hk j
    · exact j.elim0

/-- On a reference aligned block, a point of the realization over a corrected
hit with the added input of an anchor is that anchor, so a floor at the anchors
is a floor at the corrected hits. -/
theorem Segment.floor_at_corrected_of_aligned {X I V J : Endpoint source} (B : Segment X I V)
    {p : Retention I J} {v : ℕ → ℕ} (hv : StrictMono v) (h : p.Admitted (I.indexAt V B.earlier ∘ v))
    (hJ : J.n = I.n + 1) (hJk : J.k = I.k) (aligned : B.ReferenceAligned)
    {δ : ℕ → ℝ} {f : Space (J.n + J.k) → ℝ} (half : ∀ᶠ c in atTop, δ c ≤ f (J.anchors.point c)) :
    ∀ᶠ c in atTop, ∀ y : Space (J.n + J.k),
      p.project y = I.inputAt V B.earlier (V.anchors.point (v c)) →
      y (Fin.castAdd J.k ⟨0, by omega⟩) = J.anchors.point c (Fin.castAdd J.k ⟨0, by omega⟩) →
      δ c ≤ f y := by
  let ex : Fin 1 ↪ Fin (J.n + J.k) := ⟨fun _ => Fin.castAdd J.k ⟨0, by omega⟩, fun a b _ => Subsingleton.elim a b⟩
  filter_upwards [half, hv.tendsto_atTop.eventually aligned] with c hc ha y hy h0
  have eq : y = J.anchors.point c := by
    funext l
    by_cases hl : l ∈ range p.position
    · obtain ⟨i, rfl⟩ := hl
      have e1 := congrFun hy i
      have e2 := congrFun (h.toReplays.hits c) i
      rw [p.project_eq, coordinateSelector_apply] at e1 e2
      rw [e1, e2]
      exact congrFun ha i
    · obtain ⟨_, rfl⟩ := (Retention.added_iff_not_position p h.passive hJ hJk ex (fun _ => rfl) l).mpr hl
      exact h0
  rw [eq]
  exact hc

#print axioms Segment.replayed_measured_center
#print axioms Segment.referenceAligned_of_records_kept
#print axioms Segment.floor_at_corrected_of_aligned

end Hilbert16.CleanRoom
