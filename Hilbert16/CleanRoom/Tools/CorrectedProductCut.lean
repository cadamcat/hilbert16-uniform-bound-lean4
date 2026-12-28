import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CorrectedEstimates
import Hilbert16.CleanRoom.CorrectedPlacement
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.ReplayLayout
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.MeasuredProductCut
/-! # The correction on the selected final product

The corrected hit and the projected lower hit are retained by a
cofinal product restriction. The square and record maps agree with
those of the original lift. Its prescribed inverse source ball is
still contained in the new domain, hence also the approximate
reference used in the original correction.
Source: `05-elimination.tex:383–400,636–673,943–968`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r e' r' order precision : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {M : Layout V e' r'} {ρ : ℕ → ℝ} {old new : Powers} {time : ℕ → ℕ}
  {s : ℕ → ℕ} (hs : StrictMono s) {U : Set (Space E.n)} {W : Set (Space E.k)}
  (cut : Stage.cuttable E.slots U W) (points : ∀ a, E.anchors.point (s a) ∈ productSet U W)
  {M' : Layout (V.extend (E.readingSegment hs cut points)) e' r'}

set_option backward.isDefEq.respectTransparency false in
/-- The selected common positions of the corrected lift persist
on its literal product restriction. -/
theorem keepsAt.product_cut (kept : R.keepsAt M time)
    (perm : M'.perm = M.perm) (records : M'.records = M.records)
    (extra : M'.exogenous = M.exogenous) : R.keepsAt M' (time ∘ s) := by
  let Z := (E.selectedCut hs cut points).endpoint
  let S := E.readingSegment hs cut points
  have idx := (E.readingSegment_maps hs cut points).2
  obtain ⟨de,dr,keep,remaining,ht,place,read,remain,unused,used,clock⟩ := kept
  refine ⟨de,dr,keep,remaining,ht.comp hs,?_,?_,?_,unused,?_,?_⟩
  · obtain ⟨p,hp,low,old,upper,fresh,consumed⟩ := place
    let p' : CommonInputs D Z R.mode.fresh := ⟨p.ordinary,p.count,p.base,p.free⟩
    refine ⟨p',hp,?_⟩
    rw [perm]
    exact ⟨low,old,upper,fresh,consumed⟩
  · rw [records]
    exact read
  · rw [extra]
    exact remain
  · rw [records]
    exact used
  · intro a
    change I.indexAt Z (V.extend S).earlier a = _
    rw [Endpoint.indexAt_trans V.earlier S.earlier,idx,Function.comp_apply,clock]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- All estimates of the original correction hold on the selected
product, including membership of its same approximate reference. -/
theorem Corrected.product_cut (h : R.Corrected M ρ old new precision)
    (regular : M'.Regular)
    (perm : M'.perm = M.perm) (records : M'.records = M.records)
    (extra : M'.exogenous = M.exogenous)
    (anchor : M'.anchor = M.anchor ∘ s)
    (square : ∀ i, M'.square i = M.square (s i))
    (output : ∀ i, M'.output i = M.output (s i))
    (bounds : M'.Bounds ((V.extend (E.readingSegment hs cut points)).hitScale ρ) order new none) :
    R.Corrected M' ρ old new precision := by
  let Z := (E.selectedCut hs cut points).endpoint
  let S := E.readingSegment hs cut points
  obtain ⟨_,time,p,K,kept,retain,hK,accurate⟩ := h
  let p' : CommonInputs D Z R.mode.fresh := ⟨p.ordinary,p.count,p.base,p.free⟩
  have kept' := kept.product_cut hs cut points perm records extra
  refine ⟨regular,time ∘ s,p',K,kept',retain,hK,?_⟩
  obtain ⟨_,d,_,_,_,hd,_,_,room⟩ := bounds
  have idx := (E.readingSegment_maps hs cut points).2
  have scale : (V.extend S).hitScale ρ = fun i => ρ (R.referenceIndex (time (s i))) := by
    funext a
    change ρ (I.indexAt Z (V.extend S).earlier a) = _
    rw [Endpoint.indexAt_trans V.earlier S.earlier,idx,Function.comp_apply]
    obtain ⟨_,_,_,_,_,_,_,_,_,_,clock⟩ := kept
    exact congrArg ρ (clock (s a))
  have approx (a : ℕ) : R.approximate M' (time ∘ s) a = R.approximate M time (s a) := by
    unfold approximate
    rw [extra]
    rfl
  intro c hc
  let u := min c d
  have hu : 0 < u := lt_min hc hd
  filter_upwards [hs.tendsto_atTop.eventually (accurate u hu),room] with a ha hr
  dsimp only at ha ⊢
  rw [anchor,Function.comp_apply,approx,square,output,records]
  obtain ⟨pos,_,low,assemble,fixed,source,image,sourceOld,imageOld,err,inv,near,nearOld,rec₀,rec₁,rec₂⟩ := ha
  have domain : R.approximate M time (s a) ∈ M'.domain a := by
    apply hr.2.1
    rw [anchor,Function.comp_apply,scale]
    exact source.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) (pow_nonneg pos.le _))
  have le (p : ℕ) : u*ρ (R.referenceIndex (time (s a)))^p ≤ c*ρ (R.referenceIndex (time (s a)))^p :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg pos.le _)
  exact ⟨pos,domain,low,assemble,fixed,source.trans_le (le _),image.trans_le (le _),
    sourceOld.trans_le (le _),imageOld.trans_le (le _),err,inv,near,nearOld,rec₀,rec₁,rec₂⟩

#print axioms keepsAt.product_cut
#print axioms Corrected.product_cut

end Hilbert16.CleanRoom.LiftRequest
