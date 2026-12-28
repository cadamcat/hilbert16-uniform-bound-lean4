import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CommonCorrection
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.GeneratorRoom
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HitRoom
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftOpenSelect
import Hilbert16.CleanRoom.LiftStart
import Hilbert16.CleanRoom.LogJetBound
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScaleLogJets
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SingleChange
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.PromotionCalibrationOnSlice
import Hilbert16.CleanRoom.Tools.PromotionLogRoom
import Hilbert16.CleanRoom.Tools.PromotionReferenceRoom
import Hilbert16.CleanRoom.WidthScale
/-! # Logarithmic calibration on the completed selected clock

The actual reference points form a selected sequence of the
ambient chart. The charged logarithmic jet bound is obtained
on that very selection, leaving the newly introduced free
coordinates independent. Source:
`05-elimination.tex:120–131,383–401,649–673,838–858`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest
open Set Filter Metric Real Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J E : Endpoint source} {C : Segment Y J E} {L : Layout C e r} (R : LiftRequest X I L)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4500000 in
/-- The selected reference power room pays the first logarithmic
derivative estimate on its actual retained-free slice. -/
theorem log_room_on_reference (calculus : Packages.FormulaPacketClosure source)
    (form : R.width.logRemainder I) {pw : ℕ} (power : 1 ≤ pw)
    (room : RoomIn (I.anchors.point ∘ R.referenceIndex) (R.base ∘ R.referenceIndex)
      pw (frozenSlice R.retention.free (I.anchors.point ∘ R.referenceIndex)) I.field.core.realDomain) :
    ∃ c : ℝ, 0 < c ∧
      (∀ᶠ a in atTop, region (I.anchors.point ∘ R.referenceIndex) (R.base ∘ R.referenceIndex) pw
        (frozenSlice R.retention.free (I.anchors.point ∘ R.referenceIndex)) c a ⊆ I.field.core.realDomain) ∧
      LogJetBound (region (I.anchors.point ∘ R.referenceIndex) (R.base ∘ R.referenceIndex) pw
        (frozenSlice R.retention.free (I.anchors.point ∘ R.referenceIndex)) c)
        (R.base ∘ R.referenceIndex) 1 (Real.log ∘ R.width.current I) := by
  let t := R.referenceIndex
  have ht := R.referenceIndex_strictMono
  let Z := I.selectAnchors t ht
  let choose : Segment I I Z := Segment.oneChange (I.history.subsequence_earlier t ht) .select
    (I.history.subsequence_instructions t ht)
  let V := R.startSegment.extend choose
  let ρ := R.width.current I ∘ I.anchors.point
  let x := I.anchors.point ∘ t
  let w := ρ ∘ t
  have start : V.atStart = id := I.history.subsequence_inputAt t ht V.earlier
  have index : I.indexAt Z V.earlier = t := I.history.subsequence_indexAt t ht V.earlier
  have scale : V.hitScale ρ = w := by rw [Segment.hitScale,index]
  have point : V.hitAt I V.earlier = x := by
    funext a
    change V.atStart (Z.anchors.point a) = x a
    rw [start]
    rfl
  have slice : V.hitSlice I V.earlier = frozenSlice R.retention.free x := by
    funext a
    rw [V.hitSlice_eq V.earlier rfl,point]
    rfl
  have rr : V.HitRoom I V.earlier ρ pw := by
    unfold Segment.HitRoom
    rw [point,scale,slice]
    exact room
  have lim : Tendsto (V.hitScale ρ) atTop (𝓝 0) := by
    rw [scale]
    exact R.regular.vanishes.2.comp ht.tendsto_atTop
  have pos : ∀ᶠ a in atTop, 0 < V.hitScale ρ a := by
    rw [scale]
    exact ht.tendsto_atTop.eventually R.regular.vanishes.1
  have moderate : Factors.moderate R.width.exponent
      (fun a => I.field.core.realScaleFunction (V.hitAt I V.earlier a)) (V.hitScale ρ) := by
    obtain ⟨N,bound⟩ := R.regular.moderate_self calculus
    refine ⟨N,?_⟩
    filter_upwards [ht.tendsto_atTop.eventually bound] with a ha
    rw [point,scale]
    change w a^N ≤ Real.exp (-(∑ i, R.width.exponent i * I.field.core.realScaleFunction (I.anchors.point (t a)) i)) ∧
      w a^N ≤ (Real.exp (-(∑ i, R.width.exponent i * I.field.core.realScaleFunction (I.anchors.point (t a)) i)))⁻¹
    rw [← RealPacketField.scale_eq_real I.field _ (I.anchors.admissible (t a))]
    exact ha
  obtain ⟨c,K,hc,hK,N,bound⟩ := V.chargedRoom calculus.2.2.2 lim pos power rr moderate 1
  let S := region x w pw (frozenSlice R.retention.free x) c
  have box (a : ℕ) : V.boxAt I (V.atStart (Z.anchors.point a)) (c * V.hitScale ρ a^pw) = S a := by
    have read := V.hitSlice_eq V.earlier rfl a
    change {y | V.freezeAt I (V.atStart (Z.anchors.point a)) y = y} = _ at read
    rw [point] at read
    have left : V.atStart (Z.anchors.point a) = x a := by rw [start]; rfl
    rw [left] at read
    change {y | dist y (V.atStart (Z.anchors.point a)) < c * V.hitScale ρ a^pw ∧
      V.freezeAt I (V.atStart (Z.anchors.point a)) y = y} = _
    rw [scale,start]
    ext y
    change (dist y (x a) < c*w a^pw ∧ V.freezeAt I (x a) y = y) ↔ _
    exact and_congr_right (fun _ => Set.ext_iff.mp read y)
  let f := fun y => -(∑ j, R.width.exponent j * I.field.scale y j)
  have dom : ∀ᶠ a in atTop, S a ⊆ I.field.core.realDomain := by
    filter_upwards [bound] with a ha y hy
    exact (ha y ((box a).symm ▸ hy)).1
  have logJet : LogJetBound S w 1 f := by
    refine ⟨K,hK.le,N,?_⟩
    filter_upwards [bound] with a ha y hy j lo hi
    have read := (ha y ((box a).symm ▸ hy)).2.2 j lo (by omega)
    rw [scale] at read
    exact read
  obtain ⟨d,v,eq⟩ := Width.log_current_affine form
  let ℓ : Space (I.n+I.k) →L[ℝ] ℝ := ∑ j : Fin I.n, (-v j) • ContinuousLinearMap.proj (Fin.castAdd I.k j)
  let g := fun y => -d + ℓ y
  have affine : (fun y : Space (I.n+I.k) => -(d+∑ j, v j * y (Fin.castAdd I.k j))) = g := by
    funext y
    simp only [g,ℓ,ContinuousLinearMap.sum_apply,smul_apply,ContinuousLinearMap.proj_apply,smul_eq_mul,neg_mul,Finset.sum_neg_distrib,neg_add]
  have affineJet : LogJetBound S w 1 g := by
    refine ⟨‖ℓ‖,norm_nonneg _,0,Eventually.of_forall fun _ y _ j lo hi => ?_⟩
    obtain rfl : j = 1 := by omega
    rw [norm_iteratedFDeriv_one,pow_zero,mul_one]
    change ‖fderiv ℝ (fun y => -d + ℓ y) y‖ ≤ ‖ℓ‖
    rw [fderiv_const_add,ContinuousLinearMap.fderiv]
  have smooth : ∀ᶠ a in atTop, ∀ y ∈ S a, ContDiffAt ℝ 1 g y ∧ ContDiffAt ℝ 1 f y := by
    filter_upwards [dom] with a ha y hy
    refine ⟨contDiffAt_const.add ℓ.contDiff.contDiffAt,?_⟩
    have scaleSmooth (j : Fin I.m) : ContDiffAt ℝ 1 (fun z => I.field.scale z j) y := by
      apply (((LogJetBound.scale_smooth I.field.core j).contDiffAt
        (I.field.core.realDomain_open.mem_nhds (ha hy))).of_le (by simp)).congr_of_eventuallyEq
      filter_upwards [I.field.core.realDomain_open.mem_nhds (ha hy)] with z hz
      exact congrFun (RealPacketField.scale_eq_real I.field z hz) j
    exact (ContDiffAt.sum (s := Finset.univ) fun j _ => contDiffAt_const.mul (scaleSmooth j)).neg
  refine ⟨c,hc,dom,?_⟩
  have full : Real.log ∘ R.width.current I = fun y => g y + f y := by
    rw [eq]
    funext y
    exact congrArg (· + f y) (congrFun affine y)
  rw [full]
  exact affineJet.add logJet smooth

#print axioms log_room_on_reference

end Hilbert16.CleanRoom.LiftRequest
