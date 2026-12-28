import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BoundedOnSuffix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OrdinaryOpening
import Hilbert16.CleanRoom.OrdinaryProjection
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.ThicknessResponse
import Hilbert16.CleanRoom.Tools.PromotionSectionProjection
import Hilbert16.CleanRoom.Tools.RegularCenterField
import Hilbert16.CleanRoom.Tools.RegularSlotTracking
import Hilbert16.CleanRoom.Tools.ThicknessOrdinaryWidth
import Hilbert16.CleanRoom.Tools.UniformOpeningWidth
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
/-! # The uniform field estimate on the actual regular thickness lift

The regular chart retains the normalized scalar as a positive
calculated slot. Its first jets are uniformly bounded. The measured
lower center makes that slot power-small by the even-sum inequality,
and the ordinary input comparison and the literal opening equation
bound the displacement to the lifted physical point. This gives the
field estimate on every genuine ordinary continuation before the
final anchor adjustment. Source: `05-elimination.tex:439–493,870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D E : Endpoint source} {C : Segment Y J D} {L : Layout C e r} (R : LiftRequest X I L)
  {h : I.Earlier E} {time s : ℕ → ℕ} {p : CommonInputs D E R.mode.fresh} {proj : CommonInputs J I 1}
  {j : Fin (Y.d+1)} {f : Fin (X.d+1)} {l depth : ℕ}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The measured field estimate transfers to the physical scalar on
the actual regular chart of the lift. The bound is chosen before
quantifying over ordinary continuations. -/
theorem ordinary_regular_field (calculus : Packages.FormulaPacketClosure source)
    (equation : R.openingEquation h time) (lower : ∀ i, (proj.ordinary i).val = i.val)
    (inputs : R.ordinaryInputs h C.earlier p proj 1)
    (track : Tracks D.anchors.point D.b (p.project ∘ E.anchors.point) s)
    (admit : ∀ᶠ i in atTop, p.project (E.anchors.point i) ∈ D.field.core.realDomain)
    (hits : C.Hits) (w : StageWidth J)
    (width : EqOn (w.current J) (R.width.current I ∘ I.inputAt J R.augmented.2.2.2.1) J.field.core.realDomain)
    (positiveDepth : 0 < depth)
    (center : ∀ x ∈ Y.field.core.realDomain, ∀ (ρ : ℝ), 0 ≤ ρ →
      (Y.slots j).value x ≤ ρ ^ (2*l) →
      |(X.slots f).value (X.inputAt Y R.center.2.2.2.1 x)| ≤ ρ ^ depth)
    (field : ∀ x ∈ D.field.core.realDomain,
      0 < w.current J (C.atStart x) ∧ |(D.slots (C.outputSlot j hits.slots)).value x| ≤
        (w.current J (C.atStart x)) ^ (R.mode.power*(2*l))) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Z : Endpoint source) (after : E.Earlier Z), after.fixedFree →
      ∀ᶠ a in atTop, |(X.slots f).value (R.retention.project (I.inputAt Z (h.trans after) (Z.anchors.point a)))| ≤
        K * R.currentPower (h.trans after) a := by
  obtain ⟨K,hK,opening⟩ := equation.current_uniform calculus
  obtain ⟨G,hG,lip⟩ := X.slot_lipschitz_on_tracking f
  refine ⟨2+G*K,by positivity,?_⟩
  intro Z after fixed
  let ρ := R.currentPower (h.trans after)
  let xE := E.inputAt Z after ∘ Z.anchors.point
  let xI := I.inputAt Z (h.trans after) ∘ Z.anchors.point
  let xD := p.project ∘ xE
  let xJ := C.atStart ∘ xD
  let yX := X.inputAt Y R.center.2.2.2.1 ∘ C.input ∘ xD
  let uX := R.retention.project ∘ xI
  obtain ⟨lim,pos,transverse⟩ := opening Z after
  obtain ⟨trD,hD⟩ := fixed.projection track admit
  change Tracks D.anchors.point D.b xD _ at trD
  change ∀ᶠ a in atTop, xD a ∈ D.field.core.realDomain at hD
  have trJ := C.earlier.tracks trD hD
  have trY := C.initial.project_tracks trJ
  have hY := hD.mono fun _ hx => hits.inside hx
  have trX := R.center.2.2.2.1.tracks trY hY
  have hX : ∀ᶠ a in atTop, yX a ∈ X.field.core.realDomain := hY.mono fun _ hx => R.center.2.2.2.1.inside _ hx
  have map (a : ℕ) : yX a = R.retention.project (R.ordinarySectionInput p (xE a)) :=
    (R.project_zero_section (xJ a)).symm
  have sameFree : ∀ᶠ a in atTop, uX a ∈ frozenSlice id yX a := by
    refine Eventually.of_forall fun a j => ?_
    change R.retention.project (xI a) (Fin.natAdd X.n j) = yX a (Fin.natAdd X.n j)
    rw [map]
    simp only [Retention.project,Fin.append_right,R.ordinarySectionInput_free h p]
    rw [show xI a = I.inputAt E h (xE a) from congrFun (Endpoint.inputAt_trans h after) (Z.anchors.point a)]
  have distance : ∀ᶠ a in atTop, dist (uX a) (yX a) ≤ K * ρ a := by
    filter_upwards [inputs Z after fixed,pos,transverse] with a hi hp ht
    apply (dist_pi_le_iff (mul_nonneg (zero_le_one.trans hK) hp.le)).mpr
    intro j
    by_cases hj : j=R.center.transverseIndex
    · subst j
      change dist (R.retention.project (xI a) R.center.transverseIndex)
        (X.inputAt Y R.center.2.2.2.1 (C.input (xD a)) R.center.transverseIndex) ≤ K*ρ a
      rw [R.project_transverse,R.center.input_transverse,Real.dist_eq,sub_zero]
      exact ht
    · have off := R.retained_ordinary_error lower (xI a) (xJ a) j hj
      change dist (proj.project (xI a)) (xJ a) ≤ ρ a^1 at hi
      rw [pow_one] at hi
      exact (off.trans hi).trans (le_mul_of_one_le_left hp.le hK)
  have near : Tendsto (fun a => uX a-yX a) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa only [mul_zero] using lim.const_mul K)
    exact distance.mono fun a ha => by rwa [dist_eq_norm] at ha
  have vary := lip trX hX sameFree near
  have widths := R.ordinarySectionInput_width calculus equation lower inputs after fixed
  have lowerBound : ∀ᶠ a in atTop, |(X.slots f).value (yX a)| ≤ 2*ρ a := by
    filter_upwards [widths,hD,pos,lim.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with a hw hd hp small
    have centerInput := hits.inside hd
    have wJ := field (xD a) hd
    have eq := width (C.earlier.inside _ hd)
    have bound := (le_abs_self _).trans wJ.2
    rw [hits.values j _ hd] at bound
    have widthPower : (w.current J (xJ a)) ^ R.mode.power = R.widthPower (R.ordinarySectionInput p (xE a)) := by
      change w.current J (xJ a) = R.width.current I (R.ordinarySectionInput p (xE a)) at eq
      exact congrArg (· ^ R.mode.power) eq
    change (Y.slots j).value (C.input (xD a)) ≤ (w.current J (xJ a))^(R.mode.power*(2*l)) at bound
    rw [pow_mul,widthPower] at bound
    have centerPos : 0 ≤ R.widthPower (R.ordinarySectionInput p (xE a)) := widthPower ▸ pow_nonneg wJ.1.le _
    have Hsmall : (Y.slots j).value (C.input (xD a)) ≤ (2*ρ a)^(2*l) :=
      bound.trans (pow_le_pow_left₀ centerPos hw.2.2 _)
    have est := center _ centerInput (2*ρ a) (by positivity) Hsmall
    exact est.trans (by
      have unit : 2*ρ a ≤ 1 := by linarith
      simpa only [pow_one] using pow_le_pow_of_le_one (show 0 ≤ 2*ρ a by positivity) unit positiveDepth)
  filter_upwards [lowerBound,vary,distance,pos] with a low v dis hp
  change |(X.slots f).value (uX a)| ≤ (2+G*K)*ρ a
  calc |(X.slots f).value (uX a)| = |(X.slots f).value (yX a) + ((X.slots f).value (uX a)-(X.slots f).value (yX a))| := by ring_nf
    _ ≤ |(X.slots f).value (yX a)| + |(X.slots f).value (uX a)-(X.slots f).value (yX a)| := abs_add_le _ _
    _ ≤ 2*ρ a + G*(K*ρ a) := add_le_add low (v.trans (mul_le_mul_of_nonneg_left dis hG.le))
    _ = _ := by ring

#print axioms ordinary_regular_field

end Hilbert16.CleanRoom.LiftRequest
