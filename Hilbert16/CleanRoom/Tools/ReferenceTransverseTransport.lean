import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftOpenSelect
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.Tools.AlignedSectionReferences
import Hilbert16.CleanRoom.Tools.CorrectedCenterProfile
import Hilbert16.CleanRoom.Tools.MeasuredWidthCalibration
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.WidthDerivative
import Hilbert16.CleanRoom.WidthScale
/-! # The negligible physical transverse at the corrected reference

The selected ambient anchor differs from its literal zero section
in one ordinary coordinate smaller than every power of the ambient
width. The small ordinary derivative of that width compares it to
the zero-section width. The measured-record logarithmic estimate
then transfers all transverse powers to the actual corrected
reference width. Source: `05-elimination.tex:870–909,931–950`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D : Endpoint source} {C : Segment Y J D} {L : Layout C e r}
  {R : LiftRequest X I L} {w : StageWidth J}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected corrected reference and the original physical
anchor have mutually comparable width powers. -/
theorem reference_anchor_width_comparison (calculus : Packages.FormulaPacketClosure source)
    (reg : w.Regular J)
    (width : EqOn (w.current J) (R.width.current I ∘ I.inputAt J R.augmented.2.2.2.1) J.field.core.realDomain)
    (small : ∀ N : ℕ, ∀ᶠ i in atTop, |R.physicalWidth i| ≤ (R.width.current I (I.anchors.point i))^N)
    (error : ∀ᶠ i in atTop, |Real.log (R.referenceWidth i) - Real.log (C.hitScale (w.current J ∘ J.anchors.point) i)| ≤ 1) :
    ∀ᶠ i in atTop, 0 < R.base (R.referenceIndex i) ∧ 0 < R.referenceWidth i ∧
      (R.base (R.referenceIndex i))^4 ≤ R.referenceWidth i ∧
      (R.referenceWidth i)^4 ≤ R.base (R.referenceIndex i) := by
  let x := I.anchors.point ∘ R.referenceIndex
  let y := I.inputAt J R.augmented.2.2.2.1 ∘ J.anchors.point ∘ J.indexAt D C.earlier
  let η := R.width.current I ∘ x
  let ρ := C.hitScale (w.current J ∘ J.anchors.point)
  have mono := R.referenceIndex_strictMono
  have tr : Tracks I.anchors.point I.b x R.referenceIndex := Tracks.self mono.tendsto_atTop I.anchors.ordinary_converges
  have pos : ∀ᶠ i in atTop, 0 < η i := mono.tendsto_atTop.eventually R.regular.vanishes.1
  have lim : Tendsto η atTop (𝓝 0) := R.regular.vanishes.2.comp mono.tendsto_atTop
  have distance (i : ℕ) : dist (y i) (x i) ≤ |R.physicalWidth (R.referenceIndex i)| :=
    R.augmented.anchor_displacement (J.indexAt D C.earlier i)
  have fixed : ∀ᶠ i in atTop, y i ∈ frozenSlice id x i := by
    refine Eventually.of_forall fun i j => ?_
    have read := R.augmented.2.2.2.1.read_free R.augmented.2.1 (J.anchors.point (J.indexAt D C.earlier i)) j
    have same := R.augmented.anchor_inclusion (J.indexAt D C.earlier i) (Fin.natAdd J.n (Fin.cast R.augmented.2.1 j))
    change y i (Fin.natAdd I.n j) = x i (Fin.natAdd I.n j)
    rw [show y i (Fin.natAdd I.n j) = J.anchors.point (J.indexAt D C.earlier i) (Fin.natAdd J.n (Fin.cast R.augmented.2.1 j)) from read]
    rw [← same,SectionOf.inclusion,Fin.addCases_right,Fin.cast_cast,Fin.cast_eq_self]
    rfl
  have tiny : ∀ᶠ i in atTop, dist (y i) (x i) ≤ η i^2 := by
    filter_upwards [mono.tendsto_atTop.eventually (small 2)] with i hi
    exact (distance i).trans hi
  have near : Tendsto (fun i => y i-x i) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa using lim.pow 2)
    exact tiny.mono fun i h => by rwa [dist_eq_norm] at h
  have deriv := R.regular.derivative_segment calculus (power := 1) one_pos tr
    (Eventually.of_forall fun i => I.anchors.admissible _) fixed near one_pos
  have squared : ∀ᶠ i in atTop, η i^2 ≤ ρ i ∧ ρ i^2 ≤ η i := by
    filter_upwards [deriv,tiny,pos,lim.eventually (gt_mem_nhds (show (0:ℝ)<1/4 by norm_num))] with i hd ht hp hs
    have diff := hd.2.2.trans (mul_le_mul_of_nonneg_left ht zero_le_one)
    rw [pow_one,pow_one,one_mul] at diff
    have read := width (J.anchors.admissible (J.indexAt D C.earlier i))
    change ρ i = R.width.current I (y i) at read
    change dist (R.width.current I (y i)) (η i) ≤ η i^2 at diff
    rw [← read,Real.dist_eq] at diff
    have lower : η i^2 ≤ ρ i := by nlinarith [(abs_le.mp diff).1]
    have upper : ρ i ≤ 2*η i := by
      have := mul_le_mul_of_nonneg_left (show η i ≤ 1 by linarith) hp.le
      nlinarith [(abs_le.mp diff).2]
    have nonneg : 0 ≤ ρ i := (pow_nonneg hp.le 2).trans lower
    have bound : ρ i^2 ≤ (2*η i)^2 := pow_le_pow_left₀ nonneg upper 2
    have last : (2*η i)^2 ≤ η i := by nlinarith [mul_nonneg hp.le (show 0≤1-4*η i by linarith)]
    exact ⟨lower,bound.trans last⟩
  have refPos := (R.selected_width_limits calculus).1
  have ρPos := (Endpoint.indexAt_strictMono C.earlier).tendsto_atTop.eventually reg.vanishes.1
  have ρLim := reg.vanishes.2.comp (Endpoint.indexAt_strictMono C.earlier).tendsto_atTop
  have compare := square_le_of_log_error (refPos.and ρPos) ρLim (error.mono fun _ h => by rwa [abs_sub_comm])
  have compare' := square_le_of_log_error (ρPos.and refPos) (R.selected_width_limits calculus).2 error
  filter_upwards [squared,compare,compare',pos,refPos] with i hs h₁ h₂ hp hr
  change 0<η i ∧ 0<R.referenceWidth i ∧ η i^4 ≤ R.referenceWidth i ∧ (R.referenceWidth i)^4 ≤ η i
  refine ⟨hp,hr,?_,?_⟩
  · rw [show (4:ℕ)=2*2 by decide,pow_mul]
    exact (pow_le_pow_left₀ (pow_nonneg hp.le _) hs.1 _).trans h₁
  · rw [show (4:ℕ)=2*2 by decide,pow_mul]
    exact (pow_le_pow_left₀ (pow_nonneg hr.le _) h₂ _).trans hs.2

/-- The selected transcendental width at the corrected lower hit
still dominates every power-small physical transverse reference. -/
theorem reference_transverse_negligible (calculus : Packages.FormulaPacketClosure source)
    (reg : w.Regular J)
    (width : EqOn (w.current J) (R.width.current I ∘ I.inputAt J R.augmented.2.2.2.1) J.field.core.realDomain)
    (small : ∀ N : ℕ, ∀ᶠ i in atTop, |R.physicalWidth i| ≤ (R.width.current I (I.anchors.point i))^N)
    (error : ∀ᶠ i in atTop, |Real.log (R.referenceWidth i) - Real.log (C.hitScale (w.current J ∘ J.anchors.point) i)| ≤ 1) :
    ∀ N : ℕ, ∀ᶠ i in atTop, |R.physicalWidth (R.referenceIndex i)| ≤ R.referenceWidth i^N := by
  have compare := reference_anchor_width_comparison (R := R) calculus reg width small error
  intro N
  filter_upwards [R.referenceIndex_strictMono.tendsto_atTop.eventually (small (4*N)),compare] with i hi hc
  change |R.physicalWidth (R.referenceIndex i)| ≤ (R.base (R.referenceIndex i))^(4*N) at hi
  rw [pow_mul] at hi
  exact hi.trans (pow_le_pow_left₀ (pow_nonneg hc.1.le _) hc.2.2.1 _)

#print axioms reference_anchor_width_comparison
#print axioms reference_transverse_negligible

end Hilbert16.CleanRoom.LiftRequest
