import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.BoundedHistoryReadiness
import Hilbert16.CleanRoom.Calculus.BoundedStripReadback
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.CertifiedWindowRecut
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartRebase
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWindowCertifiedHistories
import Hilbert16.CleanRoom.Tools.JointLawWindowTrackedRecut
/-! # The exact final restriction of the selected bounded lift -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {growth : PacketRequest m n k b → ℝ}
  {near : Set (ComplexSpace n)} {W : PacketRequest m n k b} {ι : Type}

private theorem certified_on_eq_restriction {R : PacketRequest m n k b} {T U Z : PacketTest F n b R}
    {O : PacketTest F n b W} {s a : ℝ} {E : PacketEvaluation C T} {E' : PacketEvaluation C Z}
    {lift : Bool → Fin m → Tag} {sign : Bool} {j : Fin m} {z : ℂ}
    (same : Z = U) (cut : PacketTestStartRestriction T U s a)
    (held : CertifiedPointClauses O lift T E sign j z) (lifts : E'.lift = E.lift) (past : s < z.re) :
    CertifiedPointClauses O lift Z E' sign j z := by
  subst Z
  exact held.on_restriction cut lifts past

/-- The selected native reply is restricted two units to the right.
The units retained in the larger response pay the uniform clock-free
forward comparisons, and the same original values and calibration
remain on the re-evaluated family.
Source: `03-separation.tex:91–112,142–172,1335–1392`; `04-calculus.tex:46–77,795–817`. -/
theorem WindowTrackedFamily.finishLift_along_withGeometry (P : ScalarAnswers V.carrier C growth) (a : P.Answer)
    {A : ControlledPacketTests F b W ι} (index : ℕ → ι)
    {B : ControlledPacketTests F b (P.working a) ℕ} {E : ∀ q, PacketEvaluation C (B.test q)}
    (tracked : WindowTrackedFamily V near growth B E) (strips : BoundedTestStrips B.test)
    (shape : ∀ e ∈ B.threshold.comparisons, RateGapExpression e.1)
    {side : ℝ} (within : ∀ q, (B.test q).geometry.sideWeight ≤ side)
    (anchors : Tendsto (fun q => (B.test q).workingAnchor) atTop atTop)
    (rate : ∀ q j u, (B.test q).geometry.commonStart + 2 < u →
      (B.test q).path.referenceLog j u ≤ 2 * (B.test q).path.rate j u)
    (forward : ∀ H : RateThreshold m, (∀ e ∈ H.comparisons, RateGapExpression e.1) →
      ∀ᶠ q in atTop, ∀ u, (B.test q).geometry.commonStart + 1 ≤ u → H.Ready (B.test q).path u)
    {lift : ι → Bool → Fin m → Tag} {sign : Bool} {j : Fin m} {z : ℕ → ℂ} {Lc : ℕ → ℝ}
    (calibrated : ∀ q, CertifiedPathWindow (A.test (index q)) (B.test q))
    (points : ∀ q, CertifiedPointClauses (A.test (index q)) (lift (index q)) (B.test q) (E q) sign j (z q))
    (past : ∀ q, (B.test q).geometry.commonStart + 2 < (z q).re)
    (lead : ∀ q, (B.test q).geometry.commonStart + 2 + Lc q ≤ (z q).re) :
    let K : Blueprint.ComplexPathLiftControl := ⟨B.commonBound, B.commonBound_positive, B.smallJets,
      B.geometry_error, B.polylogBound, B.bufferBound⟩
    ∃ (D : ControlledPacketTests F b (P.working a) ℕ) (E' : ∀ q, PacketEvaluation C (D.test q))
      (_ : DifferentiatedPacketBounds D E') (_ : UniformFamilyControls D),
      WindowTrackedFamily V near growth D E' ∧ D.UniformClockFreeThresholds ∧
      (∀ e ∈ D.threshold.comparisons, e.1.ClockFree ∨ e.1 = RateExpression.sinceAnchor) ∧
      Tendsto (fun q => (D.test q).workingAnchor) atTop atTop ∧
      (∀ q j u, (D.test q).geometry.commonStart < u → (D.test q).path.referenceLog j u ≤ 2 * (D.test q).path.rate j u) ∧
      WithinControls D K B.threshold side ∧ BoundedTestStrips D.test ∧
      (∀ q, CertifiedPathWindow (A.test (index q)) (D.test q)) ∧
      (∀ q, (D.test q).workingAnchor - (P.working a).backstep + Lc q ≤ (z q).re) ∧
      (∀ q, CertifiedPointClauses (A.test (index q)) (lift (index q)) (D.test q) (E' q) sign j (z q)) ∧
      ∀ q, (D.test q).geometry.epsilon = (B.test q).geometry.epsilon ∧
        (D.test q).geometry.sidePower = (B.test q).geometry.sidePower := by
  let R := P.working a
  let anchor (q : ℕ) := (B.test q).workingAnchor + 2
  obtain ⟨cut, flag, reply, family, held, marks⟩ :=
    tracked.exists_recutReply P a anchor (fun q => le_add_of_nonneg_right (by norm_num))
  let D := reply.family
  let E' := reply.evaluation
  have actual (q : ℕ) : D.test q = cut.family.test q := congrArg (fun A => A.test q) family
  have thresholds : D.threshold = B.threshold := (congrArg (fun A => A.threshold) family).trans cut.threshold
  have newStart (q : ℕ) : (D.test q).geometry.commonStart = (B.test q).geometry.commonStart + 2 := by
    rw [actual, (cut.tests q).start, (B.test q).geometry_backstep]
    dsimp [anchor, R]
    ring
  have lower (q : ℕ) : (B.test q).workingAnchor - R.backstep ≤ (D.test q).workingAnchor - R.backstep := by
    rw [← (B.test q).geometry_backstep, ← (D.test q).geometry_backstep, newStart]
    linarith
  obtain ⟨controls⟩ := familyControls_of_angular held.angular
  refine ⟨D, E', reply.bounds, controls, held, ?_, ?_, ?_, ?_, ?_, ?_, fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_⟩
  · intro H clock names back enough
    obtain ⟨q₀, ready⟩ := eventually_atTop.mp (forward H fun e he => by
      obtain ⟨t, ht, eq⟩ := names e he
      rw [eq]
      exact shape t (thresholds ▸ ht))
    refine ⟨q₀, fun q after u late => ?_⟩
    rw [actual, (cut.tests q).path]
    have start := newStart q
    rw [(D.test q).geometry_backstep] at start
    exact ready q after u (by linarith)
  · intro e he
    rw [thresholds] at he
    exact Or.inl (shape e he).clockFree
  · have tends := tendsto_atTop_add_const_right _ 2 anchors
    exact tends.congr fun q => by rw [actual, (cut.tests q).anchor]
  · intro q l u late
    rw [newStart] at late
    rw [actual, (cut.tests q).path]
    exact rate q l u late
  · refine ⟨fun e he => thresholds ▸ he, ?_, fun L u => ?_, fun u => ?_, fun q => ?_⟩
    · rw [show D.commonBound = cut.family.commonBound from congrArg (fun A => A.commonBound) family, cut.commonBound]
    · rw [show D.smallJets = cut.family.smallJets from congrArg (fun A => A.smallJets) family, cut.smallJets]
    · rw [show D.geometry_error = cut.family.geometry_error from congrArg (fun A => A.geometry_error) family, cut.geometry_error]
    · rw [actual, (cut.tests q).polylogPower, (cut.tests q).bufferPower, (cut.tests q).sideWeight]
      exact ⟨B.polylog_bound q, B.buffer_bound q, within q⟩
  · have ordinary (q : ℕ) : (D.test q).ordinary = (B.test q).ordinary :=
      (congrArg (fun t => t.ordinary) (actual q)).trans (cut.tests q).ordinary
    exact strips.readback id (fun q => congrArg OrdinaryTest.value (ordinary q))
      (fun q => by change _ ⊆ (D.test q).ordinary.domain; rw [ordinary q]; exact Set.Subset.rfl) lower
  · have cutLater : (B.test q).workingAnchor - R.backstep ≤ (cut.family.test q).workingAnchor - R.backstep :=
      actual q ▸ lower q
    exact (actual q).symm ▸ (calibrated q).on_restriction (cut.tests q) cutLater
  · rw [← (D.test q).geometry_backstep, newStart]
    exact lead q
  · have aligned : (E' q).lift = (E q).lift := (funext fun s => funext fun l => reply.lifts q s l).trans (marks q)
    have later : anchor q - R.backstep < (z q).re := by
      have start := newStart q
      rw [(D.test q).geometry_backstep, actual, (cut.tests q).anchor] at start
      exact start.symm ▸ past q
    exact certified_on_eq_restriction (actual q) (cut.tests q) (points q) aligned later

  · rw [actual]
    exact ⟨(cut.tests q).epsilon, (cut.tests q).sidePower⟩

/-- The final restriction with one prescribed lead at all points. -/
theorem WindowTrackedFamily.finishLift_withGeometry (P : ScalarAnswers V.carrier C growth) (a : P.Answer)
    {A : ControlledPacketTests F b W ι} (index : ℕ → ι)
    {B : ControlledPacketTests F b (P.working a) ℕ} {E : ∀ q, PacketEvaluation C (B.test q)}
    (tracked : WindowTrackedFamily V near growth B E) (strips : BoundedTestStrips B.test)
    (shape : ∀ e ∈ B.threshold.comparisons, RateGapExpression e.1)
    {side : ℝ} (within : ∀ q, (B.test q).geometry.sideWeight ≤ side)
    (anchors : Tendsto (fun q => (B.test q).workingAnchor) atTop atTop)
    (rate : ∀ q j u, (B.test q).geometry.commonStart + 2 < u →
      (B.test q).path.referenceLog j u ≤ 2 * (B.test q).path.rate j u)
    (forward : ∀ H : RateThreshold m, (∀ e ∈ H.comparisons, RateGapExpression e.1) →
      ∀ᶠ q in atTop, ∀ u, (B.test q).geometry.commonStart + 1 ≤ u → H.Ready (B.test q).path u)
    {lift : ι → Bool → Fin m → Tag} {sign : Bool} {j : Fin m} {z : ℕ → ℂ} {Lc : ℝ}
    (calibrated : ∀ q, CertifiedPathWindow (A.test (index q)) (B.test q))
    (points : ∀ q, CertifiedPointClauses (A.test (index q)) (lift (index q)) (B.test q) (E q) sign j (z q))
    (past : ∀ q, (B.test q).geometry.commonStart + 2 < (z q).re)
    (lead : ∀ q, (B.test q).geometry.commonStart + 2 + Lc ≤ (z q).re) :
    let K : Blueprint.ComplexPathLiftControl := ⟨B.commonBound, B.commonBound_positive, B.smallJets,
      B.geometry_error, B.polylogBound, B.bufferBound⟩
    ∃ (D : ControlledPacketTests F b (P.working a) ℕ) (E' : ∀ q, PacketEvaluation C (D.test q))
      (_ : DifferentiatedPacketBounds D E') (_ : UniformFamilyControls D),
      WindowTrackedFamily V near growth D E' ∧ D.UniformClockFreeThresholds ∧
      (∀ e ∈ D.threshold.comparisons, e.1.ClockFree ∨ e.1 = RateExpression.sinceAnchor) ∧
      Tendsto (fun q => (D.test q).workingAnchor) atTop atTop ∧
      (∀ q j u, (D.test q).geometry.commonStart < u → (D.test q).path.referenceLog j u ≤ 2 * (D.test q).path.rate j u) ∧
      WithinControls D K B.threshold side ∧ BoundedTestStrips D.test ∧
      (∀ q, CertifiedPathWindow (A.test (index q)) (D.test q)) ∧
      (∀ q, (D.test q).workingAnchor - (P.working a).backstep + Lc ≤ (z q).re) ∧
      (∀ q, CertifiedPointClauses (A.test (index q)) (lift (index q)) (D.test q) (E' q) sign j (z q)) ∧
      ∀ q, (D.test q).geometry.epsilon = (B.test q).geometry.epsilon ∧
        (D.test q).geometry.sidePower = (B.test q).geometry.sidePower :=
  WindowTrackedFamily.finishLift_along_withGeometry P a index tracked strips shape within anchors rate forward
    (Lc := fun _ => Lc) calibrated points past lead

/-- The recut reply with its original certified point comparisons. -/
theorem WindowTrackedFamily.finishLift (P : ScalarAnswers V.carrier C growth) (a : P.Answer)
    {A : ControlledPacketTests F b W ι} (index : ℕ → ι)
    {B : ControlledPacketTests F b (P.working a) ℕ} {E : ∀ q, PacketEvaluation C (B.test q)}
    (tracked : WindowTrackedFamily V near growth B E) (strips : BoundedTestStrips B.test)
    (shape : ∀ e ∈ B.threshold.comparisons, RateGapExpression e.1)
    {side : ℝ} (within : ∀ q, (B.test q).geometry.sideWeight ≤ side)
    (anchors : Tendsto (fun q => (B.test q).workingAnchor) atTop atTop)
    (rate : ∀ q j u, (B.test q).geometry.commonStart + 2 < u →
      (B.test q).path.referenceLog j u ≤ 2 * (B.test q).path.rate j u)
    (forward : ∀ H : RateThreshold m, (∀ e ∈ H.comparisons, RateGapExpression e.1) →
      ∀ᶠ q in atTop, ∀ u, (B.test q).geometry.commonStart + 1 ≤ u → H.Ready (B.test q).path u)
    {lift : ι → Bool → Fin m → Tag} {sign : Bool} {j : Fin m} {z : ℕ → ℂ} {Lc : ℝ}
    (calibrated : ∀ q, CertifiedPathWindow (A.test (index q)) (B.test q))
    (points : ∀ q, CertifiedPointClauses (A.test (index q)) (lift (index q)) (B.test q) (E q) sign j (z q))
    (past : ∀ q, (B.test q).geometry.commonStart + 2 < (z q).re)
    (lead : ∀ q, (B.test q).geometry.commonStart + 2 + Lc ≤ (z q).re) :
    let K : Blueprint.ComplexPathLiftControl := ⟨B.commonBound, B.commonBound_positive, B.smallJets,
      B.geometry_error, B.polylogBound, B.bufferBound⟩
    ∃ (D : ControlledPacketTests F b (P.working a) ℕ) (E' : ∀ q, PacketEvaluation C (D.test q))
      (_ : DifferentiatedPacketBounds D E') (_ : UniformFamilyControls D),
      WindowTrackedFamily V near growth D E' ∧ D.UniformClockFreeThresholds ∧
      (∀ e ∈ D.threshold.comparisons, e.1.ClockFree ∨ e.1 = RateExpression.sinceAnchor) ∧
      Tendsto (fun q => (D.test q).workingAnchor) atTop atTop ∧
      (∀ q j u, (D.test q).geometry.commonStart < u → (D.test q).path.referenceLog j u ≤ 2 * (D.test q).path.rate j u) ∧
      WithinControls D K B.threshold side ∧ BoundedTestStrips D.test ∧
      (∀ q, CertifiedPathWindow (A.test (index q)) (D.test q)) ∧
      (∀ q, (D.test q).workingAnchor - (P.working a).backstep + Lc ≤ (z q).re) ∧
      ∀ q, CertifiedPointClauses (A.test (index q)) (lift (index q)) (D.test q) (E' q) sign j (z q) := by
  obtain ⟨D, E', bounds, controls, held, forward', split, far, rate', within', strip, calibrate, behind, read, _⟩ :=
    WindowTrackedFamily.finishLift_withGeometry P a index tracked strips shape within anchors rate forward
      calibrated points past lead
  exact ⟨D, E', bounds, controls, held, forward', split, far, rate', within', strip, calibrate, behind, read⟩

#print axioms WindowTrackedFamily.finishLift_along_withGeometry
#print axioms WindowTrackedFamily.finishLift_withGeometry
#print axioms WindowTrackedFamily.finishLift

end Hilbert16.CleanRoom.JointGrowth
