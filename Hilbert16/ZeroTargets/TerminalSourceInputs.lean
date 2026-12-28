import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.RootTargets.RootThreshold
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.DefectCorrection
import Hilbert16.Separation.RateDefects
import Hilbert16.ZeroTargets.Pending.TerminalSourceExists
/-!
# Explicit inputs of the terminal source

The terminal source of a selected prefix whose request has the terminal room, uses and transition
is built from finitely many choices: the transition budgets and compact ordinary sets, a left edge
past which the far threshold is ready and the geometry error small, a cutoff-ready record whose
conditions hold at every far-ready source point, compact majorants of the children's coefficients and
jets, the raw growth, the free-logarithm barrier, the source envelope and the forward shifts.
Fixing them as data makes every constant of the source an explicit function of the data, so that
families of prefixes with common data have common constants.
Source: 03-separation.tex:435–500,1065–1147,1226–1238.
-/

noncomputable section

namespace Hilbert16.ZeroTargets

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

/-- At every far-ready point of a coupled source of `G`, the geometry error is within the source
tolerance and the conditions of the cutoff-ready record hold. -/
def TerminalCutoffAt {p : Fin m} {ell : Space m} (G : SelectedCoupledPrefix V p ell) (a : ℝ)
    (cutoff : TerminalCutoffReady G.coupled G.control a G.coupled.sourcePrecision) : Prop :=
  ∀ sign (q : Fin (G.coupled.packet () sign).sourceCount) z,
    z ∈ (G.test.geometry.room sign ((G.coupled.packet () sign).sourceBand q)).domain →
    G.control.far.threshold.Ready G.test.path z.re →
    ((G.coupled.packet () sign).source q).value z ≠ 0 →
      G.test.geometry.error.value z.re ≤ G.coupled.sourcePrecision ^ 2 / (2 * (1 + |a|)) ∧
      G.test.geometry.error.value z.re ≤ min cutoff.delta (1 / 2) ∧
      (∀ sign j w, w.re = z.re → w ∈ (G.test.geometry.room sign j).domain → |w.im| ≤ 1) ∧
      (∀ i l, i < l → cutoff.gapLevel ≤ G.test.path.referenceLog i z.re -
        G.test.path.referenceLog l z.re) ∧
      Antitone (fun t => G.test.path.referenceLog t z.re) ∧
      ∀ child : Fin m,
        (1 + |a|) * Real.exp (G.test.geometry.constant * G.test.path.referenceLog p z.re) *
          Real.exp (1 + (G.control.bufferPower : ℝ) *
            (G.test.path.referenceLog child z.re + Real.log cutoff.cosineK) +
            (G.request.taylorOrder + 2 : ℝ) * G.family.commonBound) ≤
          (G.coupled.sourcePrecision ^ 2 / 2) * Real.exp (cutoff.coeffMin *
            Real.exp (G.test.path.referenceLog child z.re) /
              (2 * (G.family.commonBound + 1) *
                (1 + G.test.path.referenceLog child z.re) ^ (G.control.bufferPower + 5)))

/-- The data from which the terminal source of `G` is built. -/
structure TerminalSourceInputs {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (a : ℝ) (last : p.val + 1 = m) where
  lastFree : Fin k
  last_free : F.freeNode lastFree = p
  /-- The terminal room, the vanishing earlier children and the terminal collar uses. -/
  coefficient_room : ∀ sign,
    G.request.ordinary.larger ⊆ (C.coefficient sign (Function.update ell p a)).domain
  earlier_room : ∀ c, c ∈ earlierChildSet C p ell a → ∀ sign t,
    t ∈ G.request.ordinary.larger →
    (C.coefficient sign (Function.update ell p c)).value t = 0
  uses : ∀ sign, (⟨sign, PacketLabel.child p (prefixCoefficients ell p) a, none, p, .collar⟩ :
    PacketDomainUse m) ∈ G.request.domainUses
  /-- The requested terminal transitions and their compact ordinary sets. -/
  budget : Bool → ℝ
  budget_gt : ∀ sign, a < budget sign
  budget_transition : ∀ sign,
    (⟨sign, p, prefixCoefficients ell p, budget sign⟩ : TransitionRequest m) ∈
      G.request.transitions
  compact : Bool → Set (ComplexSpace n)
  compact_isCompact : ∀ sign, IsCompact (compact sign)
  larger_subset : ∀ sign, G.request.ordinary.larger ⊆ compact sign
  compact_domain : ∀ sign c, (c = a ∨ c ∈ C.tree.children sign p (prefixCoefficients ell p)) →
    c < max 0 (budget sign) + 1 →
      compact sign ⊆ (C.coefficient sign (Function.update ell p c)).domain
  /-- A left edge past which the far threshold is ready and the geometry error is small. -/
  left : ℝ
  left_ready : ∀ u, left ≤ u → G.control.far.threshold.Ready G.test.path u
  left_error : ∀ u, left ≤ u → G.test.geometry.error.value u ≤ 1 / 100
  /-- The cutoff-ready record of the source estimates; at every far-ready point of a source the
  geometry error is within the source tolerance and the cutoff conditions hold. -/
  cutoff : TerminalCutoffReady G.coupled G.control a G.coupled.sourcePrecision
  source_points : TerminalCutoffAt G a cutoff
  /-- Compact majorants of the bounded children's coefficients and requested jets. -/
  coefficientBound : ℝ
  coefficientBound_nonneg : 0 ≤ coefficientBound
  coefficient_bound : ∀ sign c, c ∈ C.tree.children sign p (prefixCoefficients ell p) →
    c < max 0 (budget sign) + 1 → ∀ x ∈ compact sign,
      ‖(C.coefficient sign (Function.update ell p c)).value x‖ ≤ coefficientBound
  jetBound : ℝ
  jetBound_nonneg : 0 ≤ jetBound
  jet_bound : ∀ sign c, c ∈ C.tree.children sign p (prefixCoefficients ell p) →
    c < max 0 (budget sign) + 1 → ∀ word ∈ G.request.derivatives,
      ∀ x : ComplexSpace (n + k), terminalOrdinaryProjection x ∈ compact sign →
        ‖complexIndependentJet word
          (fun y => (C.coefficient sign (Function.update ell p c)).value
            (terminalOrdinaryProjection y)) x‖ ≤ jetBound
  /-- The raw growth of the coupled value. -/
  growth : CoupledGrowth G.coupled
  /-- The free-logarithm barrier of the last free node. -/
  barrierRate : ℝ
  barrierShift : ℝ
  barrierRate_pos : 0 < barrierRate
  barrierShift_nonneg : 0 ≤ barrierShift
  barrier : ∀ i z, (G.family.test i).geometry.commonStart + barrierShift ≤ z.re →
    (∀ sign, signedHeight sign z ≤ ((G.family.test i).geometry.room sign p).good z.re) →
      |((G.family.test i).path.freeLog z lastFree).im| < Real.pi / 2 ∧
      |((G.family.test i).path.freeLog z lastFree).re -
        (G.family.test i).path.referenceLog p z.re| ≤ 1 ∧
      Real.exp (barrierRate * z.re) / 2 *
          (Complex.exp ((G.family.test i).path.freeLog z lastFree)).re ≤
        (Complex.exp ((G.family.test i).path.freeLog z lastFree) *
          Complex.exp ((barrierRate : ℂ) * z)).re ∧
      2 ≤ (Complex.exp ((G.family.test i).path.freeLog z lastFree)).re
  /-- The source envelope of the coupled sources. -/
  envelope : CoupledSourceEnvelope G.coupled
  /-- Forward shifts after the common start. -/
  growthShift : ℝ
  growthShift_nonneg : 0 ≤ growthShift
  growth_ready : ∀ i u, (G.family.test i).geometry.commonStart + growthShift ≤ u →
    growth.threshold.Ready (G.family.test i).path u
  farShift : ℝ
  farShift_nonneg : 0 ≤ farShift
  far_ready : ∀ i u, (G.family.test i).geometry.commonStart + farShift ≤ u →
    G.control.far.threshold.Ready (G.family.test i).path u
  envelopeShift : ℝ
  envelopeShift_nonneg : 0 ≤ envelopeShift
  envelope_ready : ∀ i u, (G.family.test i).geometry.commonStart + envelopeShift ≤ u →
    envelope.far.threshold.Ready (G.family.test i).path u
  backShift : ℝ
  backShift_nonneg : 0 ≤ backShift
  back : ∀ i (v u : ℝ), (G.family.test i).geometry.commonStart < v → v + backShift ≤ u →
    3 * (G.family.test i).path.referenceLog p v ≤ (G.family.test i).path.referenceLog p u

/- Reading the proof of `exists_terminalIsolationSource` (Pending/TerminalSourceExists.lean :4631) with these
inputs: `lastFree ↦ I.lastFree`; `hroom, hearlier, huses ↦ I.coefficient_room, I.earlier_room, I.uses`;
`transitionBudget, compactOrdinary ↦ I.budget, I.compact` (with `budget_gt`, `budget_transition`,
`compact_isCompact`, `larger_subset`, `compact_domain`); `readyStart, errorStart ↦ I.left` (`hready, herror ↦
I.left_ready, I.left_error`); `cutoffReady ↦ I.cutoff`; `sourceErrorStart ↦ I.sourceErrorStart`
(`hsourceErrorAfter` and `cutoffReady.after z.re _` at the source points from `I.source_points`, so the case
`htail` of `hsourceFactorBound` is always the late one); `sourceFactorConstant ↦ I.sourceFactor` (`= 0`);
`Btrue, Bfalse, coefficientBound ↦ I.coefficientBound`; `jetBound ↦ I.jetBound`; `boundedChildren ↦ I.boundedChildren`; `left ↦ I.leftEdge`; `N ↦ I.narrowing`; `normalizer, value
↦ I.normalizer, I.value`; `hEval ↦ I.evaluation`; `oldSource ↦ I.oldSource`; `growth ↦ I.growth`;
`aBarrier, sAngle, hangle ↦ I.barrierRate, I.barrierShift, I.barrier`; `Senv ↦ I.envelope`; `Ccorr ↦
correctionConstant` (`Classical.choose_spec`); `sGrowth, sFar, sEnv, sBack ↦ I.growthShift, I.farShift,
I.envelopeShift, I.backShift`; the remaining constants are the definitions below. -/

namespace TerminalSourceInputs

variable {p : Fin m} {ell : Space m} {G : SelectedCoupledPrefix V p ell} {a : ℝ}
  {last : p.val + 1 = m}

/-- The normalizer needs no early-range allowance: every far-ready source point satisfies the
cutoff conditions (`source_points`). -/
def sourceFactor (_I : TerminalSourceInputs G a last) : ℝ := 0

theorem sourceFactor_nonneg (I : TerminalSourceInputs G a last) : 0 ≤ I.sourceFactor :=
  le_refl 0

/-- The narrowing of the member geometry at the last band. -/
def narrowing (_I : TerminalSourceInputs G a last) : AngularNarrowing G.test.geometry p :=
  terminalNarrowing G.test.geometry p last

/-- The normalizer `exp (a · exp Z_p)` of the terminal source. -/
def normalizer (I : TerminalSourceInputs G a last) : ℂ → ℂ := fun z =>
  Complex.exp ((a : ℂ) * Complex.exp (G.test.path.freeLog z I.lastFree))

/-- The normalized coupled value. -/
def value (I : TerminalSourceInputs G a last) : Bool → ℂ → ℂ := fun sign z =>
  (G.coupled.packet () sign).value z * I.normalizer z

/-- The selected prefix and terminal raw label are both represented on
the admitted part of the terminal collar. Source: 03-separation.tex:91–147,1118–1136. -/
def evaluation (I : TerminalSourceInputs G a last) (sign : Bool) :
    FormulaEvaluation (G.evaluation ()) (childIsolationFormula C sign p ell a)
      {z ∈ (I.narrowing.geometry.room sign p).collar |
        G.test.InWindow G.coupled.bounds.threshold z.re} :=
  terminalFormulaEvaluation (G.evaluation ()) sign p ell a
    (fun _ hz => I.narrowing.domains sign p hz.1.1)
    (fun z hz => (G.coupled.bounds.coverage () z hz.2).1 sign _
      (Or.inl ⟨p, prefixCoefficients ell p, rfl, G.control.raw_labels sign p le_rfl,
        BandRoom.fringe_subset_belowSide _ (terminalRoom_collar_subset_fringe _
          (terminalNarrowRoom_collar_subset G.test.geometry p sign p hz.1))⟩))
    (fun z hz => (G.coupled.bounds.coverage () z hz.2).1 sign _
      (Or.inr ⟨_, I.uses sign, rfl, rfl, rfl, Or.inr (Or.inr last),
        terminalNarrowRoom_collar_subset G.test.geometry p sign p hz.1⟩))

/-- The coupled sources, read with the control's far threshold. -/
def oldSource (_I : TerminalSourceInputs G a last) (sign : Bool)
    (q : Fin (G.coupled.packet () sign).sourceCount) :
    PacketSource (G.evaluation ()) sign ((G.coupled.packet () sign).sourceBand q)
      G.control.far.threshold :=
  Hilbert16.RootTargets.packetSource_of_stronger
    (fun u h => G.control.far.packet_ready () u h) ((G.coupled.packet () sign).source q)

/-- The children below the budget of a lateral side are finitely many. -/
theorem boundedChildren_finite (I : TerminalSourceInputs G a last) (sign : Bool) :
    (C.tree.children sign p (prefixCoefficients ell p) ∩
      Set.Iio (max 0 (I.budget sign) + 1)).Finite := by
  apply (C.tree.children_left_finite sign p (prefixCoefficients ell p)
    (max 0 (I.budget sign) + 1)).subset
  intro c hc
  have hlt : c < max 0 (I.budget sign) + 1 := by
    simpa only [Set.mem_Iio] using hc.2
  exact ⟨hc.1, le_of_lt hlt⟩

/-- The children below the budget. -/
def boundedChildren (I : TerminalSourceInputs G a last) (sign : Bool) : Finset ℝ :=
  (I.boundedChildren_finite sign).toFinset

/-- The positive gaps from `a` to the later bounded children and to the budget. -/
def positiveGaps (I : TerminalSourceInputs G a last) (sign : Bool) : Finset ℝ :=
  insert (I.budget sign - a)
    (((I.boundedChildren sign).filter (fun c => decide (a < c))).image (fun c => c - a))

/-- The smallest positive gap over both lateral sides. -/
def globalGap (I : TerminalSourceInputs G a last) : ℝ :=
  min ((I.positiveGaps true).min' ⟨I.budget true - a, Finset.mem_insert_self _ _⟩)
    ((I.positiveGaps false).min' ⟨I.budget false - a, Finset.mem_insert_self _ _⟩)

/-- The lower bound of the collar margin at band `p`. -/
def marginLower (_I : TerminalSourceInputs G a last) : ℝ :=
  Real.exp (-(1 / 100 : ℝ)) * G.test.geometry.epsilon p / 2

/-- The precision of the terminal source. -/
def sourcePrecision (I : TerminalSourceInputs G a last) : ℝ :=
  min (G.coupled.sourcePrecision / 2) (I.globalGap * I.marginLower / 2)

/-- The start of the source tail estimates. -/
def sourceErrorStart (I : TerminalSourceInputs G a last) : ℝ :=
  max G.test.geometry.commonStart I.cutoff.start

/-- The number of bounded children, over both lateral sides. -/
def childCount (I : TerminalSourceInputs G a last) : ℝ :=
  max ((I.boundedChildren true).card : ℝ) ((I.boundedChildren false).card : ℝ)

/-- The derivative scale of the child exponentials. -/
def scaleFactor (I : TerminalSourceInputs G a last) : ℝ :=
  max (max 1 |a|) (max (Finset.sum (I.boundedChildren true) (fun c => |a - c|))
    (Finset.sum (I.boundedChildren false) (fun c => |a - c|)))

/-- The inflation of the requested derivative words. -/
def wordInflation (I : TerminalSourceInputs G a last) : ℝ :=
  Finset.sum G.request.derivatives (fun w => (2 : ℝ) ^ w.length * I.scaleFactor ^ w.length)

/-- The jet inflation of the isolation estimates. -/
def jetInflation (I : TerminalSourceInputs G a last) : ℝ :=
  I.wordInflation * (G.coupled.bounds.constant + I.childCount * I.jetBound)

/-- The constant of the collar and source estimates. -/
def terminalConstant (I : TerminalSourceInputs G a last) : ℝ :=
  G.coupled.commonBound * Real.exp I.sourceFactor + G.coupled.bounds.constant +
    I.childCount * I.coefficientBound + I.jetInflation + 1

/-- The first left edge clears the path start, common start, chosen
threshold and working window. Source: 03-separation.tex:91–112,1118–1136. -/
def leftEdge (I : TerminalSourceInputs G a last) : ℝ :=
  max (max (G.test.path.start + 1) G.test.geometry.commonStart)
    (max I.left (G.test.workingAnchor - G.request.backstep))

theorem window_le_leftEdge (I : TerminalSourceInputs G a last) :
    G.test.workingAnchor - G.request.backstep ≤ I.leftEdge :=
  (le_max_right _ _).trans (le_max_right _ _)

theorem inWindow_of_leftEdge (I : TerminalSourceInputs G a last) {u : ℝ} (hu : I.leftEdge ≤ u) :
    G.test.InWindow G.coupled.bounds.threshold u :=
  ⟨I.window_le_leftEdge.trans hu, G.control.far.packet_ready () u
    (I.left_ready u ((le_max_left _ _).trans ((le_max_right _ _).trans hu)))⟩

/-- The common forward shift of the growth, far, envelope and barrier thresholds. -/
def shiftBundle (I : TerminalSourceInputs G a last) : ℝ :=
  max (max (max (max I.growthShift I.farShift) I.envelopeShift) I.barrierShift) I.growth.backstep

/-- The width of the correction strip. -/
def stripWidth (_I : TerminalSourceInputs G a last) : ℝ :=
  G.test.geometry.constant ^ 2

/-- The amplitude of one source after the precision loss. -/
def sourceAmplitude (I : TerminalSourceInputs G a last) : ℝ :=
  G.coupled.commonBound * Real.exp I.sourceFactor *
    (I.sourcePrecision * I.envelope.costConstant)⁻¹

/-- The amplitude of the exact defect. -/
def defectAmplitude (I : TerminalSourceInputs G a last) : ℝ :=
  (G.coupled.sourceCount : ℝ) * I.sourceAmplitude

/-- The constant of the half-strip defect correction, chosen once. -/
def correctionConstant : ℝ :=
  Classical.choose Hilbert16.Separation.exists_zeroExtendedPathDefect_correction_bound

/-- The level past which the defect correction is small. -/
def correctionFloor (I : TerminalSourceInputs G a last) : ℝ :=
  Real.log (max (correctionConstant * (1 + 2 * I.stripWidth) * I.defectAmplitude) 1)

/-- The start of the inner field. -/
def innerShift (I : TerminalSourceInputs G a last) : ℝ :=
  max (max I.leftEdge G.test.geometry.commonStart) I.correctionFloor + I.shiftBundle +
    I.backShift + |G.request.safeIntervalLength| + 1

/-- The left edge of the terminal source. -/
def fieldLeft (I : TerminalSourceInputs G a last) : ℝ :=
  max I.leftEdge I.innerShift

/-- The slope of the safe-column barrier. -/
def growthSlope (I : TerminalSourceInputs G a last) : ℝ :=
  I.growth.constant + |a|

/-- The constant bounding the terminal value past the left edge. -/
def fieldConstant (I : TerminalSourceInputs G a last) : ℝ :=
  max I.terminalConstant
    (Real.exp (I.terminalConstant + I.coefficientBound + 1 + 8 * (4 * I.growthSlope + 1)) + 1)

end TerminalSourceInputs

end Hilbert16.ZeroTargets
