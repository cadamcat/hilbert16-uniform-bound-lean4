import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.AngularControlsDomainRestriction
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.ExplicitFreePath
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.GraphFrameTrials
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.LeftSlackControl
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLiteralReference
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWindowTrials
import Hilbert16.CleanRoom.Calculus.PreparedTrialFreeRay
import Hilbert16.CleanRoom.Calculus.RealBackstep
import Hilbert16.CleanRoom.Calculus.SlowBranch
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.Calculus.TargetTrials
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowTargetStrips
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawOuterRoom
import Hilbert16.ImplicitRoots.RealJetBridge
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.Linear
/-! # A common trial cover on the explicit earlier reference -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Filter Set Metric Hilbert16.Blueprint
open scoped Topology ContDiff

variable {Tag : Type} {m n n₁ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₁ : Space n₁}
  {C : PacketCore Tag F n b} {R : PacketRequest m n₁ k b₁}
  {ι κ : Type} {A : ControlledPacketTests F b₁ R ι} {reserve : ℝ} {nonnegative : 0 ≤ reserve}
  {order J : ℕ} {M E : ℝ} {N : Set (Space n)}

/-- Input data for serving a target trial on one selected prepared family.
The strip start, real room, exact value and background comparison are recorded
separately. Positive path jets are small on the original anchor windows. -/
structure LiteralWindowTrialData (T : TargetData C order J M E N A κ)
    (P : AnalyticLiteralReference A reserve nonnegative) (box : Set (ComplexSpace n)) (lower : κ → ℝ) where
  strips : StripTests n b κ
  start : strips.start = lower
  range : ∀ a, MapsTo (strips.value a) (interpolationStrip strips.width) box
  slowFrom : ∀ start, strips.SlowAbout (fun a => (P.reference.test (T.member a)).path.anchor) start
  after : ∀ a, (P.reference.test (T.member a)).geometry.commonStart ≤ lower a
  before : ∀ a, lower a < (T.point a).re
  usable : ∀ a, T.point a ∈ usablePacketBand (P.reference.test (T.member a)) (T.sign a) (T.band a)
  input : ∀ a, T.point a ∈ interpolationStrip strips.width ∧
    Fin.append (strips.value a (T.point a))
        (fun l => Complex.exp ((P.reference.test (T.member a)).path.freeLog (T.point a) l)) =
      Fin.append (T.target a) (fun l => Complex.exp ((A.test (T.member a)).path.freeLog (T.point a) l))
  jets : ∀ a e, e ≤ order → ∀ j,
    realJet e (fun s => (strips.reference a s j : ℂ)) (T.point a).re =
      realJet e (fun s => (T.curve a s j : ℂ)) (T.point a).re
  realRoom : ∀ a t, lower a < t → freePathInput (P.reference.test (T.member a)).path
    (strips.reference a) t ∈ C.realDomain
  background : ∀ a l e, e ≤ order →
    realJet e (fun t => (C.realBackgroundFunction
      (freePathInput (P.reference.test (T.member a)).path (strips.reference a) t) l : ℂ)) (T.point a).re =
    realJet e (fun t => ((P.reference.test (T.member a)).path.referenceBackground t l : ℂ)) (T.point a).re

/-- Anchored control from the prepared start. -/
theorem LiteralWindowTrialData.slow {T : TargetData C order J M E N A κ}
    {P : AnalyticLiteralReference A reserve nonnegative} {box : Set (ComplexSpace n)} {lower : κ → ℝ}
    (V : LiteralWindowTrialData T P box lower) :
    V.strips.SlowAbout (fun a => (P.reference.test (T.member a)).path.anchor) lower :=
  V.slowFrom lower

/-- Transport matching target and real jets to the selected prepared reference.
The background comparison only uses the requested identifying order.
Source: `02-flags.tex:729–772`, `04-calculus.tex:663–673`. -/
def LiteralWindowTrialData.of_matching
    (T : TargetData C order J M E N A κ)
    (P : AnalyticLiteralReference A reserve nonnegative) {box : Set (ComplexSpace n)} {lower : κ → ℝ}
    (O : StripTests n b κ) (start : O.start = lower)
    (inside : box ⊆ {z : ComplexSpace n | (fun j => (z j).re) ∈ C.ordinaryDomain})
    (range : ∀ a, MapsTo (O.value a) (interpolationStrip O.width) box)
    (slow : ∀ start, O.SlowAbout (fun a => (P.reference.test (T.member a)).path.anchor) start)
    (after : ∀ a, (P.reference.test (T.member a)).geometry.commonStart ≤ lower a)
    (before : ∀ a, lower a < (T.point a).re)
    (ray : ∀ a, FreeRay C (P.reference.test (T.member a)).path (lower a))
    (target : ∀ a, T.point a ∈ interpolationStrip O.width ∧ O.value a (T.point a) = T.target a)
    (retained : ∀ a e, e ≤ order → ∀ j,
      realJet e (fun s => (O.reference a s j : ℂ)) (T.point a).re =
        realJet e (fun s => (T.curve a s j : ℂ)) (T.point a).re) :
    LiteralWindowTrialData T P box lower := by
  have chart (a : κ) (t : ℝ) : O.reference a t ∈ C.ordinaryDomain := by
    have h := inside (range a (O.onStrip t))
    change (fun j => (O.value a t j).re) ∈ C.ordinaryDomain at h
    rw [O.real_value] at h
    simpa only [Complex.ofReal_re] using h
  have roomAt (a : κ) (t : ℝ) (late : lower a < t) :
      freePathInput (P.reference.test (T.member a)).path (O.reference a) t ∈ C.realDomain := by
    refine (C.real_domain_product _).mpr ⟨?_, ?_⟩
    · simpa only [freePathInput, Fin.append_left] using chart a t
    · simpa only [freePathInput, Fin.append_right] using ray a t late
  refine ⟨O, start, range, slow, after, before, fun a => P.usable _ _ _ (T.usable a), ?_,
    retained, roomAt, ?_⟩
  · intro a
    refine ⟨(target a).1, ?_⟩
    rw [(target a).2, P.freeLog]
  · intro a l e he
    let B := P.reference.test (T.member a)
    have past : B.workingAnchor - (R.backstep + reserve) < (T.point a).re := by
      have h := (after a).trans_lt (before a)
      rw [B.geometry_backstep] at h
      exact h
    have ref : ContDiffAt ℝ order (O.reference a) (T.point a).re := O.reference_contDiffAt a order _
    have own : ContDiffAt ℝ order (T.curve a) (T.point a).re := (T.smooth a).of_le (by exact_mod_cast le_top)
    have curves (d : ℕ) (hd : d ≤ order) (j : Fin (n + k)) :
        realJet d (fun t => (freePathInput B.path (O.reference a) t j : ℂ)) (T.point a).re =
          realJet d (fun t => (freePathInput B.path (T.curve a) t j : ℂ)) (T.point a).re := by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simpa only [freePathInput, Fin.append_left] using retained a d hd j
      · simp only [freePathInput, Fin.append_right]
    let L : Space m →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.proj l)
    have outer : ContDiffAt ℝ order (fun x => L (C.realBackgroundFunction x))
        (freePathInput B.path (O.reference a) (T.point a).re) :=
      L.contDiff.comp_contDiffAt _ (C.realBackground_analytic _ (roomAt a _ (before a))).contDiffAt
    have compare := realJet_comp_eq (freePathInput_contDiffAt B C.firstBand C.firstBand_zero past ref)
      (freePathInput_contDiffAt B C.firstBand C.firstBand_zero past own) outer curves e he
    have late := (A.test (T.member a)).cut_lt_re_of_mem_room (T.usable a).1
    have same : (fun t => ((A.test (T.member a)).path.referenceBackground t l : ℂ)) =ᶠ[𝓝 (T.point a).re]
        fun t => (B.path.referenceBackground t l : ℂ) := by
      filter_upwards [Ioi_mem_nhds late] with t ht
      exact (congrArg (fun x : Space m => (x l : ℂ)) (P.backgrounds (T.member a) ht)).symm
    have realData := T.background a l e he
    have sameInput : freePathInput B.path (T.curve a) =
        freePathInput (A.test (T.member a)).path (T.curve a) := by
      unfold freePathInput
      rw [P.freeLog]
    have sameJet : realJet e (fun t => ((A.test (T.member a)).path.referenceBackground t l : ℂ))
        (T.point a).re = realJet e (fun t => (B.path.referenceBackground t l : ℂ)) (T.point a).re := by
      simpa only [realJet, ← iteratedDeriv_eq_iterate] using same.iteratedDeriv_eq e
    change realJet e (fun t => (C.realBackgroundFunction
      (freePathInput B.path (O.reference a) t) l : ℂ)) (T.point a).re =
      realJet e (fun t => (C.realBackgroundFunction
        (freePathInput B.path (T.curve a) t) l : ℂ)) (T.point a).re at compare
    rw [sameInput] at compare
    exact compare.trans (realData.trans sameJet)

/-- Enlarge the caller's compact ordinary box inside the common argument domain.
Source: `04-calculus.tex:46–53`. -/
theorem exists_literalTrialRoom_of_compact (caller : OrdinaryRoom n b)
    {U : Set (ComplexSpace n)} (opened : IsOpen U) (inside : closure caller.larger ⊆ U) :
    ∃ trial : OrdinaryRoom n b, closure caller.larger ⊆ trial.smaller ∧ closure trial.larger ⊆ U := by
  have germ : Blueprint.complexify b ∈ closure caller.larger :=
    subset_closure (caller.closure_inside (subset_closure caller.contains_germ))
  have convex := caller.larger_convex.closure
  obtain ⟨mid, within, midU⟩ :=
    JointGrowth.exists_outerRoom (b := b) caller.larger_compact_closure convex germ opened inside
  obtain ⟨trial, covers, trialInside⟩ :=
    JointGrowth.exists_outerRoom (b := b) caller.larger_compact_closure convex germ mid.smaller_open within
  exact ⟨trial, covers, (closure_mono trialInside).trans (mid.closure_inside.trans midU)⟩

/-- Interpolate prepared targets inside a supplied ordinary room, from starts after
the prepared cuts where the real free rays fit the chart.
Source: `02-flags.tex:729–772`, `04-calculus.tex:48–57,663–673,695–786`. -/
theorem exists_literalWindowTrialData_inRoom
    {near : Set (ComplexSpace n)} (trial : OrdinaryRoom n b)
    (fit : closure trial.larger ⊆
      near ∩ {z : ComplexSpace n | (fun j => (z j).re) ∈ C.ordinaryDomain})
    (orders : order ≤ J) (M0 : 0 < M) (E0 : 0 ≤ E) :
    ∃ (box : Set (ComplexSpace n)) (least : ℝ),
      IsCompact box ∧ box ⊆ near ∧ 0 < least ∧
      ∀ {κ : Type} (T : TargetData C order J M E N A κ)
        (P : AnalyticLiteralReference A reserve nonnegative) (lower : κ → ℝ),
        (∀ a, Blueprint.complexify (T.curve a (T.point a).re) ∈ trial.smaller) →
        (∀ a, |(T.point a).im| ≤ least) → T.Slow →
        (∀ a, (P.reference.test (T.member a)).geometry.commonStart ≤ lower a) →
        (∀ a, lower a < (T.point a).re) →
        (∀ a, FreeRay C (P.reference.test (T.member a)).path (lower a)) →
        Nonempty (LiteralWindowTrialData T P box lower) := by
  obtain ⟨_, least, _, _, least0, strips⟩ := exists_windowTargetStrips_room b trial J M E M0 E0
  refine ⟨closure trial.larger, least, trial.larger_compact_closure, fit.trans inter_subset_left,
    least0, fun {κ} T P lower nearT low small after before ray => ?_⟩
  let v (a : κ) (e : ℕ) : Space n := fun j => iteratedDeriv e (fun t => T.curve a t j) (T.point a).re
  have read (a : κ) (e : ℕ) (j : Fin n) :
      realJet e (fun t => (T.curve a t j : ℂ)) (T.point a).re = (v a e j : ℂ) :=
    congrFun (Hilbert16.ImplicitRoots.realJet_ofReal e _) (T.point a).re
  have nonreal (a : κ) : (T.point a).im ≠ 0 := by
    intro zero
    have h := T.upward a
    rw [signedHeight, zero, mul_zero] at h
    exact lt_irrefl _ h
  have zero (a : κ) : v a 0 = T.curve a (T.point a).re := by
    funext j
    simp only [v, iteratedDeriv_zero]
  have sizes {a : κ} {c : ℝ} (c0 : 0 ≤ c) {e : ℕ}
      (h : ∀ j, |iteratedDeriv e (fun t => T.curve a t j) (T.point a).re| ≤ c) : ‖v a e‖ ≤ c :=
    (pi_norm_le_iff_of_nonneg c0).mpr fun j => h j
  obtain ⟨O₀, _, range, target, jets, _, _, flat, _⟩ := strips κ T.point v T.target nonreal low
    (fun a => by rw [zero]; exact nearT a) (fun a e positive le => sizes M0.le (T.jets a e positive le))
    (fun a => (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => by
      have h := T.error a j
      unfold realTaylor at h
      simpa only [read, Pi.sub_apply] using h)
  let O := O₀.withStart lower
  have slow (start : κ → ℝ) : O.SlowAbout (fun a => (P.reference.test (T.member a)).path.anchor) start := by
    exact flat _ (fun L => by
      obtain ⟨μ, hμ⟩ := small L
      refine ⟨μ, fun a close => ?_⟩
      rw [P.anchor] at close
      obtain ⟨height, jets⟩ := hμ a close
      exact ⟨height, fun e positive le => sizes (μ.nonnegative _) (jets e positive le)⟩) start
  exact ⟨LiteralWindowTrialData.of_matching T P O rfl (fit.trans inter_subset_right)
    (fun a z hz => subset_closure (range a hz)) slow after before ray target
    (fun a e le j => (jets a e (le.trans orders) j).trans (read a e j).symm)⟩

/-- Interpolate one prepared family of targets from any starts after its
prepared cuts for which the real free rays fit the chart.
Source: `02-flags.tex:729–772`, `04-calculus.tex:48–57,663–673,695–786`. -/
theorem exists_literalWindowTrialData
    {near : Set (ComplexSpace n)} {radius : ℝ} (radius0 : 0 < radius)
    (fit : ball (Blueprint.complexify b) radius ⊆
      near ∩ {z : ComplexSpace n | (fun j => (z j).re) ∈ C.ordinaryDomain})
    (orders : order ≤ J) (M0 : 0 < M) (E0 : 0 ≤ E) :
    ∃ (box : Set (ComplexSpace n)) (least : ℝ),
      IsCompact box ∧ box ⊆ near ∧ 0 < least ∧
      ∀ {κ : Type} (T : TargetData C order J M E N A κ)
        (P : AnalyticLiteralReference A reserve nonnegative) (lower : κ → ℝ),
        (∀ a, Blueprint.complexify (T.curve a (T.point a).re) ∈ ball (Blueprint.complexify b) (radius / 3)) →
        (∀ a, |(T.point a).im| ≤ least) → T.Slow →
        (∀ a, (P.reference.test (T.member a)).geometry.commonStart ≤ lower a) →
        (∀ a, lower a < (T.point a).re) →
        (∀ a, FreeRay C (P.reference.test (T.member a)).path (lower a)) →
        Nonempty (LiteralWindowTrialData T P box lower) := by
  have small : 0 < radius / 3 := div_pos radius0 (by norm_num)
  let trial := concentricRoom b small
  have boxed : closure trial.larger ⊆ closedBall (Blueprint.complexify b) (2 * (radius / 3)) :=
    closure_ball_subset_closedBall
  exact exists_literalWindowTrialData_inRoom (A := A) (reserve := reserve) (nonnegative := nonnegative)
    (N := N) trial (boxed.trans ((closedBall_subset_ball (by linarith)).trans fit)) orders M0 E0

#print axioms exists_literalWindowTrialData_inRoom
#print axioms exists_literalWindowTrialData

end Hilbert16.CleanRoom.PositiveAnalytic

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- View prepared target data as trials over the same selected earlier reference. -/
def LiteralWindowTrialData.toFrame
    {n₁ : ℕ} {b₁ : Space n₁} {R : PacketRequest m n₁ k b₁}
    {ι κ : Type} {A : ControlledPacketTests F b₁ R ι}
    {C : PacketCore Tag F n b} {near box : Set (ComplexSpace n)} {order J : ℕ} {M E : ℝ} {N : Set (Space n)}
    {T : TargetData C order J M E N A κ} {reserve : ℝ} {nonnegative : 0 ≤ reserve}
    {P : AnalyticLiteralReference A reserve nonnegative} {lower : κ → ℝ}
    (V : LiteralWindowTrialData T P box lower) (compact : IsCompact box) (inside : box ⊆ near) :
    WindowFrameTrials C near order (P.reference.reindex T.member) where
  tests := V.strips
  box := box
  box_compact := compact
  box_near := inside
  range := V.range
  sign := T.sign
  band := T.band
  point := T.point
  usable := V.usable
  upward := fun a => (T.upward a).le
  start := lower
  start_before := V.before
  start_after := fun a => by
    have h := V.after a
    rw [(P.reference.test (T.member a)).geometry_backstep] at h
    exact h
  tests_started := fun a => (congrFun V.start a).le
  slow := V.slow
  real_room := V.realRoom
  background_jets := V.background

end Hilbert16.CleanRoom.PositiveAnalytic

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Metric Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth
open scoped ContDiff

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : PacketCore Tag F n b}

/-- Interpolate the upward usable targets on the earlier prepared paths. The
ordinary reference values lie in the smaller box of the supplied trial room.
Source: `04-calculus.tex:42–77,494–537,540–605,675–709,795–855`. -/
theorem literalTrialCover_inRoom
    {near room : Set (ComplexSpace n)} (trial : OrdinaryRoom n b)
    (fitRoom : closure trial.larger ⊆
      (near ∩ room) ∩ {z | (fun j => (z j).re) ∈ D.ordinaryDomain}) {order : ℕ}
    {S : FlagSequence F} (sat : Saturated S) {level : ℝ} (level0 : 0 ≤ level)
    (region : farFree F level ⊆ D.freeDomain) :
    let N := Blueprint.complexify ⁻¹' trial.smaller
    ∀ {span step reserve : ℝ} (reserve0 : 0 ≤ reserve),
      0 < span → 0 ≤ step → span + step + 1 < reserve →
    ∀ (J : ℕ), order ≤ J → ∀ {O : PacketRequest m n k b} {ι : Type} (fam : ControlledPacketTests F b O ι),
      (∀ x : Space n, Blueprint.complexify x ∈ O.ordinary.larger → x ∈ N) →
      FrameReferences D fam → OrdinaryTaylorControl fam (J + 2) →
      ∀ (P : AnalyticLiteralReference fam reserve reserve0),
        ∃ (base : RateThreshold m) (κ : Type) (member : κ → ι)
          (X : WindowFrameTrials D (near ∩ room) order (P.reference.reindex member)),
          CommonFar fam base ∧ X.box ⊆ room ∧
          (∀ i sign j z, (fam.test i).InWindow base z.re → 0 < signedHeight sign z →
            z ∈ usablePacketBand (fam.test i) sign j →
            ∃ a : κ, member a = i ∧ X.point a = z ∧ X.sign a = sign ∧ X.band a = j) ∧
          (∀ a, X.start a = (X.point a).re - span) ∧
          X.tests.SlowAbout (fun a => (P.reference.test (member a)).path.anchor) (fun a => X.start a - step) ∧
          (∀ a u, X.start a - step < u → X.tests.reference a u ∈ D.ordinaryDomain) ∧
          (∀ a, FreeRay D (P.reference.test (member a)).path (X.start a - step)) ∧
          (∀ a, X.input a = (fam.test (member a)).input (X.point a)) := by
  intro N span step reserve reserve0 span0 step0 enough J orders O ι fam fit references control P
  have shape := LeftSlack.blockShape_of_saturated sat
  let Q := O.withBackstep (O.backstep + reserve) (le_add_of_nonneg_right reserve0)
  have total0 := add_nonneg span0.le step0
  have short : span + step < Q.backstep := by
    change span + step < O.backstep + reserve
    linarith only [enough, O.backstep_positive]
  have roomBefore (i : ι) : (P.reference.test i).geometry.commonStart + (span + step) +
      LeftSlack.margin Q (span + step) < (fam.test i).workingAnchor - O.backstep := by
    rw [P.cut]
    linarith only [enough, LeftSlack.margin_le_one (R := Q) (c := span + step)]
  have explicit (i : ι) :
      ExplicitPath (P.reference.test i).path ((P.reference.test i).workingAnchor - Q.backstep) := by
    rw [← (P.reference.test i).geometry_backstep, P.cut]
    exact P.explicit i
  obtain ⟨box, height, compact, inside, positive, make⟩ :=
    exists_literalWindowTrialData_inRoom (A := fam) (reserve := reserve) (nonnegative := reserve0)
      (N := N) (near := near ∩ room) trial fitRoom orders control.constant_positive control.constant_positive.le
  obtain ⟨frameGate, frameCommon, freeRay⟩ :=
    freeRay_before_workingCut_of_explicit D fam P.reference sat shape total0 level0 short region
      roomBefore (fun i => (explicit i).rulesTo) P.freeLog (fun i e _ => P.rateAgreement i e)
  obtain ⟨heightGate, heightCommon, heightBound⟩ := exists_windowTrial_heightGate fam positive
  let base : RateThreshold m := ⟨frameGate.comparisons ++ heightGate.comparisons⟩
  let Targets := {a : ι × Bool × Fin m × ℂ //
    (fam.test a.1).InWindow base a.2.2.2.re ∧
    0 < signedHeight a.2.1 a.2.2.2 ∧ a.2.2.2 ∈ usablePacketBand (fam.test a.1) a.2.1 a.2.2.1}
  let member (a : Targets) := a.val.1
  let sign (a : Targets) := a.val.2.1
  let band (a : Targets) := a.val.2.2.1
  let point (a : Targets) := a.val.2.2.2
  let T (a : Targets) := fam.test (member a)
  have usable (a : Targets) : point a ∈ usablePacketBand (T a) (sign a) (band a) := a.property.2.2
  have past (a : Targets) : (T a).workingAnchor - O.backstep < (point a).re :=
    (T a).cut_lt_re_of_mem_room (usable a).1
  have compareJet (a : Targets) (j : Fin n) (e : ℕ) :
      ‖realJet e (fun t => ((T a).ordinary.real_reference t j : ℂ)) (point a).re‖ =
        |iteratedDeriv e (fun t => (T a).ordinary.real_reference t j) (point a).re| := by
    rw [Hilbert16.ImplicitRoots.realJet_ofReal, Complex.norm_real, Real.norm_eq_abs]
  let lower (a : Targets) := (point a).re - (span + step)
  have split (a : Targets) := (RateThreshold.ready_append frameGate heightGate).mp a.property.1.2
  have early (a : Targets) : FreeRay D (P.reference.test (member a)).path (lower a) := by
    unfold FreeRay
    rw [P.freeLog]
    exact freeRay (member a) _ (past a).le (split a).1
  have after (a : Targets) : (P.reference.test (member a)).geometry.commonStart ≤ lower a := by
    have slack := (LeftSlack.margin_pos (R := Q) short).le
    dsimp [lower]
    linarith only [roomBefore (member a), (past a).le, slack]
  let originalLower (a : Targets) := max ((T a).workingAnchor - O.backstep) (lower a)
  have lowerBefore (a : Targets) : lower a < (point a).re :=
    sub_lt_self _ (add_pos_of_pos_of_nonneg span0 step0)
  have reference (a : Targets) : (T a).ordinary.real_reference (point a).re ∈ N := by
    have range := (T a).room_ordinary_range
      ((T a).root_ray_of_cut_lt D.firstBand D.firstBand_zero true (past a))
    rw [(T a).ordinary.real_agreement (point a).re range.1] at range
    exact fit _ range.2
  let data : TargetData D order J control.constant control.constant N fam Targets := {
    member := member
    sign := sign
    band := band
    point := point
    curve := fun a => (T a).ordinary.real_reference
    target := fun a => (T a).ordinary.value (point a)
    lower := originalLower
    usable := usable
    upward := fun a => a.property.2.1
    before := fun a => max_lt (past a) (lowerBefore a)
    after := fun _ => le_max_left _ _
    ray := fun a t late => by
      have h := early a t ((le_max_right _ _).trans_lt late)
      simpa only [P.freeLog (member a)] using h
    smooth := fun a => by
      have h : ContDiffAt ℝ ∞ (packetRealSourcePath (T a)) (point a).re :=
        (realTestPath_analyticAt_backstep (T a) D.firstBand D.firstBand_zero (past a)).contDiffAt
      refine contDiffAt_pi.mpr fun j => ?_
      simpa only [packetRealSourcePath, Fin.append_left] using (contDiffAt_pi.mp h) (Fin.castAdd k j)
    value := reference
    jets := fun a e _ cap j => by
      rw [← compareJet a j e]
      have ray := (T a).root_ray_of_cut_lt D.firstBand D.firstBand_zero true (past a)
      exact control.real_jet_bound (member a) j e cap (point a).re
        ((T a).room_ordinary_range ray).1 (past a).le
    error := fun a j => by
      have place : ((point a).re : ℂ) + Complex.I * ((point a).im : ℂ) = point a := by
        rw [mul_comm]
        exact Complex.re_add_im (point a)
      have h := control.comparison (member a) (sign a) (band a) j (point a).re (point a).im
        (by rw [place]; exact (usable a).1) (past a).le
      rwa [place] at h
    background := fun a l e _ => windowReferenceBackgroundJets fam references (member a)
      (T a).path rfl (fun _ _ => rfl) (past a) l e }
  have localSmall : data.Slow := windowTrial_slow_of_realReference data control le_rfl fun _ => rfl
  obtain ⟨V⟩ := make data P lower reference
    (fun a => heightBound _ _ _ _ (usable a) (split a).2) localSmall after lowerBefore early
  let X := (V.toFrame compact inside).later (fun a => (point a).re - span)
    (fun a => by
      change lower a ≤ (point a).re - span
      dsimp [lower]
      linarith only [step0])
    (fun _ => sub_lt_self _ span0)
  have start (a : Targets) : X.start a = (X.point a).re - span := rfl
  have servesRay (a : Targets) : FreeRay D (P.reference.test (member a)).path (X.start a - step) := by
    rw [start, sub_sub]
    exact early a
  have ordinary (a : Targets) (t : ℝ) (late : X.start a - step < t) :
      X.tests.reference a t ∈ D.ordinaryDomain := by
    have here : lower a < t := by
      change (point a).re - span - step < t at late
      simpa only [lower, sub_sub] using late
    have product := (D.real_domain_product _).mp (V.realRoom a t here)
    change V.strips.reference a t ∈ D.ordinaryDomain
    simpa only [freePathInput, Fin.append_left] using product.1
  refine ⟨base, Targets, member, X, frameCommon.append heightCommon, inside.trans inter_subset_right,
    ?_, start, V.slowFrom _, ordinary, servesRay, fun a => (V.input a).2⟩
  intro i sign₀ j z window upward inBand
  exact ⟨⟨⟨i, sign₀, j, z⟩, window, upward, inBand⟩, rfl, rfl, rfl, rfl⟩

/-- At a prescribed chart radius, interpolate the upward usable targets on the
earlier prepared paths when their real reference values lie within one third of
that radius from the germ.
Source: `04-calculus.tex:42–77,494–537,540–605,675–709,795–855`. -/
theorem literalTrialCover_atRadius
    {near room : Set (ComplexSpace n)} {radius : ℝ} (radius0 : 0 < radius)
    (fitRadius : ball (Blueprint.complexify b) radius ⊆
      (near ∩ room) ∩ {z | (fun j => (z j).re) ∈ D.ordinaryDomain}) {order : ℕ}
    {S : FlagSequence F} (sat : Saturated S) {level : ℝ} (level0 : 0 ≤ level)
    (region : farFree F level ⊆ D.freeDomain) :
    let N := Blueprint.complexify ⁻¹' ball (Blueprint.complexify b) (radius / 3)
    ∀ {span step reserve : ℝ} (reserve0 : 0 ≤ reserve),
      0 < span → 0 ≤ step → span + step + 1 < reserve →
    ∀ (J : ℕ), order ≤ J → ∀ {O : PacketRequest m n k b} {ι : Type} (fam : ControlledPacketTests F b O ι),
      (O.ordinary.larger ⊆ {x | (fun j => (x j).re) ∈ N}) →
      FrameReferences D fam → OrdinaryTaylorControl fam (J + 2) →
      ∀ (P : AnalyticLiteralReference fam reserve reserve0),
        ∃ (base : RateThreshold m) (κ : Type) (member : κ → ι)
          (X : WindowFrameTrials D (near ∩ room) order (P.reference.reindex member)),
          CommonFar fam base ∧ X.box ⊆ room ∧
          (∀ i sign j z, (fam.test i).InWindow base z.re → 0 < signedHeight sign z →
            z ∈ usablePacketBand (fam.test i) sign j →
            ∃ a : κ, member a = i ∧ X.point a = z ∧ X.sign a = sign ∧ X.band a = j) ∧
          (∀ a, X.start a = (X.point a).re - span) ∧
          X.tests.SlowAbout (fun a => (P.reference.test (member a)).path.anchor) (fun a => X.start a - step) ∧
          (∀ a u, X.start a - step < u → X.tests.reference a u ∈ D.ordinaryDomain) ∧
          (∀ a, FreeRay D (P.reference.test (member a)).path (X.start a - step)) ∧
          (∀ a, X.input a = (fam.test (member a)).input (X.point a)) := by
  intro N span step reserve reserve0 span0 step0 enough J orders O ι fam fit
  have small : 0 < radius / 3 := div_pos radius0 (by norm_num)
  let trial := concentricRoom b small
  have boxed : closure trial.larger ⊆ closedBall (Blueprint.complexify b) (2 * (radius / 3)) :=
    closure_ball_subset_closedBall
  refine literalTrialCover_inRoom (D := D) (order := order) trial
    (boxed.trans ((closedBall_subset_ball (by linarith)).trans fitRadius)) sat level0 region
    reserve0 span0 step0 enough J orders fam ?_
  intro x hx
  change x ∈ N
  simpa only [Set.mem_ofPred_eq, Blueprint.complexify, Complex.ofReal_re] using fit hx

/-- Choose the trial neighbourhood and interpolate all upward usable targets
on the earlier prepared paths. The original tests determine the full
trial inputs. The same trial cover serves the zero-prefix window and the
cleaned transitions.
Source: `04-calculus.tex:42–77,494–537,540–605,675–709,795–855`. -/
theorem exists_literalTrialCover
    {near room : Set (ComplexSpace n)} (openNear : IsOpen near) (inNear : Blueprint.complexify b ∈ near)
    (openRoom : IsOpen room) (inRoom : Blueprint.complexify b ∈ room) {order : ℕ}
    {S : FlagSequence F} (sat : Saturated S) {level : ℝ} (level0 : 0 ≤ level)
    (region : farFree F level ⊆ D.freeDomain) :
    ∃ N : Set (Space n), IsOpen N ∧ b ∈ N ∧
      ∀ {span step reserve : ℝ} (reserve0 : 0 ≤ reserve),
        0 < span → 0 ≤ step → span + step + 1 < reserve →
      ∀ (J : ℕ), order ≤ J → ∀ {O : PacketRequest m n k b} {ι : Type} (fam : ControlledPacketTests F b O ι),
        (O.ordinary.larger ⊆ {x | (fun j => (x j).re) ∈ N}) →
        FrameReferences D fam → OrdinaryTaylorControl fam (J + 2) →
        ∀ (P : AnalyticLiteralReference fam reserve reserve0),
          ∃ (base : RateThreshold m) (κ : Type) (member : κ → ι)
            (X : WindowFrameTrials D (near ∩ room) order (P.reference.reindex member)),
            CommonFar fam base ∧ X.box ⊆ room ∧
            (∀ i sign j z, (fam.test i).InWindow base z.re → 0 < signedHeight sign z →
              z ∈ usablePacketBand (fam.test i) sign j →
              ∃ a : κ, member a = i ∧ X.point a = z ∧ X.sign a = sign ∧ X.band a = j) ∧
            (∀ a, X.start a = (X.point a).re - span) ∧
            X.tests.SlowAbout (fun a => (P.reference.test (member a)).path.anchor) (fun a => X.start a - step) ∧
            (∀ a u, X.start a - step < u → X.tests.reference a u ∈ D.ordinaryDomain) ∧
            (∀ a, FreeRay D (P.reference.test (member a)).path (X.start a - step)) ∧
            (∀ a, X.input a = (fam.test (member a)).input (X.point a)) := by
  let realRoom : Set (ComplexSpace n) := {z | (fun j => (z j).re) ∈ D.ordinaryDomain}
  have openReal : IsOpen realRoom :=
    D.ordinaryDomain_open.preimage (continuous_pi fun j => Complex.continuous_re.comp (continuous_apply j))
  have inReal : Blueprint.complexify b ∈ realRoom := by
    simpa [realRoom, Blueprint.complexify] using D.ordinary_contains
  obtain ⟨radius, radius0, fitRadius⟩ :=
    Metric.isOpen_iff.mp ((openNear.inter openRoom).inter openReal) _ ⟨⟨inNear, inRoom⟩, inReal⟩
  let N := Blueprint.complexify ⁻¹' ball (Blueprint.complexify b) (radius / 3)
  have openN : IsOpen N :=
    isOpen_ball.preimage (continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j))
  refine ⟨N, openN, mem_ball_self (div_pos radius0 (by norm_num)), ?_⟩
  exact literalTrialCover_atRadius (D := D) (order := order) radius0 fitRadius sat level0 region

#print axioms exists_literalTrialRoom_of_compact
#print axioms literalTrialCover_inRoom
#print axioms literalTrialCover_atRadius
#print axioms exists_literalTrialCover

end Hilbert16.CleanRoom.PositiveAnalytic
