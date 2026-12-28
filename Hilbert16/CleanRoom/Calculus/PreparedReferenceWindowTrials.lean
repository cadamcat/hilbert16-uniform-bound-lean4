import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.AngularControlsDomainRestriction
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.GraphFrameTrials
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.PreparedReferenceData
import Hilbert16.CleanRoom.Calculus.SlowBranch
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.Calculus.TargetTrials
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowTargetStrips
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.ImplicitRoots.RealJetBridge
/-! # Target interpolation on a prepared family

The comparison uses the original anchors and the same free functions.
Matching finite jets transfers the background at the target.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.ReferenceTrials

open Filter Set Metric Hilbert16.Blueprint
open scoped Topology ContDiff

variable {Tag : Type} {m n n₁ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₁ : Space n₁}
  {C : PacketCore Tag F n b} {R : PacketRequest m n₁ k b₁}
  {ι κ : Type} {A : ControlledPacketTests F b₁ R ι} {reserve : ℝ} {nonnegative : 0 ≤ reserve}
  {order J : ℕ} {M E : ℝ} {N : Set (Space n)}

/-- Input data for serving a target trial on one selected prepared family.
The strip start, real room, exact value and background comparison are recorded
separately. Positive path jets are small on the original anchor windows. -/
structure PreparedWindowTrialData (T : TargetData C order J M E N A κ)
    (P : PreparedReferenceData A reserve nonnegative) (box : Set (ComplexSpace n)) (lower : κ → ℝ) where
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
theorem PreparedWindowTrialData.slow {T : TargetData C order J M E N A κ}
    {P : PreparedReferenceData A reserve nonnegative} {box : Set (ComplexSpace n)} {lower : κ → ℝ}
    (V : PreparedWindowTrialData T P box lower) :
    V.strips.SlowAbout (fun a => (P.reference.test (T.member a)).path.anchor) lower :=
  V.slowFrom lower

/-- Transport matching target and real jets to the selected prepared reference.
The background comparison only uses the requested identifying order.
Source: `02-flags.tex:729–772`, `04-calculus.tex:663–673`. -/
def PreparedWindowTrialData.of_matching
    (T : TargetData C order J M E N A κ)
    (P : PreparedReferenceData A reserve nonnegative) {box : Set (ComplexSpace n)} {lower : κ → ℝ}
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
    PreparedWindowTrialData T P box lower := by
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

/-- Interpolate one prepared family of targets from any starts after its
prepared cuts for which the real free rays fit the chart.
Source: `02-flags.tex:729–772`, `04-calculus.tex:48–57,663–673,695–786`. -/
theorem exists_preparedWindowTrialData
    {near : Set (ComplexSpace n)} {radius : ℝ} (radius0 : 0 < radius)
    (fit : ball (complexify b) radius ⊆
      near ∩ {z : ComplexSpace n | (fun j => (z j).re) ∈ C.ordinaryDomain})
    (orders : order ≤ J) (M0 : 0 < M) (E0 : 0 ≤ E) :
    ∃ (box : Set (ComplexSpace n)) (least : ℝ),
      IsCompact box ∧ box ⊆ near ∧ 0 < least ∧
      ∀ {κ : Type} (T : TargetData C order J M E N A κ)
        (P : PreparedReferenceData A reserve nonnegative) (lower : κ → ℝ),
        (∀ a, complexify (T.curve a (T.point a).re) ∈ ball (complexify b) (radius / 3)) →
        (∀ a, |(T.point a).im| ≤ least) → T.Slow →
        (∀ a, (P.reference.test (T.member a)).geometry.commonStart ≤ lower a) →
        (∀ a, lower a < (T.point a).re) →
        (∀ a, FreeRay C (P.reference.test (T.member a)).path (lower a)) →
        Nonempty (PreparedWindowTrialData T P box lower) := by
  obtain ⟨box, compact, inside, make⟩ := exists_windowTargetStrips_ball b radius0 fit
  obtain ⟨_, least, _, _, least0, strips⟩ := make J M E M0 E0
  refine ⟨box, least, compact, inside.trans inter_subset_left, least0, fun {κ} T P lower nearT low small after before ray => ?_⟩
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
  obtain ⟨O₀, _, range, target, jets, _, flat, _⟩ := strips κ T.point v T.target nonreal low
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
  exact ⟨PreparedWindowTrialData.of_matching T P O rfl (inside.trans inter_subset_right)
    range slow after before ray target
    (fun a e le j => (jets a e (le.trans orders) j).trans (read a e j).symm)⟩

#print axioms exists_preparedWindowTrialData

/-- View prepared target data as trials over the same selected earlier reference. -/
def PreparedWindowTrialData.toFrame
    {n₁ : ℕ} {b₁ : Space n₁} {R : PacketRequest m n₁ k b₁}
    {ι κ : Type} {A : ControlledPacketTests F b₁ R ι}
    {C : PacketCore Tag F n b} {near box : Set (ComplexSpace n)} {order J : ℕ} {M E : ℝ} {N : Set (Space n)}
    {T : TargetData C order J M E N A κ} {reserve : ℝ} {nonnegative : 0 ≤ reserve}
    {P : PreparedReferenceData A reserve nonnegative} {lower : κ → ℝ}
    (V : PreparedWindowTrialData T P box lower) (compact : IsCompact box) (inside : box ⊆ near) :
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

end Hilbert16.CleanRoom.ReferenceTrials
