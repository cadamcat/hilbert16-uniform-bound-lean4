import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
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
import Hilbert16.CleanRoom.Calculus.RealRays
import Hilbert16.CleanRoom.Calculus.SlowBranch
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.Calculus.TargetStrips
import Hilbert16.CleanRoom.Calculus.TrialBandReads
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.ImplicitRoots.RealJetBridge
/-! # Trials through complex targets of small height

At the points of a family of free paths one gives real curves of ordinary inputs with bounded jets, and complex
targets within a fixed multiple of the Taylor error. If the real backgrounds of a chart along these curves have
the jets of the reference backgrounds, there are trials of the chart whose complex inputs are the given targets.
When the heights and the jets at all points are at most one vanishing modulus of the time, the trials start at the given
lower ends and are slow after every start.
Source: `04-calculus.tex:46–77,660–664,663–709,795–855,927–939`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology ContDiff

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Points of a family of free paths with real curves and complex targets there. -/
structure TargetData (D : PacketCore Tag F n b) (order : ℕ) (J : ℕ) (M E : ℝ) (N : Set (Space n)) {n₁ : ℕ}
    {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type} (A : ControlledPacketTests F b₁ R₁ ι) (κ : Type) where
  member : κ → ι
  sign : κ → Bool
  band : κ → Fin m
  point : κ → ℂ
  curve : κ → ℝ → Space n
  target : κ → ComplexSpace n
  lower : κ → ℝ
  usable : ∀ a, point a ∈ usablePacketBand (A.test (member a)) (sign a) (band a)
  upward : ∀ a, 0 < signedHeight (sign a) (point a)
  before : ∀ a, lower a < (point a).re
  after : ∀ a, (A.test (member a)).workingAnchor - R₁.backstep ≤ lower a
  ray : ∀ a, FreeRay D (A.test (member a)).path (lower a)
  smooth : ∀ a, ContDiffAt ℝ ∞ (curve a) (point a).re
  value : ∀ a, curve a (point a).re ∈ N
  jets : ∀ a e, 0 < e → e ≤ J + 2 → ∀ j, |iteratedDeriv e (fun t => curve a t j) (point a).re| ≤ M
  error : ∀ a j, ‖target a j - realTaylor (J + 2) (fun t => (curve a t j : ℂ)) (point a).re (point a).im‖ ≤
    E * |(point a).im| ^ (J + 3)
  background : ∀ a l e, e ≤ order →
    realJet e (fun t => (D.realBackgroundFunction (freePathInput (A.test (member a)).path (curve a) t) l : ℂ)) (point a).re =
      realJet e (fun t => ((A.test (member a)).path.referenceBackground t l : ℂ)) (point a).re

/-- The jets and the heights are small near the anchors. -/
def TargetData.Slow {D : PacketCore Tag F n b} {order J : ℕ} {M E : ℝ} {N : Set (Space n)} {n₁ : ℕ}
    {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι} {κ : Type}
    (T : TargetData D order J M E N A κ) : Prop :=
  ∀ L : ℝ, ∃ modulus : VanishingModulus, ∀ a, |(T.point a).re - (A.test (T.member a)).path.anchor| ≤ L →
    |(T.point a).im| ≤ modulus.value (T.point a).re ∧
      ∀ e, 0 < e → e ≤ J + 2 → ∀ j, |iteratedDeriv e (fun t => T.curve a t j) (T.point a).re| ≤ modulus.value (T.point a).re

/-- The heights and the jets at all points are at most one vanishing modulus of the time. -/
def TargetData.SlowAll {D : PacketCore Tag F n b} {order J : ℕ} {M E : ℝ} {N : Set (Space n)} {n₁ : ℕ}
    {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι} {κ : Type}
    (T : TargetData D order J M E N A κ) : Prop :=
  ∃ modulus : VanishingModulus, ∀ a, |(T.point a).im| ≤ modulus.value (T.point a).re ∧
    ∀ e, 0 < e → e ≤ J + 2 → ∀ j, |iteratedDeriv e (fun t => T.curve a t j) (T.point a).re| ≤ modulus.value (T.point a).re

/-- Targets of small height over real points of `N` are the complex inputs of trials in `near` with boxes in `room`,
started at the lower ends of the data, slow after every start, with strips in the ordinary room of the chart.
Source: `04-calculus.tex:46–77,660–664,663–709,729–786,795–855`. -/
def TargetTrialsIn (D : PacketCore Tag F n b) (near room : Set (ComplexSpace n)) (N : Set (Space n)) : Prop :=
  ∀ (order J : ℕ), order ≤ J → ∀ M E : ℝ, 0 < M → 0 ≤ E →
      ∃ least : ℝ, 0 < least ∧ ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
        (A : ControlledPacketTests F b₁ R₁ ι) (κ : Type) (T : TargetData D order J M E N A κ), T.SlowAll →
        (∀ a, |(T.point a).im| ≤ least) →
        ∃ X : FrameTrials D near order (A.reindex T.member), X.box ⊆ room ∧ X.sign = T.sign ∧ X.band = T.band ∧
          X.point = T.point ∧ X.start = T.lower ∧ (∀ start, X.tests.SlowAfter start) ∧
          (∀ a t, X.tests.reference a t ∈ D.ordinaryDomain) ∧ (∀ a, X.input a = Fin.append (T.target a)
            fun l => Complex.exp ((A.test (T.member a)).path.freeLog (T.point a) l)) ∧
          ∀ a, X.tests.reference a (T.point a).re = T.curve a (T.point a).re

/-- Targets of small height are the complex inputs of trials.
Source: `04-calculus.tex:46–77,663–709,795–855,927–939`. -/
theorem exists_targetTrials (D : PacketCore Tag F n b) {near room : Set (ComplexSpace n)} (openNear : IsOpen near)
    (inNear : Blueprint.complexify b ∈ near) (openRoom : IsOpen room) (inRoom : Blueprint.complexify b ∈ room) :
∃ N : Set (Space n), IsOpen N ∧ b ∈ N ∧ TargetTrialsIn D near room N := by
  classical
  -- the box lies over real points of the ordinary room of the chart
  let real : Set (ComplexSpace n) := {x | (fun j => (x j).re) ∈ D.ordinaryDomain}
  have openReal : IsOpen real := D.ordinaryDomain_open.preimage
    (continuous_pi fun j => Complex.continuous_re.comp (continuous_apply j))
  obtain ⟨box, N, compact, fit, openN, inN, strips⟩ := exists_targetStrips b (openNear.inter (openRoom.inter openReal))
    ⟨inNear, inRoom, D.ordinary_contains⟩
  refine ⟨N, openN, inN, fun order J orders M E M0 E0 => ?_⟩
  obtain ⟨back, least, back0, -, least0, serve⟩ := strips J M E M0 E0
  refine ⟨least, least0, fun {n₁ b₁ R₁ ι} A κ T slow low => ?_⟩
  let v (a : κ) (e : ℕ) : Space n := fun j => iteratedDeriv e (fun t => T.curve a t j) (T.point a).re
  have read (a : κ) (e : ℕ) (j : Fin n) :
      realJet e (fun t => (T.curve a t j : ℂ)) (T.point a).re = (v a e j : ℂ) :=
    congrFun (Hilbert16.ImplicitRoots.realJet_ofReal e _) (T.point a).re
  have nonreal (a : κ) : (T.point a).im ≠ 0 := by
    intro zero
    have h := T.upward a
    rw [signedHeight, zero, mul_zero] at h
    exact lt_irrefl _ h
  have start (a : κ) : v a 0 = T.curve a (T.point a).re := by
    funext j
    simp only [v, iteratedDeriv_zero]
  have sizes {a : κ} {c : ℝ} (c0 : 0 ≤ c) {e : ℕ}
      (h : ∀ j, |iteratedDeriv e (fun t => T.curve a t j) (T.point a).re| ≤ c) : ‖v a e‖ ≤ c :=
    (pi_norm_le_iff_of_nonneg c0).mpr fun j => h j
  obtain ⟨O₀, -, range, target, jets, -, -, flat⟩ := serve κ T.point v T.target nonreal low
    (fun a => by rw [start]; exact T.value a) (fun a e positive le => sizes M0.le (T.jets a e positive le))
    (fun a => (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => by
      have h := T.error a j
      unfold realTaylor at h
      simpa only [read, Pi.sub_apply] using h)
  have slowO₀ : ∀ start, O₀.SlowAfter start := by
    obtain ⟨modulus, bound⟩ := slow
    exact flat ⟨modulus, fun a => ⟨(bound a).1, fun e positive le =>
      sizes (modulus.nonnegative _) ((bound a).2 e positive le)⟩⟩
  -- the strips started at the lower ends
  let O := O₀.withStart T.lower
  have slowO (start : κ → ℝ) : O.SlowAfter start := fun e positive => slowO₀ start e positive
  have past (a : κ) : (A.test (T.member a)).workingAnchor - R₁.backstep < (T.point a).re := (T.after a).trans_lt (T.before a)
  have chart (a : κ) (t : ℝ) : O.reference a t ∈ D.ordinaryDomain := by
    have h := (fit (range a (O.onStrip t))).2.2
    change (fun j => (O.value a t j).re) ∈ D.ordinaryDomain at h
    rw [O.real_value a t] at h
    simpa only [Complex.ofReal_re] using h
  have roomAt (a : κ) (t : ℝ) (late : T.lower a < t) :
      freePathInput (A.test (T.member a)).path (O.reference a) t ∈ D.realDomain := by
    refine (D.real_domain_product _).mpr ⟨?_, ?_⟩
    · simpa only [freePathInput, Fin.append_left] using chart a t
    · simpa only [freePathInput, Fin.append_right] using T.ray a t late
  let X : FrameTrials D near order (A.reindex T.member) := {
    tests := O
    box := box
    box_compact := compact
    box_near := fit.trans inter_subset_left
    range := range
    sign := T.sign
    band := T.band
    point := T.point
    usable := T.usable
    upward := fun a => (T.upward a).le
    start := T.lower
    start_before := T.before
    start_after := T.after
    tests_started := fun a => le_rfl
    slow := slowO T.lower
    real_room := fun a t late => roomAt a t late
    background_jets := fun a l e he => by
      let Q := A.test (T.member a)
      have ref : ContDiffAt ℝ order (O.reference a) (T.point a).re := O.reference_contDiffAt a order _
      have own : ContDiffAt ℝ order (T.curve a) (T.point a).re := (T.smooth a).of_le (by exact_mod_cast le_top)
      have curves (d : ℕ) (hd : d ≤ order) (j : Fin (n + k)) :
          realJet d (fun t => (freePathInput Q.path (O.reference a) t j : ℂ)) (T.point a).re =
            realJet d (fun t => (freePathInput Q.path (T.curve a) t j : ℂ)) (T.point a).re := by
        refine Fin.addCases (fun e => ?_) (fun e => ?_) j
        · simp only [freePathInput, Fin.append_left]
          exact (jets a d (hd.trans orders) e).trans (read a d e).symm
        · simp only [freePathInput, Fin.append_right]
      let L : Space m →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.proj l)
      have outer : ContDiffAt ℝ order (fun x => L (D.realBackgroundFunction x))
          (freePathInput Q.path (O.reference a) (T.point a).re) :=
        L.contDiff.comp_contDiffAt _ (D.realBackground_analytic _ (roomAt a _ (T.before a))).contDiffAt
      have compare := realJet_comp_eq (freePathInput_contDiffAt Q D.firstBand D.firstBand_zero (past a) ref)
        (freePathInput_contDiffAt Q D.firstBand D.firstBand_zero (past a) own) outer curves e he
      exact compare.trans (T.background a l e he) }
  refine ⟨X, fun x hx => (fit hx).2.1, rfl, rfl, rfl, rfl, slowO, chart, fun a => ?_, fun a => ?_⟩
  · change Fin.append (O₀.value a (T.point a)) _ = _
    rw [(target a).2]
    rfl
  · funext j
    have h := jets a 0 (Nat.zero_le _) j
    change ((O.reference a (T.point a).re j : ℝ) : ℂ) = _ at h
    rw [Complex.ofReal_inj] at h
    rw [h, start]

#print axioms exists_targetTrials

end Hilbert16.CleanRoom
