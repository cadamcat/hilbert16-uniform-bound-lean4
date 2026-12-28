import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CurvePath
import Hilbert16.CleanRoom.Calculus.ReferenceValuesAt
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialProvisional
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.ImplicitRoots.RealJetBridge
/-! # Readiness of curve paths at the points of trials

A rate and gap expression reads the logarithms and the rates at its column only, so a threshold in rates and gaps is
ready on a path wherever another path with the same logarithms and rates is ready. A curve path over a trial whose
background is the real background of the chart near the point has the logarithms and rates of the reference member
at the point, since the trial matches the first real jets there.
Source: `02-flags.tex:288–336`; `03-separation.tex:91–112`; `04-calculus.tex:36–77,663–694`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology ContDiff

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A rate or gap expression reads the logarithms and the rates at its column only. -/
theorem rateGap_eval_congr {e : RateExpression m} (shape : RateGapExpression e) {P Q : FreePath F} {u : ℝ}
    (same : ∀ l, Q.referenceLog l u = P.referenceLog l u ∧ Q.rate l u = P.rate l u) :
    e.eval Q u = e.eval P u := by
  rcases shape with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, _, rfl⟩ | ⟨i, j, _, rfl⟩ <;>
    simp only [RateExpression.eval, (same _).1, (same _).2]

/-- A common threshold is ready on a path at a column where its logarithms and rates are those of a ready path. -/
theorem CommonFar.ready_of_same {n₁ : ℕ} {b₁ : Space n₁} {R : PacketRequest m n₁ k b₁} {ι : Type}
    {A : ControlledPacketTests F b₁ R ι} {H : RateThreshold m} (common : CommonFar A H) {P Q : FreePath F} {u : ℝ}
    (same : ∀ l, Q.referenceLog l u = P.referenceLog l u ∧ Q.rate l u = P.rate l u) (ready : H.Ready P u) :
    H.Ready Q u := by
  intro e he
  rw [rateGap_eval_congr (common e he) same]
  exact ready e he

/-- A curve path over a trial, with the real background of the chart along the trial near the point, has the
logarithms and rates of the reference member at the point. Source: `02-flags.tex:288–336`; `04-calculus.tex:663–694`. -/
theorem FrameTrials.curve_values {C : PacketCore Tag F n b} {near : Set (ComplexSpace n)} {order n₁ : ℕ}
    {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type} {A : ControlledPacketTests F b₁ R₁ ι}
    (Y : FrameTrials C near order A) (first : 1 ≤ order) (i : ι) {g : ℝ → Space m} {smooth : ContDiff ℝ ∞ g}
    {lower : ℝ} (before : lower < (Y.point i).re)
    (agree : ∀ t, lower ≤ t → g t = C.realBackgroundFunction (freePathInput (A.test i).path (Y.tests.reference i) t)) :
    ∀ l, (curvePath (A.test i).path (A.free_rules i) g smooth).referenceLog l (Y.point i).re =
        (A.test i).path.referenceLog l (Y.point i).re ∧
      (curvePath (A.test i).path (A.free_rules i) g smooth).rate l (Y.point i).re =
        (A.test i).path.rate l (Y.point i).re := by
  have germ : g =ᶠ[𝓝 (Y.point i).re]
      fun t => C.realBackgroundFunction (freePathInput (A.test i).path (Y.tests.reference i) t) := by
    filter_upwards [eventually_gt_nhds before] with t ht
    exact agree t ht.le
  have started : (A.test i).path.start < (Y.point i).re :=
    ((A.test i).path_backstep.trans (Y.start_after i)).trans_lt (Y.start_before i)
  have jet (l : Fin m) (r : ℕ) (small : r ≤ order) :
      realJet r (fun t => (g t l : ℂ)) (Y.point i).re =
        realJet r (fun t => ((A.test i).path.referenceBackground t l : ℂ)) (Y.point i).re := by
    rw [← Y.background_jets i l r small]
    have germL : (fun t => (g t l : ℂ)) =ᶠ[𝓝 (Y.point i).re]
        fun t => (C.realBackgroundFunction (freePathInput (A.test i).path (Y.tests.reference i) t) l : ℂ) := by
      filter_upwards [germ] with t ht
      rw [ht]
    simp only [realJet, ← iteratedDeriv_eq_iterate]
    exact germL.iteratedDeriv_eq r
  exact FreePath.log_rate_eq_at (P := (A.test i).path) (Q := curvePath (A.test i).path (A.free_rules i) g smooth) rfl
    started started
    (fun l => by
      show g (Y.point i).re l = _
      have h := jet l 0 (Nat.zero_le _)
      simpa only [realJet, Function.iterate_zero, id_eq, Complex.ofReal_inj] using h)
    (fun l => by
      show deriv (fun t => g t l) (Y.point i).re = _
      have h := jet l 1 first
      rw [congrFun (Hilbert16.ImplicitRoots.realJet_ofReal 1 _) (Y.point i).re,
        congrFun (Hilbert16.ImplicitRoots.realJet_ofReal 1 _) (Y.point i).re] at h
      simpa only [Complex.ofReal_inj, iteratedDeriv_one] using h)

end Hilbert16.CleanRoom
