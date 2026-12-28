import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.BandEstimates
import Hilbert16.CleanRoom.Calculus.ColumnContours
import Hilbert16.CleanRoom.Calculus.CurvePath
import Hilbert16.CleanRoom.Calculus.CurveTrials
import Hilbert16.CleanRoom.Calculus.RegularColumnsSupply
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialPathEstimates
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.TunedTrialColumn
import Hilbert16.ImplicitRoots.RealJetBridge
/-! # Regular columns of curve paths

The Taylor determination of a path with the free logarithms of a tuned member and a real background whose jets are
bounded beyond a start has regular columns from that start on, with the constants of the family.
Source: `02-flags.tex:289–336,338–407,581–697`; `04-calculus.tex:46–77,795–855`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped ContDiff Topology

variable {Tag : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n₀ b₀} {R : PacketRequest m n k b} {ι : Type}

/-- The Taylor determination of a curve path is smooth on the whole plane. -/
theorem curveDetermination_smooth {old : FreePath F} {rules : FollowsFreeRules old} {g : ℝ → Space m}
    {smooth : ContDiff ℝ ∞ g} (N : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (curveDetermination old rules g smooth N).background := by
  have h := (curveDetermination old rules g smooth N).background_smooth
  rw [curveDetermination_domain] at h
  exact contDiffOn_univ.mp h

/-- Regular columns of the Taylor determinations of the curve paths over the tuned members of a family, with one
threshold, one clock and the constants of the contour settings chosen before the member and the curve.
Source: `02-flags.tex:289–336,338–407,581–697`; `04-calculus.tex:46–77,795–855`. -/
theorem controlledFamily_curveColumns (anchors : PacketRegimeWitness C)
    (A : ControlledPacketTests F b R ι) (order : 2 ≤ R.jetOrder) (tuned : ∀ a, TunedFreeRules (A.test a).path)
    {M : ℝ} (hM : 0 < M) {N : ℕ} (one : 1 ≤ N) (orders : max N 2 ≤ R.jetOrder + R.taylorOrder)
    {e : ℝ} (e0 : 0 ≤ e) {weight least : ℝ} (weight0 : 0 < weight) (least0 : 0 < least) :
    ∃ (H : RateThreshold m) (clock constant : ℝ) (power : ℕ) (error : VanishingModulus), CommonFar A H ∧ 0 < constant ∧
      ∀ c : ContourSettings m, c.constant = constant → c.polylog = power → c.weight = weight → c.least = least →
      ∀ a (g : ℝ → Space m) (smooth : ContDiff ℝ ∞ g) (start : ℝ),
        (∀ t, start < t → ∀ l r, r ≤ N + 1 → |iteratedDeriv r (fun u => g u l) t| ≤ M) →
        (A.test a).workingAnchor - R.backstep ≤ start → clock ≤ start →
        (∀ u, start < u → H.Ready (A.test a).path u) →
        ∃ X : RegularColumns c (curvePath (A.test a).path (A.free_rules a) g smooth)
          (curveDetermination (A.test a).path (A.free_rules a) g smooth N) N start e ((N + 1) * M) 1,
          X.contourError = error := by
  have trialPositive : 0 < ((N : ℝ) + 1) * M := by positivity
  obtain ⟨H, clock, constant, power, error, common, positive, columns⟩ :=
    controlledFamily_regularColumns anchors A order tuned trialPositive one_pos N orders e0 weight0 least0
  refine ⟨H, clock, constant, power, error, common, positive,
    fun c hc hp hw hl a g smooth start bound back late ready => ?_⟩
  have complexBound (t : ℝ) (past : start < t) (l : Fin m) (h : ℕ) (small : h ≤ N + 1) :
      ‖realJet h (fun u => (g u l : ℂ)) t‖ ≤ M := by
    rw [congrFun (Hilbert16.ImplicitRoots.realJet_ofReal h (fun u => g u l)) t, Complex.norm_real, Real.norm_eq_abs]
    exact bound t past l h small
  have grow : M ≤ ((N : ℝ) + 1) * M + e := by
    nlinarith [mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) hM.le]
  have runs : RunsBeyond (A.test a).path (((N : ℝ) + 1) * M + e) (max N 2)
      (curvePath (A.test a).path (A.free_rules a) g smooth) start :=
    curvePath_beyond (le_trans (by norm_num) (le_max_right N 2)) fun t past i r small =>
      (bound t past i r (small.trans (max_le (Nat.le_succ N) (by omega)))).trans grow
  exact columns c hc hp hw hl a _ _ start runs rfl (curveDetermination_domain N) (curveDetermination_smooth N) back
    late ready (fun u past => curveDetermination_trial one fun l h small =>
      complexBound u past l h (small.trans (Nat.le_succ N)))
    (fun i => curveDetermination_defect one (fun t past l => complexBound t past l (N + 1) le_rfl) i)

#print axioms controlledFamily_curveColumns

end Hilbert16.CleanRoom
