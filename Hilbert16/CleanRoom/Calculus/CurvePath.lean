import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.OwnPathEstimates
import Hilbert16.CleanRoom.Calculus.PreparedEntireFreePath
import Hilbert16.CleanRoom.Calculus.ReferenceBackgroundChange
import Hilbert16.CleanRoom.Calculus.ServedBackgrounds
import Hilbert16.CleanRoom.Calculus.TaylorReferenceBackground
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.TunedPathEstimates
import Hilbert16.CleanRoom.Calculus.TunedTrialColumn
/-! # A path over a member with the real backgrounds of a curve

The real backgrounds of a chart along a curve are given beyond some column only. Beyond any later column they
are the real background of a path over the same free logarithms. Its Taylor extension is a determination on the
whole plane.
Source: `02-flags.tex:289–364,389–407`; `04-calculus.tex:36–57,663–694,795–812`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped ContDiff Topology

variable {m k : ℕ} {F : FlagSignature m k}

/-- A smooth function on a ray agrees beyond each later point with a smooth function on the line. -/
theorem exists_smooth_extension {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {s₀ s : ℝ}
    (smooth : ContDiffOn ℝ ∞ f (Ioi s₀)) (lt : s₀ < s) :
    ∃ g : ℝ → E, ContDiff ℝ ∞ g ∧ ∀ t, s ≤ t → g t = f t := by
  let c := (s₀ + s) / 2
  have low : s₀ < c := by dsimp only [c]; linarith
  have high : 0 < s - c := by dsimp only [c]; linarith
  let χ : ℝ → ℝ := fun t => Real.smoothTransition ((t - c) / (s - c))
  have χsmooth : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  refine ⟨fun t => χ t • f t, contDiff_iff_contDiffAt.mpr fun t => ?_, fun t past => ?_⟩
  · rcases lt_or_ge t c with before | after
    · have zero : (fun t => χ t • f t) =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [eventually_lt_nhds before] with x hx
        have : χ x = 0 := Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) high.le)
        rw [this, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq zero
    · exact χsmooth.contDiffAt.smul (smooth.contDiffAt (Ioi_mem_nhds (low.trans_le after)))
  · have : χ t = 1 := Real.smoothTransition.one_of_one_le ((one_le_div high).mpr (by linarith))
    change χ t • f t = f t
    rw [this, one_smul]

/-- The path on the whole plane with the free logarithms of a member and a given real background, whose dependent
nodes carry no mark. Source: `02-flags.tex:289–364,389–392`. -/
def curvePath (old : FreePath F) (rules : FollowsFreeRules old) (g : ℝ → Space m) (smooth : ContDiff ℝ ∞ g) :
    FreePath F :=
  FreePath.freeMarked (FreePath.withReferenceBackground (FreePath.entireContinuation old rules) g smooth)

/-- The Taylor determination of a curve path. Source: `02-flags.tex:338–364`; `04-calculus.tex:46–57`. -/
def curveDetermination (old : FreePath F) (rules : FollowsFreeRules old) (g : ℝ → Space m) (smooth : ContDiff ℝ ∞ g)
    (N : ℕ) : BandDetermination (curvePath old rules g smooth) :=
  BandDetermination.ofReferenceTaylor (curvePath old rules g smooth) N isOpen_univ (fun _ _ => mem_univ _)

section Curve

variable {old : FreePath F} {rules : FollowsFreeRules old} {g : ℝ → Space m} {smooth : ContDiff ℝ ∞ g}

theorem curvePath_domain : (curvePath old rules g smooth).domain = univ := rfl
theorem curvePath_background : (curvePath old rules g smooth).referenceBackground = g := rfl

theorem curvePath_tuned (tuned : TunedFreeRules old) : TunedFreeRules (curvePath old rules g smooth) :=
  FreePath.freeMarked_tuned (P := FreePath.withReferenceBackground (FreePath.entireContinuation old rules) g smooth)
    (tuned.of_same_free rfl rfl (fun _ => rfl) fun l =>
      FreePath.withReferenceBackground_log_eq (FreePath.entireContinuation old rules) g smooth (mem_range_self l))

/-- A curve path runs over its member beyond a start from which its background has bounded jets. -/
theorem curvePath_beyond {M s : ℝ} {J : ℕ} (one : 1 ≤ J)
    (bound : ∀ t, s < t → ∀ i r, r ≤ J → |iteratedDeriv r (fun u => g u i) t| ≤ M) :
    RunsBeyond old M J (curvePath old rules g smooth) s where
  free := rfl
  start := rfl
  anchor := rfl
  marks l := by
    change freeMarks _ (F.freeNode l) = _
    simp only [freeMarks, mem_range_self, if_true]
    rfl
  dependent i hi := by
    change freeMarks _ i = none
    unfold freeMarks
    rw [if_neg hi]
  real l := FreePath.withReferenceBackground_log_eq (FreePath.entireContinuation old rules) g smooth (mem_range_self l)
  value t past i := by
    have h₀ := bound t past i 0 (Nat.zero_le _)
    have h₁ := bound t past i 1 one
    rw [iteratedDeriv_zero] at h₀
    rw [iteratedDeriv_one] at h₁
    exact ⟨h₀, h₁⟩
  jets t past i r _ small := bound t past i r small

end Curve

#print axioms exists_smooth_extension
#print axioms curvePath_beyond

end Hilbert16.CleanRoom
