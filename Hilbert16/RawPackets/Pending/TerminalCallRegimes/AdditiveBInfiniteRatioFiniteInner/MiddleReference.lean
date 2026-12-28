import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.AdditiveBWorkingRoom
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointControls
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.OriginalTube
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.Endpoints
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.MiddleConcentration
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveInfiniteRatioClocks
/-! # A fixed original middle reference at an infinite additive clock ratio

One subsequence and one reference state are chosen before the requested
accuracy and its action cut. The strict source room is inherited from the
actual old working bounds.
Source: 06-additive.tex:146–168; 10-terminal.tex:517–533,973–1029;
11-counting.tex:724–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology
open private middle_small from
  Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference

/-- The reference and subsequence precede every accuracy request. Both fast
profiles and every original state on the growing middle interval approach
that same reference uniformly after a fixed endpoint cut. -/
theorem additiveB_infinite_ratio_middle_reference
    {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S)
    (workingRoom : (PrimitiveCertificate.additiveB S C).WorkingRoom)
    (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (ratio : Tendsto (fun n => (C.layout (x n)).2.1 / (C.layout (x n)).1) atTop atTop) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ w : ℝ,
      |w - S.stateCenter| < S.stateRadius ∧
      ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧
        ∀ᶠ n in atTop, 2 * T < additiveBActionLength C (x (σ n)) ∧
          ∀ u ∈ Icc T (additiveBActionLength C (x (σ n)) - T),
            let (q, Q, δ, _, e, d, _, _) := C.layout (x (σ n))
            let v := additiveBActionPoint C (x (σ n)) u
            |additiveBActionState C (x (σ n)) u - w| < ε ∧
              ‖additiveLeftProfiles S.left S.leftPower q δ v e‖ < ε ∧
              ‖additiveRightProfiles S.right S.rightPower q Q δ v d‖ < ε := by
  have hsource := (additiveB_workingRoom_iff_source C).mp workingRoom
  have hLpos (n : ℕ) : 0 < additiveBActionLength C (x n) := action_length_positive C (hx n)
  have hL : Tendsto (fun n => additiveBActionLength C (x n)) atTop atTop :=
    (additive_infinite_ratio_clock_margins
      (fun n => (C.layout (x n)).1) (fun n => (C.layout (x n)).2.1)
      C.threshold C.threshold_large (fun n => ((C.admitted _).mp (hx n)).1) ratio).2.1
  obtain ⟨r, hr, hrS, hstate⟩ := hsource.2
  let m : ℕ → ℝ := fun n => additiveBActionState C (x n) (additiveBActionLength C (x n) / 2)
  have hmidroom (n : ℕ) : m n ∈ Icc (S.stateCenter - r) (S.stateCenter + r) := by
    have ht := action_time_mem C (hx n)
      (show additiveBActionLength C (x n) / 2 ∈ Icc (0 : ℝ) (additiveBActionLength C (x n)) from
        ⟨by linarith only [hLpos n], by linarith only [hLpos n]⟩)
    have hs := hstate (x n) (hx n) _ ht
    change |m n - S.stateCenter| ≤ r at hs
    exact ⟨by linarith only [(abs_le.mp hs).1], by linarith only [(abs_le.mp hs).2]⟩
  obtain ⟨w, hw, σ, hσ, hconv⟩ := isCompact_Icc.tendsto_subseq hmidroom
  refine ⟨σ, hσ, w, ?_, ?_⟩
  · exact (abs_le.mpr ⟨by linarith only [hw.1], by linarith only [hw.2]⟩).trans_lt hrS
  obtain ⟨A, hA, D, hD, hmiddle⟩ := additiveB_unbounded_middle_concentration C hsource
  intro ε hε
  obtain ⟨T₁, hT₁, hsmallA⟩ := middle_small A (min ε (S.profileRadius / 2))
    (lt_min hε (half_pos S.profileRadius_positive))
  obtain ⟨T₂, hT₂, hsmallD⟩ := middle_small D (ε / 2) (half_pos hε)
  let T := 2 * max T₁ T₂
  have hT : 0 < T := mul_pos (by norm_num) (hT₁.trans_le (le_max_left _ _))
  have hAt : A * Real.exp (-T / 2) < min ε (S.profileRadius / 2) :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by dsimp only [T]; linarith only [le_max_left T₁ T₂])) hA.le).trans_lt hsmallA
  have hDt : D * Real.exp (-T / 2) < ε / 2 :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by dsimp only [T]; linarith only [le_max_right T₁ T₂])) hD.le).trans_lt hsmallD
  have hnear : ∀ᶠ n in atTop, |m (σ n) - w| < ε / 2 := by
    simpa only [Function.comp_apply, Real.dist_eq] using
      Metric.tendsto_nhds.mp hconv (ε / 2) (half_pos hε)
  refine ⟨T, hT, ?_⟩
  filter_upwards [(hL.comp hσ.tendsto_atTop).eventually_gt_atTop (2 * T), hnear] with n hnL hnw
  refine ⟨hnL, ?_⟩
  intro u hu
  have hb := hmiddle (x (σ n)) (hx (σ n)) T hT hnL
    (hAt.trans_le (min_le_right _ _)) u hu
  rcases hl : C.layout (x (σ n)) with ⟨q, Q, δ, χ, e, d, z, η⟩
  simp only [hl] at hb ⊢
  refine ⟨?_, hb.2.1.trans_lt (hAt.trans_le (min_le_left _ _)),
    hb.2.2.trans_lt (hAt.trans_le (min_le_left _ _))⟩
  have he : |additiveBActionState C (x (σ n)) u - w| ≤
      |additiveBActionState C (x (σ n)) u - m (σ n)| + |m (σ n) - w| :=
    abs_sub_le _ _ _
  have ho : |additiveBActionState C (x (σ n)) u - m (σ n)| < ε / 2 := hb.1.trans_lt hDt
  linarith only [he, ho, hnw]

end Hilbert16.RawPackets.AdditiveBActionNormalization
