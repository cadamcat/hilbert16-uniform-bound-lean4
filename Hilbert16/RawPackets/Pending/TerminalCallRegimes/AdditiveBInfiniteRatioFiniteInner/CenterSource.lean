import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.RawPackets.AdditiveBWorkingRoom
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointControls
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.MiddleReference
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.RecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.SourceKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
/-! # A source kernel at the selected original middle reference

All ordinary and signed endpoint limits, the middle reference, and the
source kernel are chosen before every action cut and accuracy request.
Source: 06-additive.tex:62–103; 10-terminal.tex:517–533,973–1029;
11-counting.tex:724–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}

/-- The same reference controls every old middle state and both full fast
profiles, with the cut selected only after the requested accuracy. -/
def MiddleConvergence (C : AdditiveBCertificate K S) (x : ℕ → Space a) (w : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧
    ∀ᶠ n in atTop, 2 * T < additiveBActionLength C (x n) ∧
      ∀ u ∈ Icc T (additiveBActionLength C (x n) - T),
        let (q, Q, δ, _, e, d, _, _) := C.layout (x n)
        let v := additiveBActionPoint C (x n) u
        |additiveBActionState C (x n) u - w| < ε ∧
          ‖additiveLeftProfiles S.left S.leftPower q δ v e‖ < ε ∧
          ‖additiveRightProfiles S.right S.rightPower q Q δ v d‖ < ε

/-- Original bounded coordinates and the reference state are selected on
one original subsequence before constructing the smaller source box. -/
structure InfiniteRatioCenterData (C : AdditiveBCertificate K S) (x : ℕ → Space a) where
  subsequence : ℕ → ℕ
  strictMono : StrictMono subsequence
  actionLimit : ℝ
  slowLimit : Space S.slow.count
  originalSlowLimit : Space S.slow.count
  ordinaryLimit : Space S.ordinaryDimension
  reference : ℝ
  action_small : |actionLimit| < 1 / 4
  slow_small : ‖slowLimit‖ < S.profileRadius
  originalSlow_bound : ‖originalSlowLimit‖ ≤ C.amplitude
  ordinary_small : ‖ordinaryLimit - S.parameterCenter‖ < S.parameterRadius
  reference_small : |reference - S.stateCenter| < S.stateRadius
  action_converges : Tendsto (fun n => (C.layout (x (subsequence n))).2.2.1)
    atTop (𝓝 actionLimit)
  slow_converges : Tendsto (fun n => endpointSlow C (x (subsequence n))) atTop (𝓝 slowLimit)
  originalSlow_converges : Tendsto (fun n => (C.layout (x (subsequence n))).2.2.2.1)
    atTop (𝓝 originalSlowLimit)
  ordinary_converges : Tendsto (fun n => (C.layout (x (subsequence n))).2.2.2.2.2.2.2)
    atTop (𝓝 ordinaryLimit)
  middle : MiddleConvergence C (fun n => x (subsequence n)) reference

/-- The original admitted sequence constructs all bounded limiting data
and one middle reference while retaining its original index map. -/
theorem infiniteRatioCenterData_exists (C : AdditiveBCertificate K S)
    (workingRoom : (PrimitiveCertificate.additiveB S C).WorkingRoom)
    (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (ratio : Tendsto (fun n => (C.layout (x n)).2.1 / (C.layout (x n)).1) atTop atTop) :
    Nonempty (InfiniteRatioCenterData C x) := by
  obtain ⟨σ, hσ, δ, χ, η, hδ, hχ, hη, hδconv, hχconv, hηconv⟩ :=
    endpoint_controls_subsequence C ((additiveB_workingRoom_iff_source C).mp workingRoom) x hx
  have hbounded : ∀ n, (C.layout (x (σ n))).2.2.2.1 ∈
      Metric.closedBall (0 : Space S.slow.count) C.amplitude := by
    intro n
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ((C.admitted _).mp (hx (σ n))).2.2.2.1.le
  obtain ⟨χ₀, hχ₀, τ, hτ, hχ₀conv⟩ := (isCompact_closedBall _ _).tendsto_subseq hbounded
  have hχ₀bound : ‖χ₀‖ ≤ C.amplitude := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hχ₀
  obtain ⟨ν, hν, w, hw, hmiddle⟩ := additiveB_infinite_ratio_middle_reference C workingRoom
    (fun n => x (σ (τ n))) (fun n => hx _) ((ratio.comp hσ.tendsto_atTop).comp hτ.tendsto_atTop)
  exact ⟨{
    subsequence := fun n => σ (τ (ν n))
    strictMono := hσ.comp (hτ.comp hν)
    actionLimit := δ
    slowLimit := χ
    originalSlowLimit := χ₀
    ordinaryLimit := η
    reference := w
    action_small := hδ
    slow_small := hχ
    originalSlow_bound := hχ₀bound
    ordinary_small := hη
    reference_small := hw
    action_converges := (hδconv.comp hτ.tendsto_atTop).comp hν.tendsto_atTop
    slow_converges := (hχconv.comp hτ.tendsto_atTop).comp hν.tendsto_atTop
    originalSlow_converges := hχ₀conv.comp hν.tendsto_atTop
    ordinary_converges := (hηconv.comp hτ.tendsto_atTop).comp hν.tendsto_atTop
    middle := hmiddle }⟩

/-- The source specification retains the literal original field and lists,
and is centered at the already selected state and ordinary limits. -/
def InfiniteRatioCenterData.spec {C : AdditiveBCertificate K S} {x : ℕ → Space a}
    (D : InfiniteRatioCenterData C x) : AdditiveBSpec :=
  recenteredSpec S D.reference D.ordinaryLimit D.reference_small D.ordinary_small

/-- After the source kernel has been fixed, one fixed endpoint cut puts
every old middle state, full fast profile and ordinary block strictly
inside its numerical input, amplitude and parameter bounds. -/
theorem InfiniteRatioCenterData.source_middle_room {C : AdditiveBCertificate K S}
    {x : ℕ → Space a} (D : InfiniteRatioCenterData C x) (Q : ResidualSourceKernel D.spec) :
    ∃ T : ℝ, 0 < T ∧ ∀ᶠ n in atTop,
      2 * T < additiveBActionLength C (x (D.subsequence n)) ∧
      ‖(C.layout (x (D.subsequence n))).2.2.2.2.2.2.2 - D.ordinaryLimit‖ <
        Q.certificate.parameterSlack ∧
      ∀ u ∈ Icc T (additiveBActionLength C (x (D.subsequence n)) - T),
        let (q, Q₀, δ, _, e, d, _, _) := C.layout (x (D.subsequence n))
        let v := additiveBActionPoint C (x (D.subsequence n)) u
        |additiveBActionState C (x (D.subsequence n)) u - D.reference| <
            Q.certificate.inputRadius ∧
          ‖additiveLeftProfiles S.left S.leftPower q δ v e‖ < Q.certificate.amplitude ∧
          ‖additiveRightProfiles S.right S.rightPower q Q₀ δ v d‖ < Q.certificate.amplitude := by
  let ε := min Q.certificate.inputRadius Q.certificate.amplitude
  obtain ⟨T, hT, hmiddle⟩ := D.middle ε
    (lt_min Q.certificate.inputRadius_positive Q.certificate.amplitude_positive)
  have hparameter : ∀ᶠ n in atTop,
      ‖(C.layout (x (D.subsequence n))).2.2.2.2.2.2.2 - D.ordinaryLimit‖ <
        Q.certificate.parameterSlack := by
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp D.ordinary_converges
      Q.certificate.parameterSlack Q.certificate.parameterSlack_positive
  refine ⟨T, hT, ?_⟩
  filter_upwards [hmiddle, hparameter] with n hn hp
  refine ⟨hn.1, hp, ?_⟩
  intro u hu
  have h := hn.2 u hu
  rcases hl : C.layout (x (D.subsequence n)) with ⟨q, Q₀, δ, χ, e, d, z, η⟩
  simp only [hl] at h ⊢
  exact ⟨h.1.trans_le (min_le_left _ _), h.2.1.trans_le (min_le_right _ _),
    h.2.2.trans_le (min_le_right _ _)⟩

/-- Actual old hypotheses construct the smaller source kernel and its
library before any action cut. The library belongs to that same kernel. -/
theorem infinite_ratio_center_source (C : AdditiveBCertificate K S)
    (workingRoom : (PrimitiveCertificate.additiveB S C).WorkingRoom)
    (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (ratio : Tendsto (fun n => (C.layout (x n)).2.1 / (C.layout (x n)).1) atTop atTop) :
    ∃ D : InfiniteRatioCenterData C x, Nonempty (ResidualSourceKernel D.spec) := by
  obtain ⟨D⟩ := infiniteRatioCenterData_exists C workingRoom x hx ratio
  exact ⟨D, residualSourceKernel_exists D.spec⟩

end Hilbert16.RawPackets.AdditiveBActionNormalization
