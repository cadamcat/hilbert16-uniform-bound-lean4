import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.PowerAnnuli.PowerLayout
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FractionSelection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CenterSource
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CentralControls
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.FractionGeometry
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.FractionRight
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ProfileGeometry
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ReanchoredPoint
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ReanchoredTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ReanchoringProfiles
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.SourceKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveInfiniteRatioClocks
/-! # Actual admission of the source-backed central fraction

The source and fraction precede the endpoint cut. Every sufficiently large
fixed cut admits the actual reanchored tuple with half numerical margins,
and its transfer equals the original action state at that fixed fraction.
Source: 10-terminal.tex:973–1029; 11-counting.tex:734–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint Hilbert16.PowerAnnuli
open scoped Topology

/-- Half amplitude, input and parameter bounds leave strict room after
passing to any limit of the independent nonclock arguments. -/
def CentralInterior {S : AdditiveBSpec} (Q : ResidualSourceKernel S)
    (y : Space (bDim S)) : Prop :=
  let (q, R, δ, χ, e, d, z, η) := Q.certificate.layout y
  Q.certificate.threshold + 2 < q ∧ 4 * q < R ∧
    |δ| < Q.certificate.amplitude / 2 ∧ ‖χ‖ < Q.certificate.amplitude / 2 ∧
    ‖e‖ < Q.certificate.amplitude / 2 ∧ ‖d‖ < Q.certificate.amplitude / 2 ∧
    |z - S.stateCenter| < Q.certificate.inputRadius / 2 ∧
    ‖η - S.parameterCenter‖ < Q.certificate.parameterSlack / 2

theorem CentralInterior.admitted {S : AdditiveBSpec} {Q : ResidualSourceKernel S}
    {y : Space (bDim S)} (h : CentralInterior Q y) : y ∈ Q.kernel.domain := by
  apply (Q.certificate.admitted y).mpr
  change Q.certificate.threshold < (Q.certificate.layout y).1 ∧
    4 * (Q.certificate.layout y).1 < (Q.certificate.layout y).2.1 ∧
    |(Q.certificate.layout y).2.2.1| < Q.certificate.amplitude ∧
    ‖(Q.certificate.layout y).2.2.2.1‖ < Q.certificate.amplitude ∧
    ‖(Q.certificate.layout y).2.2.2.2.1‖ < Q.certificate.amplitude ∧
    ‖(Q.certificate.layout y).2.2.2.2.2.1‖ < Q.certificate.amplitude ∧
    |(Q.certificate.layout y).2.2.2.2.2.2.1 - S.stateCenter| < Q.certificate.inputRadius ∧
    ‖(Q.certificate.layout y).2.2.2.2.2.2.2 - S.parameterCenter‖ < Q.certificate.parameterSlack
  rcases hl : Q.certificate.layout y with ⟨q, R, δ, χ, e, d, z, η⟩
  simp only [CentralInterior, hl] at h
  exact ⟨by linarith only [h.1], h.2.1,
    h.2.2.1.trans (half_lt_self Q.certificate.amplitude_positive),
    h.2.2.2.1.trans (half_lt_self Q.certificate.amplitude_positive),
    h.2.2.2.2.1.trans (half_lt_self Q.certificate.amplitude_positive),
    h.2.2.2.2.2.1.trans (half_lt_self Q.certificate.amplitude_positive),
    h.2.2.2.2.2.2.1.trans (half_lt_self Q.certificate.inputRadius_positive),
    h.2.2.2.2.2.2.2.trans (half_lt_self Q.certificate.parameterSlack_positive)⟩

/-- The original finite inner limit and infinite ratio discharge all
numerical and state-tube requirements of the actual central source call.
The fixed fraction is chosen before every sufficiently large fixed cut. -/
theorem InfiniteRatioCenterData.central_fraction_admission
    {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} {C : AdditiveBCertificate K S}
    {x : ℕ → Space a} (D : InfiniteRatioCenterData C x) (Q : ResidualSourceKernel D.spec)
    (hx : ∀ n, x n ∈ K.domain) (innerLimit : ℝ) (hinner : 1 < innerLimit)
    (hconv : Tendsto (fun n => (C.layout (x n)).1) atTop (𝓝 innerLimit))
    (hratio : Tendsto (fun n => (C.layout (x n)).2.1 / (C.layout (x n)).1) atTop atTop) :
    ∃ k : ℕ, 2 ≤ k ∧ ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      ∀ᶠ n in atTop,
        let old := x (D.subsequence n)
        let L := additiveBActionLength C old
        let y := reanchoredPoint (S := S) C old T (L / (k : ℝ) - T)
        T ≤ L / (k : ℝ) ∧ L / (k : ℝ) ≤ L - T ∧
          CentralInterior Q y ∧ y ∈ Q.kernel.domain ∧
          Q.kernel.transfer y = additiveBActionState C old (L / (k : ℝ)) := by
  let seq := fun n => x (D.subsequence n)
  have hseq : ∀ n, seq n ∈ K.domain := fun n => hx _
  let M := innerLimit + 1
  have hM : 0 < M := by dsimp only [M]; linarith only [hinner]
  have hqM : ∀ᶠ n in atTop, (C.layout (seq n)).1 ≤ M := by
    exact ((hconv.comp D.strictMono.tendsto_atTop).eventually
      (gt_mem_nhds (lt_add_one innerLimit))).mono fun _ h => h.le
  have hL : Tendsto (fun n => additiveBActionLength C (seq n)) atTop atTop :=
    (additive_infinite_ratio_clock_margins (fun n => (C.layout (seq n)).1)
      (fun n => (C.layout (seq n)).2.1) C.threshold C.threshold_large
      (fun n => ((C.admitted _).mp (hseq n)).1) (hratio.comp D.strictMono.tendsto_atTop)).2.1
  obtain ⟨k, hk, Tc, hTc, hcontrols⟩ := central_controls_small S.slow M C.amplitude
    (Q.certificate.amplitude / 2) (Q.certificate.threshold + 2) hM
    C.amplitude_positive (half_pos Q.certificate.amplitude_positive)
  let ε := min (Q.certificate.inputRadius / 2) (Q.certificate.amplitude / 2)
  obtain ⟨Tm, hTm, hmiddle⟩ := D.middle ε
    (lt_min (half_pos Q.certificate.inputRadius_positive) (half_pos Q.certificate.amplitude_positive))
  let T₀ := max Tc Tm
  refine ⟨k, hk, T₀, hTc.trans_le (le_max_left _ _), ?_⟩
  intro T hT₀
  have hT : 0 < T := (hTc.trans_le (le_max_left _ _)).trans_le hT₀
  have hTTc : Tc ≤ T := (le_max_left _ _).trans hT₀
  have hTTm : Tm ≤ T := (le_max_right _ _).trans hT₀
  have hright := central_right_tendsto_zero C seq hseq hL M hqM k hk T hT
  have hrsmall : ∀ᶠ n in atTop,
      ‖(reanchoredLayout C (seq n) T (additiveBActionLength C (seq n) / (k : ℝ) - T)).2.2.2.2.2.1‖ <
        Q.certificate.amplitude / 2 := by
    have hn := hright.norm
    simp only [norm_zero] at hn
    exact hn.eventually (gt_mem_nhds (half_pos Q.certificate.amplitude_positive))
  have hp : ∀ᶠ n in atTop,
      ‖(C.layout (seq n)).2.2.2.2.2.2.2 - D.ordinaryLimit‖ < Q.certificate.parameterSlack / 2 := by
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp D.ordinary_converges
      _ (half_pos Q.certificate.parameterSlack_positive)
  filter_upwards [hqM, hL.eventually_ge_atTop (10 * (k : ℝ) * (M + T + 1)),
    hmiddle, hrsmall, hp] with n hnM hnL hmid hrightn hparam
  let old := seq n
  let L := additiveBActionLength C old
  let v := additiveBActionPoint C old T
  let R := v + (L / (k : ℝ) - T)
  let y := reanchoredPoint (S := S) C old T (L / (k : ℝ) - T)
  have hgeom := central_fraction_geometry C (hseq n) M T k hnM hT hk hnL
  have hfit : T ≤ L / (k : ℝ) ∧ L / (k : ℝ) ≤ L - T := ⟨hgeom.1, hgeom.2.1⟩
  have hbounds := original_action_point_bounds C (hseq n) hT.le
  have had := (C.admitted old).mp (hseq n)
  have hctl := hcontrols T hTTc (C.layout old).1 (C.layout old).2.1
    (C.layout old).2.2.1 v R (C.layout old).2.2.2.1
    (additiveB_admitted_action_ratio C (hseq n)).1 hnM had.2.2.1.le had.2.2.2.1.le
    (by linarith only [hbounds.1, (additiveB_admitted_action_ratio C (hseq n)).1])
    hgeom.2.2.2.1 hgeom.2.2.2.2.1
  have hmT := hmid.2 T ⟨hTTm, by linarith only [hfit.1, hfit.2, hTTm]⟩
  have hl : Q.certificate.layout y = reanchoredLayout C old T (L / (k : ℝ) - T) := by
    rw [Q.layout]
    exact reanchoredPoint_layout (S := S) C old T (L / (k : ℝ) - T)
  have hi : CentralInterior Q y := by
    unfold CentralInterior
    rw [hl]
    change Q.certificate.threshold + 2 < v ∧ 4 * v < R ∧ _
    exact ⟨hctl.1, hgeom.2.2.1, hctl.2.1, hctl.2.2,
      hmT.2.1.trans_le (min_le_right _ _), hrightn,
      hmT.1.trans_le (min_le_left _ _), hparam⟩
  refine ⟨hfit.1, hfit.2, hi, hi.admitted, ?_⟩
  have hid := reanchored_source_transfer C D Q (hseq n) hT.le
    (sub_nonneg.mpr hfit.1) (by dsimp only [L]; linarith only [hfit.2, hT]) hi.admitted ?_
  · have heq : T + (L / (k : ℝ) - T) = L / (k : ℝ) := by ring
    simpa only [heq] using hid
  · intro u hu
    have hum : u ∈ Icc Tm (L - Tm) := by
      constructor
      · exact hTTm.trans hu.1
      · linarith only [hu.2, hfit.2, hTTm]
    exact ((hmid.2 u hum).1.trans_le (min_le_left _ _)).trans
      ((half_lt_self Q.certificate.inputRadius_positive).trans Q.certificate.inputRadius_small)

end Hilbert16.RawPackets.AdditiveBActionNormalization
