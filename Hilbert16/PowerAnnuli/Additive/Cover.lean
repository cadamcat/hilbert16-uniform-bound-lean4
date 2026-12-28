import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.BoxKernels.PowerNozero.Family
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.Additive.AdditivePoint
import Hilbert16.PowerAnnuli.Additive.AdditiveSpec
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.PowerAnnuli.Additive.Family
import Hilbert16.PowerAnnuli.Additive.Letter
import Hilbert16.PowerAnnuli.Additive.Pending.FrameUnitDen
import Hilbert16.PowerAnnuli.Additive.Pending.PointAdmitted
import Hilbert16.PowerAnnuli.Additive.Pending.ResidualDrift
import Hilbert16.PowerAnnuli.Additive.Pending.ResidualFamily
import Hilbert16.PowerAnnuli.Additive.Pending.WeightBetween
import Hilbert16.PowerAnnuli.Additive.ResidualPath
import Hilbert16.PowerAnnuli.Additive.SubarcPath
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.PowerAnnuli.LogBase
import Hilbert16.PowerAnnuli.LogLargeBase
import Hilbert16.PowerAnnuli.PowerAdmitKernel
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ChartDynamics
/-!
# The additive cover of large-weight logarithmic annuli

Large weights with an end-weight ratio at least `8` are represented by
residual additive letters: a finite family of residual additive kernels with
frame-uniform rooms, the drift bound of the residual, admitted residual
additive points, and one letter for each pair of literal charts, family
member, sign and orientation.
Source: 10-terminal.tex:470-517.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels (sgnB exists_upper)

set_option maxHeartbeats 2000000 in
/-- Large weights with a large end-weight ratio are covered by residual
additive letters. Source: 10-terminal.tex:470-517. -/
theorem additive_large_cover (F : TerminalAnalyticFrame) :
    ∃ η : ℝ, 0 < η ∧ ∀ {d a : ℕ} {A : PolynomialFieldFamily d a}
      {P : ScalarIdentityPiece A} {ε : ℝ}, 0 < ε → ε ≤ η →
      ∀ N : AnnulusData P ε, N.FitsFrame F → N.clockPower = 1 → N.statePower = 1 →
        Hilbert16.Blueprint.LiteralChartPresentation P → ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
        CoversClass P (fun V curve start finish =>
          C ≤ weightLo N V curve start finish ∧
            8 * weightLo N V curve start finish ≤ weightHi N V curve start finish) := by
  obtain ⟨ρ₁, ρ₃, M, Cc, amp, inRad, pSlack, hρ₁, hρ₃, hM, hC, hamp, hamp8, hin, hpS, hpS2,
    hfam⟩ := exists_residual_family F
  obtain ⟨Cw, Kz, η₀, hCw, hKz, hη₀, hdrift⟩ := residual_drift F
  obtain ⟨K₁, hK₁, hadm⟩ := addPhysPoint_admitted F.profilePowers Cc Kz hC hKz
  set ρs := residStateR ρ₁ ρ₃ with hρs
  have hρs0 : 0 < ρs := by
    rw [hρs]; unfold residStateR; have := lt_min hρ₁ hρ₃; positivity
  set B := min ρ₁ (min ρ₃ (1 / 2) / Cc) with hBdef
  have hB0 : 0 < B := lt_min hρ₁ (by have := lt_min hρ₃ (by norm_num : (0 : ℝ) < 1 / 2); positivity)
  set η := min (min η₀ (B / 2)) (min (1 / K₁) (min (amp / (2 * K₁))
    (min (inRad / (2 * K₁)) (ρs / (2 * Kz))))) with hηdef
  have hη : 0 < η := by
    refine lt_min (lt_min hη₀ (by positivity)) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (by positivity))))
  refine ⟨η, hη, ?_⟩
  intro d a A P ε hε hεη N hfit hc hm L0
  have hε₀ : ε ≤ η₀ := hεη.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεs : ε ≤ B / 2 := hεη.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε1 : ε ≤ 1 / K₁ := hεη.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεa : ε ≤ amp / (2 * K₁) :=
    hεη.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hεi : ε ≤ inRad / (2 * K₁) := hεη.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hεz : ε ≤ ρs / (2 * Kz) := hεη.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hK1 : K₁ * ε ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hε1 hK₁.le
    rwa [mul_one_div_cancel hK₁.ne'] at this
  have hKa : K₁ * ε < amp := by
    have := mul_le_mul_of_nonneg_left hεa hK₁.le
    have e : K₁ * (amp / (2 * K₁)) = amp / 2 := by field_simp
    linarith
  have hKi : K₁ * ε < inRad := by
    have := mul_le_mul_of_nonneg_left hεi hK₁.le
    have e : K₁ * (inRad / (2 * K₁)) = inRad / 2 := by field_simp
    linarith
  have hKz' : Kz * ε < ρs := by
    have := mul_le_mul_of_nonneg_left hεz hKz.le
    have e : Kz * (ρs / (2 * Kz)) = ρs / 2 := by field_simp
    linarith
  obtain ⟨Fa⟩ := hfam N hfit hc hm hε.le
  set D := frameUnit F with hDdef
  have hD0 : 0 < D := frameUnit_pos F
  have hD : ∀ j, ((D : ℚ) * N.profiles.statePower j).den = 1 := fun j =>
    frameUnit_den F (hfit.1.2 j)
  obtain ⟨T₀, hT₀⟩ := exists_upper (fun x : Fin Fa.count × Bool => Fa.thr x.1 x.2)
  set C₀ := 4 * D * max T₀ 1 + Cw + 1 with hC₀
  have hC₀pos : 0 < C₀ := by
    have : 0 ≤ 4 * (D : ℝ) * max T₀ 1 := by
      have := le_max_right T₀ 1; positivity
    linarith
  refine ⟨C₀, hC₀pos, fun C hCC => ?_⟩
  -- the drift bound for every residual path with large weights
  have hdr : ∀ q (V : PolynomialVectorField) (curve : ℝ → Plane) (α β : ℝ),
      ResidualPath (Fa.Rd q) V curve α β → (∀ s ∈ Icc α β, Cw ≤ weightAt N V (curve s)) →
      ∀ s₀ ∈ Icc α β, ∀ s ∈ Icc α β, |(Fa.Rd q).zAt V curve s₀ s| < ρs :=
    fun q V curve α β h hw s₀ hs₀ s hs =>
      lt_of_le_of_lt (hdrift N hfit hc hm hε hε₀ (Fa.Rd q) h hw s₀ hs₀ s hs) hKz'
  have hlet := fun (x : Fin L0.count × Fin L0.count × Fin Fa.count × Bool × Bool) =>
    additive_letter L0 x.1 x.2.1 hc hm hD0 hD Fa x.2.2.1 x.2.2.2.1 x.2.2.2.2 hamp8 hpS2 hamp hin hpS hε
      hεs Cw (hdr x.2.2.1)
  choose L hL using hlet
  refine ⟨(Finset.univ : Finset (Fin L0.count × Fin L0.count × Fin Fa.count × Bool × Bool)).toList.map
    L, ?_⟩
  intro V curve start finish hs hcl
  obtain ⟨hlo, hratio⟩ := hcl
  have hst : start ∈ Icc start finish := left_mem_Icc.mpr hs.ordered.le
  have hfi : finish ∈ Icc start finish := right_mem_Icc.mpr hs.ordered.le
  obtain ⟨i, hi⟩ := L0.covered V hs.degree (curve start) (hs.admissible start hst)
  obtain ⟨j, hj⟩ := L0.covered V hs.degree (curve finish) (hs.admissible finish hfi)
  obtain ⟨q, hq⟩ := Fa.cover _ (hs.admissible start hst)
  rw [append_castAdd_param] at hq
  set σ := decide (0 < N.amplitude (A.parameter V)) with hσdef
  have hσ : ampSign N V = sgnB σ := by
    unfold ampSign sgnB
    by_cases h0 : 0 < N.amplitude (A.parameter V) <;> simp [hσdef, h0]
  set rev := decide (weightAt N V (curve finish) < weightAt N V (curve start)) with hrev
  have hRP : ResidualPath (Fa.Rd q) V curve start finish :=
    residualPath_of_subarc (Fa.Rd q) hs (hq.trans_le (hpS2.trans (by linarith))) hε hεs
  have hCw : Cw < C₀ := by
    have : 0 ≤ 4 * (D : ℝ) * max T₀ 1 := by
      have := le_max_right T₀ 1; positivity
    linarith
  have hloC : C₀ ≤ weightLo N V curve start finish := hCC.trans hlo
  have hws : ∀ s ∈ Icc start finish, Cw ≤ weightAt N V (curve s) := fun s hs' =>
    hCw.le.trans (hloC.trans (subarc_weight_between N hs hs').1)
  have hzb : ∀ s ∈ Icc start finish, |(Fa.Rd q).zAt V curve start s| ≤ Kz * ε :=
    fun s hs' => hdrift N hfit hc hm hε hε₀ (Fa.Rd q) hRP hws start hst s hs'
  have hthr : ∀ t, weightLo N V curve start finish ≤ t → 4 * (D : ℝ) * Fa.thr q σ ≤ t := by
    intro t ht
    have h1 : Fa.thr q σ ≤ max T₀ 1 := (hT₀ (q, σ)).trans (le_max_left _ _)
    have h2 : 4 * (D : ℝ) * Fa.thr q σ ≤ 4 * D * max T₀ 1 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  have hlo_s : weightLo N V curve start finish ≤ weightAt N V (curve start) := min_le_left _ _
  have hlo_f : weightLo N V curve start finish ≤ weightAt N V (curve finish) := min_le_right _ _
  refine ⟨L (i, j, q, σ, rev), List.mem_map.mpr ⟨_, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩,
    hL (i, j, q, σ, rev) V curve start finish hs hi hj hq hσ
      (lt_of_lt_of_le hCw (hloC.trans hlo_s)) (lt_of_lt_of_le hCw (hloC.trans hlo_f)) ?_ ?_⟩
  · intro hr
    have hle : weightAt N V (curve start) ≤ weightAt N V (curve finish) := by
      by_contra hcon
      have : rev = true := by rw [hrev]; exact decide_eq_true (not_le.mp hcon)
      rw [this] at hr; exact Bool.noConfusion hr
    have hlo_eq : weightLo N V curve start finish = weightAt N V (curve start) := min_eq_left hle
    have hhi_eq : weightHi N V curve start finish = weightAt N V (curve finish) := max_eq_right hle
    obtain ⟨hlt, hmem⟩ := hadm (Fa.Rd q) (fun j => hfit.1.2 j) hε hK1 hRP hst hfi (Or.inl rfl)
      (by rw [← hlo_eq, ← hhi_eq]; exact hratio) (sgnB σ) hD0
      (hthr _ hlo_s) (Fa.thr_large q σ) hKa hKi hq hzb
    exact ⟨hlt, by rw [Fa.dom q σ]; exact hmem⟩
  · intro hr
    have hlt' : weightAt N V (curve finish) < weightAt N V (curve start) := by
      have : rev = true := hr
      rw [hrev] at this; exact of_decide_eq_true this
    have hlo_eq : weightLo N V curve start finish = weightAt N V (curve finish) :=
      min_eq_right hlt'.le
    have hhi_eq : weightHi N V curve start finish = weightAt N V (curve start) :=
      max_eq_left hlt'.le
    obtain ⟨hlt, hmem⟩ := hadm (Fa.Rd q) (fun j => hfit.1.2 j) hε hK1 hRP hfi hst (Or.inr rfl)
      (by rw [← hlo_eq, ← hhi_eq]; exact hratio) (sgnB σ) hD0
      (hthr _ hlo_f) (Fa.thr_large q σ) hKa hKi hq hzb
    exact ⟨hlt, by rw [Fa.dom q σ]; exact hmem⟩

end Hilbert16.PowerAnnuli
