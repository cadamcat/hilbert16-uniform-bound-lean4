import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.BoxKernels.PowerNozero.Family
import Hilbert16.BoxKernels.SimpleZero.Ops
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.Additive.AdditivePoint
import Hilbert16.PowerAnnuli.Additive.AdditiveSpec
import Hilbert16.PowerAnnuli.Additive.Pending.FrameUnitDen
import Hilbert16.PowerAnnuli.Additive.Pending.ResidualDrift
import Hilbert16.PowerAnnuli.Additive.Pending.WeightBetween
import Hilbert16.PowerAnnuli.Additive.ResidualPath
import Hilbert16.PowerAnnuli.Additive.SubarcPath
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.PowerAnnuli.Engines
import Hilbert16.PowerAnnuli.Large.LargeActual
import Hilbert16.PowerAnnuli.Large.LargeCompact
import Hilbert16.PowerAnnuli.Large.ProdStep
import Hilbert16.PowerAnnuli.LayerLarge.Family
import Hilbert16.PowerAnnuli.LayerLarge.FieldDefs
import Hilbert16.PowerAnnuli.LayerLarge.Letter
import Hilbert16.PowerAnnuli.LayerLarge.Pending.LargeRealizedEnd
import Hilbert16.PowerAnnuli.LayerLarge.Pending.LyFamilyExist
import Hilbert16.PowerAnnuli.LayerLarge.Pending.PhysAdmitted
import Hilbert16.PowerAnnuli.LayerLarge.Pending.TrimTimes
import Hilbert16.PowerAnnuli.LayerLarge.Point
import Hilbert16.PowerAnnuli.LayerLarge.RoomDefs
import Hilbert16.PowerAnnuli.LayerLarge.Rooms
import Hilbert16.PowerAnnuli.LayerLarge.Spec
import Hilbert16.PowerAnnuli.LogBase
import Hilbert16.PowerAnnuli.LogLargeBase
import Hilbert16.PowerAnnuli.Long.LongCover
import Hilbert16.PowerAnnuli.Short.ShortActual
import Hilbert16.PowerAnnuli.Short.ShortCover
import Hilbert16.PowerAnnuli.Short.StepFlow
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerRoom
/-!
# The layer cover of large-weight logarithmic annuli

Large weights with an end-weight ratio at most `9` and a weight increment at
least `S₀` are represented by residual layer letters: a finite family of
residual layer rooms with library rooms over their realized centers, the
trim length `Δ` (weight increments) fixed by the least library amplitude, the
product-step trim operations on a finite ball cover of the compact set of
trim arguments, the drift bound of the residual, the admitted residual layer
points, and one letter for each pair of literal charts, family member and
center, sign, orientation and pair of trim balls.
Source: 10-terminal.tex:519-530.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels (sgnB sgnB_sq exists_upper exists_pos_lower exists_dom_ball_cover opOn)

set_option maxHeartbeats 4000000 in
/-- Large weights with bounded end-weight ratio and large weight increment are
covered by residual layer letters. Source: 10-terminal.tex:519-530. -/
theorem layer_large_cover (F : TerminalAnalyticFrame) :
    ∃ η : ℝ, 0 < η ∧ ∀ {d a : ℕ} {A : PolynomialFieldFamily d a}
      {P : ScalarIdentityPiece A} {ε : ℝ}, 0 < ε → ε ≤ η →
      ∀ N : AnnulusData P ε, N.FitsFrame F → N.clockPower = 1 → N.statePower = 1 →
        Hilbert16.Blueprint.LiteralChartPresentation P → ∃ C₀ S₀ : ℝ, 0 < C₀ ∧ 0 < S₀ ∧
        ∀ C : ℝ, C₀ ≤ C →
        CoversClass P (fun V curve start finish =>
          C ≤ weightLo N V curve start finish ∧
            weightHi N V curve start finish ≤ 9 * weightLo N V curve start finish ∧
            S₀ ≤ weightHi N V curve start finish - weightLo N V curve start finish) := by
  obtain ⟨K, pS, hpS, hpSO, hZc, hYc, hfam⟩ := exists_ly_family F
  obtain ⟨Cw, Kz, η₀, hCw, hKz, hη₀, hdrift⟩ := residual_drift F
  obtain ⟨K₁, β, Cw₁, η₁, hK₁, hβ, hCw₁, hη₁, hadm⟩ := ly_phys_admitted F K Kz hKz hZc hYc
  have hρ₁ := K.ρ₁_pos
  have hρ₃ := K.ρ₃_pos
  have hCr := K.Cr_ge
  have hroom := F.room_positive
  have hEB := frameExpBound_pos F
  set ρst := residStateR K.ρ₁ K.ρ₃ with hρst
  have hρst0 : 0 < ρst := by
    rw [hρst]; unfold residStateR; have := lt_min hρ₁ hρ₃; positivity
  set ηs := min K.ρ₁ (min K.ρ₃ (1 / 2) / K.Cr) / 2 with hηs
  have hηs0 : 0 < ηs := by
    have : 0 < min K.ρ₃ (1 / 2) := lt_min hρ₃ (by norm_num)
    rw [hηs]; have := lt_min hρ₁ (div_pos this (by linarith)); positivity
  set η := min (min η₀ η₁) (min ηs (min 1 (min (F.room / (4 * frameExpBound F))
    (ρst / (2 * Kz))))) with hηdef
  have hη : 0 < η := lt_min (lt_min hη₀ hη₁) (lt_min hηs0 (lt_min one_pos
    (lt_min (by positivity) (by positivity))))
  refine ⟨η, hη, ?_⟩
  intro d a A P ε hε hεη N hfit hc hm L0
  have hε₀ : ε ≤ η₀ := hεη.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε₁ : ε ≤ η₁ := hεη.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεs : ε ≤ ηs := hεη.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε1 : ε ≤ 1 := hεη.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _)))
  have hε2 : ε ≤ F.room / (4 * frameExpBound F) := hεη.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hεz : ε ≤ ρst / (2 * Kz) := hεη.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hKzε : Kz * ε < ρst := by
    have := mul_le_mul_of_nonneg_left hεz hKz.le
    have e : Kz * (ρst / (2 * Kz)) = ρst / 2 := by field_simp
    linarith
  obtain ⟨Fm⟩ := hfam N hfit hc hm hε.le
  set D := frameUnit F with hDdef
  have hD0 : 0 < D := frameUnit_pos F
  have hD : ∀ j, ((D : ℚ) * N.profiles.statePower j).den = 1 := fun j =>
    frameUnit_den F (hfit.1.2 j)
  have hpSρ : pS ≤ K.ρ₁ := by have := K.hO; have := K.ρp_pos; linarith
  -- uniform constants of the finite family
  obtain ⟨amp0, hamp0, hamp⟩ := exists_pos_lower
    (fun x : (Σ q : Fin Fm.count, Fin (Fm.Cs q).count) × Bool × Bool =>
      ((Fm.Cs x.1.1).R x.1.2 x.2.1 x.2.2).amp)
    (fun x => ((Fm.Cs x.1.1).R x.1.2 x.2.1 x.2.2).amp_pos)
  obtain ⟨thr0, hthr0⟩ := exists_upper
    (fun x : (Σ q : Fin Fm.count, Fin (Fm.Cs q).count) × Bool × Bool =>
      ((Fm.Cs x.1.1).R x.1.2 x.2.1 x.2.2).thr)
  -- the trim length
  set Δ : ℝ := (K₁ / amp0 + 1) / β with hΔdef
  have hΔ : 0 < Δ := by positivity
  have hampΔ : K₁ * ε * Real.exp (-(β * Δ)) < amp0 := by
    have hβΔ : β * Δ = K₁ / amp0 + 1 := by rw [hΔdef]; field_simp
    have h1 : K₁ / amp0 + 1 + 1 ≤ Real.exp (β * Δ) := by rw [hβΔ]; exact Real.add_one_le_exp _
    have h2 : K₁ < amp0 * Real.exp (β * Δ) := by
      have e : K₁ = amp0 * (K₁ / amp0) := by field_simp
      rw [e]
      have := mul_lt_mul_of_pos_left (show K₁ / amp0 < Real.exp (β * Δ) by linarith) hamp0
      linarith
    have h3 : K₁ * ε ≤ K₁ := by nlinarith
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
    linarith
  -- product steps of the trims
  set S := stepDataOf N with hS
  have hRad : F.room ≤ N.factor.radius := hfit.2.1.2.2
  have hεr : ∀ j, ε * Real.exp (2 * |S.a j| + 2 * |S.β j|) < S.radius / 2 := by
    intro j
    have hq := hfit.1.2 j
    have hle := le_frameExpBound F hq
    have h1 : ε * Real.exp (2 * |S.a j| + 2 * |S.β j|) ≤ ε * frameExpBound F :=
      mul_le_mul_of_nonneg_left hle hε.le
    have h2 : ε * frameExpBound F ≤ F.room / 4 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
      have := (le_div_iff₀ (by positivity : 0 < 4 * frameExpBound F)).mp hε2
      linarith
    have h3 : F.room / 4 < S.radius / 2 := by
      show F.room / 4 < N.factor.radius / 2
      linarith
    linarith
  obtain ⟨M, hM⟩ := N.ordinary_bound
  have hFb := S.field.bound_positive
  obtain ⟨n, hnX⟩ := exists_nat_gt (1 + Real.log 2 +
    2 * ((2 : ℝ) ^ 2 * Δ * Real.exp (2 + 2 * |S.e|) * S.field.bound))
  have hX0 : 0 ≤ (2 : ℝ) ^ 2 * Δ * Real.exp (2 + 2 * |S.e|) * S.field.bound := by positivity
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hnR : (0 : ℝ) < n := by linarith
  have hn : 0 < n := by exact_mod_cast hnR
  have hΛn : Real.log 2 ≤ n := by linarith
  have hBn : (2 : ℝ) ^ 2 * Δ / n * Real.exp (2 + 2 * |S.e|) * S.field.bound < 1 / 2 := by
    have : (2 : ℝ) ^ 2 * Δ / n * Real.exp (2 + 2 * |S.e|) * S.field.bound =
        ((2 : ℝ) ^ 2 * Δ * Real.exp (2 + 2 * |S.e|) * S.field.bound) / n := by ring
    rw [this, div_lt_iff₀ hnR]
    linarith
  have hKc := S.isCompact_pboundSet (Λ := Real.log 2) (B := Δ) (M := M) hn hΛn hBn hεr n
  have hKsub := S.pboundSet_sub_popDom (Λ := Real.log 2) (B := Δ) (M := M) hn hΛn hBn hεr
  obtain ⟨nb, cb, ρb, hρb, h2ρb, hcov⟩ := exists_dom_ball_cover hKc (S.popDom_open n) hKsub
  have htrim_an : AnalyticOnNhd ℝ (fun w => S.ptotal n (StepData.pstartStep n w)) (S.popDom n) :=
    fun w hw => AnalyticAt.comp (g := S.ptotal n) (S.ptotal_analytic n _ hw.2)
      (StepData.pstartStep_analytic n hw.1)
  set op : Fin nb → BoundedAnalyticOperation (1 + 1 + N.profiles.count + N.factor.ordinaryCount) :=
    fun b => opOn (fun w => S.ptotal n (StepData.pstartStep n w)) htrim_an (cb b) (ρb b) (hρb b)
      (h2ρb b) with hop
  have hopv : ∀ b, ∀ w ∈ ball (op b).center (op b).radius, w ∈ S.popDom n ∧
      (op b).value w = S.ptotal n (StepData.pstartStep n w) := fun b w hw =>
    ⟨h2ρb b (ball_subset_ball (by show ρb b ≤ 2 * ρb b; linarith [hρb b]) hw), rfl⟩
  -- the drift of every residual path with large weights
  have hdr : ∀ q (V : PolynomialVectorField) (curve : ℝ → Plane) (α β' : ℝ),
      ResidualPath (Fm.W q).Rd V curve α β' → (∀ s ∈ Icc α β', Cw ≤ weightAt N V (curve s)) →
      ∀ s₀ ∈ Icc α β', ∀ s ∈ Icc α β', |(Fm.W q).Rd.zAt V curve s₀ s| < ρst :=
    fun q V curve α β' h hw s₀ hs₀ s hs =>
      lt_of_le_of_lt (hdrift N hfit hc hm hε hε₀ (Fm.W q).Rd h hw s₀ hs₀ s hs) hKzε
  -- thresholds
  set C₀ : ℝ := max (max Cw Cw₁) (2 * Δ) + Δ + 1 with hC₀
  have hC₀Δ : 2 * Δ < C₀ := by
    have := le_max_right (max Cw Cw₁) (2 * Δ); linarith
  have hC₀w : Cw < C₀ ∧ Cw₁ < C₀ := by
    have h1 := le_max_left (max Cw Cw₁) (2 * Δ)
    have h2 := le_max_left Cw Cw₁
    have h3 := le_max_right Cw Cw₁
    constructor <;> linarith
  have hC₀m : max Cw (2 * Δ) < C₀ := by
    have h1 := le_max_left (max Cw Cw₁) (2 * Δ)
    have h2 := le_max_left Cw Cw₁
    have h3 := le_max_right (max Cw Cw₁) (2 * Δ)
    rcases le_total Cw (2 * Δ) with h' | h'
    · rw [max_eq_right h']; linarith
    · rw [max_eq_left h']; linarith
  set S₀ : ℝ := 2 * Δ + 4 * D * max thr0 0 + 1 with hS₀
  have hS₀pos : 0 < S₀ := by
    have : 0 ≤ 4 * (D : ℝ) * max thr0 0 := by have := le_max_right thr0 0; positivity
    linarith
  refine ⟨C₀, S₀, by linarith, hS₀pos, fun C hCC => ?_⟩
  -- the letters
  have hlet := fun (x : Fin L0.count × Fin L0.count × (Σ q : Fin Fm.count, Fin (Fm.Cs q).count) ×
      Bool × Bool × Fin nb × Fin nb) =>
    ly_letter L0 x.1 x.2.1 hc hm hD0 hD (Fm.W x.2.2.1.1) x.2.2.2.1 x.2.2.2.2.1
      ((Fm.Cs x.2.2.1.1).c x.2.2.1.2) ((Fm.Cs x.2.2.1.1).hc x.2.2.1.2)
      ((Fm.Cs x.2.2.1.1).R x.2.2.1.2 x.2.2.2.1 x.2.2.2.2.1)
      ((Fm.Cs x.2.2.1.1).thr_pos x.2.2.1.2 x.2.2.2.1 x.2.2.2.2.1)
      ((Fm.Cs x.2.2.1.1).lib x.2.2.1.2 x.2.2.2.1 x.2.2.2.2.1) hn hΔ
      (op x.2.2.2.2.2.1) (op x.2.2.2.2.2.2) (hopv x.2.2.2.2.2.1) (hopv x.2.2.2.2.2.2) hε hεs hpSO
      (max Cw (2 * Δ)) (le_max_right _ _)
      (fun V curve α β' h hw => hdr x.2.2.1.1 V curve α β' h
        (fun s hs => (le_max_left _ _).trans (hw s hs)))
  choose Lt hLt using hlet
  refine ⟨(Finset.univ : Finset (Fin L0.count × Fin L0.count ×
    (Σ q : Fin Fm.count, Fin (Fm.Cs q).count) × Bool × Bool × Fin nb × Fin nb)).toList.map Lt, ?_⟩
  intro V curve start finish hs hcl
  obtain ⟨hlo, hratio, hinc⟩ := hcl
  have hst : start ∈ Icc start finish := left_mem_Icc.mpr hs.ordered.le
  have hfi : finish ∈ Icc start finish := right_mem_Icc.mpr hs.ordered.le
  obtain ⟨i, hi⟩ := L0.covered V hs.degree (curve start) (hs.admissible start hst)
  obtain ⟨j, hj⟩ := L0.covered V hs.degree (curve finish) (hs.admissible finish hfi)
  obtain ⟨q, hq⟩ := Fm.cover _ (hs.admissible start hst)
  rw [append_castAdd_param] at hq
  set W := Fm.W q with hW
  set κ := decide (0 < N.amplitude (A.parameter V)) with hκdef
  have hκ : ampSign N V = sgnB κ := by
    unfold ampSign sgnB
    by_cases h0 : 0 < N.amplitude (A.parameter V) <;> simp [hκdef, h0]
  set wL := weightAt N V (curve start) with hwL
  set wR := weightAt N V (curve finish) with hwR
  set σ := decide (wL < wR) with hσdef
  have hσiff : σ = true ↔ wL < wR := by rw [hσdef]; exact decide_eq_true_iff
  have hloC : C₀ ≤ weightLo N V curve start finish := hCC.trans hlo
  have hwLC : C₀ ≤ wL := hloC.trans (min_le_left _ _)
  have hwRC : C₀ ≤ wR := hloC.trans (min_le_right _ _)
  have hws : ∀ s ∈ Icc start finish, C₀ ≤ weightAt N V (curve s) := fun s hs' =>
    hloC.trans (subarc_weight_between N hs hs').1
  -- the amplitude is nonzero
  have hA : 0 < |N.amplitude (A.parameter V)| := by
    rcases (abs_nonneg (N.amplitude (A.parameter V))).lt_or_eq with h0 | h0
    · exact h0
    · exfalso
      have e : wL = 0 := by rw [hwL, weightAt_eq, ← h0, zero_mul]
      linarith
  -- the weight gap
  have hgapw : weightHi N V curve start finish - weightLo N V curve start finish = |wR - wL| := by
    unfold weightHi weightLo
    rcases le_total wL wR with h' | h'
    · rw [max_eq_right h', min_eq_left h', abs_of_nonneg (by linarith)]
    · rw [max_eq_left h', min_eq_right h', abs_of_nonpos (by linarith)]; ring
  have hgap : 2 * Δ < |wR - wL| := by
    have : 0 ≤ 4 * (D : ℝ) * max thr0 0 := by have := le_max_right thr0 0; positivity
    rw [← hgapw]; linarith
  obtain ⟨t₁, t₂, hst₁, ht₁₂, ht₂f, hT₁, hT₂⟩ := ly_trim_times N hc hs hΔ hA hgap
  rw [← hwL, ← hwR, ← hσdef] at hT₁ hT₂
  have ht₁ : t₁ ∈ Icc start finish := ⟨hst₁.le, (ht₁₂.trans ht₂f).le⟩
  have ht₂ : t₂ ∈ Icc start finish := ⟨(hst₁.trans ht₁₂).le, ht₂f.le⟩
  -- weights at the trim times
  have hσs : sgnB σ = 1 ∨ sgnB σ = -1 := by cases σ <;> simp [sgnB]
  have hw₁ : weightAt N V (curve t₁) = wL + sgnB σ * Δ := by
    rw [weightAt_eq, hT₁, hwL, weightAt_eq]; field_simp
  have hw₂ : weightAt N V (curve t₂) = wR - sgnB σ * Δ := by
    rw [weightAt_eq, hT₂, hwR, weightAt_eq]; field_simp
  have hσw : sgnB σ * (wR - wL) = |wR - wL| := by
    by_cases h' : wL < wR
    · have : σ = true := hσiff.mpr h'
      rw [this]; simp [sgnB, abs_of_pos (by linarith : 0 < wR - wL)]
    · have : σ = false := by rw [hσdef]; exact decide_eq_false h'
      rw [this]; simp [sgnB, abs_of_nonpos (by linarith : wR - wL ≤ 0)]
  have hd₁ : |weightAt N V (curve t₁) - wL| = Δ := by
    rw [hw₁]; rcases hσs with h' | h' <;> rw [h'] <;> simp [abs_of_pos hΔ]
  have hd₂ : |wR - weightAt N V (curve t₂)| = Δ := by
    rw [hw₂]; rcases hσs with h' | h' <;> rw [h'] <;> simp [abs_of_pos hΔ]
  have hd₁₂ : |weightAt N V (curve t₂) - weightAt N V (curve t₁)| = |wR - wL| - 2 * Δ := by
    rw [hw₁, hw₂]
    have e : wR - sgnB σ * Δ - (wL + sgnB σ * Δ) = sgnB σ * (|wR - wL| - 2 * Δ) := by
      rcases hσs with h' | h'
      · rw [h'] at hσw ⊢; linear_combination hσw
      · rw [h'] at hσw ⊢; linear_combination -hσw
    rw [e, abs_mul, abs_of_nonneg (by linarith : 0 ≤ |wR - wL| - 2 * Δ)]
    rcases hσs with h' | h' <;> rw [h'] <;> simp
  -- the trims are short large-weight subarcs
  have hCl : 0 < C₀ - Δ := by linarith
  have hshortF : LargeShortClass N (C₀ - Δ) 2 Δ V curve start t₁ := by
    refine ⟨le_min (by linarith) ?_, ?_, ?_⟩
    · have h1 := abs_le.mp hd₁.le; linarith
    · have h1 := abs_le.mp hd₁.le
      rcases le_total wL (weightAt N V (curve t₁)) with h' | h'
      · rw [max_eq_right h', min_eq_left h']; linarith
      · rw [max_eq_left h', min_eq_right h']; linarith
    · have h1 := abs_le.mp hd₁.le
      rcases le_total wL (weightAt N V (curve t₁)) with h' | h'
      · rw [max_eq_right h', min_eq_left h']; linarith
      · rw [max_eq_left h', min_eq_right h']; linarith
  have hshortB : LargeShortClass N (C₀ - Δ) 2 Δ V curve t₂ finish := by
    have h1 := abs_le.mp hd₂.le
    refine ⟨le_min (by linarith) (by linarith), ?_, ?_⟩
    · rcases le_total (weightAt N V (curve t₂)) wR with h' | h'
      · rw [max_eq_right h', min_eq_left h']; linarith
      · rw [max_eq_left h', min_eq_right h']; linarith
    · rcases le_total (weightAt N V (curve t₂)) wR with h' | h'
      · rw [max_eq_right h', min_eq_left h']; linarith
      · rw [max_eq_left h', min_eq_right h']; linarith
  have hsubF := ScalarSubarc.restrict hs hst₁ le_rfl (ht₁₂.trans ht₂f).le
  have hsubB := ScalarSubarc.restrict hs ht₂f (hst₁.trans ht₁₂).le le_rfl
  obtain ⟨hmemF, -⟩ := large_realized N hc hm hε1 hCl (by norm_num : (1 : ℝ) ≤ 2) hM hn hΛn hBn
    hεr V curve start t₁ hsubF hshortF
  obtain ⟨hmemB, hchainB, -⟩ := large_realized_end N hc hm hε1 hCl (by norm_num : (1 : ℝ) ≤ 2)
    hM hn hΛn hBn hεr V curve t₂ finish hsubB hshortB
  obtain ⟨bF, hbF⟩ := hcov _ hmemF
  obtain ⟨bB, hbB⟩ := hcov _ hmemB
  -- the residual path and the drift
  have hRP : ResidualPath W.Rd V curve start finish :=
    residualPath_of_subarc W.Rd hs (hq.trans_le hpSρ) hε hεs
  have hzb : ∀ s ∈ Icc start finish, |W.Rd.zAt V curve start s| ≤ Kz * ε := fun s hs' =>
    hdrift N hfit hc hm hε hε₀ W.Rd hRP (fun s hs'' => hC₀w.1.le.trans (hws s hs''))
      start hst s hs'
  -- the realized residual layer point
  obtain ⟨hcen, hlen, hampL, hampR⟩ := hadm N hfit hc hm hε hε₁ W hRP (hq.le.trans hpSO)
    (fun s hs' => hC₀w.2.le.trans (hws s hs'))
    hratio hzb σ hσiff hst₁.le ht₁₂ ht₂f.le hΔ.le hd₁.ge (by rw [hd₂])
  obtain ⟨m, hm'⟩ := (Fm.Cs q).cover _ hcen
  set c := (Fm.Cs q).c m with hcdef
  set R := (Fm.Cs q).R m κ σ with hRdef
  have hampR0 : amp0 ≤ R.amp := hamp ⟨⟨q, m⟩, κ, σ⟩
  have hthrR : R.thr ≤ thr0 := hthr0 ⟨⟨q, m⟩, κ, σ⟩
  have hdom : W.physPoint (sgnB κ * sgnB σ) σ D c ((Fm.Cs q).hc m) V curve start t₁ t₂ ∈
      R.domain := by
    refine lyPoint_mem_domain _ _ _ _ _ _ R ?_ ?_ ?_ ?_ ?_
    · show R.thr < W.Rd.lyLen V curve start t₁ t₂ / D
      have hD' : (0 : ℝ) < D := by exact_mod_cast hD0
      rw [lt_div_iff₀ hD']
      have h1 : |wR - wL| - 2 * Δ ≤ 4 * W.Rd.lyLen V curve start t₁ t₂ := by
        rw [← hd₁₂]; exact hlen
      have h2 : S₀ ≤ |wR - wL| := by rw [← hgapw]; exact hinc
      have h3 : R.thr * D ≤ max thr0 0 * D :=
        mul_le_mul_of_nonneg_right (hthrR.trans (le_max_left _ _)) hD'.le
      nlinarith
    · have hL : ‖W.Rd.lyLeftAmp (sgnB κ * sgnB σ) σ V curve start t₁ t₂‖ ≤
          K₁ * ε * Real.exp (-(β * Δ)) := by rw [← hκ]; exact hampL
      exact lt_of_le_of_lt hL (lt_of_lt_of_le hampΔ hampR0)
    · have hR' : ‖W.Rd.lyRightAmp (sgnB κ * sgnB σ) σ V curve start t₁ t₂‖ ≤
          K₁ * ε * Real.exp (-(β * Δ)) := by rw [← hκ]; exact hampR
      exact lt_of_le_of_lt hR' (lt_of_lt_of_le hampΔ hampR0)
    · exact (hm' κ σ).1
    · exact (hm' κ σ).2
  refine ⟨Lt (i, j, ⟨q, m⟩, κ, σ, bF, bB),
    List.mem_map.mpr ⟨_, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩, ?_⟩
  exact hLt (i, j, ⟨q, m⟩, κ, σ, bF, bB) V curve start finish t₁ t₂ hs hi hj hq hκ
    (by rw [hσw]; exact hgap)
    (lt_of_lt_of_le hC₀m hwLC) (lt_of_lt_of_le hC₀m hwRC) hst₁ ht₁₂ ht₂f
    (by rw [hT₁]) (by rw [hT₂]) hbF hbB hchainB hdom

end Hilbert16.PowerAnnuli
