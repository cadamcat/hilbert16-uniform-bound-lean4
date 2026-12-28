import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.PowerNozero.Family
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.Additive.AdditivePoint
import Hilbert16.PowerAnnuli.Additive.AdditiveSpec
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.PowerAnnuli.Additive.Family
import Hilbert16.PowerAnnuli.Additive.LetterDef
import Hilbert16.PowerAnnuli.Additive.LetterPath
import Hilbert16.PowerAnnuli.Additive.LetterRaw
import Hilbert16.PowerAnnuli.Additive.LetterRead
import Hilbert16.PowerAnnuli.Additive.Pending.GammaConst
import Hilbert16.PowerAnnuli.Additive.Pending.LetterActual
import Hilbert16.PowerAnnuli.Additive.Pending.LetterRegular
import Hilbert16.PowerAnnuli.Additive.ResidualPath
import Hilbert16.PowerAnnuli.Additive.SubarcPath
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.PowerAnnuli.Engines
import Hilbert16.PowerAnnuli.LogBase
import Hilbert16.PowerAnnuli.Long.LongPresentation
import Hilbert16.PowerAnnuli.PowerAdmitKernel
import Hilbert16.PowerAnnuli.PowerLayout
import Hilbert16.PowerAnnuli.PowerPresentations
import Hilbert16.PowerAnnuli.Short.ShortSubarc
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.GenericSubarc
import Hilbert16.TerminalAnnuli.L3Cell
/-!
# Residual additive letters

A residual additive letter of annulus data with time power one and state
power one reads the logarithms of the four chart slots, the amplitude, the
profile coefficients and the ordinary block. Its kernel arguments are explicit
expressions: the inner and outer actions (auxiliary graph variables built from
the amplitude, the clocks and bounded analytic operations of the residual
data at the pure profiles of both ends), the ratio `δ`, the anchored slow
amplitudes, the left and right amplitudes (field coefficients times affine
exponentials of the logarithmic chart slots and of the auxiliary actions,
times bounded analytic operations) and the input, all anchored at the left
state. In the forward orientation (smaller action clock at the start) the
input is `0` and the output is `log u_R - log u_L - κ D (Q - q)`; in the
reversed one the input is `log u_R - log u_L + κ D (Q - q)` and the output
is `0`. The kernel row calls the residual additive library once.
Source: 10-terminal.tex:486-517; 11-counting.tex:315-434.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}

/-- Real inequality: the outer ratio of an admitted passage is within `1/2` of `1`. -/
theorem outer_ratio_lt {wq wp g : ℝ} {D : ℕ} (hD : 0 < D) (hq : 0 < wq) (hqp : wq < wp)
    (hδ : |g / wq| < 1 / 4) :
    |(wp / D + g / D * Real.log (wp / wq)) / (wp / D) - 1| < 1 / 2 := by
  have hp : 0 < wp := hq.trans hqp
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  set L := Real.log (wp / wq) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hq]; linarith)
  have hL1 : L ≤ wp / wq - 1 := Real.log_le_sub_one_of_pos (div_pos hp hq)
  have e : (wp / D + g / D * L) / (wp / D) - 1 = (g / wq) * (wq * L / wp) := by
    field_simp
    ring
  rw [e, abs_mul]
  have h2 : |wq * L / wp| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one hp]
    have : wq * L ≤ wq * (wp / wq - 1) := mul_le_mul_of_nonneg_left hL1 hq.le
    have e2 : wq * (wp / wq - 1) = wp - wq := by field_simp
    linarith
  calc |g / wq| * |wq * L / wp| ≤ |g / wq| * 1 := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    _ < 1 / 2 := by linarith

/-- A reading point near the center. -/
theorem readIn_mem_ball {N : AnnulusData P ε} {ω₀ : Space N.factor.ordinaryCount}
    {O : Space N.factor.ordinaryCount} {Cf : Space N.profiles.count} {lg s : ℝ}
    (hO : ‖O - ω₀‖ < s) (hY : ∀ j, |pureY N Cf lg j| < s) :
    readIn N O Cf lg ∈ ball (readCenter ω₀) s := by
  have hs : 0 < s := lt_of_le_of_lt (norm_nonneg _) hO
  rw [mem_ball, dist_eq_norm, pi_norm_lt_iff hs]
  intro idx
  refine Fin.addCases (fun l => ?_) (fun jj => ?_) idx
  · have := norm_le_pi_norm (O - ω₀) l
    have e : (readIn N O Cf lg - readCenter ω₀ : Space (N.factor.ordinaryCount + N.profiles.count))
        (Fin.castAdd N.profiles.count l) = (O - ω₀) l := by
      simp [readIn, readCenter]
    rw [e]; exact lt_of_le_of_lt this hO
  · have e : (readIn N O Cf lg - readCenter ω₀ : Space (N.factor.ordinaryCount + N.profiles.count))
        (Fin.natAdd N.factor.ordinaryCount jj) =
        pureY N Cf lg jj := by
      simp [readIn, readCenter]
    rw [e, Real.norm_eq_abs]; exact hY jj

/-- At a point of the piece the pure profiles are below the tolerance. -/
theorem pureY_actual_lt {N : AnnulusData P ε} (hε : 0 < ε) {V : PolynomialVectorField} {z : Plane}
    (hz : Fin.append (A.parameter V) (planeCoordinates z) ∈ P.region) (j : Fin N.profiles.count) :
    |pureY N (fun j => N.profiles.coefficient j (A.parameter V)) (Real.log (clockAt P V z)) j| < ε := by
  obtain ⟨hX, -, -⟩ := N.bounds _ hz
  have hT : 0 < clockAt P V z := P.positive_clock _ hz
  rw [append_castAdd_param] at hX
  unfold pureY
  split_ifs with hb
  · have h1 := hX j
    simp only [ScalarProfiles.value, hb, Rat.cast_zero] at h1
    have e : Real.rpow (P.coordinate (Fin.append (A.parameter V) (planeCoordinates z))).1
        (N.profiles.clockPower j : ℝ) =
        Real.exp ((N.profiles.clockPower j : ℝ) * Real.log (clockAt P V z)) := by
      show Real.rpow (clockAt P V z) _ = _
      rw [Real.rpow_eq_pow, Real.rpow_def_of_pos hT, mul_comm]
    rw [e] at h1
    simp only [Real.rpow_eq_pow, Real.rpow_zero, mul_one] at h1
    exact h1
  · simpa using hε

/-- Residual additive letters represent the actual large-ratio subarcs whose
ends lie in two literal charts, whose ordinary block lies within the slack of
a family center, whose amplitude has the sign of the member, whose end
weights clear the drift cut and whose residual additive point is admitted, in
either orientation. Source: 10-terminal.tex:486-517, 764-844. -/
theorem additive_letter (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (i j : Fin L0.count) {N : AnnulusData P ε} (hc : N.clockPower = 1) (hm : N.statePower = 1)
    {ρ₁ ρ₃ M C amp inRad pSlack : ℝ} {hρ₁ : 0 < ρ₁} {hρ₃ : 0 < ρ₃} {D : ℕ} (hD0 : 0 < D)
    (hD : ∀ j, ((D : ℚ) * N.profiles.statePower j).den = 1)
    (Fa : ResidualFamily N ρ₁ ρ₃ M C hρ₁ hρ₃ D amp inRad pSlack) (q : Fin Fa.count) (σ : Bool)
    (rev : Bool) (hamp : amp ≤ 1 / 8) (hpS : pSlack ≤ ρ₁ / 2) (hamp0 : 0 < amp)
    (hin0 : 0 < inRad) (hpS0 : 0 < pSlack) (hε : 0 < ε)
    (hεs : ε ≤ min ρ₁ (min ρ₃ (1 / 2) / C) / 2) (Cw : ℝ)
    (hdrift : ∀ (V : PolynomialVectorField) (curve : ℝ → Plane) (α β : ℝ),
      ResidualPath (Fa.Rd q) V curve α β → (∀ s ∈ Icc α β, Cw ≤ weightAt N V (curve s)) →
      ∀ s₀ ∈ Icc α β, ∀ s ∈ Icc α β, |(Fa.Rd q).zAt V curve s₀ s| < residStateR ρ₁ ρ₃) :
    ∃ L : TerminalLetter, ∀ (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ),
      ScalarSubarc P V curve start finish →
      Fin.append (L0.param V) (planeCoordinates (curve start)) ∈ (L0.chart i).graph.base →
      Fin.append (L0.param V) (planeCoordinates (curve finish)) ∈ (L0.chart j).graph.base →
      ‖N.factor.ordinary (A.parameter V) - Fa.ω₀ q‖ < pSlack → ampSign N V = sgnB σ →
      Cw < weightAt N V (curve start) → Cw < weightAt N V (curve finish) →
      (rev = false → (Fa.Rd q).wAt V curve start < (Fa.Rd q).wAt V curve finish ∧
        (Fa.Rd q).addPhysPoint (sgnB σ) D V curve start finish start ∈ (Fa.K q σ).domain) →
      (rev = true → (Fa.Rd q).wAt V curve finish < (Fa.Rd q).wAt V curve start ∧
        (Fa.Rd q).addPhysPoint (sgnB σ) D V curve finish start start ∈ (Fa.K q σ).domain) →
      Nonempty (TerminalSubarc L V curve start finish) := by
  refine ⟨Fa.addLetter L0 i j q σ hD0 rev Cw hamp0 hin0 hpS0, ?_⟩
  intro V curve start finish h hi hj hω hσ hwS hwF hfwd hrev
  set Rd := Fa.Rd q with hRd
  have hV := h.degree
  have hsI : start ∈ Icc start finish := left_mem_Icc.mpr h.ordered.le
  have hfI : finish ∈ Icc start finish := right_mem_Icc.mpr h.ordered.le
  have hL := h.admissible start hsI
  have hR := h.admissible finish hfI
  have hρε : ε ≤ ρ₁ / 2 := hεs.trans (by
    have := min_le_left ρ₁ (min ρ₃ (1 / 2) / C); linarith)
  have hbL : readIn N (N.factor.ordinary (A.parameter V))
      (fun j => N.profiles.coefficient j (A.parameter V))
      (Real.log (clockAt P V (curve start))) ∈ ball (readCenter (Fa.ω₀ q)) (ρ₁ / 2) :=
    readIn_mem_ball (hω.trans_le hpS) fun j => (pureY_actual_lt hε hL j).trans_le hρε
  have hbR : readIn N (N.factor.ordinary (A.parameter V))
      (fun j => N.profiles.coefficient j (A.parameter V))
      (Real.log (clockAt P V (curve finish))) ∈ ball (readCenter (Fa.ω₀ q)) (ρ₁ / 2) :=
    readIn_mem_ball (hω.trans_le hpS) fun j => (pureY_actual_lt hε hR j).trans_le hρε
  have hsub : ball (readCenter (r := N.profiles.count) (Fa.ω₀ q)) (ρ₁ / 2) ⊆
      ball (readCenter (Fa.ω₀ q)) ρ₁ := ball_subset_ball (by linarith)
  have hRP : ResidualPath Rd V curve start finish :=
    residualPath_of_subarc Rd h (hω.trans_le (hpS.trans (by linarith))) hε hεs
  have hγc := Rd.gamma_const hc hm hRP start hsI finish hfI
  obtain ⟨⟨hwL, hwR⟩, ⟨hlgL, hlgR⟩, ⟨hactL, hactR⟩, hk, -⟩ :=
    Rd.addLetter_actual L0 i j (sgnB σ) hD0 rev hV hL hR hi hj hσ (hsub hbL) (hsub hbR) hγc
  have hA : N.amplitude (A.parameter V) ≠ 0 := by
    have := N.amplitude_nonzero _ hL
    rwa [append_castAdd_param] at this
  have hκA : 0 < sgnB σ * N.amplitude (A.parameter V) := by
    rw [← hσ]; unfold ampSign
    split_ifs with h0
    · linarith
    · have : N.amplitude (A.parameter V) < 0 := lt_of_le_of_ne (not_lt.mp h0) hA
      linarith
  -- the admitted kernel arguments and the orientation
  have hdomK : Rd.addKargs L0 i j (sgnB σ) D rev
      (Fin.append (annLetterParam L0 N V) (endpointPair (curve start) (curve finish))) ∈
      (Fa.K q σ).domain := by
    rw [hk]
    cases rev
    · exact (hfwd rfl).2
    · exact (hrev rfl).2
  have hlt : Rd.actE (sgnB σ) (rdB L0 _ _ (Fin.append (annLetterParam L0 N V)
      (endpointPair (curve start) (curve finish))))
      (rdC L0 _ _ (Fin.append (annLetterParam L0 N V) (endpointPair (curve start) (curve finish))))
      (rdO L0 _ _ (Fin.append (annLetterParam L0 N V) (endpointPair (curve start) (curve finish))))
      (lgIn L0 i j (N := N) rev (Fin.append (annLetterParam L0 N V)
        (endpointPair (curve start) (curve finish)))) <
      Rd.actE (sgnB σ) (rdB L0 _ _ (Fin.append (annLetterParam L0 N V)
      (endpointPair (curve start) (curve finish))))
      (rdC L0 _ _ (Fin.append (annLetterParam L0 N V) (endpointPair (curve start) (curve finish))))
      (rdO L0 _ _ (Fin.append (annLetterParam L0 N V) (endpointPair (curve start) (curve finish))))
      (lgOut L0 i j (N := N) rev (Fin.append (annLetterParam L0 N V)
        (endpointPair (curve start) (curve finish)))) := by
    cases rev
    · simp only [lgIn, lgOut, Bool.false_eq_true, ite_false]
      rw [hactL, hactR]; exact (hfwd rfl).1
    · simp only [lgIn, lgOut, ite_true]
      rw [hactL, hactR]; exact (hrev rfl).1
  -- the outer ratio
  have hratio : |Rd.ratioE (sgnB σ) D (rdB L0 _ _ (Fin.append (annLetterParam L0 N V)
      (endpointPair (curve start) (curve finish))))
      (rdC L0 _ _ (Fin.append (annLetterParam L0 N V) (endpointPair (curve start) (curve finish))))
      (rdO L0 _ _ (Fin.append (annLetterParam L0 N V) (endpointPair (curve start) (curve finish))))
      (lgIn L0 i j (N := N) rev (Fin.append (annLetterParam L0 N V)
        (endpointPair (curve start) (curve finish))))
      (lgOut L0 i j (N := N) rev (Fin.append (annLetterParam L0 N V)
        (endpointPair (curve start) (curve finish)))) - 1| < 1 / 2 := by
    have hdom' := hdomK
    rw [Fa.dom q σ] at hdom'
    obtain ⟨hthr, -, hδ, -⟩ := hdom'
    rw [Set.mem_ofPred_eq] at hthr hδ
    have eC : layClock (N.profiles.count + 1) N.profiles.count N.profiles.count
        N.factor.ordinaryCount (Rd.addKargs L0 i j (sgnB σ) D rev
          (Fin.append (annLetterParam L0 N V) (endpointPair (curve start) (curve finish)))) =
        Rd.actE (sgnB σ) (rdB L0 _ _ (Fin.append (annLetterParam L0 N V)
          (endpointPair (curve start) (curve finish))))
          (rdC L0 _ _ (Fin.append (annLetterParam L0 N V) (endpointPair (curve start) (curve finish))))
          (rdO L0 _ _ (Fin.append (annLetterParam L0 N V) (endpointPair (curve start) (curve finish))))
          (lgIn L0 i j (N := N) rev (Fin.append (annLetterParam L0 N V)
            (endpointPair (curve start) (curve finish)))) / D := by
      rw [← additiveLayout_clock]
      unfold AnnularResidual.addKargs AnnularResidual.kargsE
      rw [ContinuousLinearEquiv.apply_symm_apply]
    have eA : layAction (N.profiles.count + 1) N.profiles.count N.profiles.count
        N.factor.ordinaryCount (Rd.addKargs L0 i j (sgnB σ) D rev
          (Fin.append (annLetterParam L0 N V) (endpointPair (curve start) (curve finish)))) =
        Rd.deltaE
          (rdC L0 _ _ (Fin.append (annLetterParam L0 N V) (endpointPair (curve start) (curve finish))))
          (rdO L0 _ _ (Fin.append (annLetterParam L0 N V) (endpointPair (curve start) (curve finish))))
          (lgIn L0 i j (N := N) rev (Fin.append (annLetterParam L0 N V)
            (endpointPair (curve start) (curve finish)))) := by
      rw [← additiveLayout_action]
      unfold AnnularResidual.addKargs AnnularResidual.kargsE
      rw [ContinuousLinearEquiv.apply_symm_apply]
    rw [eC] at hthr
    rw [eA] at hδ
    set B0 := rdB L0 _ _ (Fin.append (annLetterParam L0 N V) (endpointPair (curve start) (curve finish)))
    set C0 := rdC L0 _ _ (Fin.append (annLetterParam L0 N V) (endpointPair (curve start) (curve finish)))
    set O0 := rdO L0 _ _ (Fin.append (annLetterParam L0 N V) (endpointPair (curve start) (curve finish)))
    set lq := lgIn L0 i j (N := N) rev (Fin.append (annLetterParam L0 N V)
      (endpointPair (curve start) (curve finish)))
    set lp := lgOut L0 i j (N := N) rev (Fin.append (annLetterParam L0 N V)
      (endpointPair (curve start) (curve finish)))
    have hD' : (0 : ℝ) < D := by exact_mod_cast hD0
    have hq : 0 < Rd.actE (sgnB σ) B0 C0 O0 lq := by
      have := (Fa.thr_large q σ).trans hthr
      have h1 : 0 < Rd.actE (sgnB σ) B0 C0 O0 lq / D := by linarith
      exact (div_pos_iff_of_pos_right hD').mp h1
    have hpos : ∀ lg, 0 < Rd.actE (sgnB σ) B0 C0 O0 lg →
        Rd.gamE (sgnB σ) B0 C0 O0 lg / Rd.actE (sgnB σ) B0 C0 O0 lg = Rd.deltaE C0 O0 lg := by
      intro lg hlg
      unfold AnnularResidual.gamE AnnularResidual.deltaE
      unfold AnnularResidual.actE at hlg ⊢
      have hne : sgnB σ * B0 * Real.exp lg ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hlg; exact lt_irrefl _ hlg
      exact mul_div_mul_left _ _ hne
    have hδ' : |Rd.gamE (sgnB σ) B0 C0 O0 lq / Rd.actE (sgnB σ) B0 C0 O0 lq| < 1 / 4 := by
      rw [hpos lq hq]; exact lt_of_lt_of_le hδ (by linarith)
    have hlogs : Real.log (Rd.actE (sgnB σ) B0 C0 O0 lp / Rd.actE (sgnB σ) B0 C0 O0 lq) =
        lp - lq + (Rd.logActRe (readIn N O0 C0 lp) - Rd.logActRe (readIn N O0 C0 lq)) := by
      have hpp : 0 < Rd.actE (sgnB σ) B0 C0 O0 lp := hq.trans hlt
      unfold AnnularResidual.actE at hq hpp ⊢
      unfold AnnularResidual.logActRe
      have hk0 : 0 < sgnB σ * B0 := by
        have e : B0 = N.amplitude (A.parameter V) := rdB_ann L0 N V _ _
        rw [e]; exact hκA
      have hap : 0 < Rd.actRe (readIn N O0 C0 lp) := by
        have := hpp; rw [mul_assoc] at this
        exact pos_of_mul_pos_right (pos_of_mul_pos_right this hk0.le) (Real.exp_pos _).le
      have haq : 0 < Rd.actRe (readIn N O0 C0 lq) := by
        have := hq; rw [mul_assoc] at this
        exact pos_of_mul_pos_right (pos_of_mul_pos_right this hk0.le) (Real.exp_pos _).le
      rw [Real.log_div hpp.ne' hq.ne', Real.log_mul (by positivity) hap.ne',
        Real.log_mul (by positivity) haq.ne', Real.log_mul hk0.ne' (Real.exp_pos _).ne',
        Real.log_mul hk0.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
      ring
    have := outer_ratio_lt hD0 hq hlt hδ'
    rw [hlogs] at this
    unfold AnnularResidual.ratioE AnnularResidual.outerE
    exact this
  have hb : Fin.append (annLetterParam L0 N V) (endpointPair (curve start) (curve finish)) ∈
      Rd.addBase L0 i j (sgnB σ) D rev Cw (Fa.K q σ).domain := by
    refine ⟨⟨⟨⟨(chartSet_ann_iff L0 N V i j _ _).mpr ⟨hi, hj⟩, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_, hlt,
      hratio⟩, hdomK⟩
    · rw [Set.mem_ofPred_eq, rdClockL_ann L0 N V hV i _ _ hL hi, rdStateL_ann L0 N V hV i _ _ hL hi,
        rdClockR_ann L0 N V hV j _ _ hR hj, rdStateR_ann L0 N V hV j _ _ hR hj]
      exact ⟨P.positive_clock _ hL, N.positive_state _ hL, P.positive_clock _ hR,
        N.positive_state _ hR⟩
    · rw [rdO_ann, rdC_ann, hlgL]; exact hbL
    · rw [rdO_ann, rdC_ann, hlgR]; exact hbR
    · rw [rdB_ann]; exact hκA
    · rw [hwL]; exact hwS
    · rw [hwR]; exact hwF
  refine terminal_subarc_of_vanishing P _ V curve start finish h hb ?_ ?_
  · intro γ α β hαβ hγ hreg hb'
    exact Fa.addMismatch_path L0 i j hc hm hD0 hD q σ rev Cw hamp hε hεs hdrift hV γ α β hαβ hγ
      hreg hb'
  · exact Rd.addMismatch_regular L0 i j hρ₁ hρ₃ (sgnB σ) hD0 rev Cw (Fa.K q σ) (Fa.deriv_ne q σ)
      h hb

end Hilbert16.PowerAnnuli
