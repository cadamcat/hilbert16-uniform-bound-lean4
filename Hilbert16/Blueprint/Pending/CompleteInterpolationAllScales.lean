import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CompleteInterpolation
import Hilbert16.Blueprint.FlagCalculus.CompleteInterpolationFamilyGoal
import Hilbert16.Blueprint.FlagCalculus.Interpolation.ComplexPathJet
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationAmplitude
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationBasis
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationBump
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationCorrectionDegrees
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationEven
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationInitial
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationJetSize
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationOdd
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.ControlledOrdinaryInterpolants
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationFamilyInput
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorAnalytic
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Pending.HigherInterpolationAllScales
import Hilbert16.Blueprint.Systems
import Hilbert16.ImplicitRoots.InterpolationBasis
import Hilbert16.ImplicitRoots.InterpolationFamily
import Hilbert16.ImplicitRoots.InterpolationFunctions
import Hilbert16.ImplicitRoots.InterpolationTail
import Hilbert16.ImplicitRoots.RealJetBridge
noncomputable section

namespace Hilbert16.Blueprint

open Set Filter Metric
open scoped Topology Real Nat

private theorem selected_realJet_iteratedDeriv
    {n : ℕ} {b : Space n} {Q : OrdinaryInterpolationRequest n b}
    {S : OrdinaryInterpolationScheme Q} {ι : Type}
    {inputs : OrdinaryInterpolationFamilyInput S ι}
    (U : ControlledOrdinaryInterpolants inputs) (i : ι) (N : ℕ)
    (j : Fin n) (a : ℕ) (u : ℝ) :
    realJet a (fun w => ((U.completeTest i N).real_reference w j : ℂ)) u =
      iteratedDeriv a (fun z =>
        Hilbert16.ImplicitRoots.iFun (inputs.datum i) S.scale (inputs.bumpScale i)
          (U.selected i).coefficient (U.selected i).evenCorrection
          (U.selected i).oddCorrection z j) (u : ℂ) := by
  let I := U.selected i
  have hdomain : (u : ℂ) ∈ I.test.domain := by
    rw [I.domain]
    show |(u : ℂ).im| < Q.width
    simpa using Q.width_positive
  have hreal : (fun w : ℝ => ((U.completeTest i N).real_reference w j : ℂ)) =
      fun w : ℝ => I.test.value (w : ℂ) j := by
    have href : (U.completeTest i N).real_reference = I.test.real_reference := rfl
    funext w
    rw [href]
    exact (congrFun (I.test.real_agreement w (by
      rw [I.domain]
      show |(w : ℂ).im| < Q.width
      simpa using Q.width_positive)) j).symm
  have hfun : (fun z => I.test.value z j) =
      fun z => Hilbert16.ImplicitRoots.iFun (inputs.datum i) S.scale (inputs.bumpScale i)
        I.coefficient I.evenCorrection I.oddCorrection z j := by
    funext z
    rw [I.formula]
    rfl
  have hfunReal : (fun w : ℝ => I.test.value (w : ℂ) j) =
      fun w : ℝ => Hilbert16.ImplicitRoots.iFun (inputs.datum i) S.scale (inputs.bumpScale i)
        I.coefficient I.evenCorrection I.oddCorrection (w : ℂ) j := by
    funext w
    exact congrFun hfun (w : ℂ)
  rw [hreal, hfunReal]
  exact Hilbert16.ImplicitRoots.realJet_restrict
    (Hilbert16.ImplicitRoots.poleFree_open S.scale)
    (Hilbert16.ImplicitRoots.iFun_analyticOnNhd (inputs.datum i)
      (inputs.bump_positive i).le (inputs.bump_le i) I.coefficient
      I.evenCorrection I.oddCorrection j) a (by
        show S.scale * |(u : ℂ).im| < π / 2
        simp [Real.pi_pos])

private theorem normalized_selected_size_le
    {n : ℕ} {b : Space n} {Q : OrdinaryInterpolationRequest n b}
    (S : OrdinaryInterpolationScheme Q) (D : OrdinaryInterpolationDatum Q) (c₀ : ℝ)
    (I : LowerJetInterpolant Q D S.scale c₀ S.constant) (hc₀ : 0 < c₀) :
    Hilbert16.ImplicitRoots.iSize Q (fun a => if a = 0 then 0 else I.coefficient a)
      I.evenCorrection I.oddCorrection ≤
        (Q.matchOrder + 2) * (S.constant * interpolationAmplitude D c₀) := by
  let X := c₀ * ‖D.jet 0 - b‖ + interpolationJetSize D
  let Y := (1 + Q.targetError) *
    |D.height| ^ (Q.errorOrder - Q.lowerOrder - 2)
  let coeff : ℕ → Space n := fun a => if a = 0 then 0 else I.coefficient a
  have hjet : 0 ≤ interpolationJetSize D := by
    unfold interpolationJetSize
    exact Finset.sum_nonneg fun a _ => by split_ifs <;> positivity
  have hX : 0 ≤ X := by
    dsimp [X]
    exact add_nonneg (mul_nonneg hc₀.le (norm_nonneg _)) hjet
  have hY : 0 ≤ Y := by
    dsimp [Y]
    have htarget : 0 ≤ 1 + Q.targetError := by linarith [Q.targetError_nonnegative]
    positivity
  have hamp_eq : interpolationAmplitude D c₀ = X + Y := by
    dsimp [X, Y, interpolationAmplitude]
  have hamp_nonneg : 0 ≤ interpolationAmplitude D c₀ := by rw [hamp_eq]; positivity
  have hXamp : X ≤ interpolationAmplitude D c₀ := by rw [hamp_eq]; linarith
  have hYamp : Y ≤ interpolationAmplitude D c₀ := by rw [hamp_eq]; linarith
  have hcoef : ∀ a ∈ Finset.range (Q.matchOrder + 1),
      (if a = 0 then (0 : ℝ) else ‖I.coefficient a‖) ≤
        S.constant * interpolationAmplitude D c₀ := by
    intro a ha
    by_cases ha0 : a = 0
    · simpa [ha0] using mul_nonneg S.constant_positive.le hamp_nonneg
    · have ha_le : a ≤ Q.matchOrder := by
        have hlt := Finset.mem_range.mp ha
        omega
      simp only [ha0, ite_false]
      exact (I.coefficient_bound a (Nat.pos_of_ne_zero ha0) ha_le).trans
        (mul_le_mul_of_nonneg_left hXamp S.constant_positive.le)
  have hsum := Finset.sum_le_sum hcoef
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  push_cast at hsum
  have hcoeffsum :
      (∑ a ∈ Finset.range (Q.matchOrder + 1), ‖coeff a‖) ≤
        (Q.matchOrder + 1) * (S.constant * interpolationAmplitude D c₀) := by
    calc
      _ = ∑ a ∈ Finset.range (Q.matchOrder + 1),
          if a = 0 then 0 else ‖I.coefficient a‖ := by
        apply Finset.sum_congr rfl
        intro a ha
        by_cases ha0 : a = 0 <;> simp [coeff, ha0]
      _ ≤ _ := hsum
  have hcorr : ‖I.evenCorrection‖ + ‖I.oddCorrection‖ ≤
      S.constant * interpolationAmplitude D c₀ := by
    calc
      _ ≤ S.constant * (1 + Q.targetError) *
          |D.height| ^ (Q.errorOrder - Q.lowerOrder - 2) := I.correction_bound
      _ = S.constant * Y := by dsimp [Y]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hYamp S.constant_positive.le
  unfold Hilbert16.ImplicitRoots.iSize
  change (∑ a ∈ Finset.range (Q.matchOrder + 1), ‖coeff a‖) +
      ‖I.evenCorrection‖ + ‖I.oddCorrection‖ ≤ _
  nlinarith

/-- Copy CompleteInterpolationFamily's actual selected-function proof and
its two private support lemmas. Its only use of hSscale is the call to
higher_interpolation_bounds_proof: replace that call by the all-scale
bound. Keep every tail/modulus and completeTest identity unchanged.
The original restricted theorem can later project this stronger result.
Source: 04-calculus.tex:751–786. -/
theorem complete_interpolation_family_all_scales :
∀ (n : ℕ) (b : Space n) (Q : OrdinaryInterpolationRequest n b)
    (S : OrdinaryInterpolationScheme Q),
    ∀ (ι : Type) (inputs : OrdinaryInterpolationFamilyInput S ι)
      (U : ControlledOrdinaryInterpolants inputs) (N : ℕ),
      ∃ V : ControlledFamily ι n b N,
        (∀ i, V.test i = U.completeTest i N) ∧ V.backgroundCount = 0 ∧
        V.commonBound = S.constant := by
  intro n b Q S ι inputs U N
  classical
  obtain ⟨K, hK, hKbound⟩ :=
    higher_interpolation_bounds_all_scales n b Q S.scale S.constant S.scale_positive
      S.constant_positive (by have := S.pole_margin; nlinarith [Real.pi_pos]) N
  let jetF : ι × Fin n × Fin N → ℝ → ℝ := fun p u =>
    ‖realJet (p.2.2.val + 1)
      (fun w => ((U.completeTest p.1 N).real_reference w p.2.1 : ℂ)) u‖
  let μ : ℝ → ℝ := fun u => ⨆ p, jetF p u
  have hselected_bound : ∀ p u,
      jetF p u ≤ K * interpolationAmplitude (inputs.datum p.1) (inputs.bumpScale p.1) := by
    intro p u
    let I := U.selected p.1
    have hreal := selected_realJet_iteratedDeriv U p.1 N p.2.1 (p.2.2.val + 1) u
    have hfun : (fun z => I.test.value z p.2.1) =
        fun z => Hilbert16.ImplicitRoots.iFun (inputs.datum p.1) S.scale
          (inputs.bumpScale p.1) I.coefficient I.evenCorrection I.oddCorrection z p.2.1 := by
      funext z
      rw [I.formula]
      rfl
    have hpath : complexPathJet (p.2.2.val + 1) (fun z => I.test.value z p.2.1) =
        iteratedDeriv (p.2.2.val + 1)
          (fun z => Hilbert16.ImplicitRoots.iFun (inputs.datum p.1) S.scale
            (inputs.bumpScale p.1) I.coefficient I.evenCorrection I.oddCorrection z p.2.1) := by
      rw [hfun, iteratedDeriv_eq_iterate]
      rfl
    have hdom : (u : ℂ) ∈ I.test.domain := by
      rw [I.domain]
      show |(u : ℂ).im| < Q.width
      simpa using Q.width_positive
    have hb := hKbound (inputs.datum p.1) (inputs.bumpScale p.1)
      (inputs.bump_positive p.1) (inputs.bump_le p.1) I (p.2.2.val + 1)
      (Nat.succ_pos _) (by have := p.2.2.isLt; omega) p.2.1 (u : ℂ) hdom
    calc
      _ = ‖iteratedDeriv (p.2.2.val + 1)
          (fun z => Hilbert16.ImplicitRoots.iFun (inputs.datum p.1) S.scale
            (inputs.bumpScale p.1) I.coefficient I.evenCorrection I.oddCorrection z p.2.1)
          (u : ℂ)‖ := by
            dsimp [jetF]
            exact congrArg norm hreal
      _ = ‖complexPathJet (p.2.2.val + 1)
          (fun z => I.test.value z p.2.1) (u : ℂ)‖ := by rw [← hpath]
      _ ≤ K * interpolationAmplitude (inputs.datum p.1) (inputs.bumpScale p.1) := hb
  have hjet_radius : ∀ p u, jetF p u ≤ K * S.radius := by
    intro p u
    exact (hselected_bound p u).trans
      (mul_le_mul_of_nonneg_left (inputs.amplitude_small p.1).le hK.le)
  have hbdd : ∀ u, BddAbove (Set.range fun p => jetF p u) := by
    intro u
    exact ⟨K * S.radius, by rintro x ⟨p, rfl⟩; exact hjet_radius p u⟩
  have hμ0 : ∀ u, 0 ≤ μ u := fun u => Real.iSup_nonneg fun p => norm_nonneg _

  obtain ⟨R, hR0, hR⟩ := Hilbert16.ImplicitRoots.room_offset_bound (Q := Q)
  let d := Q.matchOrder + Q.lowerOrder + 2
  let Ksz : ℝ := (Q.matchOrder + 2) * (S.constant * S.radius)
  have hKsz : 0 ≤ Ksz := by
    dsimp [Ksz]
    have hC := S.constant_positive
    have hR := S.radius_positive
    positivity
  let Kfar : ℕ → ℝ := fun a =>
    Hilbert16.ImplicitRoots.bumpTail a S.scale * R +
      (Hilbert16.ImplicitRoots.bumpTail a S.scale +
        Hilbert16.ImplicitRoots.basisTail a d S.scale Q.width) * Ksz
  have hKfar0 : ∀ a, 0 ≤ Kfar a := by
    intro a
    have hb := Hilbert16.ImplicitRoots.bumpTail_nonneg a S.scale_positive.le
    have hB := Hilbert16.ImplicitRoots.basisTail_nonneg a d (c := S.scale) Q.width_positive
    have hR := hR0
    dsimp [Kfar]
    positivity
  let Kmax : ℝ := ∑ a ∈ Finset.range (N + 1), Kfar a
  have hKmax0 : 0 ≤ Kmax := by
    dsimp [Kmax]
    exact Finset.sum_nonneg fun a ha => hKfar0 a
  have hKmax : ∀ a, a ≤ N → Kfar a ≤ Kmax := by
    intro a ha
    dsimp [Kmax]
    exact Finset.single_le_sum (fun a _ => hKfar0 a)
      (Finset.mem_range.mpr (by omega))
  have hselected_size : ∀ i,
      Hilbert16.ImplicitRoots.iSize Q
        (fun a => if a = 0 then 0 else (U.selected i).coefficient a)
        (U.selected i).evenCorrection (U.selected i).oddCorrection ≤ Ksz := by
    intro i
    have hsize := normalized_selected_size_le S (inputs.datum i) (inputs.bumpScale i)
      (U.selected i) (inputs.bump_positive i)
    dsimp [Ksz]
    exact hsize.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (inputs.amplitude_small i).le S.constant_positive.le)
      (by positivity))
  have hselected_far : ∀ p u,
      2 * Q.width ≤ u - (inputs.datum p.1).anchor →
      1 ≤ u - (inputs.datum p.1).anchor →
      jetF p u ≤ Kmax / (u - (inputs.datum p.1).anchor) := by
    intro p u hsW hs1
    let D := inputs.datum p.1
    let c₀ := inputs.bumpScale p.1
    let I := U.selected p.1
    let coeff : ℕ → Space n := fun a => if a = 0 then 0 else I.coefficient a
    set s : ℝ := u - D.anchor
    have hs0 : 0 < s := by dsimp [s]; linarith
    obtain ⟨he1, he2, ho1, ho2⟩ := interpolation_correction_degrees Q.lowerOrder
    have htail := Hilbert16.ImplicitRoots.norm_iteratedDeriv_iFun_far D
      (inputs.bump_positive p.1) (inputs.bump_le p.1) Q.width_positive
      (by have := S.pole_margin; nlinarith [Real.pi_pos]) coeff
      I.evenCorrection I.oddCorrection p.2.1 (a := p.2.2.val + 1)
      (Nat.succ_ne_zero _) (by simpa [s] using hsW) (by simpa [s] using hs1)
      (d := d) (by dsimp [d]; omega) (by dsimp [d]; omega) (by dsimp [d]; omega)
    have hsize := hselected_size p.1
    have hoff : ‖D.jet 0 - b‖ ≤ R := hR D
    have hsum_eq :
        (∑ a' ∈ Finset.range (Q.matchOrder + 1),
          if a' = 0 then 0 else ‖coeff a'‖) =
          ∑ a' ∈ Finset.range (Q.matchOrder + 1), ‖coeff a'‖ := by
      apply Finset.sum_congr rfl
      intro a' ha'
      by_cases ha0 : a' = 0 <;> simp [coeff, ha0]
    have htail_eq :
        (∑ a' ∈ Finset.range (Q.matchOrder + 1),
          if a' = 0 then 0 else ‖coeff a'‖) +
          ‖I.evenCorrection‖ + ‖I.oddCorrection‖ =
            Hilbert16.ImplicitRoots.iSize Q coeff I.evenCorrection I.oddCorrection := by
      unfold Hilbert16.ImplicitRoots.iSize
      rw [hsum_eq]
    have hfuncoeff :
        (fun z => Hilbert16.ImplicitRoots.iFun D S.scale c₀ coeff
          I.evenCorrection I.oddCorrection z) =
        (fun z => Hilbert16.ImplicitRoots.iFun D S.scale c₀ I.coefficient
          I.evenCorrection I.oddCorrection z) := by
      have hsumFun (z : ℂ) (j : Fin n) :
          (∑ a ∈ Finset.range (Q.matchOrder + 1),
            if a = 0 then (0 : ℂ) else (coeff a j : ℂ) *
              interpolationBasis S.scale c₀ D.anchor a z) =
          ∑ a ∈ Finset.range (Q.matchOrder + 1),
            if a = 0 then (0 : ℂ) else (I.coefficient a j : ℂ) *
              interpolationBasis S.scale c₀ D.anchor a z := by
        apply Finset.sum_congr rfl
        intro a ha
        by_cases ha0 : a = 0 <;> simp [coeff, ha0]
      funext z j
      simp only [Hilbert16.ImplicitRoots.iFun, interpolationInitial]
      rw [hsumFun z j]
    have hfuncoeff_j :
        (fun z => Hilbert16.ImplicitRoots.iFun D S.scale c₀ coeff
          I.evenCorrection I.oddCorrection z p.2.1) =
        (fun z => Hilbert16.ImplicitRoots.iFun D S.scale c₀ I.coefficient
          I.evenCorrection I.oddCorrection z p.2.1) := by
      funext z
      exact congrFun (congrFun hfuncoeff z) p.2.1
    rw [htail_eq] at htail
    have htail_num :
        Hilbert16.ImplicitRoots.bumpTail (p.2.2.val + 1) S.scale * ‖D.jet 0 - b‖ +
          (Hilbert16.ImplicitRoots.bumpTail (p.2.2.val + 1) S.scale +
            Hilbert16.ImplicitRoots.basisTail (p.2.2.val + 1) d S.scale Q.width) *
              Hilbert16.ImplicitRoots.iSize Q coeff I.evenCorrection I.oddCorrection ≤
        Kfar (p.2.2.val + 1) := by
      dsimp [Kfar]
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left hoff
          (Hilbert16.ImplicitRoots.bumpTail_nonneg _ S.scale_positive.le)
      · exact mul_le_mul_of_nonneg_left hsize
          (add_nonneg (Hilbert16.ImplicitRoots.bumpTail_nonneg _ S.scale_positive.le)
            (Hilbert16.ImplicitRoots.basisTail_nonneg _ d (c := S.scale) Q.width_positive))
    have htail_le :
        ‖iteratedDeriv (p.2.2.val + 1)
          (fun z => Hilbert16.ImplicitRoots.iFun D S.scale c₀ I.coefficient
            I.evenCorrection I.oddCorrection z p.2.1) (u : ℂ)‖ ≤
          Kfar (p.2.2.val + 1) / s := by
      calc
        _ = ‖iteratedDeriv (p.2.2.val + 1)
            (fun z => Hilbert16.ImplicitRoots.iFun D S.scale c₀ coeff
              I.evenCorrection I.oddCorrection z p.2.1) (u : ℂ)‖ := by
              rw [← hfuncoeff_j]
        _ ≤ (Hilbert16.ImplicitRoots.bumpTail (p.2.2.val + 1) S.scale *
              ‖D.jet 0 - b‖ +
            (Hilbert16.ImplicitRoots.bumpTail (p.2.2.val + 1) S.scale +
              Hilbert16.ImplicitRoots.basisTail (p.2.2.val + 1) d S.scale Q.width) *
                Hilbert16.ImplicitRoots.iSize Q coeff I.evenCorrection I.oddCorrection) / s := by
              simpa [D, c₀, s, coeff] using htail
        _ ≤ _ := div_le_div_of_nonneg_right htail_num hs0.le
    have hjet := selected_realJet_iteratedDeriv U p.1 N p.2.1 (p.2.2.val + 1) u
    change ‖realJet (p.2.2.val + 1)
        (fun w => ((U.completeTest p.1 N).real_reference w p.2.1 : ℂ)) u‖ ≤ _
    calc
      _ = ‖iteratedDeriv (p.2.2.val + 1)
          (fun z => Hilbert16.ImplicitRoots.iFun D S.scale c₀ I.coefficient
            I.evenCorrection I.oddCorrection z p.2.1) (u : ℂ)‖ := congrArg norm hjet
      _ ≤ Kfar (p.2.2.val + 1) / s := htail_le
      _ ≤ Kmax / s := div_le_div_of_nonneg_right
          (hKmax _ (by have := p.2.2.isLt; omega)) hs0.le
      _ = Kmax / (u - (inputs.datum p.1).anchor) := by rfl

  have hμlim : Tendsto μ atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨V₀, hV₀⟩ := eventually_atTop.1
      (inputs.small.tends_zero.eventually
        (gt_mem_nhds (show (0 : ℝ) < ε / (2 * K) by positivity)))
    refine ⟨V₀ + max (2 * Q.width) 1 + 2 * Kmax / ε + 1, fun u hu => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hμ0 u)]
    have hμbound : μ u ≤ ε / 2 := by
      refine Real.iSup_le (fun p => ?_) (by positivity)
      by_cases hVi : V₀ ≤ (inputs.datum p.1).anchor
      · calc
          jetF p u ≤ K * interpolationAmplitude (inputs.datum p.1) (inputs.bumpScale p.1) :=
            hselected_bound p u
          _ ≤ K * inputs.small.value (inputs.datum p.1).anchor :=
            mul_le_mul_of_nonneg_left (inputs.amplitude_bound p.1) hK.le
          _ ≤ ε / 2 := by
            have hampSmall := inputs.amplitude_bound p.1
            have hsmallEps := (hV₀ _ hVi).le
            calc
              _ ≤ K * (ε / (2 * K)) := mul_le_mul_of_nonneg_left hsmallEps hK.le
              _ = ε / 2 := by field_simp
      · push Not at hVi
        set s : ℝ := u - (inputs.datum p.1).anchor
        have hs : V₀ + max (2 * Q.width) 1 + 2 * Kmax / ε + 1 ≤ s + V₀ := by
          dsimp [s]
          linarith
        have hsBase : max (2 * Q.width) 1 + 2 * Kmax / ε + 1 ≤ s := by
          linarith [hs]
        have hM1 : 1 ≤ max (2 * Q.width) 1 := le_max_right _ _
        have hMW : 2 * Q.width ≤ max (2 * Q.width) 1 := le_max_left _ _
        have hT : 0 ≤ 2 * Kmax / ε := by positivity
        have hs1 : 1 ≤ s := by
          linarith [hsBase, hM1, hT]
        have hsW : 2 * Q.width ≤ s := by
          linarith [hsBase, hMW, hT]
        have hfar := hselected_far p u (by simpa [s] using hsW)
          (by simpa [s] using hs1)
        have hs0 : 0 < s := by linarith
        have hsK : 2 * Kmax / ε ≤ s := by linarith [hsBase, hMW, hM1]
        have hquot : Kmax / s ≤ ε / 2 := by
          rw [div_le_iff₀ hs0]
          have hprod : 2 * Kmax ≤ s * ε := (div_le_iff₀ hε).mp hsK
          nlinarith
        have hfarS : jetF p u ≤ Kmax / s := by simpa [s] using hfar
        exact hfarS.trans hquot
    linarith

  refine ⟨{
    test := fun i => U.completeTest i N
    backgroundCount := 0
    background := fun _ j => Fin.elim0 j
    commonBound := S.constant
    commonBound_positive := S.constant_positive
    background_bound := by intro i j; exact Fin.elim0 j
    smallJetModulus := μ
    modulus_nonnegative := hμ0
    modulus_zero := hμlim
    jet_bound := by
      intro i j a ha haN u hu
      have h := le_ciSup (hbdd u) (i, j, ⟨a - 1, by omega⟩)
      simpa [jetF, μ, Nat.sub_add_cancel (by omega : 1 ≤ a)] using h
    individual_return := by
      intro W hW hb i
      obtain ⟨u₀, hu₀⟩ := U.family.individual_return W hW hb i
      refine ⟨u₀, fun u hu => ?_⟩
      rw [(U.completeTest_original i N).2.1]
      exact hu₀ u hu
  }, ?_, rfl, rfl⟩
  intro i
  rfl

/-- All the originally selected interpolants have common differentiated Taylor
comparisons on their strips at each later finite Taylor order.
Source: 04-calculus.tex:746–784. -/
theorem selectedInterpolants_ordinaryDerivativeTaylor {n m : ℕ} {b : Space n}
    {Q : OrdinaryInterpolationRequest n b} {S : OrdinaryInterpolationScheme Q}
    {ι : Type} {inputs : OrdinaryInterpolationFamilyInput S ι}
    (U : ControlledOrdinaryInterpolants inputs) (M : ℕ)
    (room : ι → Bool → Fin m → Set ℂ)
    (fit : ∀ i sign j, room i sign j ⊆ (U.selected i).test.domain) :
    OrdinaryDerivativeTaylor (fun i => (U.selected i).test) room M := by
  obtain ⟨K, hK, bound⟩ := higher_interpolation_bounds_all_scales n b Q S.scale S.constant
    S.scale_positive S.constant_positive (by have := S.pole_margin; linarith) (max 1 M + 1)
  apply OrdinaryDerivativeTaylor.of_complexJets _ _ M (K * S.radius)
    (mul_nonneg hK.le S.radius_positive.le)
  · intro i sign j u v inside t ht
    let I := U.selected i
    have height : |v| < Q.width := by
      have mem := fit i sign j inside
      rw [I.domain] at mem
      simpa [interpolationStrip] using mem
    change (u : ℂ) + (t : ℂ) * (Complex.I * v) ∈ I.test.domain
    rw [I.domain]
    change |((u : ℂ) + (t : ℂ) * (Complex.I * v)).im| < Q.width
    have im : ((u : ℂ) + (t : ℂ) * (Complex.I * v)).im = t * v := by simp
    rw [im, abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg v) ht.2).trans_lt height
  · intro i j h pos order z inStrip
    rw [iteratedDeriv_eq_iterate]
    exact (bound (inputs.datum i) (inputs.bumpScale i) (inputs.bump_positive i) (inputs.bump_le i)
      (U.selected i) h pos order j z inStrip).trans
        (mul_le_mul_of_nonneg_left (inputs.amplitude_small i).le hK.le)

#print axioms selectedInterpolants_ordinaryDerivativeTaylor

end Hilbert16.Blueprint
