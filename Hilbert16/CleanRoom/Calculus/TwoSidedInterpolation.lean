import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationAmplitude
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationBasis
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationBump
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationCorrectionDegrees
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationEven
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationInitial
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationOdd
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationFamilyInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.InterpolantStrips
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.ImplicitRoots.InterpolationFamily
import Hilbert16.ImplicitRoots.InterpolationFunctions
import Hilbert16.ImplicitRoots.InterpolationTail
/-! # Two-sided jet decay for fixed-strip interpolation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Complex Filter Set Hilbert16.Blueprint Hilbert16.ImplicitRoots
open scoped Real Topology

private theorem interpolationBump_reflect (c₀ u : ℝ) (z : ℂ) :
    interpolationBump c₀ u (2 * (u : ℂ) - z) = interpolationBump c₀ u z := by
  have shift : 2 * (u : ℂ) - z - u = -(z - u) := by ring
  simp only [interpolationBump, shift, mul_neg, Complex.tanh_neg, neg_sq]

private theorem interpolationBasis_reflect (c c₀ u : ℝ) (j : ℕ) (z : ℂ) :
    interpolationBasis c c₀ u j (2 * (u : ℂ) - z) =
      (-1 : ℂ) ^ j * interpolationBasis c c₀ u j z := by
  have shift : 2 * (u : ℂ) - z - u = -(z - u) := by ring
  simp only [interpolationBasis, interpolationBump_reflect, shift, mul_neg, Complex.tanh_neg]
  rw [← neg_one_mul (Complex.tanh ((c : ℂ) * (z - u))), mul_pow]
  ring

variable {n : ℕ} {b : Space n} {Q : OrdinaryInterpolationRequest n b}

private def reflectCoefficient (j : ℕ) (x : Space n) : Space n := ((-1 : ℝ) ^ j) • x

private theorem norm_reflectCoefficient (j : ℕ) (x : Space n) : ‖reflectCoefficient j x‖ = ‖x‖ := by
  simp [reflectCoefficient, norm_smul]

private theorem iFun_reflect (D : OrdinaryInterpolationDatum Q) (c c₀ : ℝ)
    (coef : ℕ → Space n) (ev od : Space n) (j : Fin n) (z : ℂ) :
    iFun D c c₀ coef ev od (2 * (D.anchor : ℂ) - z) j =
      iFun D c c₀ (fun a => reflectCoefficient a (coef a))
        (reflectCoefficient (interpolationEven Q.lowerOrder) ev)
        (reflectCoefficient (interpolationOdd Q.lowerOrder) od) z j := by
  simp only [iFun, interpolationInitial, interpolationBump_reflect, interpolationBasis_reflect,
    reflectCoefficient, Pi.smul_apply, smul_eq_mul, ofReal_mul, ofReal_pow, ofReal_neg, ofReal_one]
  have sums : (∑ a ∈ Finset.range (Q.matchOrder + 1),
    if a = 0 then 0 else (coef a j : ℂ) *
      ((-1 : ℂ) ^ a * interpolationBasis c c₀ D.anchor a z)) =
    ∑ a ∈ Finset.range (Q.matchOrder + 1),
      if a = 0 then 0 else (-1 : ℂ) ^ a * (coef a j : ℂ) * interpolationBasis c c₀ D.anchor a z := by
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> ring
  rw [sums]
  ring

private theorem norm_iteratedDeriv_iFun_far_both (D : OrdinaryInterpolationDatum Q) {c c₀ W : ℝ}
    (hc₀ : 0 < c₀) (hc : c₀ ≤ c) (hW : 0 < W) (hcW : c * W ≤ π / 8)
    (coef : ℕ → Space n) (ev od : Space n) (j : Fin n) {a : ℕ} (ha : a ≠ 0) {t : ℝ}
    (hsW : 2 * W ≤ |t - D.anchor|) (hs1 : 1 ≤ |t - D.anchor|) {d : ℕ}
    (hm : Q.matchOrder ≤ d) (he : interpolationEven Q.lowerOrder ≤ d)
    (ho : interpolationOdd Q.lowerOrder ≤ d) :
    ‖iteratedDeriv a (fun z => iFun D c c₀ coef ev od z j) (t : ℂ)‖ ≤
      (bumpTail a c * ‖D.jet 0 - b‖ + (bumpTail a c + basisTail a d c W) *
        ((∑ a' ∈ Finset.range (Q.matchOrder + 1), if a' = 0 then 0 else ‖coef a'‖) +
          ‖ev‖ + ‖od‖)) / |t - D.anchor| := by
  by_cases right : D.anchor ≤ t
  · rw [abs_of_nonneg (sub_nonneg.mpr right)] at hsW hs1 ⊢
    exact norm_iteratedDeriv_iFun_far D hc₀ hc hW hcW coef ev od j ha hsW hs1 hm he ho
  · let r := 2 * D.anchor - t
    have hr : r - D.anchor = |t - D.anchor| := by
      rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge right))]
      dsimp [r]
      ring
    let f : ℂ → ℂ := fun z => iFun D c c₀ coef ev od z j
    let g : ℂ → ℂ := fun z => iFun D c c₀ (fun a => reflectCoefficient a (coef a))
      (reflectCoefficient (interpolationEven Q.lowerOrder) ev)
      (reflectCoefficient (interpolationOdd Q.lowerOrder) od) z j
    have reflected : (fun z => f (2 * (D.anchor : ℂ) - z)) = g :=
      funext (iFun_reflect D c c₀ coef ev od j)
    have h := congrFun (iteratedDeriv_comp_const_sub a f (2 * (D.anchor : ℂ))) (r : ℂ)
    have point : 2 * (D.anchor : ℂ) - (r : ℂ) = t := by
      dsimp [r]
      push_cast
      ring
    rw [reflected, point] at h
    have norms := congrArg norm h
    simp only [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at norms
    change ‖iteratedDeriv a f (t : ℂ)‖ ≤ _
    rw [← norms]
    have bound := norm_iteratedDeriv_iFun_far D hc₀ hc hW hcW
      (fun a => reflectCoefficient a (coef a)) (reflectCoefficient (interpolationEven Q.lowerOrder) ev)
      (reflectCoefficient (interpolationOdd Q.lowerOrder) od) j ha (t := r)
      (hr.symm ▸ hsW) (hr.symm ▸ hs1) hm he ho
    simpa only [g, norm_reflectCoefficient, hr] using bound

/-- Positive real jets decay uniformly on either side of the interpolation column.
Source: `04-calculus.tex:714–755`. -/
theorem interpolant_jet_far_both (S : OrdinaryInterpolationScheme Q) (a : ℕ) (positive : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type} (D : TrialData S ι) i j (u : ℝ),
      max (2 * Q.width) 1 ≤ |u - (D.datum i).anchor| →
      ‖realJet a (fun w => ((D.sel i).test.real_reference w j : ℂ)) u‖ ≤ C / |u - (D.datum i).anchor| := by
  obtain ⟨R, hR0, offset⟩ := room_offset_bound (Q := Q)
  have width := Q.width_positive
  have scale := S.scale_positive.le
  let d := Q.matchOrder + Q.lowerOrder + 2
  let size : ℝ := (Q.matchOrder + 2) * (S.constant * S.radius)
  have sized : 0 ≤ size := by
    have := S.constant_positive
    have := S.radius_positive
    positivity
  have bump := bumpTail_nonneg a scale
  have basis := basisTail_nonneg a d (c := S.scale) width
  refine ⟨bumpTail a S.scale * R + (bumpTail a S.scale + basisTail a d S.scale Q.width) * size,
    by positivity,
    fun D i j u distance => ?_⟩
  have wide := (le_max_left _ _).trans distance
  have one := (le_max_right _ _).trans distance
  obtain ⟨-, evenDegree, -, oddDegree⟩ := interpolation_correction_degrees Q.lowerOrder
  have jet := famSel_jet (D.solo i) () j a u
  change realJet a (fun w => ((D.sel i).test.real_reference w j : ℂ)) u = _ at jet
  rw [jet]
  refine (norm_iteratedDeriv_iFun_far_both (D.datum i) (D.bump_positive i) (D.bump_le i) width
    (scale_width S) (D.sel i).coefficient (D.sel i).evenCorrection (D.sel i).oddCorrection j positive.ne'
    wide one (d := d) (by omega) (by omega) (by omega)).trans ?_
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
  exact add_le_add (mul_le_mul_of_nonneg_left (offset _) bump)
    (mul_le_mul_of_nonneg_left (famSel_size_le (D.solo i) ()) (add_nonneg bump basis))

/-- If the amplitudes are small for interpolation columns near the original anchors,
the interpolants have small positive jets on each fixed anchor window. The lower
end of the reading interval can be chosen independently of the interpolation column.
Source: `04-calculus.tex:48–57,714–755`. -/
theorem interpolantStrips_slowOnAnchorWindows {S : OrdinaryInterpolationScheme Q} {ι : Type}
    (D : TrialData S ι) (centre : ι → ℝ)
    (small : ∀ L : ℝ, ∃ modulus : VanishingModulus, ∀ i, |(D.datum i).anchor - centre i| ≤ L →
      D.amplitude i ≤ modulus.value (D.datum i).anchor) :
    ∀ start : ι → ℝ, (interpolantStrips D).SlowAbout centre start := by
  intro start L a positive
  classical
  obtain ⟨C, C0, tail⟩ := interpolant_jet_far_both S a positive
  have K0 := interpolantJetConstant_nonneg S a
  let jet (p : ι × Fin n) (u : ℝ) :=
    ‖realJet a (fun w => ((D.sel p.1).test.real_reference w p.2 : ℂ)) u‖
  let f (p : ι × Fin n) (u : ℝ) := if |u - centre p.1| ≤ L then jet p u else 0
  obtain ⟨modulus, paid⟩ := exists_familyModulus f
    (fun p u => by dsimp [f]; split_ifs <;> positivity)
    (interpolantJetConstant S a * S.radius)
    (fun p u => by
      dsimp only [f]
      split_ifs
      · exact (interpolant_jet_le D a positive p.1 p.2 u).trans
          (mul_le_mul_of_nonneg_left (D.amplitude_small p.1).le K0)
      · exact mul_nonneg K0 S.radius_positive.le)
    (fun ε tolerance => by
      let reach := max (2 * Q.width) 1 + C / ε
      have p0 := div_nonneg C0 tolerance.le
      have hreach : 1 ≤ reach := (le_max_right _ _).trans (le_add_of_nonneg_right p0)
      obtain ⟨window, cost⟩ := small (L + reach)
      obtain ⟨V, late⟩ := eventually_atTop.1 (window.tends_zero.eventually
        (gt_mem_nhds (show (0 : ℝ) < ε / (interpolantJetConstant S a + 1) by positivity)))
      refine ⟨V + reach, fun p u after => ?_⟩
      dsimp only [f]
      split_ifs with near
      · by_cases far : reach ≤ |u - (D.datum p.1).anchor|
        · refine (tail D p.1 p.2 u ((le_add_of_nonneg_right p0).trans far)).trans ?_
          have hd : 0 < |u - (D.datum p.1).anchor| := zero_lt_one.trans_le (hreach.trans far)
          rw [div_le_iff₀ hd, ← div_le_iff₀' tolerance]
          linarith [le_max_right (2 * Q.width) (1 : ℝ)]
        · have close := lt_of_not_ge far
          have windowHit : |(D.datum p.1).anchor - centre p.1| ≤ L + reach := by
            have tri := abs_sub_le (D.datum p.1).anchor u (centre p.1)
            rw [abs_sub_comm (D.datum p.1).anchor u] at tri
            linarith
          have ready : V ≤ (D.datum p.1).anchor := by
            linarith [le_abs_self (u - (D.datum p.1).anchor)]
          have amp := (cost p.1 windowHit).trans (late _ ready).le
          refine (interpolant_jet_le D a positive p.1 p.2 u).trans ?_
          calc interpolantJetConstant S a * D.amplitude p.1
              ≤ (interpolantJetConstant S a + 1) * (ε / (interpolantJetConstant S a + 1)) :=
                mul_le_mul (by linarith) amp (D.amplitude_nonneg p.1) (by linarith)
            _ = ε := by field_simp
      · exact tolerance.le)
  exact ⟨modulus, fun i j u _ near => by
    have h := paid (i, j) u
    change jet (i, j) u ≤ modulus.value u
    simpa [f, near] using h⟩

#print axioms interpolant_jet_far_both
#print axioms interpolantStrips_slowOnAnchorWindows

end Hilbert16.CleanRoom
