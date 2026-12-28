import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationAmplitude
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationCorrectionDegrees
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationEven
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationJetSize
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationOdd
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationPoint
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationFamilyInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.ImplicitRoots.InterpolationBasis
import Hilbert16.ImplicitRoots.InterpolationFamily
import Hilbert16.ImplicitRoots.InterpolationFunctions
import Hilbert16.ImplicitRoots.InterpolationTail
/-! # The interpolants of a family are strip tests

An interpolant is one finite combination of bumps on a fixed strip. Its derivative is bounded there
by the amplitude of its datum, so the estimates of Cauchy bound every real jet by the amplitude, and
far to the right of its anchor every jet decays uniformly in the member. The functions do not depend
on the order that is asked. The amplitudes are small on every window about given centres, and so are
the positive jets of the interpolants.
Source: `04-calculus.tex:46–57,711–786`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.ImplicitRoots
open scoped Topology Real Nat

variable {n : ℕ} {b : Space n} {Q : OrdinaryInterpolationRequest n b}

/-- The data of a family of interpolants. The amplitudes have one bound; how they decrease is a
separate statement. Source: `04-calculus.tex:702–709,751–786`. -/
structure TrialData (S : OrdinaryInterpolationScheme Q) (ι : Type) where
  datum : ι → OrdinaryInterpolationDatum Q
  bumpScale : ι → ℝ
  bump_positive : ∀ i, 0 < bumpScale i
  bump_le : ∀ i, bumpScale i ≤ S.scale
  height_small : ∀ i, |(datum i).height| < S.radius
  amplitude_small : ∀ i, interpolationAmplitude (datum i) (bumpScale i) < S.radius

variable {S : OrdinaryInterpolationScheme Q} {ι : Type} (D : TrialData S ι)

/-- The amplitude of a member. -/
def TrialData.amplitude (i : ι) : ℝ := interpolationAmplitude (D.datum i) (D.bumpScale i)

private theorem datum_amplitude_nonneg {D : OrdinaryInterpolationDatum Q} {c : ℝ} (positive : 0 < c) :
    0 ≤ interpolationAmplitude D c := by
  have := Q.targetError_nonnegative
  have sizes : 0 ≤ interpolationJetSize D := Finset.sum_nonneg fun a _ => by split_ifs <;> positivity
  unfold interpolationAmplitude
  positivity

theorem TrialData.amplitude_nonneg (i : ι) : 0 ≤ D.amplitude i :=
  datum_amplitude_nonneg (D.bump_positive i)

/-- One member as an input of the common construction. -/
def TrialData.solo (i : ι) : OrdinaryInterpolationFamilyInput S Unit where
  datum _ := D.datum i
  bumpScale _ := D.bumpScale i
  bump_positive _ := D.bump_positive i
  bump_le _ := D.bump_le i
  height_small _ := D.height_small i
  amplitude_small _ := D.amplitude_small i
  small := {
    value := fun u => if u ≤ (D.datum i).anchor then D.amplitude i else 0
    nonnegative := fun u => by
      split_ifs
      · exact D.amplitude_nonneg i
      · exact le_rfl
    tends_zero := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (D.datum i).anchor] with u later
      rw [if_neg (not_le.mpr later)] }
  amplitude_bound _ := by
    change _ ≤ if (D.datum i).anchor ≤ (D.datum i).anchor then D.amplitude i else 0
    rw [if_pos le_rfl]
    exact le_rfl

/-- The selected interpolant of a member. -/
def TrialData.sel (i : ι) : LowerJetInterpolant Q (D.datum i) S.scale (D.bumpScale i) S.constant :=
  famSel (D.solo i) ()

private theorem strip_poleFree {z : ℂ} (inside : z ∈ interpolationStrip Q.width) :
    z ∈ poleFree S.scale := by
  change S.scale * |z.im| < π / 2
  have small : S.scale * |z.im| ≤ S.scale * Q.width :=
    mul_le_mul_of_nonneg_left (le_of_lt inside) S.scale_positive.le
  linarith [scale_width S, Real.pi_pos]

private theorem coordinate_analytic (i : ι) (j : Fin n) :
    AnalyticOnNhd ℂ (fun z => (D.sel i).test.value z j) (interpolationStrip Q.width) := by
  intro z inside
  have read : (D.sel i).test.value = _ := famSel_value (D.solo i) ()
  rw [read]
  exact iFun_analyticOnNhd (D.datum i) (D.bump_positive i).le (D.bump_le i) _ _ _ j z
    (strip_poleFree (S := S) inside)

private theorem slope_le (i : ι) (j : Fin n) {z : ℂ} (inside : z ∈ interpolationStrip Q.width) :
    ‖deriv (fun w => (D.sel i).test.value w j) z‖ ≤ S.constant * D.amplitude i :=
  (D.sel i).derivative_bound 1 one_pos (Nat.le_add_left 1 _) j z inside

/-- The constant of the estimates of Cauchy for the positive jets. -/
def interpolantJetConstant (S : OrdinaryInterpolationScheme Q) (a : ℕ) : ℝ :=
  (a - 1)! * S.constant / (Q.width / 2) ^ (a - 1)

theorem interpolantJetConstant_nonneg (S : OrdinaryInterpolationScheme Q) (a : ℕ) :
    0 ≤ interpolantJetConstant S a := by
  have := Q.width_positive
  have := S.constant_positive
  unfold interpolantJetConstant
  positivity

/-- Every positive real jet is bounded by the amplitude, by the estimates of Cauchy on the strip.
Source: `04-calculus.tex:729–745`. -/
theorem interpolant_jet_le (a : ℕ) (positive : 0 < a) (i : ι) (j : Fin n) (u : ℝ) :
    ‖realJet a (fun w => ((D.sel i).test.real_reference w j : ℂ)) u‖ ≤
      interpolantJetConstant S a * D.amplitude i := by
  obtain ⟨a, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
  have width := Q.width_positive
  have inside : closedBall (u : ℂ) (Q.width / 2) ⊆ interpolationStrip Q.width := by
    intro z near
    have im := (Complex.abs_im_le_norm (z - u)).trans (mem_closedBall_iff_norm.mp near)
    change |z.im| < Q.width
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at im
    linarith
  have differentiable : DifferentiableOn ℂ (deriv fun w => (D.sel i).test.value w j)
      (closedBall (u : ℂ) (Q.width / 2)) := fun z near =>
    ((coordinate_analytic D i j).deriv z (inside near)).differentiableAt.differentiableWithinAt
  have cauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le a (half_pos width)
    (DifferentiableOn.diffContOnCl_ball (U := closedBall (u : ℂ) (Q.width / 2)) differentiable
      subset_rfl)
    fun z near => slope_le D i j (inside (sphere_subset_closedBall near))
  have jet := famSel_jet (D.solo i) () j (a + 1) u
  rw [iteratedDeriv_succ', ← famSel_value] at jet
  change realJet (a + 1) (fun w => ((D.sel i).test.real_reference w j : ℂ)) u =
    iteratedDeriv a (deriv fun w => (D.sel i).test.value w j) u at jet
  rw [jet]
  refine cauchy.trans (le_of_eq ?_)
  unfold interpolantJetConstant
  rw [Nat.add_sub_cancel]
  ring

/-- Far to the right of its anchor a positive real jet decays, uniformly in the member.
Source: `04-calculus.tex:751–786`. -/
theorem interpolant_jet_far (S : OrdinaryInterpolationScheme Q) (a : ℕ) (positive : 0 < a) :
    ∃ far : ℝ, 0 ≤ far ∧ ∀ {ι : Type} (D : TrialData S ι) i j (u : ℝ),
      max (2 * Q.width) 1 ≤ u - (D.datum i).anchor →
        ‖realJet a (fun w => ((D.sel i).test.real_reference w j : ℂ)) u‖ ≤ far / (u - (D.datum i).anchor) := by
  obtain ⟨R, room, offset⟩ := room_offset_bound (Q := Q)
  have width := Q.width_positive
  have scale := S.scale_positive.le
  have constant := S.constant_positive
  have radius := S.radius_positive
  let d := Q.matchOrder + Q.lowerOrder + 2
  let size : ℝ := (Q.matchOrder + 2) * (S.constant * S.radius)
  have sized : 0 ≤ size := by positivity
  have bump := bumpTail_nonneg a scale
  have basis := basisTail_nonneg a d (c := S.scale) width
  refine ⟨bumpTail a S.scale * R + (bumpTail a S.scale + basisTail a d S.scale Q.width) * size,
    by positivity, fun D i j u distance => ?_⟩
  have wide : 2 * Q.width ≤ u - (D.datum i).anchor := (le_max_left _ _).trans distance
  have one : 1 ≤ u - (D.datum i).anchor := (le_max_right _ _).trans distance
  obtain ⟨-, evenDegree, -, oddDegree⟩ := interpolation_correction_degrees Q.lowerOrder
  have jet := famSel_jet (D.solo i) () j a u
  change realJet a (fun w => ((D.sel i).test.real_reference w j : ℂ)) u = _ at jet
  rw [jet]
  refine (norm_iteratedDeriv_iFun_far (D.datum i) (D.bump_positive i) (D.bump_le i) width
    (scale_width S) (D.sel i).coefficient (D.sel i).evenCorrection
    (D.sel i).oddCorrection j positive.ne' wide one (d := d) (by omega) (by omega)
    (by omega)).trans ?_
  refine div_le_div_of_nonneg_right ?_ (by linarith)
  exact add_le_add (mul_le_mul_of_nonneg_left (offset _) bump)
    (mul_le_mul_of_nonneg_left (famSel_size_le (D.solo i) ()) (by positivity))

/-- A bounded family of functions which is small far out has one vanishing modulus. -/
theorem exists_familyModulus {κ : Type} (f : κ → ℝ → ℝ) (nonneg : ∀ p u, 0 ≤ f p u) (C : ℝ)
    (bounded : ∀ p u, f p u ≤ C) (small : ∀ ε : ℝ, 0 < ε → ∃ late : ℝ, ∀ p u, late ≤ u → f p u ≤ ε) :
    ∃ modulus : VanishingModulus, ∀ p u, f p u ≤ modulus.value u := by
  have above (u : ℝ) : BddAbove (range fun p => f p u) := ⟨C, by rintro _ ⟨p, rfl⟩; exact bounded p u⟩
  refine ⟨⟨fun u => ⨆ p, f p u, fun u => Real.iSup_nonneg fun p => nonneg p u, ?_⟩,
    fun p u => le_ciSup (above u) p⟩
  rw [Metric.tendsto_atTop]
  intro ε tolerance
  obtain ⟨late, close⟩ := small (ε / 2) (half_pos tolerance)
  refine ⟨late, fun u after => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun p => nonneg p u)]
  exact (Real.iSup_le (fun p => close p u after) (half_pos tolerance).le).trans_lt (half_lt_self tolerance)

/-- One member has a modulus for every positive order. -/
theorem interpolant_slow (a : ℕ) (positive : 0 < a) (i : ι) (j : Fin n) :
    Tendsto (realJet a (fun w => ((D.sel i).test.real_reference w j : ℂ))) atTop (𝓝 0) := by
  obtain ⟨far, nonneg, bound⟩ := interpolant_jet_far S a positive
  have shift : Tendsto (fun u : ℝ => u - (D.datum i).anchor) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  refine squeeze_zero_norm' ?_ (shift.const_div_atTop far)
  filter_upwards [shift.eventually (eventually_ge_atTop (max (2 * Q.width) 1))] with u distance
  exact bound D i j u distance

/-- The functions of a selected interpolant, as a test of any order.
Source: `04-calculus.tex:711–786`. -/
def TrialData.test (N : ℕ) (i : ι) : OrdinaryTest n b N :=
  { domain := (D.sel i).test.domain
    domain_open := (D.sel i).test.domain_open
    value := (D.sel i).test.value
    holomorphic := (D.sel i).test.holomorphic
    real_symmetric := (D.sel i).test.real_symmetric
    start := (D.sel i).test.start
    halfWidth := (D.sel i).test.halfWidth
    halfWidth_positive := (D.sel i).test.halfWidth_positive
    forward_domain := (D.sel i).test.forward_domain
    real_reference := (D.sel i).test.real_reference
    real_agreement := (D.sel i).test.real_agreement
    return_to_germ := (D.sel i).test.return_to_germ
    slow_jets := fun j a positive _ => interpolant_slow D a positive i j }

/-- The interpolants of the data as strip tests.
Source: `04-calculus.tex:46–57,711–786`. -/
def interpolantStrips : StripTests n b ι where
  width := Q.width
  width_positive := Q.width_positive
  value i := (D.sel i).test.value
  reference i := (D.sel i).test.real_reference
  start i := (D.datum i).anchor - Q.backstep
  test := D.test
  test_value _ _ := rfl
  test_reference _ _ := rfl
  test_start _ i := (D.sel i).start
  test_domain _ i := (D.sel i).domain
  test_width _ i := (D.sel i).width
  bound := S.constant
  bound_positive := S.constant_positive
  value_bound i z inside := (D.sel i).value_bound z inside
  slope_bound i z inside := by
    have differentiable (j : Fin n) : DifferentiableAt ℂ (fun w => (D.sel i).test.value w j) z :=
      (coordinate_analytic D i j z inside).differentiableAt
    refine (pi_norm_le_iff_of_nonneg S.constant_positive.le).mpr fun j => ?_
    rw [deriv_pi differentiable]
    refine (slope_le D i j inside).trans ?_
    refine (mul_le_mul_of_nonneg_left (D.amplitude_small i).le S.constant_positive.le).trans ?_
    refine mul_le_of_le_one_right S.constant_positive.le ?_
    exact (S.radius_small.trans_le (min_le_right _ _)).le
  jetBound a := if 0 < a then interpolantJetConstant S a * S.radius else S.constant
  jet_bound i j a u := by
    by_cases positive : 0 < a
    · rw [if_pos positive]
      exact (interpolant_jet_le D a positive i j u).trans
        (mul_le_mul_of_nonneg_left (D.amplitude_small i).le (interpolantJetConstant_nonneg S a))
    · rw [if_neg positive]
      obtain rfl : a = 0 := by omega
      have inside : (u : ℂ) ∈ interpolationStrip Q.width := real_mem_strip _ Q.width_positive u
      have read := congrFun ((D.sel i).test.real_agreement u
        (by rw [(D.sel i).domain]; exact inside)) j
      change ‖((D.sel i).test.real_reference u j : ℂ)‖ ≤ S.constant
      rw [← read]
      exact (norm_le_pi_norm _ j).trans ((D.sel i).value_bound u inside)

/-- Every strip value of an interpolant lies in the larger ordinary room.
Source: `04-calculus.tex:745–786`. -/
theorem interpolantStrips_range (i : ι) :
    MapsTo ((interpolantStrips D).value i) (interpolationStrip (interpolantStrips D).width)
      (closure Q.room.larger) := fun z inside =>
  subset_closure ((D.sel i).ordinary_range z inside)

/-- An interpolant hits its target.
Source: `04-calculus.tex:729–745`. -/
theorem interpolantStrips_target (i : ι) :
    (interpolantStrips D).value i (interpolationPoint (D.datum i)) = (D.datum i).target :=
  (D.sel i).target

/-- An interpolant keeps the lower real jets of its datum.
Source: `04-calculus.tex:695–727`. -/
theorem interpolantStrips_jets (i : ι) (a : ℕ) (small : a ≤ Q.lowerOrder) (j : Fin n) :
    realJet a (fun u => ((interpolantStrips D).reference i u j : ℂ)) (D.datum i).anchor =
      ((D.datum i).jet a j : ℂ) :=
  (D.sel i).lower_jets a small j

/-- Amplitudes that are small on every window about the centres give interpolants with small positive
jets on every such window. Far to the right of its anchor an interpolant is flat, and nearer to it the
anchor is close to the same centre. Source: `04-calculus.tex:46–57,751–786`. -/
theorem interpolantStrips_slow (centre : ι → ℝ)
    (small : ∀ L : ℝ, ∃ modulus : VanishingModulus, ∀ i, |(D.datum i).anchor - centre i| ≤ L →
      D.amplitude i ≤ modulus.value (D.datum i).anchor) :
    (interpolantStrips D).SlowAbout centre (interpolantStrips D).start := by
  intro L a positive
  obtain ⟨far, farNonneg, tail⟩ := interpolant_jet_far S a positive
  have constant := interpolantJetConstant_nonneg S a
  let jet : ι × Fin n → ℝ → ℝ := fun p u =>
    ‖realJet a (fun w => ((D.sel p.1).test.real_reference w p.2 : ℂ)) u‖
  classical
  obtain ⟨modulus, paid⟩ := exists_familyModulus
    (fun p u => if (D.datum p.1).anchor - Q.backstep ≤ u ∧ |u - centre p.1| ≤ L then jet p u else 0)
    (fun p u => by
      split_ifs
      · exact norm_nonneg _
      · exact le_rfl)
    (interpolantJetConstant S a * S.radius)
    (fun p u => by
      split_ifs
      · exact (interpolant_jet_le D a positive p.1 p.2 u).trans
          (mul_le_mul_of_nonneg_left (D.amplitude_small p.1).le constant)
      · exact mul_nonneg constant S.radius_positive.le)
    (fun ε tolerance => by
      let reach : ℝ := max (2 * Q.width) 1 + far / ε
      have quotient : 0 ≤ far / ε := by positivity
      have one : 1 ≤ max (2 * Q.width) 1 := le_max_right _ _
      obtain ⟨window, least⟩ := small (L + reach + |Q.backstep|)
      obtain ⟨V, late⟩ := eventually_atTop.1 (window.tends_zero.eventually
        (gt_mem_nhds (show (0 : ℝ) < ε / (interpolantJetConstant S a + 1) by positivity)))
      refine ⟨V + reach, fun p u after => ?_⟩
      split_ifs with inside
      swap
      · exact tolerance.le
      by_cases distance : reach ≤ u - (D.datum p.1).anchor
      · refine (tail D p.1 p.2 u ((le_add_of_nonneg_right quotient).trans distance)).trans ?_
        have pos : 0 < u - (D.datum p.1).anchor := by linarith
        rw [div_le_iff₀ pos, ← div_le_iff₀' tolerance]
        linarith
      · have before := not_le.mp distance
        have near : |(D.datum p.1).anchor - centre p.1| ≤ L + reach + |Q.backstep| := by
          have first := abs_le.mp inside.2
          have back := le_abs_self Q.backstep
          have nonneg := abs_nonneg Q.backstep
          rw [abs_le]
          constructor <;> linarith [inside.1]
        refine (interpolant_jet_le D a positive p.1 p.2 u).trans ?_
        have amplitude := (least p.1 near).trans (late _ (by linarith)).le
        calc interpolantJetConstant S a * D.amplitude p.1
            ≤ (interpolantJetConstant S a + 1) * (ε / (interpolantJetConstant S a + 1)) :=
              mul_le_mul (by linarith) amplitude (D.amplitude_nonneg p.1) (by linarith)
          _ = ε := by field_simp)
  refine ⟨modulus, fun i j u past near => ?_⟩
  have h := paid (i, j) u
  dsimp only at h
  rw [if_pos ⟨past, near⟩] at h
  exact h

#print axioms interpolantStrips
#print axioms interpolantStrips_range
#print axioms interpolantStrips_target
#print axioms interpolantStrips_jets
#print axioms interpolantStrips_slow

end Hilbert16.CleanRoom
