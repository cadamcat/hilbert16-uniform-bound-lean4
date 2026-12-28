import Hilbert16.AdditiveB.Pending.ResidualEntryAnalytic
import Hilbert16.AdditiveB.Pending.ResidualEntryEstimates
import Hilbert16.AdditiveB.Pending.ResidualRadialPartial
import Hilbert16.AdditiveB.SlowParts
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCenter
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowPartial
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowWorkingPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Entry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Series
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialSlowCoefficients
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialSlowPartial
import Hilbert16.Blueprint.PrimitiveModels
/-! # Radial restrictions of the residual entries -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped BigOperators Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private lemma continuous_additiveBSlowPoint (S : AdditiveBSpec) (q : ℂ) :
    Continuous (fun wz : ℝ × AdditiveBSlowArguments S => additiveBSlowPoint S q (wz.1 : ℂ) wz.2) := by
  have h_coord (j : Fin (S.slow.count + 1 + S.ordinaryDimension)) :
      Continuous (fun wz : ℝ × AdditiveBSlowArguments S =>
        Fin.append (fun i => wz.2 (Fin.castAdd (1 + S.ordinaryDimension) i))
          (fun i => wz.2 (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 i))) j) := by
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp only [Fin.append_left]
      exact (continuous_apply _).comp continuous_snd
    · simp only [Fin.append_right]
      exact (continuous_apply _).comp continuous_snd
  have hpi := continuous_pi_iff.2 h_coord
  have h1 : Continuous (fun wz : ℝ × AdditiveBSlowArguments S =>
      (q, (wz.1 : ℂ), Fin.append (fun i => wz.2 (Fin.castAdd (1 + S.ordinaryDimension) i))
        (fun i => wz.2 (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 i))))) :=
    continuous_const.prodMk ((Complex.continuous_ofReal.comp continuous_fst).prodMk hpi)
  have h2 : Continuous (fun wz : ℝ × AdditiveBSlowArguments S =>
      wz.2 (Fin.natAdd (S.slow.count + 1) (Fin.castAdd S.ordinaryDimension (0 : Fin 1)))) :=
    (continuous_apply _).comp continuous_snd
  exact h1.prodMk h2

private lemma analyticOnNhd_additiveBSlowPoint (S : AdditiveBSpec) (q w : ℂ) :
    AnalyticOnNhd ℂ (fun z : AdditiveBSlowArguments S => additiveBSlowPoint S q w z) Set.univ := by
  have h_coord (j : Fin (S.slow.count + 1 + S.ordinaryDimension)) :
      AnalyticOnNhd ℂ (fun z : AdditiveBSlowArguments S =>
        Fin.append (fun i => z (Fin.castAdd (1 + S.ordinaryDimension) i))
          (fun i => z (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 i))) j) Set.univ := by
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp only [Fin.append_left]
      exact (ContinuousLinearMap.proj (R := ℂ)
        (Fin.castAdd (1 + S.ordinaryDimension) k) : AdditiveBSlowArguments S →L[ℂ] ℂ).analyticOnNhd Set.univ
    · simp only [Fin.append_right]
      exact (ContinuousLinearMap.proj (R := ℂ)
        (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 k)) : AdditiveBSlowArguments S →L[ℂ] ℂ).analyticOnNhd Set.univ
  have hpi := AnalyticOnNhd.pi h_coord
  have h1 : AnalyticOnNhd ℂ (fun z : AdditiveBSlowArguments S =>
      (q, w, Fin.append (fun i => z (Fin.castAdd (1 + S.ordinaryDimension) i))
        (fun i => z (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 i))))) Set.univ :=
    analyticOnNhd_const.prod (analyticOnNhd_const.prod hpi)
  have h2 : AnalyticOnNhd ℂ (fun z : AdditiveBSlowArguments S =>
      z (Fin.natAdd (S.slow.count + 1) (Fin.castAdd S.ordinaryDimension (0 : Fin 1)))) Set.univ :=
    (ContinuousLinearMap.proj (R := ℂ)
      (Fin.natAdd (S.slow.count + 1) (Fin.castAdd S.ordinaryDimension (0 : Fin 1))) :
      AdditiveBSlowArguments S →L[ℂ] ℂ).analyticOnNhd Set.univ
  exact h1.prod h2

private lemma norm_parameter_sub_center_le (S : AdditiveBSpec)
    (z : AdditiveBSlowArguments S) :
    ‖(fun i : Fin S.ordinaryDimension =>
        z (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 i))) -
      complexify S.parameterCenter‖ ≤
    ‖(fun i : Fin (1 + S.ordinaryDimension) =>
        z (Fin.natAdd (S.slow.count + 1) i)) -
      additiveBSlowCenter S‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 ?_
  intro i
  have hcomp := norm_le_pi_norm
    ((fun i : Fin (1 + S.ordinaryDimension) =>
      z (Fin.natAdd (S.slow.count + 1) i)) - additiveBSlowCenter S) (Fin.natAdd 1 i)
  simpa [additiveBSlowCenter, Pi.sub_apply] using hcomp

private lemma norm_state_sub_center_le (S : AdditiveBSpec)
    (z : AdditiveBSlowArguments S) :
    ‖z (Fin.natAdd (S.slow.count + 1) (Fin.castAdd S.ordinaryDimension (0 : Fin 1))) -
      (S.stateCenter : ℂ)‖ ≤
    ‖(fun i : Fin (1 + S.ordinaryDimension) =>
        z (Fin.natAdd (S.slow.count + 1) i)) -
      additiveBSlowCenter S‖ := by
  have hcomp := norm_le_pi_norm
    ((fun i : Fin (1 + S.ordinaryDimension) =>
      z (Fin.natAdd (S.slow.count + 1) i)) - additiveBSlowCenter S)
    (Fin.castAdd S.ordinaryDimension (0 : Fin 1))
  simpa [additiveBSlowCenter, Pi.sub_apply] using hcomp

private lemma slowPoint_profile_coord (S : AdditiveBSpec) (q w : ℂ)
    (z : AdditiveBSlowArguments S) (i : Fin (S.slow.count + 1)) :
    (additiveBSlowPoint S q w z).1.2.2 (Fin.castAdd S.ordinaryDimension i) =
      z (Fin.castAdd (1 + S.ordinaryDimension) i) := by
  simp only [additiveBSlowPoint, Fin.append_left]

private lemma slowPoint_profile_fun (S : AdditiveBSpec) (q w : ℂ)
    (z : AdditiveBSlowArguments S) (R : ℝ) :
    (fun i : Fin (S.slow.count + 1) =>
      (additiveBSlowPoint S q w z).1.2.2 (Fin.castAdd S.ordinaryDimension i) *
        (if 0 < additiveSlowWeight S.slow i then
          (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)) =
    (fun i : Fin (S.slow.count + 1) =>
      z (Fin.castAdd (1 + S.ordinaryDimension) i) *
        (if 0 < additiveSlowWeight S.slow i then
          (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)) := by
  funext i
  rw [slowPoint_profile_coord]

private lemma slowPoint_parameter_coord (S : AdditiveBSpec) (q w : ℂ)
    (z : AdditiveBSlowArguments S) (i : Fin S.ordinaryDimension) :
    (additiveBSlowPoint S q w z).1.2.2 (Fin.natAdd (S.slow.count + 1) i) =
      z (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 i)) := by
  simp only [additiveBSlowPoint, Fin.append_right]

private lemma slowPoint_parameter_fun (S : AdditiveBSpec) (q w : ℂ)
    (z : AdditiveBSlowArguments S) :
    (fun i : Fin S.ordinaryDimension =>
      (additiveBSlowPoint S q w z).1.2.2 (Fin.natAdd (S.slow.count + 1) i)) =
    (fun i : Fin S.ordinaryDimension =>
      z (Fin.natAdd (S.slow.count + 1) (Fin.natAdd 1 i))) := by
  funext i
  rw [slowPoint_parameter_coord]

/-- The actual residual entries restricted to the radial interval form radial slow
coefficients of the formal series, with the lateral threshold and the smaller of the formal
and primitive rooms. Source: `06-additive.tex:285–316,666–694,735–741`. -/
theorem exists_residual_radial_of_formal {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    (F : AdditiveBFormalCoefficients T) (length : ℕ)
    (entries : Fin length → AdditiveBSlowEntry S) (degree : Fin length → ℚ)
    (B : FormalSlowPrimitives (F.series entries degree)) (D : ℕ) (upper : Bool) :
    ∃ C : RadialSlowCoefficients (F.series entries degree) B D,
      C.threshold = T.geometry.threshold ∧
      C.profileRadius = min F.profileRadius (B.profileRadius / 4) ∧
      C.parameterRadius = min F.ordinaryRadius (B.parameterRadius / 4) ∧
      ∀ q R e w z, C.coefficient q R e w z =
        T.entry (entries e) upper q R (additiveBSlowPoint S q w z) := by
  classical
  let profileRadius := min F.profileRadius (B.profileRadius / 4)
  let parameterRadius := min F.ordinaryRadius (B.parameterRadius / 4)
  let boundWitness (e : Fin length) := (residual_entry_estimates F (entries e) D).1
  let remainderWitness (e : Fin length) := (residual_entry_estimates F (entries e) D).2.1
  let Kbound : Fin length → ℝ := fun e => Classical.choose (boundWitness e)
  let Kremainder : Fin length → ℝ := fun e => Classical.choose (remainderWitness e)
  let cutoffEntry : Fin length → ℝ := fun e =>
    Classical.choose (Classical.choose_spec (remainderWitness e))
  let constant := 1 + ∑ e : Fin length, (Kbound e + Kremainder e)
  let cutoff := 1 / (1 + ∑ e, (cutoffEntry e)⁻¹)
  have hKbound (e : Fin length) :
      0 < Kbound e ∧ ∀ upper' q R qArg w z word, T.geometry.threshold < q → 4 * q < R →
        word.length ≤ D →
        additiveBSlowWorkingPoint T F.profileRadius F.ordinaryRadius upper' q R qArg w z →
        ‖complexProfileJet word
          (fun a => T.entry (entries e) upper' q R (additiveBSlowPoint S qArg w a)) z‖ ≤
          Kbound e * Real.rpow ‖w‖ (radialJetWeight S.slow word : ℝ) := by
    exact Classical.choose_spec (boundWitness e)
  have hKremainder (e : Fin length) :
      0 < Kremainder e ∧ 0 < cutoffEntry e ∧
        ∀ upper' q R qArg w z word (J : ℕ), T.geometry.threshold < q → 4 * q < R →
          word.length ≤ D → 1 ≤ J → (J : ℝ) ≤ cutoffEntry e * ‖w‖ →
          additiveBSlowWorkingPoint T F.profileRadius F.ordinaryRadius upper' q R qArg w z →
          ‖complexProfileJet word
            (fun a => T.entry (entries e) upper' q R (additiveBSlowPoint S qArg w a) -
              additiveBSlowPartial T F.coefficient (entries e) J upper' q R
                (additiveBSlowPoint S qArg w a)) z‖ ≤
            Kremainder e ^ (J + 1) * (J.factorial : ℝ) *
              Real.rpow ‖w‖ ((radialJetWeight S.slow word : ℝ) - (J : ℝ)) := by
    exact Classical.choose_spec (Classical.choose_spec (remainderWitness e))
  have hKbound_le (e : Fin length) : Kbound e ≤ constant := by
    have hsum : Kbound e + Kremainder e ≤
        ∑ i ∈ Finset.univ, (Kbound i + Kremainder i) := by
      exact Finset.single_le_sum (s := Finset.univ)
        (f := fun i => Kbound i + Kremainder i)
        (by intro i hi; exact add_nonneg (hKbound i).1.le (hKremainder i).1.le)
        (Finset.mem_univ e)
    have hsum' : (∑ i ∈ Finset.univ, (Kbound i + Kremainder i)) =
        ∑ i : Fin length, (Kbound i + Kremainder i) := by simp
    dsimp [constant]
    rw [← hsum'] at hsum
    linarith [(hKremainder e).1.le]
  have hKremainder_le (e : Fin length) : Kremainder e ≤ constant := by
    have hsum : Kbound e + Kremainder e ≤
        ∑ i ∈ Finset.univ, (Kbound i + Kremainder i) := by
      exact Finset.single_le_sum (s := Finset.univ)
        (f := fun i => Kbound i + Kremainder i)
        (by intro i hi; exact add_nonneg (hKbound i).1.le (hKremainder i).1.le)
        (Finset.mem_univ e)
    have hsum' : (∑ i ∈ Finset.univ, (Kbound i + Kremainder i)) =
        ∑ i : Fin length, (Kbound i + Kremainder i) := by simp
    dsimp [constant]
    rw [← hsum'] at hsum
    linarith [(hKbound e).1.le]
  have hcutoff_positive : 0 < cutoff := by
    apply div_pos one_pos
    have hsum : 0 ≤ ∑ e : Fin length, (cutoffEntry e)⁻¹ := by
      apply Finset.sum_nonneg
      intro i hi
      exact inv_nonneg.mpr (hKremainder i).2.1.le
    linarith
  have hcutoff_le (e : Fin length) : cutoff ≤ cutoffEntry e := by
    have hsum : (cutoffEntry e)⁻¹ ≤ ∑ i ∈ Finset.univ, (cutoffEntry i)⁻¹ := by
      exact Finset.single_le_sum (s := Finset.univ) (f := fun i => (cutoffEntry i)⁻¹)
        (by intro i hi; exact inv_nonneg.mpr (hKremainder i).2.1.le)
        (Finset.mem_univ e)
    have hsum' : (∑ i ∈ Finset.univ, (cutoffEntry i)⁻¹) =
        ∑ i : Fin length, (cutoffEntry i)⁻¹ := by simp
    rw [hsum'] at hsum
    have hdenom : 1 + (cutoffEntry e)⁻¹ ≤ 1 + ∑ i : Fin length, (cutoffEntry i)⁻¹ := by
      linarith
    have hsum_nonneg : 0 ≤ ∑ i : Fin length, (cutoffEntry i)⁻¹ := by
      apply Finset.sum_nonneg
      intro i hi
      exact inv_nonneg.mpr (hKremainder i).2.1.le
    have hdenom_pos : 0 < 1 + ∑ i : Fin length, (cutoffEntry i)⁻¹ := by linarith
    apply (div_le_iff₀ hdenom_pos).2
    calc
      1 = cutoffEntry e * (cutoffEntry e)⁻¹ :=
        (mul_inv_cancel₀ (ne_of_gt (hKremainder e).2.1)).symm
      _ ≤ cutoffEntry e * (1 + ∑ i : Fin length, (cutoffEntry i)⁻¹) :=
        mul_le_mul_of_nonneg_left (by linarith) (hKremainder e).2.1.le
  have hprofile_pos : 0 < profileRadius := by
    dsimp [profileRadius]
    exact lt_min F.profileRadius_positive (by positivity [B.profileRadius_positive])
  have hprofile_small : profileRadius < B.profileRadius := by
    dsimp [profileRadius]
    calc
      min F.profileRadius (B.profileRadius / 4) ≤ B.profileRadius / 4 := min_le_right _ _
      _ < B.profileRadius := by linarith [B.profileRadius_positive]
  have hparameter_pos : 0 < parameterRadius := by
    dsimp [parameterRadius]
    exact lt_min F.ordinaryRadius_positive (by positivity [B.parameterRadius_positive])
  have hparameter_small : parameterRadius < B.parameterRadius := by
    dsimp [parameterRadius]
    calc
      min F.ordinaryRadius (B.parameterRadius / 4) ≤ B.parameterRadius / 4 := min_le_right _ _
      _ < B.parameterRadius := by linarith [B.parameterRadius_positive]
  have hformal_profile_small : F.profileRadius < T.profileRadius := by
    linarith [F.profileRadius_positive, F.profileRoom]
  have hformal_parameter_small : F.ordinaryRadius < T.parameterRadius := by
    have := F.ordinaryRoom
    have := min_le_left T.parameterRadius T.stateRadius
    linarith [F.ordinaryRadius_positive]
  have hformal_state_small : F.ordinaryRadius < T.stateRadius := by
    have := F.ordinaryRoom
    have := min_le_right T.parameterRadius T.stateRadius
    linarith [F.ordinaryRadius_positive]
  have hprofile_to_T : profileRadius < T.profileRadius := by
    calc
      profileRadius ≤ F.profileRadius := min_le_left _ _
      _ < T.profileRadius := hformal_profile_small
  have hparameter_to_T : parameterRadius < T.parameterRadius := by
    calc
      parameterRadius ≤ F.ordinaryRadius := min_le_left _ _
      _ < T.parameterRadius := hformal_parameter_small
  have hstate_to_T : parameterRadius < T.stateRadius := by
    calc
      parameterRadius ≤ F.ordinaryRadius := min_le_left _ _
      _ < T.stateRadius := hformal_state_small
  have working (q R w : ℝ) (z : AdditiveBSlowArguments S)
      (hq : T.geometry.threshold < q) (hR : 4 * q < R) (hw : w ∈ Icc q R)
      (hz : z ∈ radialProfileBox S.slow (additiveBSlowCenter S)
        profileRadius parameterRadius R) :
      additiveBSlowWorkingPoint T F.profileRadius F.ordinaryRadius upper q R (q : ℂ) (w : ℂ) z := by
    have hqpos : 0 < q := lt_trans (lt_trans zero_lt_one T.geometry.threshold_large) hq
    have hqR : q ≤ R := by nlinarith
    have hqinterval : q ∈ Icc q R := ⟨le_rfl, hqR⟩
    obtain ⟨hqpolygon, _⟩ := T.geometry.radial_room upper q R q hq hR hqinterval
    have hqinner : (q : ℂ) ∈ T.geometry.innerRoom upper q R := by
      refine ⟨hqpolygon, ?_, ?_⟩
      · rw [Complex.norm_real, Real.norm_of_nonneg hqpos.le]
        linarith
      · rw [Complex.norm_real, Real.norm_of_nonneg hqpos.le]
        linarith
    obtain ⟨hwpolygon, hwball⟩ := T.geometry.radial_room upper q R w hq hR hw
    have hwpos : 0 < w := lt_of_lt_of_le hqpos hw.1
    have hnorm : ‖(w : ℂ)‖ = w := by
      rw [Complex.norm_real, Real.norm_of_nonneg hwpos.le]
    have hsmallball : Metric.ball (w : ℂ)
        (T.geometry.padding / 2 * ‖(w : ℂ)‖) ⊆
          additivePolygon T.geometry.factor T.geometry.slope T.geometry.obstacle
            T.geometry.tilt q R upper := by
      apply Set.Subset.trans ?_ hwball
      intro y hy
      rw [Metric.mem_ball] at hy ⊢
      have hradius : T.geometry.padding / 2 * ‖(w : ℂ)‖ ≤
          T.geometry.padding * |w| := by
        rw [hnorm, abs_of_pos hwpos]
        nlinarith [T.geometry.padding_positive]
      exact hy.trans_le hradius
    rcases hz with ⟨hzp, hza⟩
    have hzF : z ∈ radialProfileBox S.slow (additiveBSlowCenter S)
        F.profileRadius F.ordinaryRadius R :=
      ⟨lt_of_lt_of_le hzp (min_le_left _ _), lt_of_lt_of_le hza (min_le_left _ _)⟩
    have hx_prof : ‖fun i : Fin (S.slow.count + 1) =>
        (additiveBSlowPoint S (q : ℂ) (w : ℂ) z).1.2.2 (Fin.castAdd S.ordinaryDimension i) *
          (if 0 < additiveSlowWeight S.slow i then
            (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖ <
        T.profileRadius := by
      rw [slowPoint_profile_fun]
      exact lt_of_lt_of_le hzp hprofile_to_T.le
    have hx_param : ‖(fun i : Fin S.ordinaryDimension =>
        (additiveBSlowPoint S (q : ℂ) (w : ℂ) z).1.2.2 (Fin.natAdd (S.slow.count + 1) i)) -
          complexify S.parameterCenter‖ < T.parameterRadius := by
      rw [slowPoint_parameter_fun]
      exact (norm_parameter_sub_center_le S z).trans_lt (lt_of_lt_of_le hza hparameter_to_T.le)
    have hx_state : ‖(additiveBSlowPoint S (q : ℂ) (w : ℂ) z).2 - (S.stateCenter : ℂ)‖ <
        T.stateRadius := by
      exact (norm_state_sub_center_le S z).trans_lt (lt_of_lt_of_le hza hstate_to_T.le)
    have hdomain : additiveBSlowPoint S (q : ℂ) (w : ℂ) z ∈
        additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius T.stateRadius
          upper q R := by
      refine ⟨hqinner, Or.inl (Or.inl hwpolygon), ⟨hx_prof, hx_param⟩, hx_state⟩
    exact ⟨hdomain, hzF, hsmallball⟩
  let C : RadialSlowCoefficients (F.series entries degree) B D := {
    threshold := T.geometry.threshold
    threshold_large := T.geometry.threshold_large
    profileRadius := profileRadius
    profileRadius_positive := hprofile_pos
    profileRadius_smaller := hprofile_small
    parameterRadius := parameterRadius
    parameterRadius_positive := hparameter_pos
    parameterRadius_smaller := hparameter_small
    coefficient := fun q R e w z => T.entry (entries e) upper q R (additiveBSlowPoint S q w z)
    continuous := by
      intro q R e hq hR
      let φ : ℝ × AdditiveBSlowArguments S → AdditiveBPoint S :=
        fun wz => additiveBSlowPoint S (q : ℂ) (wz.1 : ℂ) wz.2
      have hφ : Continuous φ := continuous_additiveBSlowPoint S (q : ℂ)
      have hentry := (residual_entry_analytic T (entries e) upper q R hq hR).continuousOn
      change ContinuousOn (T.entry (entries e) upper q R ∘ φ)
        (Icc q R ×ˢ radialProfileBox S.slow (additiveBSlowCenter S)
          profileRadius parameterRadius R)
      apply hentry.comp hφ.continuousOn
      intro wz hwz
      rcases hwz with ⟨hw, hz⟩
      exact (working q R wz.1 wz.2 hq hR hw hz).1
    analytic := by
      intro q R e w hq hR hw
      let φ : AdditiveBSlowArguments S → AdditiveBPoint S :=
        fun z => additiveBSlowPoint S (q : ℂ) (w : ℂ) z
      have hφ : AnalyticOnNhd ℂ φ
          (radialProfileBox S.slow (additiveBSlowCenter S)
            profileRadius parameterRadius R) :=
        (analyticOnNhd_additiveBSlowPoint S (q : ℂ) (w : ℂ)).mono (Set.subset_univ _)
      have hentry := residual_entry_analytic T (entries e) upper q R hq hR
      change AnalyticOnNhd ℂ (T.entry (entries e) upper q R ∘ φ)
        (radialProfileBox S.slow (additiveBSlowCenter S)
          profileRadius parameterRadius R)
      apply AnalyticOnNhd.comp hentry hφ
      intro z hz
      exact (working q R w z hq hR hw hz).1
    constant := constant
    constant_positive := by
      dsimp [constant]
      have hsum : 0 ≤ ∑ e : Fin length, (Kbound e + Kremainder e) := by
        apply Finset.sum_nonneg
        intro e he
        exact add_nonneg (hKbound e).1.le (hKremainder e).1.le
      linarith
    cutoff := cutoff
    cutoff_positive := hcutoff_positive
    bounded := by
      intro q R e word w z hq hR hword hw hz
      have hwpos : 0 < w := lt_of_lt_of_le
        (lt_trans (lt_trans zero_lt_one T.geometry.threshold_large) hq) hw.1
      have hnorm : ‖(w : ℂ)‖ = w := by
        rw [Complex.norm_real, Real.norm_of_nonneg hwpos.le]
      have h := (hKbound e).2 upper q R (q : ℂ) (w : ℂ) z word hq hR hword
        (working q R w z hq hR hw hz)
      calc
        ‖complexProfileJet word
            (fun x => T.entry (entries e) upper q R (additiveBSlowPoint S q w x)) z‖ ≤
            Kbound e * Real.rpow ‖(w : ℂ)‖ (radialJetWeight S.slow word : ℝ) := h
        _ ≤ constant * Real.rpow w (radialJetWeight S.slow word : ℝ) := by
              rw [hnorm]
              exact mul_le_mul_of_nonneg_right (hKbound_le e)
                (Real.rpow_nonneg hwpos.le _)
    remainder := by
      intro q R e word J w z hq hR hword hJ hcut hw hz
      have hwpos : 0 < w := lt_of_lt_of_le
        (lt_trans (lt_trans zero_lt_one T.geometry.threshold_large) hq) hw.1
      have hnorm : ‖(w : ℂ)‖ = w := by
        rw [Complex.norm_real, Real.norm_of_nonneg hwpos.le]
      have hcut' : (J : ℝ) ≤ cutoffEntry e * ‖(w : ℂ)‖ := by
        calc
          (J : ℝ) ≤ cutoff * w := hcut
          _ ≤ cutoffEntry e * w := mul_le_mul_of_nonneg_right (hcutoff_le e) hwpos.le
          _ = cutoffEntry e * ‖(w : ℂ)‖ := by rw [hnorm]
      have hpartial : (fun x => additiveBSlowPartial T F.coefficient (entries e)
          J upper q R (additiveBSlowPoint S q w x)) =
          (fun x => radialSlowPartial (F.series entries degree) e J q w x) := by
        funext x
        exact additiveBSlowPartial_eq_radial F entries degree e J upper q R w hq hR hw x
      have hfun : (fun x => T.entry (entries e) upper q R (additiveBSlowPoint S q w x) -
          additiveBSlowPartial T F.coefficient (entries e) J upper q R
            (additiveBSlowPoint S q w x)) =
          (fun x => T.entry (entries e) upper q R (additiveBSlowPoint S q w x) -
            radialSlowPartial (F.series entries degree) e J q w x) := by
        funext x
        exact congrArg (fun y : ℂ => T.entry (entries e) upper q R
          (additiveBSlowPoint S q w x) - y) (congrFun hpartial x)
      have h := (hKremainder e).2.2 upper q R (q : ℂ) (w : ℂ) z word J
        hq hR hword hJ hcut' (working q R w z hq hR hw hz)
      have hpow := pow_le_pow_left₀ (le_of_lt (hKremainder e).1) (hKremainder_le e)
        (J + 1)
      calc
        ‖complexProfileJet word
            (fun x => T.entry (entries e) upper q R (additiveBSlowPoint S q w x) -
              radialSlowPartial (F.series entries degree) e J q w x) z‖ ≤
            Kremainder e ^ (J + 1) * (J.factorial : ℝ) *
              Real.rpow ‖(w : ℂ)‖
                ((radialJetWeight S.slow word : ℝ) - (J : ℝ)) := by
              have h' : ‖complexProfileJet word
                  (fun x => T.entry (entries e) upper q R (additiveBSlowPoint S (q : ℂ) (w : ℂ) x) -
                    additiveBSlowPartial T F.coefficient (entries e) J upper q R
                      (additiveBSlowPoint S (q : ℂ) (w : ℂ) x)) z‖ ≤
                  Kremainder e ^ (J + 1) * (J.factorial : ℝ) *
                    Real.rpow ‖(w : ℂ)‖
                      ((radialJetWeight S.slow word : ℝ) - (J : ℝ)) := h
              rw [hfun] at h'
              simpa only [hnorm] using h'
        _ ≤ constant ^ (J + 1) * (J.factorial : ℝ) *
              Real.rpow w ((radialJetWeight S.slow word : ℝ) - (J : ℝ)) := by
              rw [hnorm]
              apply mul_le_mul_of_nonneg_right
              · exact mul_le_mul_of_nonneg_right hpow (by positivity)
              · exact Real.rpow_nonneg hwpos.le _
  }
  refine ⟨C, rfl, rfl, rfl, ?_⟩
  intro q R e w z
  rfl

end Hilbert16.AdditiveB

