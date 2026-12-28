import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditiveB.Pending.ResidualEntryAnalytic
import Hilbert16.AdditiveB.Pending.ResidualEntryEstimates
import Hilbert16.AdditiveB.Pending.ResidualRadialPartial
import Hilbert16.AdditiveB.SlowParts
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalEntry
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
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.InfiniteRadialCoefficientJets
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.ZeroPositiveArguments
import Hilbert16.Blueprint.Elimination.InfinitePrimitives.ZeroProfileBox
import Hilbert16.Blueprint.Elimination.RadialPrimitives.Box
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialArguments
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfiles
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialSlowCoefficients
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialSlowPartial
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.Pending.UniformLimitAnalytic
/-! # Canonical infinite-anchor jets of the residual radial entries -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Filter
open scoped BigOperators Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private lemma zeroPositiveArguments_idem {S : SlowProfileList} {p : ℕ}
    (z : ComplexSpace (S.count + 1 + p)) :
    zeroPositiveArguments S (zeroPositiveArguments S z) = zeroPositiveArguments S z := by
  funext i
  simp only [zeroPositiveArguments]
  split_ifs <;> rfl

private lemma zeroPos_mem_box {S : SlowProfileList} {p length D : ℕ}
    {A : AdditiveSlowSeries S p length} {B : FormalSlowPrimitives A}
    (C : RadialSlowCoefficients A B D) {z : ComplexSpace (S.count + 1 + p)}
    (hz : z ∈ C.zeroProfileBox) (R : ℝ) :
    zeroPositiveArguments S z ∈ C.box R := by
  have h : zeroPositiveArguments S z ∈ C.box 1 := hz
  refine ⟨?_, h.2⟩
  have heq : (fun i : Fin (S.count + 1) => zeroPositiveArguments S z (Fin.castAdd p i) *
      (if 0 < additiveSlowWeight S i then (Real.rpow R (additiveSlowWeight S i : ℝ) : ℂ) else 1)) =
      (fun i : Fin (S.count + 1) => zeroPositiveArguments S z (Fin.castAdd p i) *
      (if 0 < additiveSlowWeight S i then (Real.rpow 1 (additiveSlowWeight S i : ℝ) : ℂ) else 1)) := by
    funext i
    by_cases hi : 0 < additiveSlowWeight S i
    · have : zeroPositiveArguments S z (Fin.castAdd p i) = 0 := by
        simp [zeroPositiveArguments, Fin.append_left, hi]
      simp [this]
    · simp [hi]
  rw [heq]; exact h.1

private def zeroCLM (S : SlowProfileList) (p : ℕ) :
    ComplexSpace (S.count + 1 + p) →L[ℂ] ComplexSpace (S.count + 1 + p) :=
  ContinuousLinearMap.pi fun i =>
    if 0 < Fin.append (additiveSlowWeight S) (fun _ : Fin p => 0) i then 0
    else ContinuousLinearMap.proj i

private lemma zeroCLM_apply {S : SlowProfileList} {p : ℕ} (z : ComplexSpace (S.count + 1 + p)) :
    zeroCLM S p z = zeroPositiveArguments S z := by
  funext i; simp only [zeroCLM, zeroPositiveArguments, ContinuousLinearMap.pi_apply]
  split_ifs <;> simp

private lemma continuous_zeroPositiveArguments {S : SlowProfileList} {p : ℕ} :
    Continuous (zeroPositiveArguments S (p := p)) := by
  rw [show zeroPositiveArguments S (p := p) = zeroCLM S p from
    funext fun z => (zeroCLM_apply z).symm]
  exact (zeroCLM S p).continuous

private lemma analyticAt_zeroPositiveArguments {S : SlowProfileList} {p : ℕ}
    (z : ComplexSpace (S.count + 1 + p)) :
    AnalyticAt ℂ (zeroPositiveArguments S (p := p)) z := by
  rw [show zeroPositiveArguments S (p := p) = zeroCLM S p from
    funext fun z => (zeroCLM_apply z).symm]
  exact (zeroCLM S p).analyticAt z

private lemma isOpen_radialProfileBox {S : SlowProfileList} {p : ℕ} (η : ComplexSpace p) (r σ R : ℝ) :
    IsOpen (radialProfileBox S η r σ R) := by
  have h1 : Continuous fun z : ComplexSpace (S.count + 1 + p) =>
      fun i : Fin (S.count + 1) => z (Fin.castAdd p i) *
        (if 0 < additiveSlowWeight S i then
          (Real.rpow R (additiveSlowWeight S i : ℝ) : ℂ) else 1) :=
    continuous_pi fun i => (continuous_apply _).mul continuous_const
  have h2 : Continuous fun z : ComplexSpace (S.count + 1 + p) =>
      (fun i : Fin p => z (Fin.natAdd (S.count + 1) i)) - η :=
    (continuous_pi fun i => continuous_apply _).sub continuous_const
  exact (isOpen_lt (continuous_norm.comp h1) continuous_const).inter
    (isOpen_lt (continuous_norm.comp h2) continuous_const)

private lemma isOpen_zeroProfileBox {S : SlowProfileList} {p length D : ℕ}
    {A : AdditiveSlowSeries S p length} {B : FormalSlowPrimitives A}
    (C : RadialSlowCoefficients A B D) : IsOpen C.zeroProfileBox := by
  change IsOpen {z | zeroPositiveArguments S z ∈ C.box 1}
  exact (isOpen_radialProfileBox A.parameterCenter C.profileRadius C.parameterRadius 1).preimage
    continuous_zeroPositiveArguments

private lemma mixedComplexProfileJetAnalytic {n : ℕ} {U : Set (ComplexSpace n)}
    {f : ComplexSpace n → ℂ} (hf : AnalyticOnNhd ℂ f U) :
    ∀ word : List (Fin n), AnalyticOnNhd ℂ (complexProfileJet word f) U := by
  intro word
  induction word with
  | nil => exact hf
  | cons i word ih =>
      have hderiv : AnalyticOnNhd ℂ (fderiv ℂ (complexProfileJet word f)) U := ih.fderiv
      exact (ContinuousLinearMap.apply ℂ ℂ (Pi.single i (1 : ℂ))).comp_analyticOnNhd hderiv

private lemma analyticOnNhd_jet_zeroPos {S : SlowProfileList} {p length D : ℕ}
    {A : AdditiveSlowSeries S p length} {B : FormalSlowPrimitives A}
    (C : RadialSlowCoefficients A B D) {R : ℝ} {f : ComplexSpace (S.count + 1 + p) → ℂ}
    (hf : AnalyticOnNhd ℂ f (C.box R)) (word : List (Fin (S.count + 1 + p))) :
    AnalyticOnNhd ℂ (fun z => complexProfileJet word f (zeroPositiveArguments S z)) C.zeroProfileBox := by
  intro z hz
  have hjet : AnalyticOnNhd ℂ (complexProfileJet word f) (C.box R) :=
    mixedComplexProfileJetAnalytic hf word
  have hmem : zeroPositiveArguments S z ∈ C.box R := zeroPos_mem_box C hz R
  exact (hjet (zeroPositiveArguments S z) hmem).comp (analyticAt_zeroPositiveArguments z)

private lemma analyticAt_append {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {m n : ℕ} {f : V → ComplexSpace m} {g : V → ComplexSpace n} {x : V}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun y => Fin.append (f y) (g y)) x := by
  apply AnalyticAt.pi
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [Fin.append_left] using (analyticAt_pi_iff.mp hf) j
  · simpa only [Fin.append_right] using (analyticAt_pi_iff.mp hg) j

private lemma radialArguments_mem_formalDomain {S : AdditiveBSpec}
    {T : AdditiveBResidualTransformation S} (F : AdditiveBFormalCoefficients T)
    {length : ℕ} (entries : Fin length → AdditiveBSlowEntry S) (degree : Fin length → ℚ)
    {B : FormalSlowPrimitives (F.series entries degree)} (D : ℕ)
    (C : RadialSlowCoefficients (F.series entries degree) B D)
    (hprofile : C.profileRadius ≤ F.profileRadius)
    (hparameter : C.parameterRadius ≤ F.ordinaryRadius)
    (q w R : ℝ) (hq : 0 < q) (hqw : q ≤ w) (hwR : w ≤ R)
    {z : ComplexSpace (S.slow.count + 1 + (1 + S.ordinaryDimension))} (hz : z ∈ C.box R) :
    radialArguments S.slow q w z ∈
      {x | ‖fun i : Fin (S.slow.count + 1) =>
          x (Fin.castAdd (1 + S.ordinaryDimension) i)‖ <
            (F.series entries degree).profileRadius ∧
        ‖(fun i : Fin (1 + S.ordinaryDimension) =>
          x (Fin.natAdd (S.slow.count + 1) i)) -
            (F.series entries degree).parameterCenter‖ <
              (F.series entries degree).parameterRadius} := by
  change ‖fun i : Fin (S.slow.count + 1) =>
      radialArguments S.slow q w z (Fin.castAdd (1 + S.ordinaryDimension) i)‖ <
        (F.series entries degree).profileRadius ∧
    ‖(fun i : Fin (1 + S.ordinaryDimension) =>
      radialArguments S.slow q w z (Fin.natAdd (S.slow.count + 1) i)) -
        (F.series entries degree).parameterCenter‖ <
          (F.series entries degree).parameterRadius
  simp only [radialArguments, Fin.append_left, Fin.append_right]
  rcases hz with ⟨hzprof, hzparam⟩
  have hwpos : 0 < w := lt_of_lt_of_le hq hqw
  let atW : ComplexSpace (S.slow.count + 1) := fun i =>
    radialProfiles S.slow q w (fun j => z (Fin.castAdd (1 + S.ordinaryDimension) j)) i
  let atR : ComplexSpace (S.slow.count + 1) := fun i =>
    z (Fin.castAdd (1 + S.ordinaryDimension) i) *
      (if 0 < additiveSlowWeight S.slow i then
        (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)
  have hcoord (i : Fin (S.slow.count + 1)) : ‖atW i‖ ≤ ‖atR i‖ := by
    change ‖z (Fin.castAdd (1 + S.ordinaryDimension) i) *
        (if 0 < additiveSlowWeight S.slow i then
          (Real.rpow w (additiveSlowWeight S.slow i : ℝ) : ℂ)
        else (Real.rpow (w / q) (additiveSlowWeight S.slow i : ℝ) : ℂ))‖ ≤
      ‖z (Fin.castAdd (1 + S.ordinaryDimension) i) *
        (if 0 < additiveSlowWeight S.slow i then
          (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ) else 1)‖
    by_cases hi : 0 < additiveSlowWeight S.slow i
    · have hweight : 0 ≤ (additiveSlowWeight S.slow i : ℝ) := by positivity
      have hpow : Real.rpow w (additiveSlowWeight S.slow i : ℝ) ≤
          Real.rpow R (additiveSlowWeight S.slow i : ℝ) :=
        Real.rpow_le_rpow (le_of_lt hwpos) hwR hweight
      have hwPow : 0 ≤ Real.rpow w (additiveSlowWeight S.slow i : ℝ) :=
        Real.rpow_nonneg (le_of_lt hwpos) _
      have hRPow : 0 ≤ Real.rpow R (additiveSlowWeight S.slow i : ℝ) :=
        Real.rpow_nonneg (by linarith [hwpos, hwR]) _
      have hmul :
          ‖z (Fin.castAdd (1 + S.ordinaryDimension) i) *
              (Real.rpow w (additiveSlowWeight S.slow i : ℝ) : ℂ)‖ ≤
            ‖z (Fin.castAdd (1 + S.ordinaryDimension) i) *
              (Real.rpow R (additiveSlowWeight S.slow i : ℝ) : ℂ)‖ := by
        rw [norm_mul, Complex.norm_of_nonneg hwPow, norm_mul, Complex.norm_of_nonneg hRPow]
        exact mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
      simpa [hi] using hmul
    · have hweightQ : additiveSlowWeight S.slow i ≤ 0 := le_of_not_gt hi
      have hweight : (additiveSlowWeight S.slow i : ℝ) ≤ 0 := by exact_mod_cast hweightQ
      have hbase : 1 ≤ w / q := (le_div_iff₀ hq).2 (by nlinarith [hqw])
      have hscale : Real.rpow (w / q) (additiveSlowWeight S.slow i : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hbase hweight
      have hscale0 : 0 ≤ Real.rpow (w / q) (additiveSlowWeight S.slow i : ℝ) :=
        Real.rpow_nonneg (by positivity) _
      have hmul :
          ‖z (Fin.castAdd (1 + S.ordinaryDimension) i) *
              (Real.rpow (w / q) (additiveSlowWeight S.slow i : ℝ) : ℂ)‖ ≤
            ‖z (Fin.castAdd (1 + S.ordinaryDimension) i) * (1 : ℂ)‖ := by
        rw [norm_mul, Complex.norm_of_nonneg hscale0, norm_mul, norm_one, mul_one]
        exact mul_le_of_le_one_right (norm_nonneg _) hscale
      simpa [hi] using hmul
  have hnorm : ‖atW‖ ≤ ‖atR‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg atR)).2
    intro i
    exact (hcoord i).trans (norm_le_pi_norm atR i)
  have hprof : ‖atW‖ < (F.series entries degree).profileRadius := by
    calc
      ‖atW‖ ≤ ‖atR‖ := hnorm
      _ < C.profileRadius := by simpa [atR] using hzprof
      _ ≤ F.profileRadius := hprofile
      _ < 4 * F.profileRadius := by nlinarith [F.profileRadius_positive]
      _ = (F.series entries degree).profileRadius := by simp [AdditiveBFormalCoefficients.series]
  have hparam : ‖(fun i : Fin (1 + S.ordinaryDimension) =>
      z (Fin.natAdd (S.slow.count + 1) i)) -
      (F.series entries degree).parameterCenter‖ <
      (F.series entries degree).parameterRadius := by
    calc
      ‖(fun i : Fin (1 + S.ordinaryDimension) => z (Fin.natAdd (S.slow.count + 1) i)) -
          (F.series entries degree).parameterCenter‖ < C.parameterRadius := by
        simpa [AdditiveBFormalCoefficients.series] using hzparam
      _ ≤ F.ordinaryRadius := hparameter
      _ < 4 * F.ordinaryRadius := by nlinarith [F.ordinaryRadius_positive]
      _ = (F.series entries degree).parameterRadius := by simp [AdditiveBFormalCoefficients.series]
  exact ⟨by simpa [atW] using hprof, hparam⟩

private lemma analyticAt_radialArguments {S : AdditiveBSpec} (q w : ℝ)
    (z : ComplexSpace (S.slow.count + 1 + (1 + S.ordinaryDimension))) :
    AnalyticAt ℂ (fun z => radialArguments S.slow q w z) z := by
  have hleft : AnalyticAt ℂ
      (fun z => radialProfiles S.slow q w
        (fun i => z (Fin.castAdd (1 + S.ordinaryDimension) i))) z := by
    apply AnalyticAt.pi
    intro i
    have hcoord : AnalyticAt ℂ (fun z => z (Fin.castAdd (1 + S.ordinaryDimension) i)) z := by
      exact (analyticAt_pi_iff.mp (analyticAt_id : AnalyticAt ℂ
        (fun z : ComplexSpace (S.slow.count + 1 + (1 + S.ordinaryDimension)) => z) z))
        (Fin.castAdd (1 + S.ordinaryDimension) i)
    by_cases hi : 0 < additiveSlowWeight S.slow i
    · simp only [radialProfiles, hi]
      exact hcoord.mul analyticAt_const
    · simp only [radialProfiles, hi]
      exact hcoord.mul analyticAt_const
  have hright : AnalyticAt ℂ
      (fun z => fun i : Fin (1 + S.ordinaryDimension) =>
        z (Fin.natAdd (S.slow.count + 1) i)) z := by
    apply AnalyticAt.pi
    intro i
    exact (analyticAt_pi_iff.mp (analyticAt_id : AnalyticAt ℂ
      (fun z : ComplexSpace (S.slow.count + 1 + (1 + S.ordinaryDimension)) => z) z))
      (Fin.natAdd (S.slow.count + 1) i)
  simpa only [radialArguments] using analyticAt_append hleft hright

private lemma analyticOnNhd_radialSlowPartial_formal {S : AdditiveBSpec}
    {T : AdditiveBResidualTransformation S} (F : AdditiveBFormalCoefficients T)
    {length : ℕ} (entries : Fin length → AdditiveBSlowEntry S) (degree : Fin length → ℚ)
    {B : FormalSlowPrimitives (F.series entries degree)} (D : ℕ)
    (C : RadialSlowCoefficients (F.series entries degree) B D)
    (hprofile : C.profileRadius ≤ F.profileRadius)
    (hparameter : C.parameterRadius ≤ F.ordinaryRadius)
    (e : Fin length) (J : ℕ) {q w R : ℝ} (hq : 0 < q) (hqw : q ≤ w)
    (hwR : w ≤ R) :
    AnalyticOnNhd ℂ (radialSlowPartial (F.series entries degree) e J q w) (C.box R) := by
  intro z hz
  unfold radialSlowPartial
  apply Finset.analyticAt_fun_sum
  intro j hj
  have hmem := radialArguments_mem_formalDomain F entries degree D C hprofile hparameter
    q w R hq hqw hwR hz
  have hcoef := (F.series entries degree).analytic e j (radialArguments S.slow q w z) hmem
  exact analyticAt_const.mul (hcoef.comp (analyticAt_radialArguments q w z))

private lemma complexProfileJet_sub_on {m : ℕ} {U : Set (ComplexSpace m)}
    (hU : IsOpen U) {f g : ComplexSpace m → ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U) :
    ∀ (word : List (Fin m)) (z : ComplexSpace m), z ∈ U →
      complexProfileJet word (fun y => f y - g y) z =
        complexProfileJet word f z - complexProfileJet word g z := by
  intro word
  induction word with
  | nil => intro z hz; rfl
  | cons i word ih =>
      intro z hz
      have hEq : (fun y => complexProfileJet word (fun x => f x - g x) y) =ᶠ[𝓝 z]
          (fun y => complexProfileJet word f y - complexProfileJet word g y) := by
        filter_upwards [hU.mem_nhds hz] with y hy
        exact ih y hy
      have hdf : DifferentiableAt ℂ (complexProfileJet word f) z :=
        (mixedComplexProfileJetAnalytic hf word z hz).differentiableAt
      have hdg : DifferentiableAt ℂ (complexProfileJet word g) z :=
        (mixedComplexProfileJetAnalytic hg word z hz).differentiableAt
      change fderiv ℂ (complexProfileJet word (fun x => f x - g x)) z (Pi.single i 1) = _
      rw [hEq.fderiv_eq]
      change fderiv ℂ (complexProfileJet word f - complexProfileJet word g) z
        (Pi.single i 1) = _
      rw [fderiv_sub hdf hdg]
      rfl

private def dyadicAnchor (q w : ℝ) (n : ℕ) : ℝ :=
  (2 : ℝ) ^ n * (4 * q + w)

private lemma dyadicAnchor_pos {q w : ℝ} (hq : 0 < q) (hqw : q ≤ w) (n : ℕ) :
    0 < dyadicAnchor q w n := by
  have : 0 < 4 * q + w := by linarith
  dsimp [dyadicAnchor]
  positivity

private lemma dyadicAnchor_succ (q w : ℝ) (n : ℕ) :
    dyadicAnchor q w (n + 1) = 2 * dyadicAnchor q w n := by
  dsimp [dyadicAnchor]
  rw [pow_succ]
  ring

private lemma dyadicAnchor_le_succ (q w : ℝ) (hq : 0 ≤ q) (hw : 0 ≤ w) (n : ℕ) :
    dyadicAnchor q w n ≤ dyadicAnchor q w (n + 1) := by
  rw [dyadicAnchor_succ]
  have : 0 ≤ dyadicAnchor q w n := by
    dsimp [dyadicAnchor]
    positivity
  linarith

private lemma dyadicAnchor_succ_le_two_mul (q w : ℝ) (n : ℕ) :
    dyadicAnchor q w (n + 1) ≤ 2 * dyadicAnchor q w n := by
  rw [dyadicAnchor_succ]

private lemma four_mul_lt_dyadicAnchor {q w : ℝ} (hq : 0 < q) (hw : 0 < w) (n : ℕ) :
    4 * q < dyadicAnchor q w n := by
  have h0 : 4 * q < 4 * q + w := by linarith
  have h1 : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have h2 : 4 * q + w ≤ (4 * q + w) * (2 : ℝ) ^ n := by
    calc 4 * q + w = (4 * q + w) * 1 := (mul_one _).symm
      _ ≤ (4 * q + w) * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_left h1 (by linarith)
  dsimp [dyadicAnchor]
  linarith

private lemma mem_Icc_dyadicAnchor {q w : ℝ} (hq : 0 < q) (hqw : q ≤ w) (n : ℕ) :
    w ∈ Icc q (dyadicAnchor q w n) := by
  refine ⟨hqw, ?_⟩
  have h0 : w ≤ 4 * q + w := by linarith
  have h1 : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have h2 : 4 * q + w ≤ (4 * q + w) * (2 : ℝ) ^ n := by
    calc 4 * q + w = (4 * q + w) * 1 := (mul_one _).symm
      _ ≤ (4 * q + w) * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_left h1 (by linarith)
  dsimp [dyadicAnchor]
  linarith

private def infiniteStep {S : SlowProfileList} {p length D : ℕ}
    {A : AdditiveSlowSeries S p length} {B : FormalSlowPrimitives A}
    (C : RadialSlowCoefficients A B D) (q : ℝ) (e : Fin length)
    (word : List (Fin (S.count + 1 + p))) (w : ℝ)
    (z : ComplexSpace (S.count + 1 + p)) (n : ℕ) : ℂ :=
  complexProfileJet word (C.coefficient q (dyadicAnchor q w (n + 1)) e w) (zeroPositiveArguments S z) -
  complexProfileJet word (C.coefficient q (dyadicAnchor q w n) e w) (zeroPositiveArguments S z)

private def infiniteValue {S : SlowProfileList} {p length D : ℕ}
    {A : AdditiveSlowSeries S p length} {B : FormalSlowPrimitives A}
    (C : RadialSlowCoefficients A B D) (q : ℝ) (e : Fin length)
    (word : List (Fin (S.count + 1 + p))) (w : ℝ)
    (z : ComplexSpace (S.count + 1 + p)) : ℂ :=
  complexProfileJet word (C.coefficient q (dyadicAnchor q w 0) e w) (zeroPositiveArguments S z) +
  ∑' n : ℕ, infiniteStep C q e word w z n

private lemma sum_infiniteStep_eq {S : SlowProfileList} {p length D : ℕ}
    {A : AdditiveSlowSeries S p length} {B : FormalSlowPrimitives A}
    (C : RadialSlowCoefficients A B D) (q : ℝ) (e : Fin length)
    (word : List (Fin (S.count + 1 + p))) (w : ℝ)
    (z : ComplexSpace (S.count + 1 + p)) (N : ℕ) :
    complexProfileJet word (C.coefficient q (dyadicAnchor q w 0) e w) (zeroPositiveArguments S z) +
      ∑ n ∈ Finset.range N, infiniteStep C q e word w z n =
    complexProfileJet word (C.coefficient q (dyadicAnchor q w N) e w) (zeroPositiveArguments S z) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih]
      simp [infiniteStep]

private lemma infiniteValue_independent {S : SlowProfileList} {p length D : ℕ}
    {A : AdditiveSlowSeries S p length} {B : FormalSlowPrimitives A}
    (C : RadialSlowCoefficients A B D) (q : ℝ) (e : Fin length)
    (word : List (Fin (S.count + 1 + p))) (w : ℝ)
    (z : ComplexSpace (S.count + 1 + p)) :
    infiniteValue C q e word w z = infiniteValue C q e word w (zeroPositiveArguments S z) := by
  dsimp [infiniteValue, infiniteStep]
  rw [zeroPositiveArguments_idem]

private noncomputable def K_neighbor {S : AdditiveBSpec}
    {T : AdditiveBResidualTransformation S}
    (F : AdditiveBFormalCoefficients T) (entry : AdditiveBSlowEntry S) (D : ℕ) : ℝ :=
  Classical.choose ((residual_entry_estimates F entry D).2.2)

private noncomputable def c_neighbor {S : AdditiveBSpec}
    {T : AdditiveBResidualTransformation S}
    (F : AdditiveBFormalCoefficients T) (entry : AdditiveBSlowEntry S) (D : ℕ) : ℝ :=
  Classical.choose (Classical.choose_spec ((residual_entry_estimates F entry D).2.2))

private lemma K_neighbor_pos {S : AdditiveBSpec}
    {T : AdditiveBResidualTransformation S}
    (F : AdditiveBFormalCoefficients T) (entry : AdditiveBSlowEntry S) (D : ℕ) :
    0 < K_neighbor F entry D :=
  (Classical.choose_spec
    (Classical.choose_spec ((residual_entry_estimates F entry D).2.2))).1

private lemma c_neighbor_pos {S : AdditiveBSpec}
    {T : AdditiveBResidualTransformation S}
    (F : AdditiveBFormalCoefficients T) (entry : AdditiveBSlowEntry S) (D : ℕ) :
    0 < c_neighbor F entry D :=
  (Classical.choose_spec
    (Classical.choose_spec ((residual_entry_estimates F entry D).2.2))).2.1

private lemma neighbor_bound {S : AdditiveBSpec}
    {T : AdditiveBResidualTransformation S}
    (F : AdditiveBFormalCoefficients T) (entry : AdditiveBSlowEntry S) (D : ℕ)
    (upper' : Bool) (q R R' w : ℝ)
    (z : ComplexSpace (S.slow.count + 1 + (1 + S.ordinaryDimension)))
    (word : List (Fin (S.slow.count + 1 + (1 + S.ordinaryDimension))))
    (hq : T.geometry.threshold < q) (hR : 4 * q < R) (hRR' : R ≤ R') (hR'2R : R' ≤ 2 * R)
    (hw : w ∈ Icc q R) (hword : word.length ≤ D)
    (hz : z ∈ radialProfileBox S.slow (additiveBSlowCenter S)
      F.profileRadius F.ordinaryRadius R') :
    ‖complexProfileJet word (fun a =>
      T.entry entry upper' q R (additiveBSlowPoint S q w a) -
        T.entry entry upper' q R' (additiveBSlowPoint S q w a)) z‖ ≤
      K_neighbor F entry D * Real.exp (-c_neighbor F entry D * R) :=
  (Classical.choose_spec
    (Classical.choose_spec ((residual_entry_estimates F entry D).2.2))).2.2
    upper' q R R' w z word hq hR hRR' hR'2R hw hword hz

private lemma zeroPos_mem_formalBox {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    (F : AdditiveBFormalCoefficients T) {length : ℕ}
    (entries : Fin length → AdditiveBSlowEntry S) (degree : Fin length → ℚ)
    (B : FormalSlowPrimitives (F.series entries degree)) (D : ℕ)
    (C : RadialSlowCoefficients (F.series entries degree) B D)
    (hprofile : C.profileRadius ≤ F.profileRadius)
    (hparameter : C.parameterRadius ≤ F.ordinaryRadius)
    {z : ComplexSpace (S.slow.count + 1 + (1 + S.ordinaryDimension))}
    (hz : z ∈ C.zeroProfileBox) (R : ℝ) :
    zeroPositiveArguments S.slow z ∈ radialProfileBox S.slow (additiveBSlowCenter S)
      F.profileRadius F.ordinaryRadius R := by
  have h := zeroPos_mem_box C hz R
  simp only [RadialSlowCoefficients.box, AdditiveBFormalCoefficients.series] at h
  rcases h with ⟨hp, hη⟩
  exact ⟨lt_of_lt_of_le hp hprofile, lt_of_lt_of_le hη hparameter⟩

private lemma dyadicAnchor_ge_base_add {q w : ℝ} (hq : 1 < q) (hqw : q ≤ w)
    (n : ℕ) : 5 * q + n ≤ dyadicAnchor q w n := by
  have hpowNat : n + 1 ≤ 2 ^ n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
        rw [pow_succ]
        omega
  have hpow : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast hpowNat
  have hbase : 5 * q ≤ 4 * q + w := by linarith
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  calc
    5 * q + n ≤ 5 * q * ((n : ℝ) + 1) := by nlinarith [hq]
    _ ≤ (4 * q + w) * (2 : ℝ) ^ n :=
      mul_le_mul hbase hpow (by positivity) (by linarith [hbase])
    _ = dyadicAnchor q w n := by dsimp [dyadicAnchor]; ring

private lemma nat_succ_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [pow_succ]
      omega

private lemma exists_dyadicAnchor_Icc {q w R : ℝ} (hq : 1 < q)
    (hqw : q ≤ w) (hR : 4 * q < R) (hwR : w ≤ R) :
    ∃ n : ℕ, R ≤ dyadicAnchor q w n ∧ dyadicAnchor q w n ≤ 2 * R := by
  classical
  let A : ℕ → ℝ := fun n => dyadicAnchor q w n
  have hbase : 0 < 4 * q + w := by linarith
  have hpow : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hAtop : Tendsto A atTop atTop := by
    have hmul : Tendsto (fun n : ℕ => (2 : ℝ) ^ n * (4 * q + w)) atTop atTop :=
      Tendsto.atTop_mul_const hbase hpow
    simpa [A, dyadicAnchor, mul_comm] using hmul
  have hexists : ∃ n : ℕ, R ≤ A n := by
    rcases (hAtop.eventually_ge_atTop R).exists with ⟨n, hn⟩
    exact ⟨n, hn⟩
  let n := Nat.find hexists
  have hnlow : R ≤ A n := Nat.find_spec hexists
  have hA0 : A 0 < 2 * R := by
    dsimp [A, dyadicAnchor]
    rw [pow_zero, one_mul]
    calc
      4 * q + w < R + R := add_lt_add_of_lt_of_le hR hwR
      _ = 2 * R := by ring
  by_cases hn0 : n = 0
  · have hfind0 : Nat.find hexists = 0 := by simpa [n] using hn0
    have hlow0 : R ≤ dyadicAnchor q w 0 := by simpa [A, n, hfind0] using hnlow
    exact ⟨0, hlow0, le_of_lt hA0⟩
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
    have hnot : ¬ R ≤ A (n - 1) :=
      Nat.find_min hexists (Nat.sub_lt hnpos (by omega))
    have hprev : A (n - 1) < R := lt_of_not_ge hnot
    have hsucc : A n = 2 * A (n - 1) := by
      have h1n : 1 ≤ n := by omega
      have hindex : n - 1 + 1 = n := Nat.sub_add_cancel h1n
      calc
        A n = dyadicAnchor q w (n - 1 + 1) := by simp [A, hindex]
        _ = 2 * dyadicAnchor q w (n - 1) := dyadicAnchor_succ q w (n - 1)
        _ = 2 * A (n - 1) := by rfl
    refine ⟨n, hnlow, ?_⟩
    change A n ≤ 2 * R
    rw [hsucc]
    exact mul_le_mul_of_nonneg_left hprev.le (by norm_num)

private lemma exp_anchor_majorant_summable (q K c : ℝ) (hc : 0 < c) :
    Summable (fun n : ℕ => K * Real.exp (-c * (5 * q + n))) := by
  have hr : 0 < Real.exp (-c) := Real.exp_pos _
  have hr1 : Real.exp (-c) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have heq (n : ℕ) : K * Real.exp (-c * (5 * q + n)) =
      (K * Real.exp (-c * (5 * q))) * Real.exp (-c) ^ n := by
    rw [show -c * (5 * q + (n : ℝ)) = -c * (5 * q) + (n : ℝ) * (-c) by ring,
      Real.exp_add, ← Real.exp_nat_mul]
    ring
  have hs : Summable (fun n : ℕ => Real.exp (-c) ^ n) :=
    summable_geometric_of_lt_one hr.le hr1
  convert hs.mul_left (K * Real.exp (-c * (5 * q))) using 1
  ext n
  exact heq n

private lemma infiniteStep_anchor_bound {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    (F : AdditiveBFormalCoefficients T) {length : ℕ}
    (entries : Fin length → AdditiveBSlowEntry S) (degree : Fin length → ℚ)
    (B : FormalSlowPrimitives (F.series entries degree)) (D : ℕ)
    (C : RadialSlowCoefficients (F.series entries degree) B D)
    (upper : Bool)
    (hthreshold : C.threshold = T.geometry.threshold)
    (hprofile : C.profileRadius ≤ F.profileRadius)
    (hparameter : C.parameterRadius ≤ F.ordinaryRadius)
    (hcoefficient : ∀ q R e w z, C.coefficient q R e w z =
      T.entry (entries e) upper q R (additiveBSlowPoint S q w z))
    (q : ℝ) (e : Fin length) (word : List (Fin (S.slow.count + 1 + (1 + S.ordinaryDimension))))
    (w : ℝ) (z : ComplexSpace (S.slow.count + 1 + (1 + S.ordinaryDimension))) (n : ℕ)
    (hq : C.threshold < q) (hqw : q ≤ w) (hword : word.length ≤ D)
    (hz : z ∈ C.zeroProfileBox) :
    ‖infiniteStep C q e word w z n‖ ≤
      K_neighbor F (entries e) D *
        Real.exp (-c_neighbor F (entries e) D * dyadicAnchor q w n) := by
  have hq1 : 1 < q := lt_trans C.threshold_large hq
  have hqpos : 0 < q := lt_trans zero_lt_one hq1
  have hwpos : 0 < w := lt_of_lt_of_le hqpos hqw
  have hqL : T.geometry.threshold < q := by simpa [hthreshold] using hq
  let R := dyadicAnchor q w n
  let R' := dyadicAnchor q w (n + 1)
  have hR : 4 * q < R := by
    dsimp [R]
    exact four_mul_lt_dyadicAnchor hqpos hwpos n
  have hRR : R ≤ R' := by
    dsimp [R, R']
    exact dyadicAnchor_le_succ q w hqpos.le hwpos.le n
  have hR'2 : R' ≤ 2 * R := by
    dsimp [R, R']
    exact dyadicAnchor_succ_le_two_mul q w n
  have hR' : 4 * q < R' := hR.trans_le hRR
  have hwR : w ∈ Icc q R := by
    dsimp [R]
    exact mem_Icc_dyadicAnchor hqpos hqw n
  have hwR' : w ∈ Icc q R' := ⟨hqw, le_trans hwR.2 hRR⟩
  have hzR : zeroPositiveArguments S.slow z ∈ C.box R := zeroPos_mem_box C hz R
  have hzR' : zeroPositiveArguments S.slow z ∈ C.box R' := zeroPos_mem_box C hz R'
  have hU : IsOpen (C.box R ∩ C.box R') := by
    change IsOpen (radialProfileBox S.slow (F.series entries degree).parameterCenter
      C.profileRadius C.parameterRadius R ∩
      radialProfileBox S.slow (F.series entries degree).parameterCenter
      C.profileRadius C.parameterRadius R')
    exact (isOpen_radialProfileBox (S := S.slow) (p := (1 + S.ordinaryDimension))
      (F.series entries degree).parameterCenter
      C.profileRadius C.parameterRadius R).inter
      (isOpen_radialProfileBox (S := S.slow) (p := (1 + S.ordinaryDimension))
        (F.series entries degree).parameterCenter
        C.profileRadius C.parameterRadius R')
  have hfR : AnalyticOnNhd ℂ (C.coefficient q R e w) (C.box R) :=
    C.analytic q R e w hq hR hwR
  have hfR' : AnalyticOnNhd ℂ (C.coefficient q R' e w) (C.box R') :=
    C.analytic q R' e w hq hR' hwR'
  have hfR'' : AnalyticOnNhd ℂ (C.coefficient q R e w) (C.box R ∩ C.box R') :=
    hfR.mono (by intro y hy; exact hy.1)
  have hfR''' : AnalyticOnNhd ℂ (C.coefficient q R' e w) (C.box R ∩ C.box R') :=
    hfR'.mono (by intro y hy; exact hy.2)
  have hzU : zeroPositiveArguments S.slow z ∈ C.box R ∩ C.box R' := ⟨hzR, hzR'⟩
  have hjet := complexProfileJet_sub_on hU hfR'' hfR''' word
    (zeroPositiveArguments S.slow z) hzU
  have hlow : (fun a => C.coefficient q R e w a) =
      (fun a => T.entry (entries e) upper q R (additiveBSlowPoint S q w a)) := by
    funext a
    exact hcoefficient q R e w a
  have hhigh : (fun a => C.coefficient q R' e w a) =
      (fun a => T.entry (entries e) upper q R' (additiveBSlowPoint S q w a)) := by
    funext a
    exact hcoefficient q R' e w a
  have hdiff : (fun a => C.coefficient q R e w a - C.coefficient q R' e w a) =
      (fun a => T.entry (entries e) upper q R (additiveBSlowPoint S q w a) -
        T.entry (entries e) upper q R' (additiveBSlowPoint S q w a)) := by
    funext a
    rw [hcoefficient, hcoefficient]
  have hjet' : complexProfileJet word
      (fun a => C.coefficient q R e w a - C.coefficient q R' e w a)
      (zeroPositiveArguments S.slow z) =
      complexProfileJet word
        (fun a => T.entry (entries e) upper q R (additiveBSlowPoint S q w a) -
          T.entry (entries e) upper q R' (additiveBSlowPoint S q w a))
        (zeroPositiveArguments S.slow z) := by rw [hdiff]
  have hneigh := neighbor_bound F (entries e) D upper q R R' w
    (zeroPositiveArguments S.slow z) word hqL hR hRR hR'2 hwR hword
    (zeroPos_mem_formalBox F entries degree B D C hprofile hparameter hz R')
  change ‖complexProfileJet word (C.coefficient q R' e w)
      (zeroPositiveArguments S.slow z) -
    complexProfileJet word (C.coefficient q R e w)
      (zeroPositiveArguments S.slow z)‖ ≤ _
  calc
    ‖complexProfileJet word (C.coefficient q R' e w) (zeroPositiveArguments S.slow z) -
        complexProfileJet word (C.coefficient q R e w) (zeroPositiveArguments S.slow z)‖ =
      ‖complexProfileJet word (C.coefficient q R e w) (zeroPositiveArguments S.slow z) -
        complexProfileJet word (C.coefficient q R' e w) (zeroPositiveArguments S.slow z)‖ := by
      rw [norm_sub_rev]
    _ = ‖complexProfileJet word
          (fun a => C.coefficient q R e w a - C.coefficient q R' e w a)
          (zeroPositiveArguments S.slow z)‖ := by rw [← hjet]
    _ = ‖complexProfileJet word
          (fun a => T.entry (entries e) upper q R (additiveBSlowPoint S q w a) -
            T.entry (entries e) upper q R' (additiveBSlowPoint S q w a))
          (zeroPositiveArguments S.slow z)‖ := by rw [hjet']
    _ ≤ K_neighbor F (entries e) D * Real.exp (-c_neighbor F (entries e) D * R) := hneigh
    _ = K_neighbor F (entries e) D *
          Real.exp (-c_neighbor F (entries e) D * dyadicAnchor q w n) := by simp [R]

private lemma infiniteStep_bound {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    (F : AdditiveBFormalCoefficients T) {length : ℕ}
    (entries : Fin length → AdditiveBSlowEntry S) (degree : Fin length → ℚ)
    (B : FormalSlowPrimitives (F.series entries degree)) (D : ℕ)
    (C : RadialSlowCoefficients (F.series entries degree) B D) (upper : Bool)
    (hthreshold : C.threshold = T.geometry.threshold)
    (hprofile : C.profileRadius ≤ F.profileRadius)
    (hparameter : C.parameterRadius ≤ F.ordinaryRadius)
    (hcoefficient : ∀ q R e w z, C.coefficient q R e w z =
      T.entry (entries e) upper q R (additiveBSlowPoint S q w z))
    (q : ℝ) (e : Fin length) (word : List (Fin (S.slow.count + 1 + (1 + S.ordinaryDimension))))
    (w : ℝ) (z : ComplexSpace (S.slow.count + 1 + (1 + S.ordinaryDimension))) (n : ℕ)
    (hq : C.threshold < q) (hqw : q ≤ w) (hword : word.length ≤ D)
    (hz : z ∈ C.zeroProfileBox) :
    ‖infiniteStep C q e word w z n‖ ≤
      K_neighbor F (entries e) D *
        Real.exp (-c_neighbor F (entries e) D * (5 * q + n)) := by
  have hq1 : 1 < q := lt_trans C.threshold_large hq
  have hgrowth := dyadicAnchor_ge_base_add (n := n) hq1 hqw
  have hanchor := infiniteStep_anchor_bound F entries degree B D C upper hthreshold hprofile
    hparameter hcoefficient q e word w z n hq hqw hword hz
  calc
    ‖infiniteStep C q e word w z n‖ ≤ K_neighbor F (entries e) D *
        Real.exp (-c_neighbor F (entries e) D * dyadicAnchor q w n) := hanchor
    _ ≤ K_neighbor F (entries e) D *
        Real.exp (-c_neighbor F (entries e) D * (5 * q + n)) := by
      apply mul_le_mul_of_nonneg_left _ (K_neighbor_pos F (entries e) D).le
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left hgrowth (by linarith [c_neighbor_pos F (entries e) D])

private lemma infiniteAnchor_tendstoUniformlyOn {S : AdditiveBSpec}
    {T : AdditiveBResidualTransformation S} (F : AdditiveBFormalCoefficients T)
    {length : ℕ} (entries : Fin length → AdditiveBSlowEntry S) (degree : Fin length → ℚ)
    (B : FormalSlowPrimitives (F.series entries degree)) (D : ℕ)
    (C : RadialSlowCoefficients (F.series entries degree) B D) (upper : Bool)
    (hthreshold : C.threshold = T.geometry.threshold)
    (hprofile : C.profileRadius ≤ F.profileRadius)
    (hparameter : C.parameterRadius ≤ F.ordinaryRadius)
    (hcoefficient : ∀ q R e w z, C.coefficient q R e w z =
      T.entry (entries e) upper q R (additiveBSlowPoint S q w z))
    (q : ℝ) (e : Fin length) (word : List (Fin (S.slow.count + 1 + (1 + S.ordinaryDimension))))
    (hq : C.threshold < q) (hword : word.length ≤ D) :
    TendstoUniformlyOn
      (fun (N : ℕ) (wz : ℝ × ComplexSpace (S.slow.count + 1 + (1 + S.ordinaryDimension))) =>
        complexProfileJet word (C.coefficient q (dyadicAnchor q wz.1 N) e wz.1)
          (zeroPositiveArguments S.slow wz.2))
      (fun wz => infiniteValue C q e word wz.1 wz.2) atTop
      (Ici q ×ˢ C.zeroProfileBox) := by
  let step : ℕ → (ℝ × ComplexSpace (S.slow.count + 1 + (1 + S.ordinaryDimension))) → ℂ :=
    fun n wz => infiniteStep C q e word wz.1 wz.2 n
  let majorant : ℕ → ℝ := fun n => K_neighbor F (entries e) D *
    Real.exp (-c_neighbor F (entries e) D * (5 * q + n))
  have hsum : Summable majorant := by
    exact exp_anchor_majorant_summable q (K_neighbor F (entries e) D)
      (c_neighbor F (entries e) D) (c_neighbor_pos F (entries e) D)
  have hbound : ∀ n wz, wz ∈ Ici q ×ˢ C.zeroProfileBox → ‖step n wz‖ ≤ majorant n := by
    intro n wz hwz
    rcases hwz with ⟨hw, hz⟩
    exact infiniteStep_bound F entries degree B D C upper hthreshold hprofile hparameter
      hcoefficient q e word wz.1 wz.2 n hq hw hword hz
  have hsteps := tendstoUniformlyOn_tsum_nat hsum hbound
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hclose := Metric.tendstoUniformlyOn_iff.mp hsteps ε hε
  filter_upwards [hclose] with N hN
  intro wz hwz
  have htel := sum_infiniteStep_eq C q e word wz.1 wz.2 N
  have hpoint := hN wz hwz
  rw [dist_eq_norm] at hpoint ⊢
  rw [infiniteValue, ← htel]
  simpa only [step, add_sub_add_left_eq_sub, norm_sub_rev] using hpoint

private lemma exp_geometric_majorant (K c R : ℝ) (hc : 0 < c) :
    Summable (fun j : ℕ => K * Real.exp (-c * R) * Real.exp (-c) ^ j) ∧
      ∑' j : ℕ, K * Real.exp (-c * R) * Real.exp (-c) ^ j =
        K * Real.exp (-c * R) * (1 - Real.exp (-c))⁻¹ := by
  have hr : 0 ≤ Real.exp (-c) := (Real.exp_pos _).le
  have hr1 : Real.exp (-c) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have hgeo : Summable (fun j : ℕ => Real.exp (-c) ^ j) :=
    summable_geometric_of_lt_one hr hr1
  refine ⟨hgeo.mul_left (K * Real.exp (-c * R)), ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr hr1]

private lemma infiniteValue_tail_bound {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    (F : AdditiveBFormalCoefficients T) {length : ℕ}
    (entries : Fin length → AdditiveBSlowEntry S) (degree : Fin length → ℚ)
    (B : FormalSlowPrimitives (F.series entries degree)) (D : ℕ)
    (C : RadialSlowCoefficients (F.series entries degree) B D) (upper : Bool)
    (hthreshold : C.threshold = T.geometry.threshold)
    (hprofile : C.profileRadius ≤ F.profileRadius)
    (hparameter : C.parameterRadius ≤ F.ordinaryRadius)
    (hcoefficient : ∀ q R e w z, C.coefficient q R e w z =
      T.entry (entries e) upper q R (additiveBSlowPoint S q w z))
    (q : ℝ) (e : Fin length) (word : List (Fin (S.slow.count + 1 + (1 + S.ordinaryDimension))))
    (w : ℝ) (z : ComplexSpace (S.slow.count + 1 + (1 + S.ordinaryDimension)))
    (n : ℕ) (hq : C.threshold < q) (hqw : q ≤ w)
    (hword : word.length ≤ D) (hz : z ∈ C.zeroProfileBox)
    {R : ℝ} (hR : 4 * q < R) (hRn : R ≤ dyadicAnchor q w n) :
    ‖infiniteValue C q e word w z -
      complexProfileJet word (C.coefficient q (dyadicAnchor q w n) e w)
        (zeroPositiveArguments S.slow z)‖ ≤
      K_neighbor F (entries e) D * Real.exp (-c_neighbor F (entries e) D * R) *
        (1 - Real.exp (-c_neighbor F (entries e) D))⁻¹ := by
  let step : ℕ → ℂ := fun k => infiniteStep C q e word w z k
  let majorant : ℕ → ℝ := fun k => K_neighbor F (entries e) D *
    Real.exp (-c_neighbor F (entries e) D * (5 * q + k))
  let tail : ℕ → ℂ := fun j => step (j + n)
  let tailMajorant : ℕ → ℝ := fun j =>
    K_neighbor F (entries e) D * Real.exp (-c_neighbor F (entries e) D * R) *
      Real.exp (-c_neighbor F (entries e) D) ^ j
  have hc : 0 < c_neighbor F (entries e) D := c_neighbor_pos F (entries e) D
  have hK : 0 < K_neighbor F (entries e) D := K_neighbor_pos F (entries e) D
  have hq1 : 1 < q := lt_trans C.threshold_large hq
  have hRlarge : 1 < R := by linarith [hR, hq1]
  have hstepSummable : Summable step := by
    apply Summable.of_norm_bounded
      (exp_anchor_majorant_summable q (K_neighbor F (entries e) D)
        (c_neighbor F (entries e) D) hc)
    intro k
    exact infiniteStep_bound F entries degree B D C upper hthreshold hprofile hparameter
      hcoefficient q e word w z k hq hqw hword hz
  have hpow (j : ℕ) : (j : ℝ) + 1 ≤ (2 : ℝ) ^ j := by
    exact_mod_cast nat_succ_le_two_pow j
  have hDrepr (j : ℕ) : dyadicAnchor q w (j + n) =
      dyadicAnchor q w n * (2 : ℝ) ^ j := by
    dsimp [dyadicAnchor]
    rw [Nat.add_comm j n, pow_add]
    ring
  have hDlower (j : ℕ) : R + j ≤ dyadicAnchor q w (j + n) := by
    have hDn1 : 1 ≤ dyadicAnchor q w n := le_trans (by linarith [hRlarge]) hRn
    have hj : (j : ℝ) ≤ dyadicAnchor q w n * j := by
      calc
        (j : ℝ) = 1 * j := by ring
        _ ≤ dyadicAnchor q w n * j :=
          mul_le_mul_of_nonneg_right hDn1 (Nat.cast_nonneg _)
    calc
      R + j ≤ dyadicAnchor q w n + dyadicAnchor q w n * j := add_le_add hRn hj
      _ = dyadicAnchor q w n * ((j : ℝ) + 1) := by ring
      _ ≤ dyadicAnchor q w n * (2 : ℝ) ^ j :=
        mul_le_mul_of_nonneg_left (hpow j) (by linarith [hDn1])
      _ = dyadicAnchor q w (j + n) := (hDrepr j).symm
  have htailBound : ∀ j, ‖tail j‖ ≤ tailMajorant j := by
    intro j
    have hanchor := infiniteStep_anchor_bound F entries degree B D C upper hthreshold
      hprofile hparameter hcoefficient q e word w z (j + n) hq hqw hword hz
    have hexp : Real.exp (-c_neighbor F (entries e) D * dyadicAnchor q w (j + n)) ≤
        Real.exp (-c_neighbor F (entries e) D * (R + j)) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left (hDlower j) (by linarith [hc])
    calc
      ‖tail j‖ ≤ K_neighbor F (entries e) D *
          Real.exp (-c_neighbor F (entries e) D * dyadicAnchor q w (j + n)) := by
            exact hanchor
      _ ≤ K_neighbor F (entries e) D *
          Real.exp (-c_neighbor F (entries e) D * (R + j)) :=
            mul_le_mul_of_nonneg_left hexp hK.le
      _ = tailMajorant j := by
        dsimp [tailMajorant]
        rw [show -c_neighbor F (entries e) D * (R + (j : ℝ)) =
          (-c_neighbor F (entries e) D * R) + (j : ℝ) * (-c_neighbor F (entries e) D) by ring,
          Real.exp_add, ← Real.exp_nat_mul]
        ring
  have htailMajorant := exp_geometric_majorant (K_neighbor F (entries e) D)
    (c_neighbor F (entries e) D) R hc
  have htailSummable : Summable tail := by
    apply htailMajorant.1.of_norm_bounded
    exact htailBound
  have hsplit := hstepSummable.sum_add_tsum_nat_add n
  have htel := sum_infiniteStep_eq C q e word w z n
  have hdiff : infiniteValue C q e word w z -
      complexProfileJet word (C.coefficient q (dyadicAnchor q w n) e w)
        (zeroPositiveArguments S.slow z) = ∑' j, tail j := by
    dsimp [infiniteValue, step, tail]
    rw [← htel, ← hsplit]
    abel
  calc
    ‖infiniteValue C q e word w z -
        complexProfileJet word (C.coefficient q (dyadicAnchor q w n) e w)
          (zeroPositiveArguments S.slow z)‖ = ‖∑' j, tail j‖ := by rw [hdiff]
    _ ≤ ∑' j, ‖tail j‖ := norm_tsum_le_tsum_norm htailSummable.norm
    _ ≤ ∑' j, tailMajorant j := htailSummable.norm.tsum_le_tsum htailBound htailMajorant.1
    _ = K_neighbor F (entries e) D * Real.exp (-c_neighbor F (entries e) D * R) *
        (1 - Real.exp (-c_neighbor F (entries e) D))⁻¹ := htailMajorant.2

private lemma infiniteValue_close_anchor {S : AdditiveBSpec}
    {T : AdditiveBResidualTransformation S} (F : AdditiveBFormalCoefficients T)
    {length : ℕ} (entries : Fin length → AdditiveBSlowEntry S) (degree : Fin length → ℚ)
    (B : FormalSlowPrimitives (F.series entries degree)) (D : ℕ)
    (C : RadialSlowCoefficients (F.series entries degree) B D) (upper : Bool)
    (hthreshold : C.threshold = T.geometry.threshold)
    (hprofile : C.profileRadius ≤ F.profileRadius)
    (hparameter : C.parameterRadius ≤ F.ordinaryRadius)
    (hcoefficient : ∀ q R e w z, C.coefficient q R e w z =
      T.entry (entries e) upper q R (additiveBSlowPoint S q w z))
    (q : ℝ) (e : Fin length) (word : List (Fin (S.slow.count + 1 + (1 + S.ordinaryDimension))))
    (w : ℝ) (z : ComplexSpace (S.slow.count + 1 + (1 + S.ordinaryDimension))) (R : ℝ)
    (hq : C.threshold < q) (hR : 4 * q < R) (hword : word.length ≤ D)
    (hw : w ∈ Icc q R) (hz : z ∈ C.zeroProfileBox) :
    ‖infiniteValue C q e word w z -
      complexProfileJet word (C.coefficient q R e w) (zeroPositiveArguments S.slow z)‖ ≤
      K_neighbor F (entries e) D *
        (1 + (1 - Real.exp (-c_neighbor F (entries e) D))⁻¹) *
        Real.exp (-c_neighbor F (entries e) D * R) := by
  have hq1 : 1 < q := lt_trans C.threshold_large hq
  obtain ⟨n, hRn, hnR⟩ := exists_dyadicAnchor_Icc hq1 hw.1 hR hw.2
  have htail := infiniteValue_tail_bound F entries degree B D C upper hthreshold hprofile
    hparameter hcoefficient q e word w z n hq hw.1 hword hz hR hRn
  have hzeroR : zeroPositiveArguments S.slow z ∈ C.box R := zeroPos_mem_box C hz R
  have hzeroN : zeroPositiveArguments S.slow z ∈ C.box (dyadicAnchor q w n) :=
    zeroPos_mem_box C hz (dyadicAnchor q w n)
  have hwN : w ∈ Icc q (dyadicAnchor q w n) := ⟨hw.1, hw.2.trans hRn⟩
  have hRN : 4 * q < dyadicAnchor q w n := hR.trans_le hRn
  have hU : IsOpen (C.box R ∩ C.box (dyadicAnchor q w n)) := by
    change IsOpen (radialProfileBox S.slow (F.series entries degree).parameterCenter
      C.profileRadius C.parameterRadius R ∩
      radialProfileBox S.slow (F.series entries degree).parameterCenter C.profileRadius
        C.parameterRadius (dyadicAnchor q w n))
    exact (isOpen_radialProfileBox (S := S.slow) (p := (1 + S.ordinaryDimension))
      (F.series entries degree).parameterCenter C.profileRadius C.parameterRadius R).inter
      (isOpen_radialProfileBox (S := S.slow) (p := (1 + S.ordinaryDimension))
        (F.series entries degree).parameterCenter C.profileRadius C.parameterRadius
        (dyadicAnchor q w n))
  have hfR : AnalyticOnNhd ℂ (C.coefficient q R e w) (C.box R) :=
    C.analytic q R e w hq hR hw
  have hfN : AnalyticOnNhd ℂ (C.coefficient q (dyadicAnchor q w n) e w)
      (C.box (dyadicAnchor q w n)) := C.analytic q (dyadicAnchor q w n) e w hq hRN hwN
  have hfR' : AnalyticOnNhd ℂ (C.coefficient q R e w)
      (C.box R ∩ C.box (dyadicAnchor q w n)) :=
    hfR.mono (by intro y hy; exact hy.1)
  have hfN' : AnalyticOnNhd ℂ (C.coefficient q (dyadicAnchor q w n) e w)
      (C.box R ∩ C.box (dyadicAnchor q w n)) :=
    hfN.mono (by intro y hy; exact hy.2)
  have hjet := complexProfileJet_sub_on hU hfR' hfN' word
    (zeroPositiveArguments S.slow z) ⟨hzeroR, hzeroN⟩
  have hdiff : (fun a => C.coefficient q R e w a -
      C.coefficient q (dyadicAnchor q w n) e w a) =
      (fun a => T.entry (entries e) upper q R (additiveBSlowPoint S q w a) -
        T.entry (entries e) upper q (dyadicAnchor q w n) (additiveBSlowPoint S q w a)) := by
    funext a
    rw [hcoefficient, hcoefficient]
  have hjet' : complexProfileJet word
      (fun a => C.coefficient q R e w a -
        C.coefficient q (dyadicAnchor q w n) e w a) (zeroPositiveArguments S.slow z) =
      complexProfileJet word
        (fun a => T.entry (entries e) upper q R (additiveBSlowPoint S q w a) -
          T.entry (entries e) upper q (dyadicAnchor q w n) (additiveBSlowPoint S q w a))
        (zeroPositiveArguments S.slow z) := by rw [hdiff]
  have hneigh := neighbor_bound F (entries e) D upper q R (dyadicAnchor q w n) w
    (zeroPositiveArguments S.slow z) word
    (by simpa [hthreshold] using hq) hR hRn hnR hw hword
    (zeroPos_mem_formalBox F entries degree B D C hprofile hparameter hz
      (dyadicAnchor q w n))
  have hcross :
      ‖complexProfileJet word (C.coefficient q R e w) (zeroPositiveArguments S.slow z) -
        complexProfileJet word (C.coefficient q (dyadicAnchor q w n) e w)
          (zeroPositiveArguments S.slow z)‖ ≤
        K_neighbor F (entries e) D * Real.exp (-c_neighbor F (entries e) D * R) := by
    rw [← hjet, hjet']
    exact hneigh
  have hcrossRev :
      ‖complexProfileJet word (C.coefficient q (dyadicAnchor q w n) e w)
          (zeroPositiveArguments S.slow z) -
        complexProfileJet word (C.coefficient q R e w) (zeroPositiveArguments S.slow z)‖ ≤
        K_neighbor F (entries e) D * Real.exp (-c_neighbor F (entries e) D * R) := by
    rw [norm_sub_rev]
    exact hcross
  calc
    ‖infiniteValue C q e word w z -
        complexProfileJet word (C.coefficient q R e w) (zeroPositiveArguments S.slow z)‖ ≤
        ‖infiniteValue C q e word w z -
          complexProfileJet word (C.coefficient q (dyadicAnchor q w n) e w)
            (zeroPositiveArguments S.slow z)‖ +
        ‖complexProfileJet word (C.coefficient q (dyadicAnchor q w n) e w)
            (zeroPositiveArguments S.slow z) -
          complexProfileJet word (C.coefficient q R e w) (zeroPositiveArguments S.slow z)‖ := by
      have heq : infiniteValue C q e word w z -
          complexProfileJet word (C.coefficient q R e w) (zeroPositiveArguments S.slow z) =
          (infiniteValue C q e word w z -
            complexProfileJet word (C.coefficient q (dyadicAnchor q w n) e w)
              (zeroPositiveArguments S.slow z)) +
          (complexProfileJet word (C.coefficient q (dyadicAnchor q w n) e w)
            (zeroPositiveArguments S.slow z) -
            complexProfileJet word (C.coefficient q R e w) (zeroPositiveArguments S.slow z)) := by
        abel
      rw [heq]
      exact norm_add_le _ _
    _ ≤ K_neighbor F (entries e) D *
          Real.exp (-c_neighbor F (entries e) D * R) *
          (1 - Real.exp (-c_neighbor F (entries e) D))⁻¹ +
          K_neighbor F (entries e) D *
            Real.exp (-c_neighbor F (entries e) D * R) := add_le_add htail hcrossRev
    _ = K_neighbor F (entries e) D *
          (1 + (1 - Real.exp (-c_neighbor F (entries e) D))⁻¹) *
          Real.exp (-c_neighbor F (entries e) D * R) := by ring

private lemma expLinear_tendsto_zero (A c R : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => A * Real.exp (-c * (R + n))) atTop (𝓝 0) := by
  have hr : 0 ≤ Real.exp (-c) := (Real.exp_pos _).le
  have hr1 : Real.exp (-c) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have hpow : Tendsto (fun n : ℕ => Real.exp (-c) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1
  have hmul : Tendsto (fun n : ℕ =>
      (A * Real.exp (-c * R)) * Real.exp (-c) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hpow)
  have heq : (fun n : ℕ => A * Real.exp (-c * (R + n))) =
      (fun n : ℕ => (A * Real.exp (-c * R)) * Real.exp (-c) ^ n) := by
    funext n
    rw [show -c * (R + (n : ℝ)) = -c * R + (n : ℝ) * (-c) by ring,
      Real.exp_add, ← Real.exp_nat_mul]
    ring
  rw [heq]
  exact hmul

private lemma infiniteValue_fixedAnchor_tendstoUniformlyOn {S : AdditiveBSpec}
    {T : AdditiveBResidualTransformation S} (F : AdditiveBFormalCoefficients T)
    {length : ℕ} (entries : Fin length → AdditiveBSlowEntry S) (degree : Fin length → ℚ)
    (B : FormalSlowPrimitives (F.series entries degree)) (D : ℕ)
    (C : RadialSlowCoefficients (F.series entries degree) B D) (upper : Bool)
    (hthreshold : C.threshold = T.geometry.threshold)
    (hprofile : C.profileRadius ≤ F.profileRadius)
    (hparameter : C.parameterRadius ≤ F.ordinaryRadius)
    (hcoefficient : ∀ q R e w z, C.coefficient q R e w z =
      T.entry (entries e) upper q R (additiveBSlowPoint S q w z))
    (q R₀ : ℝ) (e : Fin length)
    (word : List (Fin (S.slow.count + 1 + (1 + S.ordinaryDimension))))
    (hq : C.threshold < q) (hR₀ : 4 * q < R₀) (hword : word.length ≤ D) :
    TendstoUniformlyOn
      (fun (N : ℕ) (wz : ℝ × ComplexSpace (S.slow.count + 1 + (1 + S.ordinaryDimension))) =>
        complexProfileJet word (C.coefficient q (R₀ + N) e wz.1)
          (zeroPositiveArguments S.slow wz.2))
      (fun wz => infiniteValue C q e word wz.1 wz.2) atTop
      (Icc q R₀ ×ˢ C.zeroProfileBox) := by
  let A : ℝ := K_neighbor F (entries e) D *
    (1 + (1 - Real.exp (-c_neighbor F (entries e) D))⁻¹)
  have hc : 0 < c_neighbor F (entries e) D := c_neighbor_pos F (entries e) D
  have hA : Tendsto (fun N : ℕ =>
      A * Real.exp (-c_neighbor F (entries e) D * (R₀ + N))) atTop (𝓝 0) :=
    expLinear_tendsto_zero A (c_neighbor F (entries e) D) R₀ hc
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hA.eventually (gt_mem_nhds hε)] with n hn
  intro wz hwz
  rcases hwz with ⟨hw, hz⟩
  have hanchor : 4 * q < R₀ + n := by
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    nlinarith [hR₀]
  have hwanchor : wz.1 ∈ Icc q (R₀ + n) := by
    refine ⟨hw.1, ?_⟩
    exact hw.2.trans (le_add_of_nonneg_right (Nat.cast_nonneg n))
  have hclose := infiniteValue_close_anchor F entries degree B D C upper hthreshold
    hprofile hparameter hcoefficient q e word wz.1 wz.2 (R₀ + n) hq hanchor hword
    hwanchor hz
  have hεn := hn
  rw [dist_eq_norm]
  simpa [A] using lt_of_le_of_lt hclose hεn

private def circleDerivative (r : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ •
    ∮ w in C(z, r), ((w - z) ^ 2)⁻¹ • f w

private lemma coordJet_eq_circleDerivative {m : ℕ} {U : Set (ComplexSpace m)}
    (hU : IsOpen U) {f : ComplexSpace m → ℂ} (hf : AnalyticOnNhd ℂ f U)
    {y : ComplexSpace m} (hy : y ∈ U) {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall y r ⊆ U) (i : Fin m) :
    complexProfileJet [i] f y =
      circleDerivative r (fun ζ => f (y + ζ • Pi.single i (1 : ℂ))) 0 := by
  let L : ℂ → ComplexSpace m := fun ζ => y + ζ • Pi.single i (1 : ℂ)
  let V : Set ℂ := L ⁻¹' U
  let g : ℂ → ℂ := fun ζ => f (L ζ)
  have hLc : Continuous L := by fun_prop
  have hVo : IsOpen V := hU.preimage hLc
  have hL : MapsTo L (Metric.closedBall 0 r) U := by
    intro ζ hζ
    apply hball
    rw [Metric.mem_closedBall, dist_eq_norm] at hζ ⊢
    simpa [L, norm_smul, Pi.norm_single] using hζ
  have hg : DifferentiableOn ℂ g (Metric.closedBall 0 r) := by
    intro ζ hζ
    have hz : L ζ ∈ U := hL hζ
    exact ((hf (L ζ) hz).differentiableAt.comp ζ (by fun_prop)).differentiableWithinAt
  have hcauchy := hg.deriv_eq_smul_circleIntegral hr
  have hcauchy' :
      ∮ ζ in C(0, r), ((ζ - 0) ^ 2)⁻¹ • g ζ =
        (2 * Real.pi * Complex.I : ℂ) • deriv g 0 := by
    simpa [one_div, g] using hcauchy
  have hcauchy'' :
      ∮ ζ in C(0, r), ((ζ - 0) ^ 2)⁻¹ * g ζ =
        (2 * Real.pi * Complex.I : ℂ) * deriv g 0 := by
    simpa only [smul_eq_mul] using hcauchy'
  have hcancel : circleDerivative r g 0 = deriv g 0 := by
    dsimp [circleDerivative]
    rw [hcauchy'']
    field_simp [Complex.two_pi_I_ne_zero]
  have hmap : HasDerivAt L (Pi.single i (1 : ℂ)) 0 := by
    simpa [L, add_comm] using ((hasDerivAt_id (0 : ℂ)).smul_const
      (Pi.single i (1 : ℂ) : ComplexSpace m)).const_add y
  have hfd : HasFDerivAt f (fderiv ℂ f y) (L 0) := by
    simpa [L] using (hf y hy).differentiableAt.hasFDerivAt
  have hcomp := hfd.comp_hasDerivAt 0 hmap
  calc
    complexProfileJet [i] f y = fderiv ℂ f y (Pi.single i 1) := rfl
    _ = deriv g 0 := by
      have heq := hcomp.deriv
      simpa [g, L, Function.comp_def] using heq.symm
    _ = circleDerivative r g 0 := hcancel.symm

private lemma parametric_jet_continuousOn {m : ℕ} {U : Set (ComplexSpace m)}
    {G : ℝ → ComplexSpace m → ℂ} {a b : ℝ} (hU : IsOpen U)
    (hGanalytic : ∀ s ∈ Icc a b, AnalyticOnNhd ℂ (G s) U)
    (hGcontinuous : ContinuousOn (fun p : ℝ × ComplexSpace m => G p.1 p.2)
      (Icc a b ×ˢ U)) :
    ∀ word : List (Fin m), ContinuousOn
      (fun p : ℝ × ComplexSpace m => complexProfileJet word (G p.1) p.2)
      (Icc a b ×ˢ U) := by
  intro word
  induction word with
  | nil => simpa [complexProfileJet] using hGcontinuous
  | cons i word ih =>
      have hjetAnalytic (s : ℝ) (hs : s ∈ Icc a b) :
          AnalyticOnNhd ℂ (complexProfileJet word (G s)) U :=
        mixedComplexProfileJetAnalytic (hGanalytic s hs) word
      intro p hp
      obtain ⟨hpτ, hpy⟩ := hp
      obtain ⟨ε, hε, hballε⟩ := Metric.isOpen_iff.mp hU p.2 hpy
      let r : ℝ := ε / 4
      have hr : 0 < r := by dsimp [r]; positivity
      let W : Set (ℝ × ComplexSpace m) := Icc a b ×ˢ Metric.ball p.2 r
      have hW : W ∈ 𝓝[Icc a b ×ˢ U] p := by
        refine mem_nhdsWithin.2 ⟨univ ×ˢ Metric.ball p.2 r, isOpen_univ.prod Metric.isOpen_ball,
          ⟨mem_univ _, Metric.mem_ball_self hr⟩, ?_⟩
        rintro ⟨s, y⟩ ⟨⟨_, hy⟩, hs, _⟩
        exact ⟨hs, hy⟩
      have hsub : ∀ y ∈ Metric.ball p.2 r, Metric.closedBall y r ⊆ U := by
        intro y hy z hz
        apply hballε
        rw [Metric.mem_ball] at hy ⊢
        rw [Metric.mem_closedBall] at hz
        calc dist z p.2 ≤ dist z y + dist y p.2 := dist_triangle _ _ _
          _ < r + r := by linarith
          _ < ε := by dsimp [r]; linarith
      have heq : EqOn
          (fun q : ℝ × ComplexSpace m => complexProfileJet (i :: word) (G q.1) q.2)
          (fun q => circleDerivative r (fun ζ : ℂ =>
            complexProfileJet word (G q.1) (q.2 + ζ • Pi.single i 1)) 0) W := by
        rintro ⟨s, y⟩ ⟨hs, hy⟩
        change fderiv ℂ (complexProfileJet word (G s)) y (Pi.single i 1) = _
        have hyU : y ∈ U := hsub y hy (Metric.mem_closedBall_self hr.le)
        exact coordJet_eq_circleDerivative hU (hjetAnalytic s hs) hyU hr (hsub y hy) i
      refine ContinuousWithinAt.congr_of_eventuallyEq
        (ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ hW)
        (Filter.mem_of_superset hW fun q hq => heq hq)
        (heq ⟨hpτ, Metric.mem_ball_self hr⟩)
      have hcont : ContinuousOn (fun q : ℝ × ComplexSpace m =>
          circleDerivative r (fun ζ : ℂ =>
            complexProfileJet word (G q.1) (q.2 + ζ • Pi.single i 1)) 0) W := by
        rw [continuousOn_iff_continuous_domRestrict]
        show Continuous (fun q : W => circleDerivative r (fun ζ : ℂ =>
          complexProfileJet word (G (q : ℝ × ComplexSpace m).1)
            ((q : ℝ × ComplexSpace m).2 + ζ • Pi.single i 1)) 0)
        simp only [circleDerivative, circleIntegral, smul_eq_mul]
        have hf : Continuous (Function.uncurry fun (q : W) (θ : ℝ) =>
            deriv (circleMap 0 r) θ * (((circleMap 0 r θ - 0) ^ 2)⁻¹ *
              complexProfileJet word (G (q : ℝ × ComplexSpace m).1)
                ((q : ℝ × ComplexSpace m).2 + circleMap 0 r θ • Pi.single i 1))) := by
          refine Continuous.mul ?_ (Continuous.mul ?_ ?_)
          · simp only [deriv_circleMap]
            exact (continuous_circleMap 0 r).comp continuous_snd |>.mul continuous_const
          · refine Continuous.inv₀ (by fun_prop) fun x => ?_
            refine pow_ne_zero 2 (sub_ne_zero.mpr fun h => ?_)
            have := norm_circleMap_zero r x.2
            rw [h, norm_zero, abs_of_pos hr] at this
            linarith
          · have hmaps : ∀ x : W × ℝ,
                ((x.1 : ℝ × ComplexSpace m).1,
                  (x.1 : ℝ × ComplexSpace m).2 + circleMap 0 r x.2 • Pi.single i 1)
                    ∈ Icc a b ×ˢ U := by
              rintro ⟨⟨⟨s, y⟩, hs, hy⟩, θ⟩
              refine ⟨hs, hsub y hy ?_⟩
              rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul]
              calc ‖circleMap 0 r θ‖ * ‖(Pi.single i (1 : ℂ) : ComplexSpace m)‖
                  ≤ ‖circleMap 0 r θ‖ * 1 :=
                    mul_le_mul_of_nonneg_left (by
                      exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
                        by_cases h : j = i <;> simp [h]) (norm_nonneg _)
                _ = r := by rw [mul_one, norm_circleMap_zero, abs_of_pos hr]
            refine ih.comp_continuous ?_ hmaps
            refine Continuous.prodMk ?_ ?_
            · exact continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
            · exact (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).add
                (((continuous_circleMap 0 r).comp continuous_snd).smul continuous_const)
        exact continuous_const.mul
          (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 0
            (2 * Real.pi))
      exact hcont.continuousWithinAt ⟨hpτ, Metric.mem_ball_self hr⟩

private lemma finiteAnchor_jet_continuousOn {S : AdditiveBSpec}
    {T : AdditiveBResidualTransformation S} (F : AdditiveBFormalCoefficients T)
    {length : ℕ} (entries : Fin length → AdditiveBSlowEntry S) (degree : Fin length → ℚ)
    (B : FormalSlowPrimitives (F.series entries degree)) (D : ℕ)
    (C : RadialSlowCoefficients (F.series entries degree) B D)
    (q R : ℝ) (e : Fin length)
    (word : List (Fin (S.slow.count + 1 + (1 + S.ordinaryDimension))))
    (hq : C.threshold < q) (hR : 4 * q < R) :
    ContinuousOn
      (fun wz : ℝ × ComplexSpace (S.slow.count + 1 + (1 + S.ordinaryDimension)) =>
        complexProfileJet word (C.coefficient q R e wz.1)
          (zeroPositiveArguments S.slow wz.2))
      (Icc q R ×ˢ C.zeroProfileBox) := by
  have hU : IsOpen (C.box R) := by
    change IsOpen (radialProfileBox S.slow (F.series entries degree).parameterCenter
      C.profileRadius C.parameterRadius R)
    exact isOpen_radialProfileBox (S := S.slow) (p := (1 + S.ordinaryDimension))
      (F.series entries degree).parameterCenter C.profileRadius C.parameterRadius R
  have hanalytic : ∀ w ∈ Icc q R, AnalyticOnNhd ℂ (C.coefficient q R e w) (C.box R) := by
    intro w hw
    exact C.analytic q R e w hq hR hw
  have hcontinuous : ContinuousOn
      (fun wz : ℝ × ComplexSpace (S.slow.count + 1 + (1 + S.ordinaryDimension)) =>
        C.coefficient q R e wz.1 wz.2) (Icc q R ×ˢ C.box R) := C.continuous q R e hq hR
  have hjet := parametric_jet_continuousOn hU hanalytic hcontinuous word
  have hmap : Continuous (fun wz : ℝ × ComplexSpace (S.slow.count + 1 + (1 + S.ordinaryDimension)) =>
      (wz.1, zeroPositiveArguments S.slow wz.2)) :=
    continuous_fst.prodMk (continuous_zeroPositiveArguments.comp continuous_snd)
  refine hjet.comp hmap.continuousOn ?_
  intro wz hwz
  rcases hwz with ⟨hw, hz⟩
  exact ⟨hw, zeroPos_mem_box C hz R⟩

private lemma infiniteValue_analytic {S : AdditiveBSpec}
    {T : AdditiveBResidualTransformation S} (F : AdditiveBFormalCoefficients T)
    {length : ℕ} (entries : Fin length → AdditiveBSlowEntry S) (degree : Fin length → ℚ)
    (B : FormalSlowPrimitives (F.series entries degree)) (D : ℕ)
    (C : RadialSlowCoefficients (F.series entries degree) B D) (upper : Bool)
    (hthreshold : C.threshold = T.geometry.threshold)
    (hprofile : C.profileRadius ≤ F.profileRadius)
    (hparameter : C.parameterRadius ≤ F.ordinaryRadius)
    (hcoefficient : ∀ q R e w z, C.coefficient q R e w z =
      T.entry (entries e) upper q R (additiveBSlowPoint S q w z))
    (q : ℝ) (e : Fin length)
    (word : List (Fin (S.slow.count + 1 + (1 + S.ordinaryDimension)))) (w : ℝ)
    (hq : C.threshold < q) (hword : word.length ≤ D) (hw : q ≤ w) :
    AnalyticOnNhd ℂ (infiniteValue C q e word w) C.zeroProfileBox := by
  have hAnchor := infiniteAnchor_tendstoUniformlyOn F entries degree B D C upper
    hthreshold hprofile hparameter hcoefficient q e word hq hword
  have hpartial : ∀ N, AnalyticOnNhd ℂ
      (fun z => complexProfileJet word
        (C.coefficient q (dyadicAnchor q w N) e w) (zeroPositiveArguments S.slow z))
      C.zeroProfileBox := by
    intro N
    have hqpos : 0 < q := lt_trans (lt_trans zero_lt_one C.threshold_large) hq
    have hwpos : 0 < w := lt_of_lt_of_le hqpos hw
    have hR : 4 * q < dyadicAnchor q w N :=
      four_mul_lt_dyadicAnchor hqpos hwpos N
    have hwR : w ∈ Icc q (dyadicAnchor q w N) :=
      mem_Icc_dyadicAnchor hqpos hw N
    exact analyticOnNhd_jet_zeroPos C
      (C.analytic q (dyadicAnchor q w N) e w hq hR hwR) word
  have hUniform : TendstoUniformlyOn
      (fun N z => complexProfileJet word
        (C.coefficient q (dyadicAnchor q w N) e w) (zeroPositiveArguments S.slow z))
      (fun z => infiniteValue C q e word w z) atTop C.zeroProfileBox := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hclose := Metric.tendstoUniformlyOn_iff.mp hAnchor ε hε
    filter_upwards [hclose] with N hN
    intro z hz
    exact hN (w, z) ⟨Set.mem_Ici.mpr hw, hz⟩
  exact Hilbert16.OneRateLayers.analyticOnNhd_of_tendstoUniformlyOn
    (isOpen_zeroProfileBox C) hpartial hUniform

private lemma infiniteValue_continuousOn {S : AdditiveBSpec}
    {T : AdditiveBResidualTransformation S} (F : AdditiveBFormalCoefficients T)
    {length : ℕ} (entries : Fin length → AdditiveBSlowEntry S) (degree : Fin length → ℚ)
    (B : FormalSlowPrimitives (F.series entries degree)) (D : ℕ)
    (C : RadialSlowCoefficients (F.series entries degree) B D) (upper : Bool)
    (hthreshold : C.threshold = T.geometry.threshold)
    (hprofile : C.profileRadius ≤ F.profileRadius)
    (hparameter : C.parameterRadius ≤ F.ordinaryRadius)
    (hcoefficient : ∀ q R e w z, C.coefficient q R e w z =
      T.entry (entries e) upper q R (additiveBSlowPoint S q w z))
    (q : ℝ) (e : Fin length)
    (word : List (Fin (S.slow.count + 1 + (1 + S.ordinaryDimension))))
    (hq : C.threshold < q) (hword : word.length ≤ D) :
    ContinuousOn (fun wz : ℝ × ComplexSpace (S.slow.count + 1 + (1 + S.ordinaryDimension)) =>
      infiniteValue C q e word wz.1 wz.2) (Ici q ×ˢ C.zeroProfileBox) := by
  intro x hx
  rcases hx with ⟨hxq, hxz⟩
  have hqpos : 0 < q := lt_trans (lt_trans zero_lt_one C.threshold_large) hq
  let R₀ : ℝ := 4 * q + x.1 + 1
  have hxR₀ : x.1 < R₀ := by dsimp [R₀]; linarith
  have hxpos : 0 < x.1 := lt_of_lt_of_le hqpos hxq
  have h4qR₀ : 4 * q < R₀ := by dsimp [R₀]; nlinarith [hxpos]
  let K : Set (ℝ × ComplexSpace (S.slow.count + 1 + (1 + S.ordinaryDimension))) :=
    Icc q R₀ ×ˢ C.zeroProfileBox
  have hxK : x ∈ K := ⟨⟨hxq, le_of_lt hxR₀⟩, hxz⟩
  have hUniform := infiniteValue_fixedAnchor_tendstoUniformlyOn F entries degree B D C upper
    hthreshold hprofile hparameter hcoefficient q R₀ e word hq h4qR₀ hword
  have hcontinuousN : ∀ N : ℕ, ContinuousOn
      (fun wz : ℝ × ComplexSpace (S.slow.count + 1 + (1 + S.ordinaryDimension)) =>
        complexProfileJet word (C.coefficient q (R₀ + (N : ℝ)) e wz.1)
          (zeroPositiveArguments S.slow wz.2)) K := by
    intro N
    have h4q : 4 * q < R₀ + (N : ℝ) := by
      have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
      nlinarith [h4qR₀]
    have hsubset : K ⊆ Icc q (R₀ + (N : ℝ)) ×ˢ C.zeroProfileBox := by
      rintro ⟨w, z⟩ ⟨⟨hwq, hwR₀⟩, hz⟩
      exact ⟨⟨hwq, hwR₀.trans (le_add_of_nonneg_right (Nat.cast_nonneg N))⟩, hz⟩
    exact (finiteAnchor_jet_continuousOn F entries degree B D C q (R₀ + (N : ℝ)) e word
      hq h4q).mono hsubset
  have hlimit : ContinuousOn (fun wz : ℝ × ComplexSpace (S.slow.count + 1 + (1 + S.ordinaryDimension)) =>
      infiniteValue C q e word wz.1 wz.2) K :=
    hUniform.continuousOn
      (Filter.Eventually.frequently (Filter.Eventually.of_forall hcontinuousN))
  have hKneigh : K ∈ 𝓝[Ici q ×ˢ C.zeroProfileBox] x := by
    refine mem_nhdsWithin.2 ⟨Iio R₀ ×ˢ univ, isOpen_Iio.prod isOpen_univ,
      ⟨mem_Iio.mpr hxR₀, mem_univ _⟩, ?_⟩
    rintro ⟨w, z⟩ ⟨⟨hwR₀, _⟩, ⟨hwq, hz⟩⟩
    exact ⟨⟨hwq, le_of_lt hwR₀⟩, hz⟩
  exact ContinuousWithinAt.mono_of_mem_nhdsWithin
    (hlimit.continuousWithinAt hxK) hKneigh

private lemma infiniteValue_remainder {S : AdditiveBSpec}
    {T : AdditiveBResidualTransformation S} (F : AdditiveBFormalCoefficients T)
    {length : ℕ} (entries : Fin length → AdditiveBSlowEntry S) (degree : Fin length → ℚ)
    (B : FormalSlowPrimitives (F.series entries degree)) (D : ℕ)
    (C : RadialSlowCoefficients (F.series entries degree) B D) (upper : Bool)
    (hthreshold : C.threshold = T.geometry.threshold)
    (hprofile : C.profileRadius ≤ F.profileRadius)
    (hparameter : C.parameterRadius ≤ F.ordinaryRadius)
    (hcoefficient : ∀ q R e w z, C.coefficient q R e w z =
      T.entry (entries e) upper q R (additiveBSlowPoint S q w z))
    (q : ℝ) (e : Fin length)
    (word : List (Fin (S.slow.count + 1 + (1 + S.ordinaryDimension))))
    (J : ℕ) (w : ℝ) (z : ComplexSpace (S.slow.count + 1 + (1 + S.ordinaryDimension)))
    (hq : C.threshold < q) (hword : word.length ≤ D) (hJ : 1 ≤ J)
    (hcut : (J : ℝ) ≤ C.cutoff * w) (hw : q ≤ w) (hz : z ∈ C.zeroProfileBox) :
    ‖infiniteValue C q e word w z - complexProfileJet word
      (radialSlowPartial (F.series entries degree) e J q w) (zeroPositiveArguments S.slow z)‖ ≤
      C.constant ^ (J + 1) * (J.factorial : ℝ) *
        Real.rpow w ((radialJetWeight S.slow word : ℝ) - (J : ℝ)) := by
  have hqpos : 0 < q := lt_trans (lt_trans zero_lt_one C.threshold_large) hq
  have hwpos : 0 < w := lt_of_lt_of_le hqpos hw
  have hAnchor := infiniteAnchor_tendstoUniformlyOn F entries degree B D C upper
    hthreshold hprofile hparameter hcoefficient q e word hq hword
  have hlim : Tendsto
      (fun N => complexProfileJet word
        (C.coefficient q (dyadicAnchor q w N) e w) (zeroPositiveArguments S.slow z))
      atTop (𝓝 (infiniteValue C q e word w z)) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    have hclose := Metric.tendstoUniformlyOn_iff.mp hAnchor ε hε
    filter_upwards [hclose] with N hN
    simpa only [dist_comm] using hN (w, z) ⟨Set.mem_Ici.mpr hw, hz⟩
  let pjet := complexProfileJet word
    (radialSlowPartial (F.series entries degree) e J q w) (zeroPositiveArguments S.slow z)
  let bound := C.constant ^ (J + 1) * (J.factorial : ℝ) *
    Real.rpow w ((radialJetWeight S.slow word : ℝ) - (J : ℝ))
  have hbound : 0 ≤ bound := by
    dsimp [bound]
    exact mul_nonneg (mul_nonneg (pow_nonneg C.constant_positive.le _)
      (Nat.cast_nonneg _)) (Real.rpow_nonneg (le_of_lt hwpos) _)
  have hbounded : ∀ N, ‖complexProfileJet word
      (C.coefficient q (dyadicAnchor q w N) e w) (zeroPositiveArguments S.slow z) - pjet‖ ≤ bound := by
    intro N
    have hR : 4 * q < dyadicAnchor q w N :=
      four_mul_lt_dyadicAnchor hqpos hwpos N
    have hwR : w ∈ Icc q (dyadicAnchor q w N) := mem_Icc_dyadicAnchor hqpos hw N
    have hzR : zeroPositiveArguments S.slow z ∈ C.box (dyadicAnchor q w N) :=
      zeroPos_mem_box C hz (dyadicAnchor q w N)
    have hU : IsOpen (C.box (dyadicAnchor q w N)) := by
      change IsOpen (radialProfileBox S.slow (F.series entries degree).parameterCenter
        C.profileRadius C.parameterRadius (dyadicAnchor q w N))
      exact isOpen_radialProfileBox (S := S.slow) (p := (1 + S.ordinaryDimension))
        (F.series entries degree).parameterCenter C.profileRadius C.parameterRadius
        (dyadicAnchor q w N)
    have hf : AnalyticOnNhd ℂ (C.coefficient q (dyadicAnchor q w N) e w)
        (C.box (dyadicAnchor q w N)) :=
      C.analytic q (dyadicAnchor q w N) e w hq hR hwR
    have hp : AnalyticOnNhd ℂ (radialSlowPartial (F.series entries degree) e J q w)
        (C.box (dyadicAnchor q w N)) :=
      analyticOnNhd_radialSlowPartial_formal F entries degree D C hprofile hparameter
        e J hqpos hw hwR.2
    have hjet := complexProfileJet_sub_on hU hf hp word
      (zeroPositiveArguments S.slow z) hzR
    have hrem := C.remainder q (dyadicAnchor q w N) e word J w
      (zeroPositiveArguments S.slow z) hq hR hword hJ hcut hwR hzR
    change ‖complexProfileJet word (C.coefficient q (dyadicAnchor q w N) e w)
      (zeroPositiveArguments S.slow z) - pjet‖ ≤ bound
    dsimp [pjet, bound]
    rw [← hjet]
    exact hrem
  have hlimSub : Tendsto
      (fun N => complexProfileJet word
        (C.coefficient q (dyadicAnchor q w N) e w) (zeroPositiveArguments S.slow z) - pjet)
      atTop (𝓝 (infiniteValue C q e word w z - pjet)) := hlim.sub_const pjet
  have hclosed : infiniteValue C q e word w z - pjet ∈ Metric.closedBall (0 : ℂ) bound :=
    Metric.isClosed_closedBall.mem_of_tendsto hlimSub <| Filter.Eventually.of_forall fun N => by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
      exact hbounded N
  have hnorm := Metric.mem_closedBall.mp hclosed
  simpa only [dist_eq_norm, sub_zero, pjet, bound] using hnorm

private lemma infiniteValue_bounded {S : AdditiveBSpec}
    {T : AdditiveBResidualTransformation S} (F : AdditiveBFormalCoefficients T)
    {length : ℕ} (entries : Fin length → AdditiveBSlowEntry S) (degree : Fin length → ℚ)
    (B : FormalSlowPrimitives (F.series entries degree)) (D : ℕ)
    (C : RadialSlowCoefficients (F.series entries degree) B D) (upper : Bool)
    (hthreshold : C.threshold = T.geometry.threshold)
    (hprofile : C.profileRadius ≤ F.profileRadius)
    (hparameter : C.parameterRadius ≤ F.ordinaryRadius)
    (hcoefficient : ∀ q R e w z, C.coefficient q R e w z =
      T.entry (entries e) upper q R (additiveBSlowPoint S q w z))
    (q : ℝ) (e : Fin length)
    (word : List (Fin (S.slow.count + 1 + (1 + S.ordinaryDimension)))) (w : ℝ)
    (z : ComplexSpace (S.slow.count + 1 + (1 + S.ordinaryDimension)))
    (hq : C.threshold < q) (hword : word.length ≤ D) (hw : q ≤ w)
    (hz : z ∈ C.zeroProfileBox) :
    ‖infiniteValue C q e word w z‖ ≤
      C.constant * Real.rpow w (radialJetWeight S.slow word : ℝ) := by
  have hqpos : 0 < q := lt_trans (lt_trans zero_lt_one C.threshold_large) hq
  have hwpos : 0 < w := lt_of_lt_of_le hqpos hw
  have hAnchor := infiniteAnchor_tendstoUniformlyOn F entries degree B D C upper
    hthreshold hprofile hparameter hcoefficient q e word hq hword
  have hlim : Tendsto
      (fun N => complexProfileJet word
        (C.coefficient q (dyadicAnchor q w N) e w) (zeroPositiveArguments S.slow z))
      atTop (𝓝 (infiniteValue C q e word w z)) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    have hclose := Metric.tendstoUniformlyOn_iff.mp hAnchor ε hε
    filter_upwards [hclose] with N hN
    simpa only [dist_comm] using hN (w, z) ⟨Set.mem_Ici.mpr hw, hz⟩
  have hbound : ∀ N, ‖complexProfileJet word
      (C.coefficient q (dyadicAnchor q w N) e w) (zeroPositiveArguments S.slow z)‖ ≤
      C.constant * Real.rpow w (radialJetWeight S.slow word : ℝ) := by
    intro N
    have hR : 4 * q < dyadicAnchor q w N :=
      four_mul_lt_dyadicAnchor hqpos hwpos N
    have hwR : w ∈ Icc q (dyadicAnchor q w N) := mem_Icc_dyadicAnchor hqpos hw N
    exact C.bounded q (dyadicAnchor q w N) e word w (zeroPositiveArguments S.slow z)
      hq hR hword hwR (zeroPos_mem_box C hz (dyadicAnchor q w N))
  have hM : 0 ≤ C.constant * Real.rpow w (radialJetWeight S.slow word : ℝ) := by
    exact mul_nonneg C.constant_positive.le (Real.rpow_nonneg (le_of_lt hwpos) _)
  have hclosed : infiniteValue C q e word w z ∈ Metric.closedBall (0 : ℂ)
      (C.constant * Real.rpow w (radialJetWeight S.slow word : ℝ)) :=
    Metric.isClosed_closedBall.mem_of_tendsto hlim <| Filter.Eventually.of_forall fun N => by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
      exact hbound N
  have hnorm := Metric.mem_closedBall.mp hclosed
  simpa only [dist_eq_norm, sub_zero] using hnorm


/-- The residual radial entries have canonical infinite-anchor jets at zero positive
profiles, identified with the actual finite-anchor jets up to exponentially small errors.
Source: `06-additive.tex:696–726,978–985`. -/
theorem exists_residual_infinite_of_formal {S : AdditiveBSpec}
    {T : AdditiveBResidualTransformation S} (F : AdditiveBFormalCoefficients T) {length : ℕ}
    (entries : Fin length → AdditiveBSlowEntry S) (degree : Fin length → ℚ)
    (B : FormalSlowPrimitives (F.series entries degree)) (D : ℕ) (upper : Bool)
    (C : RadialSlowCoefficients (F.series entries degree) B D)
    (hthreshold : C.threshold = T.geometry.threshold)
    (hprofile : C.profileRadius ≤ F.profileRadius)
    (hordinary : C.parameterRadius ≤ F.ordinaryRadius)
    (hcoefficient : ∀ q R e w z, C.coefficient q R e w z =
      T.entry (entries e) upper q R (additiveBSlowPoint S q w z)) :
    Nonempty (InfiniteRadialCoefficientJets C) := by
  classical
  let K : Fin length → ℝ := fun e => K_neighbor F (entries e) D
  let c : Fin length → ℝ := fun e => c_neighbor F (entries e) D
  let tailFactor : Fin length → ℝ := fun e => 1 + (1 - Real.exp (-c e))⁻¹
  let invSum : ℝ := ∑ e : Fin length, (c e)⁻¹
  let constant : ℝ := 1 + C.constant + ∑ e : Fin length, K e * tailFactor e
  let decay : ℝ := (1 + invSum)⁻¹
  have hKpos (e : Fin length) : 0 < K e := by exact K_neighbor_pos F (entries e) D
  have hcpos (e : Fin length) : 0 < c e := by exact c_neighbor_pos F (entries e) D
  have hexp_lt_one (e : Fin length) : Real.exp (-c e) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith [hcpos e]
  have hfactor_pos (e : Fin length) : 0 < tailFactor e := by
    dsimp [tailFactor]
    have hden : 0 < 1 - Real.exp (-c e) := sub_pos.mpr (hexp_lt_one e)
    positivity
  have hterm_nonneg (e : Fin length) : 0 ≤ K e * tailFactor e :=
    (mul_nonneg (hKpos e).le (hfactor_pos e).le)
  have hsum_nonneg : 0 ≤ ∑ e : Fin length, K e * tailFactor e := by
    apply Finset.sum_nonneg
    intro e he
    exact hterm_nonneg e
  have hconstant_pos : 0 < constant := by
    dsimp [constant]
    linarith [C.constant_positive, hsum_nonneg]
  have hconstant_ge_C : C.constant ≤ constant := by
    dsimp [constant]
    linarith [hsum_nonneg]
  have hsum_term (e : Fin length) :
      K e * tailFactor e ≤ ∑ i : Fin length, K i * tailFactor i := by
    exact Finset.single_le_sum (s := Finset.univ) (f := fun i => K i * tailFactor i)
      (by intro i hi; exact hterm_nonneg i) (Finset.mem_univ e)
  have hconstant_tail (e : Fin length) : K e * tailFactor e ≤ constant := by
    dsimp [constant]
    linarith [hsum_term e, C.constant_positive]
  have hinv_nonneg (e : Fin length) : 0 ≤ (c e)⁻¹ := inv_nonneg.mpr (hcpos e).le
  have hinvSum_nonneg : 0 ≤ invSum := by
    dsimp [invSum]
    apply Finset.sum_nonneg
    intro e he
    exact hinv_nonneg e
  have hdecayDen : 0 < 1 + invSum := by linarith [hinvSum_nonneg]
  have hdecay_pos : 0 < decay := by
    dsimp [decay]
    exact inv_pos.mpr hdecayDen
  have hdecay_le (e : Fin length) : decay ≤ c e := by
    have hsingle : (c e)⁻¹ ≤ invSum := by
      dsimp [invSum]
      exact Finset.single_le_sum (s := Finset.univ) (f := fun i => (c i)⁻¹)
        (by intro i hi; exact hinv_nonneg i) (Finset.mem_univ e)
    have hmul : 1 ≤ c e * invSum := by
      calc
        1 = c e * (c e)⁻¹ := (mul_inv_cancel₀ (ne_of_gt (hcpos e))).symm
        _ ≤ c e * invSum := mul_le_mul_of_nonneg_left hsingle (hcpos e).le
    have hmul' : 1 ≤ c e * (1 + invSum) := by nlinarith [hmul, hcpos e]
    dsimp [decay]
    rw [inv_le_iff_one_le_mul₀' hdecayDen]
    nlinarith [hmul']
  refine ⟨{
    value := infiniteValue C
    independent := by
      intro q e word w z hq hword hw hz
      exact infiniteValue_independent C q e word w z
    continuous := by
      intro q e word hq hword
      exact infiniteValue_continuousOn F entries degree B D C upper hthreshold
        hprofile hordinary hcoefficient q e word hq hword
    analytic := by
      intro q e word w hq hword hw
      exact infiniteValue_analytic F entries degree B D C upper hthreshold
        hprofile hordinary hcoefficient q e word w hq hword hw
    constant := constant
    constant_positive := hconstant_pos
    cutoff := C.cutoff
    cutoff_positive := C.cutoff_positive
    decay := decay
    decay_positive := hdecay_pos
    bounded := by
      intro q e word w z hq hword hw hz
      have hbound := infiniteValue_bounded F entries degree B D C upper hthreshold
        hprofile hordinary hcoefficient q e word w z hq hword hw hz
      have hwpos : 0 < w :=
        lt_of_lt_of_le (lt_trans (lt_trans zero_lt_one C.threshold_large) hq) hw
      calc
        ‖infiniteValue C q e word w z‖ ≤
            C.constant * Real.rpow w (radialJetWeight S.slow word : ℝ) := hbound
        _ ≤ constant * Real.rpow w (radialJetWeight S.slow word : ℝ) :=
          mul_le_mul_of_nonneg_right hconstant_ge_C
            (Real.rpow_nonneg (le_of_lt hwpos) _)
    remainder := by
      intro q e word J w z hq hword hJ hcut hw hz
      have hrem := infiniteValue_remainder F entries degree B D C upper hthreshold
        hprofile hordinary hcoefficient q e word J w z hq hword hJ hcut hw hz
      have hwpos : 0 < w :=
        lt_of_lt_of_le (lt_trans (lt_trans zero_lt_one C.threshold_large) hq) hw
      have hpow : C.constant ^ (J + 1) ≤ constant ^ (J + 1) :=
        pow_le_pow_left₀ C.constant_positive.le hconstant_ge_C (J + 1)
      have hfac : 0 ≤ (J.factorial : ℝ) := Nat.cast_nonneg _
      have hrpow : 0 ≤ Real.rpow w
          ((radialJetWeight S.slow word : ℝ) - (J : ℝ)) :=
        Real.rpow_nonneg (le_of_lt hwpos) _
      calc
        ‖infiniteValue C q e word w z - complexProfileJet word
            (radialSlowPartial (F.series entries degree) e J q w)
            (zeroPositiveArguments S.slow z)‖ ≤
            C.constant ^ (J + 1) * (J.factorial : ℝ) *
              Real.rpow w ((radialJetWeight S.slow word : ℝ) - (J : ℝ)) := hrem
        _ ≤ constant ^ (J + 1) * (J.factorial : ℝ) *
              Real.rpow w ((radialJetWeight S.slow word : ℝ) - (J : ℝ)) := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hpow hfac) hrpow
    finite_comparison := by
      intro q R e word w z hq hR hword hw hz
      have hclose := infiniteValue_close_anchor F entries degree B D C upper hthreshold
        hprofile hordinary hcoefficient q e word w z R hq hR hword hw hz
      have hRpos : 0 < R := by
        have hqpos : 0 < q := lt_trans (lt_trans zero_lt_one C.threshold_large) hq
        linarith
      have hexp : Real.exp (-c e * R) ≤ Real.exp (-decay * R) := by
        apply Real.exp_le_exp.mpr
        have hcoeff : -c e ≤ -decay := by linarith [hdecay_le e]
        exact mul_le_mul_of_nonneg_right hcoeff (le_of_lt hRpos)
      calc
        ‖complexProfileJet word (C.coefficient q R e w) (zeroPositiveArguments S.slow z) -
            infiniteValue C q e word w z‖ =
            ‖infiniteValue C q e word w z -
              complexProfileJet word (C.coefficient q R e w) (zeroPositiveArguments S.slow z)‖ := by
          rw [norm_sub_rev]
        _ ≤ K e * tailFactor e * Real.exp (-c e * R) := by simpa [K, tailFactor] using hclose
        _ ≤ constant * Real.exp (-decay * R) := by
          calc
            K e * tailFactor e * Real.exp (-c e * R) ≤
                constant * Real.exp (-c e * R) :=
              mul_le_mul_of_nonneg_right (hconstant_tail e) (Real.exp_pos _).le
            _ ≤ constant * Real.exp (-decay * R) :=
              mul_le_mul_of_nonneg_left hexp hconstant_pos.le
  }⟩

end Hilbert16.AdditiveB
