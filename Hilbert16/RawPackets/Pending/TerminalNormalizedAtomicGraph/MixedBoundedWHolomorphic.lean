import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWProfiles
/-! # The independent bounded-clock mixed gauge field -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

theorem mixedBoundedWProfiles_coord_analytic (R : MixedRateList) (j : Fin R.count)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {W t E e : X → ℂ} {x : X} (hW : AnalyticAt ℂ W x) (ht : AnalyticAt ℂ t x)
    (hE : AnalyticAt ℂ E x) (he : AnalyticAt ℂ e x) :
    AnalyticAt ℂ (fun u => (if 0 < R.intercept j then E u else e u) *
      Complex.exp (-(R.slope j : ℂ) * W u * t u)) x := by
  have hprofile : AnalyticAt ℂ (fun u => Complex.exp (-(R.slope j : ℂ) * W u * t u)) x :=
    ((analyticAt_const.mul hW).mul ht).cexp' 
  by_cases h : 0 < R.intercept j
  · simpa only [h, ite_true] using! hE.mul hprofile
  · simpa only [h, ite_false] using! he.mul hprofile

theorem mixedBoundedWSourceArgument_analytic (S : MixedSpec) (v : ℝ) (pure : Bool)
    (x : MixedBoundedWPoint S ℂ) :
    AnalyticAt ℂ (mixedBoundedWSourceArgument Complex.exp S (v : ℂ) pure) x := by
  have hp (i : Fin (2 + mixedBoundedWFieldCount S)) : AnalyticAt ℂ
      (fun y : MixedBoundedWPoint S ℂ => y i) x :=
    (ContinuousLinearMap.proj i : MixedBoundedWPoint S ℂ →L[ℂ] ℂ).analyticAt x
  have hW : AnalyticAt ℂ (mixedBoundedWClock S) x := hp _
  have ht : AnalyticAt ℂ (mixedBoundedWTime S) x := hp _
  have hg : AnalyticAt ℂ (fun y : MixedBoundedWPoint S ℂ =>
      if S.damped then Complex.exp (-mixedBoundedWClock S y * mixedBoundedWTime S y) else 1) x := by
    cases h : S.damped
    · simpa only [h, Bool.false_eq_true, ite_false] using (analyticAt_const : AnalyticAt ℂ (fun _ : MixedBoundedWPoint S ℂ => (1 : ℂ)) x)
    · simpa only [h, ite_true] using! (hW.neg.mul ht).cexp'
  apply AnalyticAt.pi
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp only [mixedBoundedWSourceArgument, Fin.append_left, mixedBoundedWProfiles]
        apply mixedBoundedWProfiles_coord_analytic S.left j hW ht
        · cases pure <;> first | exact hp _ | exact analyticAt_const
        · exact hp _
      · simp only [mixedBoundedWSourceArgument, Fin.append_left, Fin.append_right, mixedBoundedWProfiles]
        apply mixedBoundedWProfiles_coord_analytic S.right j hW (analyticAt_const.sub ht)
        · cases pure <;> first | exact hp _ | exact analyticAt_const
        · exact hp _
    · simp only [mixedBoundedWSourceArgument, Fin.append_left, Fin.append_right]
      exact hg.mul (analyticAt_const.add (hp _))
  · simpa only [mixedBoundedWSourceArgument, Fin.append_right, mixedBoundedWOrdinary] using hp _

theorem mixedBoundedWDomain_open (S : MixedSpec) (v : ℝ) : IsOpen (mixedBoundedWDomain S v) :=
  (S.field.domain_open.preimage (continuous_iff_continuousAt.mpr fun x =>
    (mixedBoundedWSourceArgument_analytic S v false x).continuousAt)).inter
  (S.field.domain_open.preimage (continuous_iff_continuousAt.mpr fun x =>
    (mixedBoundedWSourceArgument_analytic S v true x).continuousAt))

theorem mixedBoundedWValue_analytic (S : MixedSpec) (v : ℝ) :
    AnalyticOnNhd ℂ (mixedBoundedWValue S v) (mixedBoundedWDomain S v) := by
  intro x hx
  have hf := ((S.field.analytic _ hx.1).comp (mixedBoundedWSourceArgument_analytic S v false x)).sub
    ((S.field.analytic _ hx.2).comp (mixedBoundedWSourceArgument_analytic S v true x))
  have hp (i : Fin (2 + mixedBoundedWFieldCount S)) : AnalyticAt ℂ
      (fun y : MixedBoundedWPoint S ℂ => y i) x :=
    (ContinuousLinearMap.proj i : MixedBoundedWPoint S ℂ →L[ℂ] ℂ).analyticAt x
  have hg : AnalyticAt ℂ (fun y : MixedBoundedWPoint S ℂ =>
      if S.damped then Complex.exp (mixedBoundedWClock S y * mixedBoundedWTime S y) else 1) x := by
    cases h : S.damped
    · simpa only [h, Bool.false_eq_true, ite_false] using (analyticAt_const : AnalyticAt ℂ (fun _ : MixedBoundedWPoint S ℂ => (1 : ℂ)) x)
    · simpa only [h, ite_true] using! ((show AnalyticAt ℂ (mixedBoundedWClock S) x from hp _).mul
        (show AnalyticAt ℂ (mixedBoundedWTime S) x from hp _)).cexp'
  exact hg.mul hf

theorem mixedBoundedWSourceArgument_complexify (S : MixedSpec) (v : ℝ) (pure : Bool)
    (x : MixedBoundedWPoint S ℝ) :
    mixedBoundedWSourceArgument Complex.exp S (v : ℂ) pure (complexify x) =
      complexify (mixedBoundedWSourceArgument Real.exp S v pure x) := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · cases pure <;> by_cases h : 0 < S.left.intercept j <;>
          simp [h, mixedBoundedWSourceArgument, mixedBoundedWProfiles, mixedBoundedWClock,
            mixedBoundedWTime, mixedBoundedWFastLeft, mixedBoundedWSlowLeft, complexify, Complex.ofReal_exp]
      · cases pure <;> by_cases h : 0 < S.right.intercept j <;>
          simp [h, mixedBoundedWSourceArgument, mixedBoundedWProfiles, mixedBoundedWClock,
            mixedBoundedWTime, mixedBoundedWFastRight, mixedBoundedWSlowRight, complexify, Complex.ofReal_exp]
    · cases h : S.damped <;>
        simp [mixedBoundedWSourceArgument, mixedBoundedWState, mixedBoundedWClock,
          mixedBoundedWTime, complexify, h, Complex.ofReal_exp]
  · simp [mixedBoundedWSourceArgument, mixedBoundedWOrdinary, complexify]

theorem mixedBoundedWValue_real (S : MixedSpec) (v : ℝ) (x : MixedBoundedWPoint S ℝ)
    (hx : complexify x ∈ mixedBoundedWDomain S v) :
    (mixedBoundedWValue S v (complexify x)).im = 0 := by
  have hmfalse : complexify (mixedBoundedWSourceArgument Real.exp S v false x) ∈ S.field.domain := by
    rw [← mixedBoundedWSourceArgument_complexify]
    exact hx.1
  have hmtrue : complexify (mixedBoundedWSourceArgument Real.exp S v true x) ∈ S.field.domain := by
    rw [← mixedBoundedWSourceArgument_complexify]
    exact hx.2
  have hfalse := S.field.real_values _ hmfalse
  have htrue := S.field.real_values _ hmtrue
  change (S.field.value (complexify (mixedBoundedWSourceArgument Real.exp S v false x))).im = 0 at hfalse
  change (S.field.value (complexify (mixedBoundedWSourceArgument Real.exp S v true x))).im = 0 at htrue
  unfold mixedBoundedWValue
  rw [mixedBoundedWSourceArgument_complexify, mixedBoundedWSourceArgument_complexify]
  have he : (if S.damped then Complex.exp (mixedBoundedWClock S (complexify x) *
      mixedBoundedWTime S (complexify x)) else 1) =
      ((if S.damped then Real.exp (mixedBoundedWClock S x * mixedBoundedWTime S x) else 1 : ℝ) : ℂ) := by
    cases h : S.damped <;> simp [h, mixedBoundedWClock, mixedBoundedWTime, complexify, Complex.ofReal_exp]
  rw [he]
  simp only [Complex.mul_im, Complex.sub_im, Complex.ofReal_im, zero_mul, add_zero,
    hfalse, htrue, sub_self, mul_zero]

/-- The structural zero identity holds throughout the independent family,
without any tie between the old amplitude copies and new fast layers.
Source: 10-terminal.tex:846–889. -/
theorem mixedBoundedWValue_zero (S : MixedSpec) (v : ℝ) (t y : ℂ)
    (ξ : ComplexSpace (mixedBoundedWParameterCount S)) :
    mixedBoundedWValue S v (mixedBoundedWPack S t y 0 0 ξ) = 0 := by
  have heq : mixedBoundedWSourceArgument Complex.exp S (v : ℂ) false (mixedBoundedWPack S t y 0 0 ξ) =
      mixedBoundedWSourceArgument Complex.exp S (v : ℂ) true (mixedBoundedWPack S t y 0 0 ξ) := by
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
          simp [mixedBoundedWSourceArgument, mixedBoundedWProfiles, mixedBoundedWFastLeft,
            mixedBoundedWFastRight, mixedBoundedWPack, mixedBoundedWFieldParameter]
      · simp only [mixedBoundedWSourceArgument, Fin.append_left, Fin.append_right]
    · simp only [mixedBoundedWSourceArgument, Fin.append_right]
  unfold mixedBoundedWValue
  rw [heq, sub_self, mul_zero]

end Hilbert16.RawPackets
