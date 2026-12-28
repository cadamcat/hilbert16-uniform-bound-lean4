import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.ComparisonSampleCover
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.FlagContours.Slice
/-! # The vertical jet of an actual free path -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.FlagContours
open scoped ContDiff

/-- Real derivatives of a holomorphic germ restricted to an affine line. -/
theorem holomorphicLine_realJet {f : ℂ → ℂ} {U : Set ℂ} (openU : IsOpen U)
    (analytic : AnalyticOnNhd ℂ f U) (x : ℝ) (a c : ℂ) (r : ℕ)
    (hx : c + (x : ℂ) * a ∈ U) :
    realJet r (fun t : ℝ => f (c + (t : ℂ) * a)) x =
      a ^ r * iteratedDeriv r f (c + (x : ℂ) * a) := by
  let L : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight a
  let g : ℝ →ᴬ[ℝ] ℂ := ContinuousAffineMap.const ℝ ℝ c +ᵥ L.toContinuousAffineMap
  have gval (t : ℝ) : g t = c + (t : ℂ) * a := by
    change c + t • a = _
    rw [Complex.real_smul]
  have glinear : g.contLinear = L := by
    change (0 : ℝ →L[ℝ] ℂ) + L = L
    exact zero_add L
  have hx' : g x ∈ U := by rwa [gval]
  have hC : ContDiffAt ℂ r f (g x) := (analytic _ hx').contDiffAt
  have hreal : ContDiffOn ℝ r f U := fun z hz =>
    (((analytic z hz).restrictScalars (𝕜 := ℝ)).contDiffAt).contDiffWithinAt
  have domain : IsOpen (g ⁻¹' U) := openU.preimage g.continuous
  have mapSmooth : ContDiff ℝ r (fun t : ℝ => c + L t) := contDiff_const.add L.contDiff
  have mapEq : (fun t : ℝ => c + L t) = (g : ℝ → ℂ) := rfl
  have gSmooth : ContDiffAt ℝ r g x := (mapEq ▸ mapSmooth).contDiffAt
  have composed : ContDiffAt ℝ r (f ∘ g) x :=
    (hreal.contDiffAt (openU.mem_nhds hx')).comp x gSmooth
  have series := (hreal.ftaylorSeriesWithin openU.uniqueDiffOn).comp_continuousAffineMap g
  have expand := series.eq_iteratedFDerivWithin_of_uniqueDiffOn le_rfl domain.uniqueDiffOn hx'
  have realAt : ContDiffAt ℝ r f (g x) := hreal.contDiffAt (openU.mem_nhds hx')
  change (iteratedFDerivWithin ℝ r f U (g x)).compContinuousLinearMap (fun _ => g.contLinear) =
    iteratedFDerivWithin ℝ r (f ∘ g) (g ⁻¹' U) x at expand
  rw [iteratedFDerivWithin_eq_iteratedFDeriv domain.uniqueDiffOn composed hx',
    iteratedFDerivWithin_eq_iteratedFDeriv openU.uniqueDiffOn realAt hx'] at expand
  have restriction := hC.restrictScalars_iteratedFDeriv (𝕜 := ℝ)
  simp only [Function.comp_apply] at restriction
  rw [← restriction, glinear] at expand
  have write (t : ℝ) : (f ∘ g) t = f (c + (t : ℂ) * a) := congrArg f (gval t)
  rw [show (fun t : ℝ => f (c + (t : ℂ) * a)) = f ∘ g from (funext write).symm]
  simp only [realJet, ← iteratedDeriv_eq_iterate, iteratedDeriv]
  rw [← expand, ← gval]
  change ((iteratedFDeriv ℂ r f (g x)) fun _ => (1 : ℝ) • a) =
    a ^ r * (iteratedFDeriv ℂ r f (g x)) (fun _ => 1)
  simp only [one_smul]
  simpa only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (iteratedFDeriv ℂ r f (g x)).map_smul_univ (fun _ => a) (fun _ => 1)

/-- The horizontal and signed vertical jets of an actual free
exponential have the same norms. Source: `04-calculus.tex:588–605,856–869`. -/
theorem signedFreePathJet_bound {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) (sign : Bool) (band : Fin m) (l : Fin k)
    (r : ℕ) {u v : ℝ} (kept : band ≤ F.freeNode l) (order : r ≤ G.jetOrder)
    (inside : atHeight sign u v ∈ (G.room sign band).domain) :
    ‖realJet r (fun t => Complex.exp (P.freeLog (atHeight sign u t) l)) v‖ ≤
      Real.exp (G.constant * P.referenceLog (F.freeNode l) u) := by
  let f := fun z => Complex.exp (P.freeLog z l)
  have analytic : AnalyticOnNhd ℂ f P.domain := by
    intro z hz
    exact (((ContinuousLinearMap.proj l : ComplexSpace k →L[ℂ] ℂ).analyticAt _).comp
      (P.freeLog_analytic z hz)).cexp
  let a := Complex.I * (lateralSign sign : ℂ)
  have z : atHeight sign u v = (u : ℂ) + (v : ℂ) * a := by
    simp only [atHeight, a]
    ring
  have vertical (t : ℝ) : atHeight sign u t = (u : ℂ) + (t : ℂ) * a := by
    simp only [atHeight, a]
    ring
  have line := holomorphicLine_realJet P.domain_open analytic v a (u : ℂ) r
    (z ▸ G.path_domain sign band inside)
  let w := atHeight sign u v
  have realPart : w.re = u := atHeight_re sign u v
  have horizontalPoint : Complex.I * (w.im : ℂ) + (u : ℂ) * 1 = w := by
    calc
      _ = (w.re : ℂ) + (w.im : ℂ) * Complex.I := by rw [realPart]; ring
      _ = w := Complex.re_add_im w
  have horizontal := holomorphicLine_realJet P.domain_open analytic u 1
    (Complex.I * (w.im : ℂ)) r (by
      rw [horizontalPoint]
      exact G.path_domain sign band inside)
  have old := G.free_path_jets sign band l r (atHeight sign u v) kept order inside
  rw [atHeight_re] at old
  have horizontalCurve : (fun t : ℝ => f ((t : ℂ) + Complex.I * w.im)) =
      (fun t : ℝ => f (Complex.I * w.im + (t : ℂ) * 1)) := by
    funext t
    rw [mul_one, add_comm]
  have horizont : realJet r (fun t : ℝ => f ((t : ℂ) + Complex.I * w.im)) u =
      iteratedDeriv r f w := by
    rw [horizontalCurve]
    simpa only [horizontalPoint, one_pow, one_mul] using horizontal
  change ‖realJet r (fun t : ℝ => f ((t : ℂ) + Complex.I * (atHeight sign u v).im)) u‖ ≤ _ at old
  rw [horizont] at old
  change ‖realJet r (fun t => f (atHeight sign u t)) v‖ ≤ _
  simp_rw [vertical]
  rw [line, ← z, norm_mul, norm_pow]
  simpa [a, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_lateralSign] using old

#print axioms holomorphicLine_realJet
#print axioms signedFreePathJet_bound

end Hilbert16.CleanRoom
