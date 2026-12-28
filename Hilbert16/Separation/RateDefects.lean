import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.LateralGluing
/-!
Exact anti-Cauchy–Riemann defects of the triangular logarithms and rates,
with the actual background source decompositions used in §3,
lines 379–411. All derivatives are taken before estimating their size.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

/-- The real-coordinate anti-Cauchy–Riemann defect. -/
noncomputable def pathDefect (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  fderiv ℝ f z Complex.I - Complex.I * fderiv ℝ f z 1

/-- Local equality preserves the actual defect. -/
theorem pathDefect_congr {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    pathDefect f z = pathDefect g z := by
  unfold pathDefect
  rw [h.fderiv_eq]

theorem pathDefect_add {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    pathDefect (fun w => f w + g w) z = pathDefect f z + pathDefect g z := by
  simp only [pathDefect, fderiv_fun_add hf hg, add_apply]
  ring

theorem pathDefect_const_mul {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (c : ℂ) :
    pathDefect (fun w => c * f w) z = c * pathDefect f z := by
  simp only [pathDefect, fderiv_const_mul hf c, smul_apply, smul_eq_mul]
  ring

/-- The defect obeys the full product rule for actual differentiable functions. -/
theorem pathDefect_mul {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    pathDefect (fun w => f w * g w) z = f z * pathDefect g z + g z * pathDefect f z := by
  simp only [pathDefect, fderiv_fun_mul hf hg, add_apply, smul_apply, smul_eq_mul]
  ring

/-- Exponentiating a logarithm multiplies its defect by its actual rate. -/
theorem pathDefect_exp {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    pathDefect (fun w => Complex.exp (f w)) z = Complex.exp (f z) * pathDefect f z := by
  simp only [pathDefect, hf.hasFDerivAt.cexp.fderiv, smul_apply, smul_eq_mul]
  ring

theorem pathDefect_sum {m : ℕ} {f : Fin m → ℂ → ℂ} {z : ℂ}
    (hf : ∀ l, DifferentiableAt ℝ (f l) z) :
    pathDefect (fun w => ∑ l, f l w) z = ∑ l, pathDefect (f l) z := by
  simp only [pathDefect, fderiv_fun_sum (fun l _ => hf l), sum_apply,
    Finset.mul_sum, Finset.sum_sub_distrib]

/-- A complex differentiable function has zero anti-Cauchy–Riemann defect. -/
theorem pathDefect_eq_zero_of_differentiableAt {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) : pathDefect f z = 0 := by
  unfold pathDefect
  simp only [hf.fderiv_restrictScalars ℝ]
  change (fderiv ℂ f z) Complex.I - Complex.I * (fderiv ℂ f z) 1 = 0
  have hI := (fderiv ℂ f z).map_smul Complex.I (1 : ℂ)
  simpa only [smul_eq_mul, mul_one, sub_eq_zero] using hI

/-- The original broad band is open; no collar-width regularity is needed. -/
theorem bandRoom_domain_isOpen {sign : Bool} (B : BandRoom sign) : IsOpen B.domain := by
  have hheight : Continuous (signedHeight sign) := by
    exact continuous_const.mul Complex.continuous_im
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt (B.continuous_lower.comp Complex.continuous_re) hheight).inter
      (isOpen_lt hheight (B.continuous_upper.comp Complex.continuous_re)))

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The current lifted logarithms are real differentiable inside each band. -/
theorem band_logarithm_differentiableAt (geometry : AngularGeometry P)
    {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (geometry.room sign j).domain) (l : Fin m) :
    DifferentiableAt ℝ ((geometry.determination sign j).logarithm l) z := by
  have hdom := geometry.domain_inside sign j hz
  have hd := ((geometry.determination sign j).logarithm_smooth l).differentiableOn (by simp) z hdom
  exact hd.differentiableAt ((geometry.determination sign j).domain_open.mem_nhds hdom)

/-- The current background components are real differentiable in the same band. -/
theorem band_background_differentiableAt (geometry : AngularGeometry P)
    {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (geometry.room sign j).domain) (r : Fin m) :
    DifferentiableAt ℝ (fun w => (geometry.determination sign j).background w r) z := by
  have hdom := geometry.domain_inside sign j hz
  have hsmooth := contDiffOn_pi.mp (geometry.determination sign j).background_smooth r
  exact (hsmooth.differentiableOn (by simp) z hdom).differentiableAt
    ((geometry.determination sign j).domain_open.mem_nhds hdom)

/-- A free lifted logarithm retains the holomorphic free input's zero defect. -/
theorem band_free_logarithm_defect (geometry : AngularGeometry P)
    {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (geometry.room sign j).domain) (r : Fin k) :
    pathDefect ((geometry.determination sign j).logarithm (F.freeNode r)) z = 0 := by
  let D := geometry.determination sign j
  have hdom := geometry.domain_inside sign j hz
  have hlocal : D.logarithm (F.freeNode r) =ᶠ[𝓝 z] (fun w => P.freeLog w r) := by
    filter_upwards [D.domain_open.mem_nhds hdom] with w hw
    exact D.free_identity w hw r
  have han := analyticAt_pi_iff.mp (P.freeLog_analytic z (geometry.path_domain sign j hz)) r
  exact (pathDefect_congr hlocal).trans (pathDefect_eq_zero_of_differentiableAt han.differentiableAt)

/-- The dependent logarithm's actual defect is the exact triangular sum of
later rate defects and its own current background defect. -/
theorem band_dependent_logarithm_defect (geometry : AngularGeometry P)
    {sign : Bool} {j r : Fin m} {z : ℂ}
    (hz : z ∈ (geometry.room sign j).domain) (hr : r ∉ Set.range F.freeNode) :
    pathDefect ((geometry.determination sign j).logarithm r) z =
      (∑ l, (F.coefficient r l : ℂ) * (geometry.determination sign j).scale l z *
        pathDefect ((geometry.determination sign j).logarithm l) z) +
      pathDefect (fun w => (geometry.determination sign j).background w r) z := by
  let D := geometry.determination sign j
  have hdom := geometry.domain_inside sign j hz
  have hlocal : D.logarithm r =ᶠ[𝓝 z]
      (fun w => (∑ l, (F.coefficient r l : ℂ) * Complex.exp (D.logarithm l w)) +
        D.background w r) := by
    filter_upwards [D.domain_open.mem_nhds hdom] with w hw
    exact D.dependency_identity w hw r hr
  have hlog (l : Fin m) := band_logarithm_differentiableAt geometry hz l
  have hterm (l : Fin m) := (hlog l).cexp.const_mul (F.coefficient r l : ℂ)
  have hsum := DifferentiableAt.fun_sum (fun l (_ : l ∈ (Finset.univ : Finset (Fin m))) => hterm l)
  rw [pathDefect_congr hlocal, pathDefect_add hsum (band_background_differentiableAt geometry hz r),
    pathDefect_sum hterm]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [pathDefect_const_mul (hlog l).cexp, pathDefect_exp (hlog l)]
  simp only [BandDetermination.scale, mul_assoc]

/-- The exact exponential chain rule applies to every current scale. -/
theorem band_scale_defect (geometry : AngularGeometry P)
    {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (geometry.room sign j).domain) (l : Fin m) :
    pathDefect ((geometry.determination sign j).scale l) z =
      (geometry.determination sign j).scale l z *
        pathDefect ((geometry.determination sign j).logarithm l) z :=
  pathDefect_exp (band_logarithm_differentiableAt geometry hz l)

variable {Tag : Type} {n : ℕ} {b : Space n} {C : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}

/-- The actual source decomposition for a current background is part of
every controlled request, with its path direction and zeroth jet retained. -/
noncomputable def backgroundPathSources (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (i : ι) (sign : Bool) (j r : Fin m) :
    SourceDecomposition (E i) sign j (.background sign j r) [] .path G.bounds.threshold :=
  G.bounds.sources i sign j (.background sign j r) (Or.inr (Or.inl ⟨r, rfl⟩)) [] Q.zeroth .path

/-- The defect of the actual current background is exactly its supported
finite source sum below the side of the band and in the forward window,
without assuming individual source measurability.
Source: 03-separation.tex:91–147,174–205. -/
theorem band_background_defect_eq_sources (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) {i : ι} {sign : Bool} {j r : Fin m} {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign j).belowSide)
    (hwin : (A.test i).InWindow G.bounds.threshold z.re) :
    pathDefect (fun w => ((A.test i).geometry.determination sign j).background w r) z =
      ∑ q, ((backgroundPathSources G Q i sign j r).source q).value z := by
  have hlocal : (fun w => ((A.test i).geometry.determination sign j).background w r) =ᶠ[𝓝 z]
      ((E i).background sign j r).jet [] := by
    filter_upwards [(bandRoom_domain_isOpen ((A.test i).geometry.room sign j)).mem_nhds hz.1]
      with w hw
    exact ((E i).background_identity sign j r w hw).symm
  rw [pathDefect_congr hlocal]
  exact (backgroundPathSources G Q i sign j r).exact_sum z ⟨⟨hz, hwin⟩, trivial⟩

end Hilbert16.Separation

#print axioms Hilbert16.Separation.pathDefect_exp
#print axioms Hilbert16.Separation.pathDefect_eq_zero_of_differentiableAt
#print axioms Hilbert16.Separation.bandRoom_domain_isOpen
#print axioms Hilbert16.Separation.band_free_logarithm_defect
#print axioms Hilbert16.Separation.band_dependent_logarithm_defect
#print axioms Hilbert16.Separation.band_scale_defect
#print axioms Hilbert16.Separation.band_background_defect_eq_sources
