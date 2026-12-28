import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.OneRateLayers.PathSupply.Pending.ChartBackgroundGlobal
import Hilbert16.OneRateLayers.PathSupply.Pending.FlagLogReal
import Hilbert16.OneRateLayers.PathSupply.Pending.FlagLogSmoothReal
import Hilbert16.OneRateLayers.Pending.FlagLogDependent
import Hilbert16.OneRateLayers.Pending.FlagLogFree
/-!
# Chart paths over explicit free paths

The free logarithms of an explicit path are kept, its real backgrounds are
replaced by the chart backgrounds along a real-symmetric ordinary function,
and the dependent real logarithms are recomputed from the exact triangular
relations. The ordinary function stays in the chart domain on the whole real
line, so the chart backgrounds along it are real analytic there.

Source: `02-flags.tex:338–364` (ordinary inputs varying with bounded
derivatives, the same free paths); `04-calculus.tex:141–173`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

/-- The chart path over `P₀` along `f`, started at `s`: the free logarithms, domain,
anchor, smallest node and exceptional data of `P₀`, the chart backgrounds along `f`
as real backgrounds, and real logarithms solving the triangular relations.
Source: `02-flags.tex:338–364`; `04-calculus.tex:141–173`. -/
theorem exists_chartPath (E : FlagChartExtension C) (P₀ : FreePath F) (f : ℂ → ComplexSpace n)
    {s : ℝ} (hs : P₀.start ≤ s) (hsa : s < P₀.anchor)
    (hf : ∀ u : ℝ, f u ∈ E.domain ∧ AnalyticAt ℂ f u)
    (hreal : ∀ u : ℝ, ∀ l, (E.background (f u) l).im = 0) :
    ∃ P : FreePath F, P.domain = P₀.domain ∧ P.start = s ∧ P.anchor = P₀.anchor ∧
      P.freeLog = P₀.freeLog ∧ P.uncappedAnchor = P₀.uncappedAnchor ∧
      P.smallestNode = P₀.smallestNode ∧
      ∀ u, s < u → ∀ l, (P.referenceBackground u l : ℂ) = E.background (f u) l := by
  classical
  set bg : ℝ → Space m := fun u l => (E.background (f u) l).re with hbg
  have hbg_smooth : ContDiff ℝ ⊤ bg := contDiff_pi.2 fun l => chartBackground_re_contDiff E hf l
  set freeRef : ℝ → Fin k → ℝ := fun u l => P₀.referenceLog (F.freeNode l) u with hfreeRef
  set L : Fin m → ℝ → ℝ := fun i u =>
    (flagLogVector F (fun l => (bg u l : ℂ)) (fun l => (freeRef u l : ℂ)) i).re with hL
  have hL_smooth : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (L i) := by
    intro i
    have hB : ContDiff ℝ (⊤ : ℕ∞) (fun u => fun l => (bg u l : ℂ)) :=
      contDiff_pi.2 fun l => Complex.ofRealCLM.contDiff.comp ((contDiff_pi.1 hbg_smooth l).of_le le_top)
    have hlam : ContDiff ℝ (⊤ : ℕ∞) (fun u => fun l => (freeRef u l : ℂ)) :=
      contDiff_pi.2 fun l => Complex.ofRealCLM.contDiff.comp (P₀.referenceLog_smooth _)
    exact Complex.reCLM.contDiff.comp (flagLogVector_contDiff F hB hlam i)
  have hL_free : ∀ (l : Fin k) u, L (F.freeNode l) u = P₀.referenceLog (F.freeNode l) u := by
    intro l u
    simp only [hL, flagLogVector_free, Complex.ofReal_re, hfreeRef]
  have hL_real : ∀ i u, ((L i u : ℝ) : ℂ) =
      flagLogVector F (fun l => (bg u l : ℂ)) (fun l => (freeRef u l : ℂ)) i := by
    intro i u
    apply Complex.ext
    · simp [hL]
    · simp only [Complex.ofReal_im]
      exact (flagLogVector_im_eq_zero F (bg u) (freeRef u) i).symm
  have hdep : ∀ i u, i ∉ Set.range F.freeNode →
      L i u = ∑ j, F.coefficient i j * Real.exp (L j u) + bg u i := by
    intro i u hi
    have h := flagLogVector_dependent F (fun l => (bg u l : ℂ)) (fun l => (freeRef u l : ℂ)) hi
    rw [← hL_real i u] at h
    simp_rw [← hL_real _ u] at h
    have h' := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.add_re, Complex.re_sum] at h'
    rw [h']
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
  obtain ⟨l₀, hl₀⟩ := P₀.smallest_free
  refine ⟨{
    domain := P₀.domain
    domain_open := P₀.domain_open
    start := s
    ray := fun u hu => P₀.ray u (lt_of_le_of_lt hs hu)
    anchor := P₀.anchor
    anchor_after_start := hsa
    freeLog := P₀.freeLog
    freeLog_analytic := P₀.freeLog_analytic
    freeLog_real := fun u hu => P₀.freeLog_real u (lt_of_le_of_lt hs hu)
    referenceBackground := bg
    referenceBackground_smooth := hbg_smooth.of_le le_top
    referenceLog := L
    referenceLog_smooth := hL_smooth
    free_agreement := fun i u hu => by
      rw [hL_free]; exact P₀.free_agreement i u (lt_of_le_of_lt hs hu)
    dependent_agreement := fun i u _ hi => hdep i u hi
    smallestNode := P₀.smallestNode
    smallest_last := P₀.smallest_last
    smallest_free := P₀.smallest_free
    smallest_log := fun u hu => by
      rw [← hl₀, hL_free, hl₀]; exact P₀.smallest_log u (lt_of_le_of_lt hs hu)
    uncappedAnchor := P₀.uncappedAnchor
    uncapped_positive := P₀.uncapped_positive }, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro u _ l
  show (((E.background (f u) l).re : ℝ) : ℂ) = E.background (f u) l
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im]; exact (hreal u l).symm

end Hilbert16.OneRateLayers.PathSupply
