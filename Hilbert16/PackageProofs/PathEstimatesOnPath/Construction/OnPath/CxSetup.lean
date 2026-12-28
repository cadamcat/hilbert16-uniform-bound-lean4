import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.VertCalc
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.VerticalRegions
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealInduction
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealPaths
/-!
# Vertical segments in the angular ranges

For a band `j` and a real point `u`, the vertical segment `|w| < W / Λ_j(u)`
lies in the angular range of the band. The logarithms of each band
determination restrict to smooth functions on it, and the free logarithms
satisfy their continuation rules on the whole range (identity theorem).
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath

open Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
  {X : ExplicitFlagPaths A B} {J : ℕ} (V : ControlledPathVariations X J)
variable [FirstZero V]

/-- The half-length of the vertical segment of band `j` at `u`. -/
def segR (q : ℕ) (j : Fin m) (u : ℝ) : ℝ := V.width / (V.path q).rate j u

/-- The open vertical segment of band `j` at `u`. -/
def segOf (q : ℕ) (j : Fin m) (u : ℝ) : Set ℝ := Ioo (-segR V q j u) (segR V q j u)

/-- The angular range of band `j`. -/
def rangeOf (q : ℕ) (j : Fin m) : Set ℂ :=
  angularRange (V.path q) j V.width (startOf V q)

/-- A band logarithm restricted to a vertical line. -/
def vfun (q : ℕ) (sign : Bool) (j i : Fin m) (u : ℝ) : ℝ → ℂ :=
  fun w => (V.determination q sign j).logarithm i ((u : ℂ) + Complex.I * w)

variable {V}

theorem isOpen_segOf (q : ℕ) (j : Fin m) (u : ℝ) : IsOpen (segOf V q j u) := isOpen_Ioo

theorem point_re (u w : ℝ) : ((u : ℂ) + Complex.I * w).re = u := by simp

theorem point_im (u w : ℝ) : ((u : ℂ) + Complex.I * w).im = w := by simp

theorem mem_rangeOf {q : ℕ} {j : Fin m} {u w : ℝ} (hu : startOf V q < u) (hw : w ∈ segOf V q j u) :
    (u : ℂ) + Complex.I * w ∈ rangeOf V q j := by
  refine ⟨by rw [point_re]; exact hu, ?_⟩
  rw [point_re, point_im]
  exact abs_lt.2 ⟨hw.1, hw.2⟩

theorem rangeOf_subset_domain (q : ℕ) (sign : Bool) (j : Fin m) :
    rangeOf V q j ⊆ (V.determination q sign j).domain := V.domain q (first_le V q) sign j

theorem vfun_smooth {q : ℕ} (sign : Bool) {j : Fin m} (i : Fin m) {u : ℝ} (hu : startOf V q < u) :
    VSm (vfun V q sign j i u) (segOf V q j u) := by
  intro n
  have hlog := ((V.determination q sign j).logarithm_smooth i).of_le
    (show ((n : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) by exact_mod_cast le_top)
  have hmap : ContDiff ℝ n (fun w : ℝ => (u : ℂ) + Complex.I * w) :=
    contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff)
  exact hlog.comp hmap.contDiffOn
    (fun w hw => rangeOf_subset_domain q sign j (mem_rangeOf hu hw))

theorem rate_continuous (q : ℕ) (j : Fin m) : Continuous ((V.path q).rate j) := by
  have h := (V.path q).referenceLog_smooth j
  exact (h.of_le (show ((1 : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) by exact_mod_cast le_top)).continuous_deriv
    le_rfl

theorem rangeOf_eq (q : ℕ) (j : Fin m) :
    rangeOf V q j = verticalRegion (startOf V q) (fun u => V.width / (V.path q).rate j u) := rfl

/-- The identity theorem on the part of an angular range beyond a point after
which the rate is positive: a formula analytic there that agrees with a free
logarithm on the explicit path's domain agrees with it there. -/
theorem freeLog_eqOn_range {q : ℕ} {j : Fin m} {s' : ℝ} (hs : startOf V q ≤ s')
    (hpos : ∀ u, s' < u → 0 < (V.path q).rate j u)
    {l : Fin k} {E : ℂ → ℂ} (hE : AnalyticOnNhd ℂ E (rangeOf V q j ∩ {z | s' < z.re}))
    (hX : ∀ z ∈ (X.path q).domain, (V.path q).freeLog z l = E z) :
    ∀ z ∈ rangeOf V q j, s' < z.re → (V.path q).freeLog z l = E z := by
  have hw : ContinuousOn (fun u => V.width / (V.path q).rate j u) (Ioi s') :=
    (continuous_const.continuousOn).div (rate_continuous q j).continuousOn
      (fun u hu => (hpos u hu).ne')
  have hwpos : ∀ u, s' < u → 0 < V.width / (V.path q).rate j u := fun u hu =>
    div_pos (by have := V.width_large; linarith) (hpos u hu)
  have hsub : verticalRegion s' (fun u => V.width / (V.path q).rate j u) =
      rangeOf V q j ∩ {z | s' < z.re} := by
    ext z
    simp only [verticalRegion, rangeOf, angularRange, mem_inter_iff, mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨lt_of_le_of_lt hs h1, h2⟩, h1⟩
    · rintro ⟨⟨_, h2⟩, h1⟩; exact ⟨h1, h2⟩
  have hf : AnalyticOnNhd ℂ (fun z => (V.path q).freeLog z l)
      (verticalRegion s' (fun u => V.width / (V.path q).rate j u)) := by
    intro z hz
    rw [hsub] at hz
    exact analyticAt_pi_iff.1 ((V.path q).freeLog_analytic z (V.path_domain q (first_le V q) j hz.1)) l
  rw [← hsub] at hE
  have heq := eqOn_verticalRegion hw hwpos hf hE (X.path q).domain_open
    (u₀ := s' + 1) (by linarith) ((X.path q).ray _ (by
      have := X_start_lt V q; linarith)) (fun z hz => hX z hz)
  intro z hz hzs
  exact heq (by rw [hsub]; exact ⟨hz, hzs⟩)

/-- The band logarithm of a free node is the free logarithm. -/
theorem logarithm_free {q : ℕ} {sign : Bool} {j : Fin m} {l : Fin k} {z : ℂ}
    (hz : z ∈ rangeOf V q j) :
    (V.determination q sign j).logarithm (F.freeNode l) z = (V.path q).freeLog z l :=
  (V.determination q sign j).free_identity z (rangeOf_subset_domain q sign j hz) l

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath
