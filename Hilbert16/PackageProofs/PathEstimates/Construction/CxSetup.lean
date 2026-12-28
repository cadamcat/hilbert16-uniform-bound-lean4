import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.PathEstimates.Construction.RealInduction
import Hilbert16.PackageProofs.PathEstimates.Construction.RealPaths
import Hilbert16.PackageProofs.PathEstimates.Construction.VertCalc
import Hilbert16.PackageProofs.PathEstimates.Construction.VerticalRegions
/-!
# Vertical segments in the angular ranges

For a band `j` and a real point `u`, the vertical segment `|w| < W / Λ_j(u)`
lies in the angular range of the band. The logarithms of each band
determination restrict to smooth functions on it, and the free logarithms
satisfy their continuation rules on the whole range (identity theorem).
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimates

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
  {X : ExplicitFlagPaths A B} {J : ℕ} (V : ControlledPathVariations X J)

/-- The width of the controlled angular ranges of member `q`: the width of the
variations from the member `first` on; before it the ranges are empty. -/
def effWidth (q : ℕ) : ℝ := if V.first ≤ q then V.width else 0

/-- The half-length of the vertical segment of band `j` at `u`. -/
def segR (q : ℕ) (j : Fin m) (u : ℝ) : ℝ := effWidth V q / (V.path q).rate j u

/-- The open vertical segment of band `j` at `u`. -/
def segOf (q : ℕ) (j : Fin m) (u : ℝ) : Set ℝ := Ioo (-segR V q j u) (segR V q j u)

/-- The angular range of band `j`. -/
def rangeOf (q : ℕ) (j : Fin m) : Set ℂ :=
  angularRange (V.path q) j (effWidth V q) (startOf V q)

/-- A band logarithm restricted to a vertical line. -/
def vfun (q : ℕ) (sign : Bool) (j i : Fin m) (u : ℝ) : ℝ → ℂ :=
  fun w => (V.determination q sign j).logarithm i ((u : ℂ) + Complex.I * w)

variable {V}

theorem effWidth_of_le {q : ℕ} (hq : V.first ≤ q) : effWidth V q = V.width := if_pos hq

theorem effWidth_of_not_le {q : ℕ} (hq : ¬ V.first ≤ q) : effWidth V q = 0 := if_neg hq

theorem effWidth_nonneg (q : ℕ) : 0 ≤ effWidth V q := by
  unfold effWidth; split_ifs
  · have := V.width_large; linarith
  · exact le_rfl

theorem effWidth_le (q : ℕ) : effWidth V q ≤ V.width := by
  unfold effWidth; split_ifs
  · exact le_rfl
  · have := V.width_large; linarith

theorem first_le_of_mem_rangeOf {q : ℕ} {j : Fin m} {z : ℂ} (hz : z ∈ rangeOf V q j) :
    V.first ≤ q := by
  by_contra h
  have h2 := hz.2
  rw [effWidth_of_not_le h, zero_div] at h2
  exact absurd h2 (not_lt.2 (abs_nonneg _))

theorem rangeOf_eq_of_le {q : ℕ} (hq : V.first ≤ q) (j : Fin m) :
    rangeOf V q j = angularRange (V.path q) j V.width (startOf V q) := by
  unfold rangeOf; rw [effWidth_of_le hq]

theorem first_le_of_mem_segOf {q : ℕ} {j : Fin m} {u w : ℝ} (hw : w ∈ segOf V q j u) :
    V.first ≤ q := by
  by_contra h
  have h1 := hw.1
  have h2 := hw.2
  unfold segR at h1 h2
  rw [effWidth_of_not_le h, zero_div] at h1 h2
  linarith

theorem isOpen_segOf (q : ℕ) (j : Fin m) (u : ℝ) : IsOpen (segOf V q j u) := isOpen_Ioo

theorem point_re (u w : ℝ) : ((u : ℂ) + Complex.I * w).re = u := by simp

theorem point_im (u w : ℝ) : ((u : ℂ) + Complex.I * w).im = w := by simp

theorem mem_rangeOf {q : ℕ} {j : Fin m} {u w : ℝ} (hu : startOf V q < u) (hw : w ∈ segOf V q j u) :
    (u : ℂ) + Complex.I * w ∈ rangeOf V q j := by
  refine ⟨by rw [point_re]; exact hu, ?_⟩
  rw [point_re, point_im]
  exact abs_lt.2 ⟨hw.1, hw.2⟩

/-- A point of a band segment lies in the angular range of the variations. -/
theorem mem_wrange {q : ℕ} {j : Fin m} {u w : ℝ} (hu : startOf V q < u)
    (hw : w ∈ segOf V q j u) :
    (u : ℂ) + Complex.I * w ∈ angularRange (V.path q) j V.width ((V.path q).anchor - B) := by
  have h := mem_rangeOf hu hw
  rw [rangeOf_eq_of_le (first_le_of_mem_segOf hw)] at h
  exact h

theorem rangeOf_subset_domain (q : ℕ) (sign : Bool) (j : Fin m) :
    rangeOf V q j ⊆ (V.determination q sign j).domain := fun z hz => by
  have hq := first_le_of_mem_rangeOf hz
  rw [rangeOf_eq_of_le hq] at hz
  exact V.domain q hq sign j hz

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
    rangeOf V q j = verticalRegion (startOf V q) (fun u => effWidth V q / (V.path q).rate j u) := rfl

/-- The identity theorem on an angular range: a formula analytic on the range
that agrees with a free logarithm on the explicit path's domain agrees with
it on the whole range. -/
theorem freeLog_eqOn_range {q : ℕ} {j : Fin m} (hpos : ∀ u, startOf V q < u → 0 < (V.path q).rate j u)
    {l : Fin k} {E : ℂ → ℂ} (hE : AnalyticOnNhd ℂ E (rangeOf V q j))
    (hX : ∀ z ∈ (X.path q).domain, (V.path q).freeLog z l = E z) :
    EqOn (fun z => (V.path q).freeLog z l) E (rangeOf V q j) := by
  by_cases hq : V.first ≤ q
  swap
  · intro z hz; exact absurd (first_le_of_mem_rangeOf hz) hq
  have hw : ContinuousOn (fun u => effWidth V q / (V.path q).rate j u) (Ioi (startOf V q)) :=
    (continuous_const.continuousOn).div (rate_continuous q j).continuousOn
      (fun u hu => (hpos u hu).ne')
  have hwpos : ∀ u, startOf V q < u → 0 < effWidth V q / (V.path q).rate j u := fun u hu =>
    div_pos (by rw [effWidth_of_le hq]; have := V.width_large; linarith) (hpos u hu)
  rw [rangeOf_eq] at hE ⊢
  have hf : AnalyticOnNhd ℂ (fun z => (V.path q).freeLog z l)
      (verticalRegion (startOf V q) (fun u => effWidth V q / (V.path q).rate j u)) := by
    intro z hz
    have hz' : z ∈ (V.path q).domain := V.path_domain q hq j (by
      rw [← rangeOf_eq, rangeOf_eq_of_le hq] at hz; exact hz)
    exact analyticAt_pi_iff.1 ((V.path q).freeLog_analytic z hz') l
  refine eqOn_verticalRegion hw hwpos hf hE (X.path q).domain_open
    (u₀ := startOf V q + 1) (by linarith) ((X.path q).ray _ (by
      have := X_start_lt V q; linarith)) ?_
  intro z hz
  exact hX z hz

/-- The band logarithm of a free node is the free logarithm. -/
theorem logarithm_free {q : ℕ} {sign : Bool} {j : Fin m} {l : Fin k} {z : ℂ}
    (hz : z ∈ rangeOf V q j) :
    (V.determination q sign j).logarithm (F.freeNode l) z = (V.path q).freeLog z l :=
  (V.determination q sign j).free_identity z (rangeOf_subset_domain q sign j hz) l

end Hilbert16.PackageProofs.PathEstimates
