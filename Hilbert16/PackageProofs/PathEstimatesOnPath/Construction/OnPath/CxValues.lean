import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.AffineSum
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.LineDerivatives
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealCalc
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.TaylorPoly
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.VertCalc
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Auxiliary.BackgroundRealPoint
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxSetup
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealAffine
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealDependent
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealPaths
/-!
# Values and first vertical derivatives on the real ray

At a real point the band logarithms equal the real logarithms, and their
vertical derivative is `I` times the real rate. The background restricted to
a vertical line is controlled by its Taylor polynomial.
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath

open Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
  {X : ExplicitFlagPaths A B} {J : ℕ} {V : ControlledPathVariations X J}
variable [FirstZero V]

/-- The background of node `d` in band `j` along a vertical line. -/
def bgv (V : ControlledPathVariations X J) (q : ℕ) (sign : Bool) (j d : Fin m) (u : ℝ) :
    ℝ → ℂ := fun w => (V.determination q sign j).background ((u : ℂ) + Complex.I * w) d

theorem zero_mem_segOf {q : ℕ} {j : Fin m} {u : ℝ} (hpos : 0 < (V.path q).rate j u) :
    (0 : ℝ) ∈ segOf V q j u := by
  have : 0 < segR V q j u := div_pos (by have := V.width_large; linarith) hpos
  exact ⟨by linarith, this⟩

theorem bgv_eqOn {q : ℕ} (sign : Bool) {j : Fin m} (d : Fin m) {u : ℝ} (hu : startOf V q < u) :
    EqOn (bgv V q sign j d u) (fun w => (V.background q sign j d).value ((u : ℂ) + Complex.I * w))
      (segOf V q j u) := fun w hw =>
  (V.current_background q (first_le V q) sign j d (mem_rangeOf hu hw)).symm

theorem bgv_smooth {q : ℕ} (sign : Bool) {j : Fin m} (d : Fin m) {u : ℝ} (hu : startOf V q < u) :
    VSm (bgv V q sign j d u) (segOf V q j u) := by
  intro n
  have hb := ((V.determination q sign j).background_smooth).of_le
    (show ((n : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) by exact_mod_cast le_top)
  have hb' : ContDiffOn ℝ n (fun z => (V.determination q sign j).background z d)
      (V.determination q sign j).domain :=
    (contDiff_apply ℝ ℂ d).comp_contDiffOn hb
  have hmap : ContDiff ℝ n (fun w : ℝ => (u : ℂ) + Complex.I * w) :=
    contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff)
  exact hb'.comp hmap.contDiffOn
    (fun w hw => rangeOf_subset_domain q sign j (mem_rangeOf hu hw))

/-- The reference of a controlled background is the real background. -/
theorem background_reference (q : ℕ) (sign : Bool) (j d : Fin m) :
    (V.background q sign j d).reference = fun t => (((V.path q).referenceBackground t d : ℝ) : ℂ) := by
  funext t; exact V.real_background q sign j d t

theorem bgv_jet_eq {q : ℕ} {sign : Bool} {j d : Fin m} {u : ℝ} (hu : startOf V q < u) {w : ℝ}
    (hw : w ∈ segOf V q j u) (r : ℕ) :
    iteratedDeriv r (bgv V q sign j d u) w =
      realJet r (fun w => (V.background q sign j d).value ((u : ℂ) + Complex.I * w)) w := by
  rw [realJet_eq_iteratedDeriv]
  exact (bgv_eqOn sign d hu).iteratedDeriv_of_isOpen (isOpen_segOf q j u) r hw

theorem real_mem_bgDomain {q : ℕ} {sign : Bool} {j d : Fin m} {u : ℝ} (hu : startOf V q < u)
    (hpos : 0 < (V.path q).rate j u) : (u : ℂ) ∈ (V.background q sign j d).domain := by
  have := V.background_domain q (first_le V q) sign j d (mem_rangeOf (w := 0) hu (zero_mem_segOf hpos))
  simpa using this

theorem bgv_zero {q : ℕ} {sign : Bool} {j d : Fin m} {u : ℝ} (hu : startOf V q < u)
    (hpos : 0 < (V.path q).rate j u) :
    bgv V q sign j d u 0 = (((V.path q).referenceBackground u d : ℝ) : ℂ) := by
  have h0 := zero_mem_segOf hpos
  rw [bgv_eqOn sign d hu h0]
  show (V.background q sign j d).value ((u : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) = _
  have hc := (V.background q sign j d).comparison 0 (Nat.zero_le _) u 0
    ((V.background_domain q (first_le V q) sign j d) (mem_rangeOf hu h0))
  simp only [abs_zero, zero_pow (show J + 1 - 0 ≠ 0 by omega), mul_zero, realJet,
    Function.iterate_zero, id, norm_le_zero_iff, sub_eq_zero] at hc
  rw [hc, realTaylor_zero, background_reference]

theorem bgv_deriv_zero (hJ : 1 ≤ J) {q : ℕ} {sign : Bool} {j d : Fin m} {u : ℝ}
    (hu : startOf V q < u) (hpos : 0 < (V.path q).rate j u) :
    deriv (bgv V q sign j d u) 0 =
      Complex.I * ((deriv (fun t => (V.path q).referenceBackground t d) u : ℝ) : ℂ) := by
  have h0 := zero_mem_segOf hpos
  have e := bgv_jet_eq (sign := sign) (d := d) hu h0 1
  rw [iteratedDeriv_one] at e
  rw [e]
  have hc := (V.background q sign j d).comparison 1 hJ u 0
    ((V.background_domain q (first_le V q) sign j d) (mem_rangeOf hu h0))
  rw [abs_zero, zero_pow (show J + 1 - 1 ≠ 0 by omega), mul_zero, norm_le_zero_iff,
    sub_eq_zero] at hc
  rw [hc, deriv_realTaylor_zero J hJ, background_reference]
  have hsm : Smooth (fun t => (V.path q).referenceBackground t d) := fun n =>
    (contDiff_apply ℝ ℝ d).comp (((V.path q).referenceBackground_smooth).of_le
      (by exact_mod_cast le_top))
  rw [realJet_ofReal hsm, iteratedDeriv_one]

/-- Vertical derivatives of the background are bounded on the unit part of
the segment. -/
theorem bgv_jets {q : ℕ} {sign : Bool} {j d : Fin m} {u : ℝ} (hu : startOf V q < u)
    (hpos : 0 < (V.path q).rate j u) {w : ℝ} (hw : w ∈ segOf V q j u) (hw1 : |w| ≤ 1)
    {r : ℕ} (hr : r ≤ J) :
    ‖iteratedDeriv r (bgv V q sign j d u) w‖ ≤ (J + 2) * V.constant := by
  rw [bgv_jet_eq hu hw r]
  have hc := (V.background q sign j d).comparison r hr u w
    ((V.background_domain q (first_le V q) sign j d) (mem_rangeOf hu hw))
  have hCb := V.background_bound q sign j d
  have hdom := real_mem_bgDomain (sign := sign) (d := d) hu hpos
  have hT := norm_realJet_realTaylor_le J (V.background q sign j d).reference u r hw1
    (C := (V.background q sign j d).constant) (fun h hh =>
      Auxiliary.ControlledBackground.realJetBound_at_real (V.background q sign j d) h (by omega) u hdom)
  have hpow : |w| ^ (J + 1 - r) ≤ 1 := pow_le_one₀ (abs_nonneg _) hw1
  have hc0 := (V.background q sign j d).constant_positive
  calc ‖realJet r (fun w => (V.background q sign j d).value ((u : ℂ) + Complex.I * w)) w‖
      ≤ ‖realJet r (fun w => (V.background q sign j d).value ((u : ℂ) + Complex.I * w)) w -
          realJet r (realTaylor J (V.background q sign j d).reference u) w‖ +
        ‖realJet r (realTaylor J (V.background q sign j d).reference u) w‖ := by
        have := norm_le_insert' (realJet r (fun w => (V.background q sign j d).value
          ((u : ℂ) + Complex.I * w)) w) (realJet r (realTaylor J (V.background q sign j d).reference u) w)
        linarith
    _ ≤ (V.background q sign j d).constant * 1 + (J + 1) * (V.background q sign j d).constant :=
        add_le_add (hc.trans (mul_le_mul_of_nonneg_left hpow hc0.le)) hT
    _ ≤ (J + 2) * V.constant := by nlinarith

theorem point_zero (u : ℝ) : (u : ℂ) + Complex.I * ((0 : ℝ) : ℂ) = u := by simp

/-- Downward induction over the nodes. -/
theorem node_induction {P : Fin m → Prop} (h : ∀ i, (∀ j, i < j → P j) → P i) : ∀ i, P i := by
  have key : ∀ n : ℕ, ∀ i : Fin m, m - 1 - i.val = n → P i := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hi
      exact h i fun j hij => ih (m - 1 - j.val) (by simp only [Fin.lt_def] at hij; have := j.isLt; omega) j rfl
  exact fun i => key _ i rfl

theorem vfun_zero {q : ℕ} {sign : Bool} {j : Fin m} {u : ℝ} (hu : startOf V q < u)
    (hpos : 0 < (V.path q).rate j u) :
    ∀ i, vfun V q sign j i u 0 = ((pathLog V q i u : ℝ) : ℂ) := by
  have h0 := zero_mem_segOf hpos
  have hz : (u : ℂ) ∈ rangeOf V q j := by simpa using mem_rangeOf hu h0
  refine node_induction fun i ih => ?_
  simp only [vfun, point_zero]
  by_cases hfree : i ∈ Set.range F.freeNode
  · obtain ⟨l, rfl⟩ := hfree
    rw [logarithm_free hz, freeLog_eq_ofReal V q l hu]
  · rw [(V.determination q sign j).dependency_identity _ (rangeOf_subset_domain q sign j hz) i hfree,
      pathLog_dependent V hfree hu]
    have hb := bgv_zero (sign := sign) (d := i) hu hpos
    simp only [bgv, point_zero] at hb
    rw [hb]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hil : i < l
    · have := ih l hil
      simp only [vfun, point_zero] at this
      rw [this, ← Complex.ofReal_exp]
    · rw [F.triangular i l (not_lt.1 hil)]; simp

theorem vfun_deriv_zero (hJ : 1 ≤ J) {q : ℕ} {sign : Bool} {j : Fin m} {u : ℝ}
    (hu : startOf V q < u) (hpos : 0 < (V.path q).rate j u) :
    ∀ i, deriv (vfun V q sign j i u) 0 = Complex.I * ((deriv (pathLog V q i) u : ℝ) : ℂ) := by
  have h0 := zero_mem_segOf hpos
  have hseg : segOf V q j u ∈ 𝓝 (0 : ℝ) := (isOpen_segOf q j u).mem_nhds h0
  refine node_induction fun i ih => ?_
  by_cases hfree : i ∈ Set.range F.freeNode
  · obtain ⟨l, rfl⟩ := hfree
    set G : ℂ → ℂ := fun z => (V.path q).freeLog z l
    have hGd : DifferentiableOn ℂ G (V.path q).domain := fun z hz =>
      (analyticAt_pi_iff.1 ((V.path q).freeLog_analytic z hz) l).differentiableAt.differentiableWithinAt
    have heq : vfun V q sign j (F.freeNode l) u =ᶠ[𝓝 0] fun t => G ((u : ℂ) + Complex.I * t) := by
      filter_upwards [hseg] with w hw
      exact logarithm_free (mem_rangeOf hu hw)
    have hmem : (u : ℂ) + Complex.I * ((0 : ℝ) : ℂ) ∈ (V.path q).domain := by
      rw [point_zero]; exact (V.path q).ray u ((V_start_lt V q).trans hu)
    rw [heq.deriv_eq]
    have hv := iteratedDeriv_vertical (V.path q).domain_open hGd u hmem 1
    have hh := iteratedDeriv_horizontal (V.path q).domain_open hGd 0 (u := u) hmem 1
    rw [iteratedDeriv_one, iteratedDeriv_one] at hv hh
    rw [hv, pow_one, ← hh]
    congr 1
    have heq2 : (fun t : ℝ => G ((t : ℂ) + Complex.I * ((0 : ℝ) : ℂ))) =ᶠ[𝓝 u]
        fun t => ((pathLog V q (F.freeNode l) t : ℝ) : ℂ) := by
      filter_upwards [Ioi_mem_nhds hu] with t ht
      simp only [G, point_zero]
      exact freeLog_eq_ofReal V q l ht
    rw [heq2.deriv_eq, ← iteratedDeriv_one, iteratedDeriv_ofReal (pathLog_smooth V q _),
      iteratedDeriv_one]
  · -- the dependent relation along the vertical line
    have hvs : ∀ l, VSm (vfun V q sign j l u) (segOf V q j u) := fun l => vfun_smooth sign l hu
    have hdl : ∀ l, HasDerivAt (vfun V q sign j l u) (deriv (vfun V q sign j l u) 0) 0 := fun l =>
      ((((hvs l) 1).contDiffAt hseg).differentiableAt (by norm_num)).hasDerivAt
    have hbs := bgv_smooth (j := j) sign i hu
    have hdb : HasDerivAt (bgv V q sign j i u) (deriv (bgv V q sign j i u) 0) 0 :=
      (((hbs 1).contDiffAt hseg).differentiableAt (by norm_num)).hasDerivAt
    have heq : vfun V q sign j i u =ᶠ[𝓝 0] fun w => ∑ l, (F.coefficient i l : ℂ) *
        Complex.exp (vfun V q sign j l u w) + bgv V q sign j i u w := by
      filter_upwards [hseg] with w hw
      exact (V.determination q sign j).dependency_identity _
        (rangeOf_subset_domain q sign j (mem_rangeOf hu hw)) i hfree
    have hsum := (HasDerivAt.fun_sum (u := Finset.univ) (fun l _ =>
      ((hdl l).cexp).const_mul (F.coefficient i l : ℂ))).add hdb
    rw [heq.deriv_eq, show (fun w => ∑ l, (F.coefficient i l : ℂ) *
        Complex.exp (vfun V q sign j l u w) + bgv V q sign j i u w) =
      (fun y => ∑ l, (F.coefficient i l : ℂ) * Complex.exp (vfun V q sign j l u y)) +
        bgv V q sign j i u from rfl, hsum.deriv]
    -- the real rate of the dependent node
    have hreal : deriv (pathLog V q i) u = ∑ l, F.coefficient i l *
        (Real.exp (pathLog V q l u) * deriv (pathLog V q l) u) +
          deriv (fun t => (V.path q).referenceBackground t i) u := by
      rw [deriv_eq_of_eqOn (fun t ht => pathLog_eq_affSum hfree q t ht) hu,
        (hasDerivAt_affSum (fun l => logs_smooth q l) (bgFun_smooth q i) u).deriv]
      rfl
    rw [hreal, bgv_deriv_zero hJ hu hpos]
    push_cast
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hil : i < l
    · rw [ih l hil, vfun_zero hu hpos l, ← Complex.ofReal_exp]; ring
    · rw [F.triangular i l (not_lt.1 hil)]; simp

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath
