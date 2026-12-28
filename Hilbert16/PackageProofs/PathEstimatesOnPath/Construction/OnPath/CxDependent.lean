import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.AffineSum
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.Blocks
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.LeadingDifference
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.RealCalc
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis.VertCalc
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxAffine
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxFree
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxGood
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxSetup
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.CxValues
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealAffine
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealBlockEnd
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealCapped
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealDependent
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealFree
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealGood
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.RealPaths
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath.Tail
/-!
# Vertical control at dependent nodes
-/

noncomputable section

namespace Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath

open Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.Analysis

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {A : FlagSequence F} {B : ℝ}
  {X : ExplicitFlagPaths A B} {J : ℕ} {V : ControlledPathVariations X J} {S : ℕ}
variable [FirstZero V]

/-- Band segments of nodes up to `i` have length at most one. -/
theorem seg_small (hall : ∀ i, Good V S i) (i : Fin m) :
    Tail (startOf V) (fun q u => ∀ j, j ≤ i → ∀ w ∈ segOf V q j u, |w| ≤ 1) := by
  have hrates0 : ∀ j : Fin m, Tail (startOf V) (fun q u => j ≤ i →
      deriv (pathLog V q i) u ≤ deriv (pathLog V q j) u) := by
    intro j
    by_cases hj : j ≤ i
    · exact (rate_le_of_le hj (hall j)).mono fun _ _ _ h _ => h
    · exact Tail.of_forall fun _ _ _ h => absurd h hj
  refine (((Tail.all hrates0).and (rate_pos (hall i))).and ((hall i).growth.and
    ((hall i).exp_le.and (Tail.start_ge (tendsto_startOf V) (Real.log (2 * V.width) + 1))))).mono
    fun q u _ ⟨⟨hr, hpos⟩, hgr, he, hu⟩ j hj w hw => ?_
  simp only at hgr
  have hwle := abs_le_of_seg hw (hr j hj) hpos
  have hW : 4 ≤ V.width := V.width_large
  have hf : 2 * V.width ≤ pathLog V q i u := by
    have h1 : Real.log (2 * V.width) ≤ u := by linarith
    have := Real.exp_le_exp.2 h1
    rw [Real.exp_log (by linarith)] at this
    linarith
  refine hwle.trans ?_
  rw [div_le_one hpos]
  linarith

theorem bgv_VJ (hall : ∀ i, Good V S i) (hSJ : S ≤ J) (d : Fin m) :
    Tail (startOf V) (fun q u => ∀ sign j, j ≤ d →
      VJ S ((J + 2) * V.constant) (bgv V q sign j d u) (segOf V q j u)) := by
  refine ((seg_small hall d).and (ratePos hall)).mono
    fun q u hu ⟨hs, s', _, hsu, hpos⟩ sign j hj => ?_
  intro w hw r _ hr
  exact bgv_jets hu (hpos j u hsu) hw (hs j hj w hw) (hr.trans hSJ)

theorem vfun_dependent_eq {q : ℕ} {sign : Bool} {j d : Fin m} {u : ℝ} (hu : startOf V q < u)
    (hd : d ∉ Set.range F.freeNode) :
    EqOn (vfun V q sign j d u) (fun w => ∑ l, (F.coefficient d l : ℂ) *
      Complex.exp (vfun V q sign j l u w) + bgv V q sign j d u w) (segOf V q j u) := fun w hw =>
  (V.determination q sign j).dependency_identity _
    (rangeOf_subset_domain q sign j (mem_rangeOf hu hw)) d hd

/-- Vertical jets of a dependent node. -/
theorem cdep_vjets (hall : ∀ i, Good V S i) (hJ : 1 ≤ J) (hS2 : 2 ≤ S) (hSJ : S ≤ J) {d : Fin m}
    (hd : d ∉ Set.range F.freeNode) (hcg : ∀ l, d < l → CGood V S l) :
    ∃ K : ℝ, ∃ P : ℕ, 0 ≤ K ∧ Tail (startOf V) (fun q u => ∀ sign j, j ≤ d →
      VJ S (K * pathLog V q d u * plog P (pathLog V q d u)) (vfun V q sign j d u) (segOf V q j u)) := by
  have hlc := leadingChild_leadingOf hd
  set σ := leadingOf d hd
  set a := F.coefficient d σ
  have ha : 0 < a := hlc.2.2.1
  obtain ⟨K₂, Q, hK₂, haff⟩ := affine_vertical hall hJ hS2 (c := F.coefficient d) (j₀ := σ)
    (fun l hl => hlc.2.2.2 l hl) hlc.2.1 hcg
  set lam := min (3 / 4 * a) 1
  have hlam0 : 0 < lam := lt_min (by positivity) one_pos
  have hlam1 : lam ≤ 1 := min_le_right _ _
  set Cβ := ((J : ℝ) + 2) * V.constant
  have hCβ : 0 ≤ Cβ := by have := V.constant_positive; positivity
  have hlarge : Tail (startOf V) (fun q u => 1 / lam ≤ pathLog V q d u) := by
    refine ((hall d).exp_le.and (Tail.start_ge (tendsto_startOf V) (1 / lam))).mono
      fun q u _ ⟨h1, h2⟩ => ?_
    have := Real.add_one_le_exp u; linarith
  refine ⟨(coeffMass (F.coefficient d) * K₂ + Cβ) * (2 ^ Q / lam), Q, by
      have := coeffMass_nonneg (F.coefficient d); positivity,
    ((((haff.and (bgv_VJ hall hSJ d)).and ((hall d).leading hd)).and
      ((hall σ).exp_le.and (Tail.start_ge (tendsto_startOf V) 0))).and hlarge).mono
      fun q u hu ⟨⟨⟨⟨ha', hb⟩, l1, _⟩, he, hu0⟩, hl⟩ sign j hj => ?_⟩
  have hv := ha' sign j hj (bgv V q sign j d u) Cβ hCβ (bgv_smooth sign d hu) (hb sign j hj)
  refine (hv.congr (isOpen_segOf (V := V) q j u) (vfun_dependent_eq hu hd)).mono ?_
  have hZ1 : 1 ≤ Real.exp (pathLog V q σ u) := Real.one_le_exp (le_trans (Real.exp_pos u).le he)
  have hsc := plog_scale (P := Q) hlam0 hlam1
    (le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le) l1) hZ1 hl
  have hC0 : 0 ≤ coeffMass (F.coefficient d) * K₂ + Cβ := by
    have := coeffMass_nonneg (F.coefficient d); positivity
  calc (coeffMass (F.coefficient d) * K₂ + Cβ) * Real.exp (pathLog V q σ u) *
        plog Q (Real.exp (pathLog V q σ u))
      = (coeffMass (F.coefficient d) * K₂ + Cβ) *
          (Real.exp (pathLog V q σ u) * plog Q (Real.exp (pathLog V q σ u))) := by ring
    _ ≤ (coeffMass (F.coefficient d) * K₂ + Cβ) *
          (2 ^ Q / lam * (pathLog V q d u * plog Q (pathLog V q d u))) :=
        mul_le_mul_of_nonneg_left hsc hC0
    _ = _ := by ring

/-- A numerical conversion: two values bounded by `K Z` give a jet bound by
`G` when `λ Z ≤ G`. -/
theorem two_term_scale {K₁ K₂ f₁ f₂ Z Kc lam G : ℝ} {P₁ P₂ : ℕ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hf₁ : 1 ≤ f₁) (hf₂ : 1 ≤ f₂) (h₁ : f₁ ≤ Kc * Z) (h₂ : f₂ ≤ Kc * Z) (hKc : 1 ≤ Kc)
    (hZK : Kc ≤ Z) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hG : lam * Z ≤ G) (hG1 : 1 / lam ≤ G) :
    K₁ * f₁ * plog P₁ f₁ + K₂ * f₂ * plog P₂ f₂ ≤
      ((K₁ + K₂) * Kc * 2 ^ (max P₁ P₂) * (2 ^ (max P₁ P₂) / lam)) * G * plog (max P₁ P₂) G := by
  set P := max P₁ P₂
  have hZ1 : 1 ≤ Z := hKc.trans hZK
  have hKZ1 : 1 ≤ Kc * Z := by nlinarith
  have hpl : plog P (Kc * Z) ≤ 2 ^ P * plog P Z := by
    have := plog_div_le (g := Z) (lam := 1 / Kc) (by positivity)
      (by rw [div_le_one (by linarith)]; exact hKc) (by rw [one_div_one_div]; exact hZK) P
    rwa [div_div_eq_mul_div, div_one, mul_comm] at this
  have b1 : K₁ * f₁ * plog P₁ f₁ ≤ K₁ * (Kc * Z) * plog P (Kc * Z) :=
    mul_le_mul (mul_le_mul_of_nonneg_left h₁ hK₁)
      ((plog_mono_pow hf₁ (le_max_left _ _)).trans (plog_mono hf₁ h₁ P))
      (plog_nonneg hf₁ _) (by positivity)
  have b2 : K₂ * f₂ * plog P₂ f₂ ≤ K₂ * (Kc * Z) * plog P (Kc * Z) :=
    mul_le_mul (mul_le_mul_of_nonneg_left h₂ hK₂)
      ((plog_mono_pow hf₂ (le_max_right _ _)).trans (plog_mono hf₂ h₂ P))
      (plog_nonneg hf₂ _) (by positivity)
  have hsc := plog_scale (P := P) hlam0 hlam1 hG hZ1 hG1
  have hKZ0 : 0 ≤ (K₁ + K₂) * (Kc * Z) := by positivity
  calc K₁ * f₁ * plog P₁ f₁ + K₂ * f₂ * plog P₂ f₂
      ≤ (K₁ + K₂) * (Kc * Z) * plog P (Kc * Z) := by linarith
    _ ≤ (K₁ + K₂) * (Kc * Z) * (2 ^ P * plog P Z) := mul_le_mul_of_nonneg_left hpl hKZ0
    _ = (K₁ + K₂) * Kc * 2 ^ P * (Z * plog P Z) := by ring
    _ ≤ (K₁ + K₂) * Kc * 2 ^ P * (2 ^ P / lam * (G * plog P G)) :=
        mul_le_mul_of_nonneg_left hsc (by have := (le_trans zero_le_one hKc); positivity)
    _ = _ := by ring

theorem cgood_dependent (hall : ∀ i, Good V S i) (hA : Saturated A) (hJ : 1 ≤ J) (hS2 : 2 ≤ S)
    (hSJ : S ≤ J) {d : Fin m} (hd : d ∉ Set.range F.freeNode) (hcg : ∀ l, d < l → CGood V S l) :
    CGood V S d := by
  have h : d.val + 1 < m := by
    by_contra hlast
    exact hd (last_mem_range (by have := d.isLt; omega))
  set e := succNode d h
  have hde : d < e := succNode_lt d h
  obtain ⟨Kd, Pd, hKd, hjd⟩ := cdep_vjets hall hJ hS2 hSJ hd hcg
  refine ⟨⟨Kd, Pd, hKd, hjd⟩, cgaps_of_adjacent h (hall d) (hcg e hde) ?_ (hall e)⟩
  by_cases hfree : e ∈ Set.range F.freeNode
  · -- block end
    obtain ⟨ck, hlc', hek, hcore⟩ := blockEnd_core hSJ hA hd (fun j hj => hall j) h hfree
    obtain ⟨Ke, Pe, hKe, hje⟩ := (hcg e hde).vjets
    set a := F.coefficient d (F.freeNode ck)
    have ha : 0 < a := hlc'.2.2.1
    set M := coeffMass (F.coefficient d)
    have hM0 : 0 ≤ M := coeffMass_nonneg _
    set lam := min (a / 2) 1
    have hlam0 : 0 < lam := lt_min (by positivity) one_pos
    have hlam1 : lam ≤ 1 := min_le_right _ _
    set Kc := 3 * M + 1
    have hbigZ : Tail (startOf V) (fun q u => Kc + 1 / lam ^ 2 ≤ Real.exp (pathLog V q (F.freeNode ck) u)) := by
      refine ((hall (F.freeNode ck)).exp_le.and (Tail.start_ge (tendsto_startOf V) (Kc + 1 / lam ^ 2))).mono
        fun q u _ ⟨h1, h2⟩ => ?_
      have := Real.add_one_le_exp u
      have := Real.add_one_le_exp (pathLog V q (F.freeNode ck) u)
      linarith
    refine ⟨((Kd + Ke) * Kc * 2 ^ (max Pd Pe) * (2 ^ (max Pd Pe) / lam)), max Pd Pe, by positivity,
      ((((hjd.and hje).and hcore).and hbigZ).and ((hall d).exp_le.and ((hall e).exp_le.and
        (Tail.start_ge (tendsto_startOf V) 0)))).mono
        fun q u hu ⟨⟨⟨⟨jd, je⟩, g1, g2, _, _, g5⟩, hZ⟩, hed, hee, hu0⟩ sign j hj => ?_⟩
    have hsub := (jd sign j hj).sub (isOpen_segOf (V := V) q j u) (je sign j (hj.trans hde.le))
      (vfun_smooth sign d hu) (vfun_smooth sign e hu)
    refine hsub.mono ?_
    have hfd1 : 1 ≤ pathLog V q d u := (Real.one_le_exp hu0.le).trans hed
    have hfe1 : 1 ≤ pathLog V q e u := (Real.one_le_exp hu0.le).trans hee
    have hZ0 := Real.exp_pos (pathLog V q (F.freeNode ck) u)
    have hfdK : pathLog V q d u ≤ Kc * Real.exp (pathLog V q (F.freeNode ck) u) := by
      have : pathLog V q d u = gapFun V q d e u + pathLog V q e u := by simp only [gapFun]; ring
      have hMZ : 0 ≤ M * Real.exp (pathLog V q (F.freeNode ck) u) := mul_nonneg hM0 hZ0.le
      simp only [Kc]; nlinarith
    have hfeK : pathLog V q e u ≤ Kc * Real.exp (pathLog V q (F.freeNode ck) u) := by
      have hMZ : 0 ≤ M * Real.exp (pathLog V q (F.freeNode ck) u) := mul_nonneg hM0 hZ0.le
      simp only [Kc]; nlinarith
    have hlZ : lam * Real.exp (pathLog V q (F.freeNode ck) u) ≤ gapFun V q d e u :=
      le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hZ0.le) g1
    have hG1 : 1 / lam ≤ gapFun V q d e u := by
      have h1 : 1 / lam ^ 2 ≤ Real.exp (pathLog V q (F.freeNode ck) u) := by
        have : (0:ℝ) ≤ Kc := by positivity
        linarith
      have h2 : lam * (1 / lam ^ 2) ≤ lam * Real.exp (pathLog V q (F.freeNode ck) u) :=
        mul_le_mul_of_nonneg_left h1 hlam0.le
      have h3 : lam * (1 / lam ^ 2) = 1 / lam := by field_simp
      linarith
    exact two_term_scale hKd hKe hfd1 hfe1 hfdK hfeK (by linarith) (by
      have : (0:ℝ) ≤ 1 / lam ^ 2 := by positivity
      linarith) hlam0 hlam1 hlZ hG1
  · -- a dependent successor
    obtain ⟨j₀, hbefore, hpos⟩ := exists_leading_difference A hd hfree hde
    set c : Fin m → ℝ := fun j => F.coefficient d j - F.coefficient e j with hc
    have hj₀ : e ≤ j₀ := by
      by_contra hlt
      push Not at hlt
      have h1 : F.coefficient d j₀ = 0 := by
        by_cases hle : j₀ ≤ d
        · exact F.triangular d j₀ hle
        · push Not at hle
          exfalso
          simp only [e, succNode, Fin.lt_def] at hlt hle; omega
      have h2 : F.coefficient e j₀ = 0 := F.triangular e j₀ hlt.le
      rw [h1, h2] at hpos; norm_num at hpos
    have hdj : d < j₀ := lt_of_lt_of_le hde hj₀
    obtain ⟨K₂, Q, hK₂, haff⟩ := affine_vertical hall hJ hS2 (c := c) (j₀ := j₀) hbefore hdj hcg
    -- the real two-sided bound of the gap
    set β : ℕ → ℝ → ℝ := fun q t => bgFun V q d t - bgFun V q e t with hβ
    have hβs : ∀ q, Smooth (β q) := fun q => (bgFun_smooth q d).sub (bgFun_smooth q e)
    have hβj : Tail (startOf V) (fun q u => ∀ r, r ≤ S + 1 →
        |iteratedDeriv r (β q) u| ≤ 2 * V.constant) := by
      refine ((bgFun_jets hSJ d).and (bgFun_jets hSJ e)).mono fun q u _ ⟨h1, h2⟩ r hr => ?_
      simp only [hβ]
      rw [show (fun t => bgFun V q d t - bgFun V q e t) = bgFun V q d - bgFun V q e from rfl,
        iteratedDeriv_sub ((bgFun_smooth q d).contDiffAt r u) ((bgFun_smooth q e).contDiffAt r u)]
      have := abs_sub (iteratedDeriv r (bgFun V q d) u) (iteratedDeriv r (bgFun V q e) u)
      linarith [h1 r hr, h2 r hr]
    have hG : ∀ q u, startOf V q < u → gapFun V q d e u = affSum c (logs V q) (β q) u := by
      intro q u hu
      unfold gapFun
      rw [pathLog_eq_affSum hd q u hu, pathLog_eq_affSum hfree q u hu]
      simp only [affSum, hc, hβ, sub_mul, Finset.sum_sub_distrib]
      ring
    obtain ⟨hb, _, _, _⟩ := affine_estimates hbefore hpos (fun j hj => hall j)
      hβs (by have := V.constant_positive; positivity) hβj hG
    set lam := min (3 / 4 * c j₀) 1
    have hlam0 : 0 < lam := lt_min (by positivity) one_pos
    have hlam1 : lam ≤ 1 := min_le_right _ _
    set Cβ := ((J : ℝ) + 2) * V.constant + ((J : ℝ) + 2) * V.constant
    have hCβ : 0 ≤ Cβ := by have := V.constant_positive; positivity
    have hGl : Tail (startOf V) (fun q u => 1 / lam ≤ gapFun V q d e u) := by
      have := (hall d).gap_large e hde (1 / lam)
      exact this
    refine ⟨(coeffMass c * K₂ + Cβ) * (2 ^ Q / lam), Q, by
        have := coeffMass_nonneg c; positivity,
      ((((haff.and (bgv_VJ hall hSJ d)).and (bgv_VJ hall hSJ e)).and hb).and
        (hGl.and ((hall j₀).exp_le.and (Tail.start_ge (tendsto_startOf V) 0)))).mono
        fun q u hu ⟨⟨⟨⟨ha', hbd⟩, hbe⟩, l1, _⟩, hl, he0, hu0⟩ sign j hj => ?_⟩
    have hβv := (hbd sign j hj).sub (isOpen_segOf (V := V) q j u) (hbe sign j (hj.trans hde.le))
      (bgv_smooth sign d hu) (bgv_smooth sign e hu)
    have hv := ha' sign j hj (fun w => bgv V q sign j d u w - bgv V q sign j e u w) Cβ hCβ
      ((bgv_smooth sign d hu).sub (bgv_smooth sign e hu)) hβv
    have heq : EqOn (vgap V q sign j d e u) (fun w => ∑ l, (c l : ℂ) *
        Complex.exp (vfun V q sign j l u w) + (bgv V q sign j d u w - bgv V q sign j e u w))
        (segOf V q j u) := by
      intro w hw
      simp only [vgap]
      rw [vfun_dependent_eq hu hd hw, vfun_dependent_eq hu hfree hw]
      simp only [hc]
      push_cast
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    refine (hv.congr (isOpen_segOf (V := V) q j u) heq).mono ?_
    have hZ1 : 1 ≤ Real.exp (pathLog V q j₀ u) :=
      Real.one_le_exp (le_trans (Real.exp_pos u).le he0)
    have hsc := plog_scale (P := Q) hlam0 hlam1
      (le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le) l1) hZ1 hl
    have hC0 : 0 ≤ coeffMass c * K₂ + Cβ := by have := coeffMass_nonneg c; positivity
    calc (coeffMass c * K₂ + Cβ) * Real.exp (pathLog V q j₀ u) * plog Q (Real.exp (pathLog V q j₀ u))
        = (coeffMass c * K₂ + Cβ) *
            (Real.exp (pathLog V q j₀ u) * plog Q (Real.exp (pathLog V q j₀ u))) := by ring
      _ ≤ (coeffMass c * K₂ + Cβ) *
            (2 ^ Q / lam * (gapFun V q d e u * plog Q (gapFun V q d e u))) :=
          mul_le_mul_of_nonneg_left hsc hC0
      _ = _ := by ring

end Hilbert16.PackageProofs.PathEstimatesOnPath.Construction.OnPath

