import Hilbert16.AdditiveA.PrefixBands
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
/-!
# Cutoff nodes of a band and the slot jets of the global cutoff rules

A cutoff source of band `j` is attached to a dependent node `r < j` whose triangular row starts
at `j` or later (`SourceMechanism.cutoff`). The global cutoff rules of the additive prefix data are
`1/2 + 1/4 sin (Re x_c)` and `1/2 + 1/4 cos (Re x_c)`; their first real slot jets in the coordinate
`c` are `1/4 cos (Re x_c)` and `-1/4 sin (Re x_c)`, so at every point one of them is nonzero.
Source: `03-separation.tex:174–205`; `06-additive.tex:1436–1460`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

open Classical in
/-- The cutoff nodes of band `j`: the dependent nodes before `j` whose triangular rows vanish
before `j`. Source: `03-separation.tex:174–205`. -/
def cutoffNodes (F : FlagSignature m k) (j : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun r => r < j ∧ r ∉ Set.range F.freeNode ∧ ∀ l, l < j → F.coefficient r l = 0

theorem mem_cutoffNodes {F : FlagSignature m k} {j r : Fin m} :
    r ∈ cutoffNodes F j ↔
      r < j ∧ r ∉ Set.range F.freeNode ∧ ∀ l, l < j → F.coefficient r l = 0 := by
  classical
  unfold cutoffNodes
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]


/-- The logarithmic size of the current scales from node `j` on at an independent point: the sum of
the moduli of their real parts and of their logarithmic norms. -/
def chartScaleMass {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    (x : ComplexSpace (n + k)) (j : ℕ) : ℝ := by
  classical
  exact ∑ l ∈ Finset.univ.filter (fun l : Fin m => j ≤ l.val),
    (|(flagScales E x l).re| + logPlusNorm (flagScales E x l))

theorem chartScaleMass_nonneg {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    (x : ComplexSpace (n + k)) (j : ℕ) : 0 ≤ chartScaleMass E x j := by
  classical
  unfold chartScaleMass
  refine Finset.sum_nonneg fun l _ => add_nonneg (abs_nonneg _) ?_
  exact Real.log_nonneg (le_max_left _ _)

/-- The real slot jet of a global cutoff rule in its own coordinate. -/
theorem additivePrefixCutoff_slot_jet (G : PrimitiveFlagMap model D) (c₀ : Fin (n + k))
    (b' : Bool) (r : (additivePrefixCutoff G (c₀, b')).Representative)
    (x : ComplexSpace (n + k)) :
    complexIndependentJet [(c₀, false)] ((additivePrefixCutoff G (c₀, b')).value r) x =
      if b' then (((1 / 4) * Real.cos (x c₀).re : ℝ) : ℂ)
      else ((-((1 / 4) * Real.sin (x c₀).re) : ℝ) : ℂ) := by
  let L_re : ComplexSpace (n + k) →L[ℝ] ℝ :=
    Complex.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + k) => ℂ) c₀)
  have hL : ∀ y, L_re y = (y c₀).re := fun _ => rfl
  have hv : L_re (Pi.single c₀ (1 : ℂ)) = 1 := by
    rw [hL]; simp
  cases b' with
  | true =>
    let h_real : ℝ → ℝ := fun t => 1 / 2 + (1 / 4) * Real.sin t
    have hgeq : (additivePrefixCutoff G (c₀, true)).value r =
        (⇑Complex.ofRealCLM) ∘ (h_real ∘ ⇑L_re) := by
      funext y
      change (additivePrefixCutoffReal (c₀, true) y : ℂ) = _
      simp [additivePrefixCutoffReal, h_real, hL]
    have hh : HasDerivAt h_real ((1 / 4) * Real.cos (L_re x)) (L_re x) := by
      have := ((Real.hasDerivAt_sin (L_re x)).const_mul (1 / 4)).const_add (1 / 2)
      simpa [h_real] using this
    have hc := Complex.ofRealCLM.hasFDerivAt.comp x (hh.comp_hasFDerivAt x L_re.hasFDerivAt)
    change fderiv ℝ ((additivePrefixCutoff G (c₀, true)).value r) x
      (Pi.single c₀ (if false then Complex.I else 1)) = _
    rw [hgeq, hc.fderiv]
    have h1 : (if false = true then Complex.I else (1 : ℂ)) = 1 := by simp
    simp only [h1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, hv,
      smul_eq_mul, mul_one, Complex.ofRealCLM_apply, hL, if_true]
  | false =>
    let h_real : ℝ → ℝ := fun t => 1 / 2 + (1 / 4) * Real.cos t
    have hgeq : (additivePrefixCutoff G (c₀, false)).value r =
        (⇑Complex.ofRealCLM) ∘ (h_real ∘ ⇑L_re) := by
      funext y
      change (additivePrefixCutoffReal (c₀, false) y : ℂ) = _
      simp [additivePrefixCutoffReal, h_real, hL]
    have hh : HasDerivAt h_real ((1 / 4) * (-Real.sin (L_re x))) (L_re x) := by
      have := ((Real.hasDerivAt_cos (L_re x)).const_mul (1 / 4)).const_add (1 / 2)
      simpa [h_real] using this
    have hc := Complex.ofRealCLM.hasFDerivAt.comp x (hh.comp_hasFDerivAt x L_re.hasFDerivAt)
    change fderiv ℝ ((additivePrefixCutoff G (c₀, false)).value r) x
      (Pi.single c₀ (if false then Complex.I else 1)) = _
    rw [hgeq, hc.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, hv,
      smul_eq_mul, mul_one, Complex.ofRealCLM_apply, hL, Bool.false_eq_true, if_false]
    push_cast
    ring

/-- At every point one of the two global cutoff rules of a coordinate has a nonzero slot jet:
the cosine rule where the sine of the coordinate is nonzero, the sine rule elsewhere. -/
theorem additivePrefixCutoff_slot_jet_ne_zero (G : PrimitiveFlagMap model D) (c₀ : Fin (n + k))
    (x : ComplexSpace (n + k))
    (r : (additivePrefixCutoff G (c₀, decide (Real.sin (x c₀).re = 0))).Representative) :
    complexIndependentJet [(c₀, false)]
      ((additivePrefixCutoff G (c₀, decide (Real.sin (x c₀).re = 0))).value r) x ≠ 0 := by
  rw [additivePrefixCutoff_slot_jet]
  by_cases hs : Real.sin (x c₀).re = 0
  · have hd : decide (Real.sin (x c₀).re = 0) = true := by simp [hs]
    rw [hd]
    simp only [if_true]
    have hc : Real.cos (x c₀).re ≠ 0 := by
      intro hc
      have := Real.sin_sq_add_cos_sq (x c₀).re
      rw [hs, hc] at this
      norm_num at this
    have h2 : (1 / 4 : ℝ) * Real.cos (x c₀).re ≠ 0 := mul_ne_zero (by norm_num) hc
    exact_mod_cast h2
  · have hd : decide (Real.sin (x c₀).re = 0) = false := by simp [hs]
    rw [hd]
    simp only [Bool.false_eq_true, if_false]
    have h2 : (1 / 4 : ℝ) * Real.sin (x c₀).re ≠ 0 := mul_ne_zero (by norm_num) hs
    exact_mod_cast neg_ne_zero.mpr h2

end Hilbert16.AdditiveA
