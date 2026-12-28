import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedKernelPoint
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.Basic
/-!
# The terms of the jet of a recipe term
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}

/-! ### The coefficient point as a real-linear function of the ambient argument -/

/-- Real vectors embed linearly into complex vectors. -/
private def mixedKernelComplexify (d : ℕ) : Space d →L[ℝ] ComplexSpace d :=
  ContinuousLinearMap.pi fun i =>
    (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).comp (ContinuousLinearMap.proj i)

private theorem mixedKernelComplexify_apply {d : ℕ} (v : Space d) :
    mixedKernelComplexify d v = complexify v := by
  ext i
  simp [mixedKernelComplexify, complexify]

/-- The coefficient point of the bounded arguments as a real-linear function of the mixed
arguments. -/
private def mixedKernelPointMap (S : MixedSpec) :
    MixedArguments S.left.count S.right.count S.ordinaryDimension →L[ℝ]
      MixedCoefficientPoint S := by
  let E := Space S.left.count
  let H := Space S.right.count
  let P := Space S.ordinaryDimension
  let Tail := E × H × ℝ × P
  let TailH := H × ℝ × P
  let TailP := ℝ × P
  let tailClock : MixedArguments S.left.count S.right.count S.ordinaryDimension →L[ℝ]
      (ℝ × Tail) := ContinuousLinearMap.snd ℝ ℝ (ℝ × Tail)
  let tail : MixedArguments S.left.count S.right.count S.ordinaryDimension →L[ℝ] Tail :=
    (ContinuousLinearMap.snd ℝ ℝ Tail).comp tailClock
  let left : _ →L[ℝ] E := (ContinuousLinearMap.fst ℝ E (H × ℝ × P)).comp tail
  let tailH : _ →L[ℝ] TailH := (ContinuousLinearMap.snd ℝ E TailH).comp tail
  let right : _ →L[ℝ] H := (ContinuousLinearMap.fst ℝ H TailP).comp tailH
  let tailP : _ →L[ℝ] TailP := (ContinuousLinearMap.snd ℝ H TailP).comp tailH
  let state : _ →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ P).comp tailP
  let parameters : _ →L[ℝ] P := (ContinuousLinearMap.snd ℝ ℝ P).comp tailP
  exact ContinuousLinearMap.prod (mixedKernelComplexify S.left.count |>.comp left)
    (ContinuousLinearMap.prod (mixedKernelComplexify S.right.count |>.comp right)
      (ContinuousLinearMap.prod (Complex.ofRealCLM.comp state)
        (mixedKernelComplexify S.ordinaryDimension |>.comp parameters)))

private theorem mixedKernelPointMap_apply (C : MixedCertificate K S) (x : Space a) :
    mixedKernelPointMap S (C.layout x) = mixedKernelPoint C x := by
  rcases h : C.layout x with ⟨L, W, e, d, z, η⟩
  simp [mixedKernelPointMap, mixedKernelComplexify, mixedKernelPoint,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, h]
  exact ⟨rfl, ⟨rfl, rfl⟩⟩

private def mixedKernelPointCLM (C : MixedCertificate K S) :
    Space a →L[ℝ] MixedCoefficientPoint S :=
  (mixedKernelPointMap S).comp C.layout.toContinuousLinearMap

@[simp] private theorem mixedKernelPointCLM_apply (C : MixedCertificate K S) (x : Space a) :
    mixedKernelPointCLM C x = mixedKernelPoint C x := by
  simp [mixedKernelPointCLM, mixedKernelPointMap_apply]

private theorem mixedKernelPoint_direction (C : MixedCertificate K S) (x : Space a) :
    mixedKernelPoint C x = (mixedDirection (C.layout x)).2 := by
  simp [mixedKernelPoint, mixedDirection]

/-- The terms `11 ^ |w| N + q`, `q < 11 ^ |w|`, of the jet of a recipe along a word are the terms of the jet of its term
`N`, when the coefficient of that term is a holomorphic function of the coefficient point of the bounded arguments.
Source: `08-mixed.tex:1366–1408`. -/
theorem mixedRecipeJet_term_eq (C : MixedCertificate K S) (R : MixedTerminalRecipe a) (sign : Bool) (N : ℕ)
    {O : Set (MixedCoefficientPoint S)} (hO : IsOpen O) (c : MixedCoefficientPoint S → ℂ)
    (hc : AnalyticOnNhd ℂ c O)
    (hcoef : ∀ (xb : Space a) (oL oW : ℝ), mixedKernelPoint C xb ∈ O →
      R.coefficient sign N xb oL oW = c (mixedKernelPoint C xb))
    (w : List (Fin a)) (q : ℕ) (hq : q < 11 ^ w.length) :
    (mixedRecipeJet C.layout w R).monomial sign (11 ^ w.length * N + q) =
        (recipeJetTerm C w (c, R.monomial sign N) q).2 ∧
      AnalyticOnNhd ℂ (recipeJetTerm C w (c, R.monomial sign N) q).1 O ∧
      ∀ (xb : Space a) (oL oW : ℝ), mixedKernelPoint C xb ∈ O →
        (mixedRecipeJet C.layout w R).coefficient sign (11 ^ w.length * N + q) xb oL oW =
          (recipeJetTerm C w (c, R.monomial sign N) q).1 (mixedKernelPoint C xb) := by
  revert q
  induction w with
  | nil =>
      intro q hq
      have hq0 : q = 0 := by
        have h1 : q < 1 := by simpa using hq
        omega
      subst hq0
      refine ⟨?_, hc, ?_⟩
      · simp [mixedRecipeJet, recipeJetTerm]
      · intro xb oL oW h
        simpa [mixedRecipeJet, recipeJetTerm] using hcoef xb oL oW h
  | cons j ws ih =>
      intro q hq
      set v : MixedArguments S.left.count S.right.count S.ordinaryDimension :=
        C.layout (Pi.single j 1) with hv
      set vb : Space a := C.layout.symm (0, 0, v.2.2) with hvb
      have hlen : (j :: ws).length = ws.length + 1 := rfl
      have hsplit : 11 ^ (j :: ws).length * N + q = q + 11 * (11 ^ ws.length * N) := by
        rw [hlen, pow_succ]
        ring
      have hpmod : (11 ^ (j :: ws).length * N + q) % 11 = q % 11 := by
        rw [hsplit, Nat.add_mul_mod_self_left]
      have hpdiv : (11 ^ (j :: ws).length * N + q) / 11 = 11 ^ ws.length * N + q / 11 := by
        rw [hsplit, Nat.add_mul_div_left q (11 ^ ws.length * N) (y := 11) (by norm_num)]
        omega
      have hq2 : q < 11 ^ ws.length * 11 := by
        have h := hq
        rw [hlen, pow_succ] at h
        exact h
      have hq' : q / 11 < 11 ^ ws.length :=
        (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 11)).mpr hq2
      obtain ⟨ihMono, ihAn, ihCoef⟩ := ih (q / 11) hq'
      have hclm_vb : mixedKernelPointCLM C vb = (mixedDirection v).2 := by
        rw [mixedKernelPointCLM_apply]
        have hlay : C.layout vb = (0, 0, v.2.2) := by
          rw [hvb, ContinuousLinearEquiv.apply_symm_apply]
        rw [mixedKernelPoint_direction, hlay]
        rfl
      refine ⟨?_, ?_, ?_⟩
      · -- the monomials agree
        simp only [mixedRecipeJet, recipeJetTerm, ← hv, mixedRecipeDerivative, hpdiv, hpmod, ihMono]
        by_cases h0 : q % 11 = 0
        · rw [h0]
          simp [recipeJetPiece, mixedMonomialShift]
        · simp [recipeJetPiece, h0]
      · -- the coefficient function is holomorphic
        simp only [recipeJetTerm, ← hv]
        by_cases h0 : q % 11 = 0
        · simp only [recipeJetPiece, if_pos h0]
          have hdf : AnalyticOnNhd ℂ
              (fun pt => fderiv ℂ (recipeJetTerm C ws (c, R.monomial sign N) (q / 11)).1 pt) O :=
            ihAn.fderiv_of_isOpen hO
          simpa only [ContinuousLinearMap.apply_apply, Function.comp_def] using
            ((ContinuousLinearMap.apply ℂ ℂ (mixedDirection v).2).comp_analyticOnNhd hdf)
        · simp only [recipeJetPiece, if_neg h0]
          exact (analyticOnNhd_const (v :=
            mixedMonomialFactor (recipeJetTerm C ws (c, R.monomial sign N) (q / 11)).2
              v.1 v.2.1 (q % 11))).mul ihAn
      · -- the coefficients agree
        intro xb oL oW hkp
        simp only [mixedRecipeJet, recipeJetTerm, ← hv, mixedRecipeDerivative, hpdiv, hpmod]
        by_cases h0 : q % 11 = 0
        · -- the differentiated term: the coefficient is locally the holomorphic function
          have hU : IsOpen {y : Space a | mixedKernelPoint C y ∈ O} := by
            have hEq : {y : Space a | mixedKernelPoint C y ∈ O} =
                (mixedKernelPointCLM C) ⁻¹' O := by
              ext y
              simp
            rw [hEq]
            exact hO.preimage (mixedKernelPointCLM C).continuous
          have hUmem : {y : Space a | mixedKernelPoint C y ∈ O} ∈ nhds xb :=
            hU.mem_nhds hkp
          have hev : (fun y : Space a => (mixedRecipeJet C.layout ws R).coefficient sign
                (11 ^ ws.length * N + q / 11) y oL oW)
              =ᶠ[nhds xb]
                (fun y => (recipeJetTerm C ws (c, R.monomial sign N) (q / 11)).1
                  (mixedKernelPoint C y)) :=
            Filter.eventually_of_mem hUmem fun y hy => ihCoef y oL oW hy
          have hL0 : deriv (fun s : ℝ => (mixedRecipeJet C.layout ws R).coefficient sign
                (11 ^ ws.length * N + q / 11) xb s oW) oL = 0 := by
            have hev' : (fun s : ℝ => (mixedRecipeJet C.layout ws R).coefficient sign
                  (11 ^ ws.length * N + q / 11) xb s oW)
                =ᶠ[nhds oL]
                  (fun _ => (recipeJetTerm C ws (c, R.monomial sign N) (q / 11)).1
                    (mixedKernelPoint C xb)) :=
              Filter.Eventually.of_forall fun s => ihCoef xb s oW hkp
            rw [hev'.deriv_eq, deriv_const]
          have hW0 : deriv (fun s : ℝ => (mixedRecipeJet C.layout ws R).coefficient sign
                (11 ^ ws.length * N + q / 11) xb oL s) oW = 0 := by
            have hev' : (fun s : ℝ => (mixedRecipeJet C.layout ws R).coefficient sign
                  (11 ^ ws.length * N + q / 11) xb oL s)
                =ᶠ[nhds oW]
                  (fun _ => (recipeJetTerm C ws (c, R.monomial sign N) (q / 11)).1
                    (mixedKernelPoint C xb)) :=
              Filter.Eventually.of_forall fun s => ihCoef xb oL s hkp
            rw [hev'.deriv_eq, deriv_const]
          have hchain : fderiv ℝ
                (fun y => (recipeJetTerm C ws (c, R.monomial sign N) (q / 11)).1
                  (mixedKernelPoint C y)) xb
              = (fderiv ℂ (recipeJetTerm C ws (c, R.monomial sign N) (q / 11)).1
                    (mixedKernelPointCLM C xb)).restrictScalars ℝ ∘L mixedKernelPointCLM C := by
            have hfun : (fun y : Space a => (recipeJetTerm C ws (c, R.monomial sign N) (q / 11)).1
                  (mixedKernelPoint C y))
                = (fun y => (recipeJetTerm C ws (c, R.monomial sign N) (q / 11)).1
                  (mixedKernelPointCLM C y)) := by
              funext y
              rw [mixedKernelPointCLM_apply]
            rw [hfun]
            have haux : AnalyticAt ℂ (recipeJetTerm C ws (c, R.monomial sign N) (q / 11)).1
                (mixedKernelPointCLM C xb) := by
              rw [mixedKernelPointCLM_apply]
              exact ihAn _ hkp
            have houter : HasFDerivAt
                (recipeJetTerm C ws (c, R.monomial sign N) (q / 11)).1
                (fderiv ℂ (recipeJetTerm C ws (c, R.monomial sign N) (q / 11)).1
                  (mixedKernelPointCLM C xb)) (mixedKernelPointCLM C xb) :=
              haux.differentiableAt.hasFDerivAt
            exact ((houter.restrictScalars ℝ).comp xb
              ((mixedKernelPointCLM C).hasFDerivAt)).fderiv
          have hval : fderiv ℝ (fun y : Space a => (mixedRecipeJet C.layout ws R).coefficient sign
                (11 ^ ws.length * N + q / 11) y oL oW) xb vb
              = fderiv ℂ (recipeJetTerm C ws (c, R.monomial sign N) (q / 11)).1
                  (mixedKernelPoint C xb) (mixedDirection v).2 := by
            rw [hev.fderiv_eq, hchain, ContinuousLinearMap.comp_apply, hclm_vb,
              mixedKernelPointCLM_apply]
            rfl
          simp only [recipeJetPiece, if_pos h0]
          rw [hval, hL0, hW0]
          ring
        · simp only [if_neg h0, recipeJetPiece, ihMono]
          rw [ihCoef xb oL oW hkp]

end Hilbert16.MixedLayers
