import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.AnalyticStep
import Hilbert16.OneRateLayers.Pending.AnalyticStepAnalytic
import Hilbert16.OneRateLayers.Pending.TruncationWeightSmooth
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-!
# The truncation weights are real analytic

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {C : StableCertificate K S}

private theorem analyticOnNhd_analyticStep' : AnalyticOnNhd ℝ analyticStep Set.univ := by
  intro v _
  change AnalyticAt ℝ (fun v => 1 / (1 + Real.exp (-2 * Real.sinh v))) v
  have hne : 1 + Real.exp (-2 * Real.sinh v) ≠ 0 := by
    positivity
  fun_prop

private theorem flagScaleStep_iterate_stable (F : FlagSignature m k)
    (B : ComplexSpace m) (X : ComplexSpace k) :
    ∀ d : ℕ, ∀ i : Fin m, m - d ≤ i.val →
      (flagScaleStep F B X)^[d + 1] 0 i = (flagScaleStep F B X)^[d] 0 i := by
  intro d
  induction d with
  | zero =>
      intro i hi
      omega
  | succ d ih =>
      intro i hi
      let T := flagScaleStep F B X
      have hleft : (T^[d + 1 + 1] 0) i = T (T^[d + 1] 0) i := by
        exact congrFun (Function.iterate_succ_apply' T (d + 1) 0) i
      have hright : (T^[d + 1] 0) i = T (T^[d] 0) i := by
        exact congrFun (Function.iterate_succ_apply' T d 0) i
      rw [hleft, hright]
      change flagScaleStep F B X (T^[d + 1] 0) i =
        flagScaleStep F B X (T^[d] 0) i
      by_cases hfree : i ∈ Set.range F.freeNode
      · simp [flagScaleStep, hfree]
      · simp only [flagScaleStep, dite_eq_right hfree]
        apply congrArg Complex.exp
        apply congrArg (fun z : ℂ => z + B i)
        apply Finset.sum_congr rfl
        intro j _
        by_cases hji : j ≤ i
        · have hzero := F.triangular i j hji
          simp [hzero]
        · have hij : i < j := lt_of_not_ge hji
          have hdj : m - d ≤ j.val := by
            have hval : i.val < j.val := by
              simpa only [Fin.lt_def] using hij
            omega
          rw [ih j hdj]

private theorem flagScaleVector_dependent (F : FlagSignature m k) (B : ComplexSpace m)
    (X : ComplexSpace k) {i : Fin m} (hi : i ∉ Set.range F.freeNode) :
    flagScaleVector F B X i =
      Complex.exp (∑ j, (F.coefficient i j : ℂ) * flagScaleVector F B X j + B i) := by
  have hstable : ∀ j : Fin m,
      (flagScaleStep F B X)^[m + 1] 0 j = (flagScaleStep F B X)^[m] 0 j := by
    intro j
    exact flagScaleStep_iterate_stable F B X m j (by omega)
  have hfixed : flagScaleStep F B X (flagScaleVector F B X) = flagScaleVector F B X := by
    funext j
    simpa only [flagScaleVector, Function.iterate_succ_apply'] using hstable j
  have hcoord := congrFun hfixed i
  simpa [flagScaleVector, flagScaleStep, dite_eq_right hi] using hcoord.symm

private theorem analyticAt_stableFlagScaleTransition (F : FlagSignature m k)
    (q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m) :
    AnalyticAt ℂ (fun q => (q.1, flagScaleStep F q.1.1 q.1.2 q.2)) q := by
  apply AnalyticAt.prod
  · exact analyticAt_fst
  · apply analyticAt_pi_iff.mpr
    intro i
    change AnalyticAt ℂ (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
      flagScaleStep F q.1.1 q.1.2 q.2 i) q
    by_cases hi : i ∈ Set.range F.freeNode
    · have hX : AnalyticAt ℂ (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
          q.1.2) q := analyticAt_snd.comp analyticAt_fst
      have hXi := (analyticAt_pi_iff.mp hX) (Classical.choose hi)
      simpa [flagScaleStep, hi] using hXi
    · have hB : AnalyticAt ℂ (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
          q.1.1) q := analyticAt_fst.comp analyticAt_fst
      have hZ : AnalyticAt ℂ (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
          q.2) q := analyticAt_snd
      have hsum : AnalyticAt ℂ (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
          ∑ j : Fin m, (F.coefficient i j : ℂ) * q.2 j) q :=
        Finset.analyticAt_fun_sum _ fun j _ =>
          analyticAt_const.mul ((analyticAt_pi_iff.mp hZ) j)
      have hdep : AnalyticAt ℂ (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
          Complex.exp ((∑ j : Fin m, (F.coefficient i j : ℂ) * q.2 j) + q.1.1 i)) q := by
        exact (hsum.add ((analyticAt_pi_iff.mp hB) i)).cexp
      simpa [flagScaleStep, hi] using hdep

private theorem analyticAt_stableFlagScaleTransition_iter (F : FlagSignature m k) (r : ℕ)
    (q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m) :
    AnalyticAt ℂ
      (fun z => (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
        (q.1, flagScaleStep F q.1.1 q.1.2 q.2))^[r] z) q := by
  let T : ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) →
      ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) := fun q =>
    (q.1, flagScaleStep F q.1.1 q.1.2 q.2)
  change AnalyticAt ℂ (fun z => T^[r] z) q
  induction r with
  | zero =>
      change AnalyticAt ℂ id q
      exact analyticAt_id
  | succ r ih =>
      have hexp : r + 1 = Nat.succ r := by omega
      rw [hexp]
      have heq : (fun z => T^[Nat.succ r] z) = (fun z => T (T^[r] z)) := by
        funext z
        exact Function.iterate_succ_apply' T r z
      rw [heq]
      exact (analyticAt_stableFlagScaleTransition F (T^[r] q)).comp ih

private theorem stableFlagScaleTransition_iter_fst (F : FlagSignature m k) (r : ℕ)
    (p : ComplexSpace m × ComplexSpace k) :
    ((fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
      (q.1, flagScaleStep F q.1.1 q.1.2 q.2))^[r] (p, (0 : ComplexSpace m))).1 = p := by
  let T : ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) →
      ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) := fun q =>
    (q.1, flagScaleStep F q.1.1 q.1.2 q.2)
  change (T^[r] (p, (0 : ComplexSpace m))).1 = p
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [Function.iterate_succ_apply']
      simp [T, ih]

private theorem stableFlagScaleTransition_iter_snd (F : FlagSignature m k) (r : ℕ)
    (p : ComplexSpace m × ComplexSpace k) :
    ((fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
      (q.1, flagScaleStep F q.1.1 q.1.2 q.2))^[r] (p, (0 : ComplexSpace m))).2 =
      (flagScaleStep F p.1 p.2)^[r] 0 := by
  let T : ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) →
      ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) := fun q =>
    (q.1, flagScaleStep F q.1.1 q.1.2 q.2)
  change (T^[r] (p, (0 : ComplexSpace m))).2 = (flagScaleStep F p.1 p.2)^[r] 0
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      simp only [T]
      rw [stableFlagScaleTransition_iter_fst F r p, ih]

private theorem analyticAt_flagScaleVector (F : FlagSignature m k)
    (p : ComplexSpace m × ComplexSpace k) :
    AnalyticAt ℂ (fun z : ComplexSpace m × ComplexSpace k => flagScaleVector F z.1 z.2) p := by
  let T : ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) →
      ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) := fun q =>
    (q.1, flagScaleStep F q.1.1 q.1.2 q.2)
  let embed : (ComplexSpace m × ComplexSpace k) →
      ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) := fun z => (z, 0)
  have hembed : AnalyticAt ℂ embed p := by
    change AnalyticAt ℂ (fun z => (z, (0 : ComplexSpace m))) p
    exact analyticAt_id.prod analyticAt_const
  have hiter := analyticAt_stableFlagScaleTransition_iter F m (p, (0 : ComplexSpace m))
  have hcompMap : AnalyticAt ℂ
      ((fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m => T^[m] q) ∘ embed) p :=
    AnalyticAt.comp
      (g := fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m => T^[m] q)
      (f := embed) (x := p) hiter hembed
  have hcompEq :
      ((fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m => T^[m] q) ∘ embed) =
        (fun z => T^[m] (z, 0)) := by
    funext z
    rfl
  have hcomp : AnalyticAt ℂ (fun z => T^[m] (z, 0)) p := by
    rw [← hcompEq]
    exact hcompMap
  have houtMap : AnalyticAt ℂ
      ((fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m => q.2) ∘
        (fun z => T^[m] (z, 0))) p := analyticAt_snd.comp hcomp
  have houtEq :
      ((fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m => q.2) ∘
        (fun z => T^[m] (z, 0))) = (fun z => (T^[m] (z, 0)).2) := by
    funext z
    rfl
  have hout : AnalyticAt ℂ (fun z => (T^[m] (z, 0)).2) p := by
    rw [← houtEq]
    exact houtMap
  have heq : (fun z : ComplexSpace m × ComplexSpace k =>
      (T^[m] (z, 0)).2) =
      (fun z => flagScaleVector F z.1 z.2) := by
    funext z
    simpa [flagScaleVector] using stableFlagScaleTransition_iter_snd F m z
  rw [← heq]
  exact hout

private theorem analyticAt_complexOrdinaryPart (x : ComplexSpace (n + k)) :
    AnalyticAt ℂ complexOrdinaryPart x := by
  apply analyticAt_pi_iff.mpr
  intro j
  exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + k) => ℂ)
    (Fin.castAdd k j)).analyticAt x

private theorem analyticAt_complexFreePart (x : ComplexSpace (n + k)) :
    AnalyticAt ℂ complexFreePart x := by
  apply analyticAt_pi_iff.mpr
  intro j
  exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + k) => ℂ)
    (Fin.natAdd n j)).analyticAt x

private theorem analyticAt_flagScales (E : FlagChartExtension D) (x : ComplexSpace (n + k))
    (hx : complexOrdinaryPart x ∈ E.domain) :
    AnalyticAt ℂ (fun z => flagScales E z) x := by
  have hbackground : AnalyticAt ℂ (fun w : ComplexSpace n => E.background w)
      (complexOrdinaryPart x) := by
    apply analyticAt_pi_iff.mpr
    intro l
    exact E.background_analytic l _ hx
  have hinput : AnalyticAt ℂ
      (fun z : ComplexSpace (n + k) =>
        (E.background (complexOrdinaryPart z), complexFreePart z)) x :=
    (hbackground.comp (analyticAt_complexOrdinaryPart x)).prod
      (analyticAt_complexFreePart x)
  let z₀ : ComplexSpace m × ComplexSpace k :=
    (E.background (complexOrdinaryPart x), complexFreePart x)
  have hscaleMap : AnalyticAt ℂ
      ((fun q : ComplexSpace m × ComplexSpace k => flagScaleVector F q.1 q.2) ∘
        (fun z : ComplexSpace (n + k) =>
          (E.background (complexOrdinaryPart z), complexFreePart z))) x :=
    AnalyticAt.comp
      (g := fun q : ComplexSpace m × ComplexSpace k => flagScaleVector F q.1 q.2)
      (f := fun z : ComplexSpace (n + k) =>
        (E.background (complexOrdinaryPart z), complexFreePart z)) (x := x)
      (analyticAt_flagScaleVector F z₀) hinput
  have hscaleEq :
      ((fun q : ComplexSpace m × ComplexSpace k => flagScaleVector F q.1 q.2) ∘
        (fun z : ComplexSpace (n + k) =>
          (E.background (complexOrdinaryPart z), complexFreePart z))) =
        (fun z : ComplexSpace (n + k) =>
          flagScaleVector F (E.background (complexOrdinaryPart z)) (complexFreePart z)) := by
    funext z
    rfl
  have hscale : AnalyticAt ℂ
      (fun z : ComplexSpace (n + k) =>
        flagScaleVector F (E.background (complexOrdinaryPart z)) (complexFreePart z)) x := by
    rw [← hscaleEq]
    exact hscaleMap
  simpa [flagScales] using hscale

private theorem analyticAt_stableLeadModulus (E : FlagChartExtension D)
    (A : PrimitiveFlagMap (.stable S C) D) (x : ComplexSpace (n + k))
    (hx : complexOrdinaryPart x ∈ E.domain) :
    AnalyticAt ℝ (fun z => stableLeadModulus E A z) x := by
  let L : ComplexSpace (n + k) → ℂ := fun z =>
    ∑ j, (F.coefficient (stableLeadNode A) j : ℂ) * flagScales E z j +
      E.background (complexOrdinaryPart z) (stableLeadNode A)
  have hL : AnalyticAt ℂ L x := by
    have hscales := analyticAt_flagScales E x hx
    have hsum : AnalyticAt ℂ (fun z => ∑ j : Fin m, (F.coefficient (stableLeadNode A) j : ℂ) * flagScales E z j) x := by
      apply Finset.analyticAt_fun_sum
      intro j _
      have hj : AnalyticAt ℂ (fun z => flagScales E z j) x := (analyticAt_pi_iff.mp hscales) j
      exact analyticAt_const.mul hj
    have hbg : AnalyticAt ℂ (fun z => E.background (complexOrdinaryPart z) (stableLeadNode A)) x := by
      have hbg_at : AnalyticAt ℂ (fun w => E.background w (stableLeadNode A)) (complexOrdinaryPart x) :=
        E.background_analytic (stableLeadNode A) _ hx
      exact hbg_at.comp (analyticAt_complexOrdinaryPart x)
    exact hsum.add hbg
  have hpos : 0 < (stablePrimary A).coefficient (stableLeadNode A) := stableLeadCoeff_pos A
  have hne : (stablePrimary A).coefficient (stableLeadNode A) ≠ 0 := ne_of_gt hpos
  have hdep : stableLeadNode A ∉ Set.range F.freeNode := (stablePrimary A).primary_logs (stableLeadNode A) hne
  have heq : (fun z => ‖flagScales E z (stableLeadNode A)‖) = (fun z => Real.exp (L z).re) := by
    funext z
    have heqz := flagScaleVector_dependent F (E.background (complexOrdinaryPart z)) (complexFreePart z) hdep
    change ‖flagScales E z (stableLeadNode A)‖ = Real.exp (L z).re
    rw [show flagScales E z (stableLeadNode A) = _ from heqz]
    exact Complex.norm_exp (L z)
  have hnorm : AnalyticAt ℝ (fun z => ‖flagScales E z (stableLeadNode A)‖) x := by
    rw [heq]
    have hL_real : AnalyticAt ℝ L x := AnalyticAt.restrictScalars (𝕜 := ℝ) hL
    have hre : AnalyticAt ℝ (fun z => (L z).re) x := (Complex.reCLM.analyticAt (L x)).comp hL_real
    exact analyticAt_rexp.comp hre
  change AnalyticAt ℝ (fun z => stableLeadCoeff A * ‖flagScales E z (stableLeadNode A)‖) x
  exact analyticAt_const.mul hnorm

/-- The truncation weights are real analytic where the chart backgrounds are holomorphic.
Source: `07-regular.tex:511–526`. -/
theorem contDiffOn_stableTruncationWeight (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) (A : PrimitiveFlagMap (.stable S C) D) (E : FlagChartExtension D) (κ d : ℕ) :
    ContDiffOn ℝ ⊤ (fun x : ComplexSpace (n + k) => (stableTruncationWeight X C word A E κ d x : ℂ))
      {x | complexOrdinaryPart x ∈ E.domain} := by
  apply AnalyticOnNhd.contDiffOn_of_completeSpace (n := ⊤)
  intro x hx
  have hmod := analyticAt_stableLeadModulus E A x hx
  have harg : AnalyticAt ℝ (fun z => stableProportion X C word κ * stableLeadModulus E A z - (d : ℝ)) x :=
    (analyticAt_const.mul hmod).sub analyticAt_const
  have hstep := AnalyticAt.comp (g := analyticStep)
    (f := fun z => stableProportion X C word κ * stableLeadModulus E A z - (d : ℝ))
    (analyticOnNhd_analyticStep' _ trivial) harg
  exact (Complex.ofRealCLM.analyticAt (stableTruncationWeight X C word A E κ d x)).comp hstep

end Hilbert16.OneRateLayers
