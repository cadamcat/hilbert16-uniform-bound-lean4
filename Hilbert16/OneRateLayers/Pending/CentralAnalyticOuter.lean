import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.ClockSectorOpen
import Hilbert16.OneRateLayers.Pending.LayerBoxOpen
/-!
# The central function is holomorphic on the wider passage domain
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}

variable {C : LayerCertificate K S}

private theorem analyticAt_layerFlagScaleTransition (F : FlagSignature m k)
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

private theorem analyticAt_layerFlagScaleTransition_iter (F : FlagSignature m k) (r : ℕ)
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
      exact (analyticAt_layerFlagScaleTransition F (T^[r] q)).comp ih

private theorem layerFlagScaleTransition_iter_fst (F : FlagSignature m k) (r : ℕ)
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

private theorem layerFlagScaleTransition_iter_snd (F : FlagSignature m k) (r : ℕ)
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
      rw [layerFlagScaleTransition_iter_fst F r p, ih]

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
  have hiter := analyticAt_layerFlagScaleTransition_iter F m (p, (0 : ComplexSpace m))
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
    simpa [flagScaleVector] using layerFlagScaleTransition_iter_snd F m z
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

private theorem analyticAt_layerChartPoint {A : PrimitiveFlagMap (.layer S C) D}
    {E : FlagChartExtension D} (Y : LayerChartData A E)
    (x : ComplexSpace (n + k)) (hx : complexOrdinaryPart x ∈ Y.ordinaryDomain) :
    AnalyticAt ℂ (fun z => Y.point z) x := by
  change complexOrdinaryPart x ∈
    (E.domain ∩ Y.clock.domain) ∩ (⋂ j, (Y.bounded j).domain) at hx
  rcases hx with ⟨⟨hE, hclock⟩, hbounded⟩
  have hscales := analyticAt_flagScales E x hE
  have hclockSum : AnalyticAt ℂ
      (fun z : ComplexSpace (n + k) =>
        ∑ l : Fin m, (clockCoefficients (A.clockExpression 0) l : ℂ) * flagScales E z l) x :=
    Finset.analyticAt_fun_sum _ fun l _ =>
      analyticAt_const.mul ((analyticAt_pi_iff.mp hscales) l)
  have hclockRest : AnalyticAt ℂ
      (fun z : ComplexSpace (n + k) => Y.clock.value (complexOrdinaryPart z)) x :=
    (Y.clock.analytic _ hclock).comp (analyticAt_complexOrdinaryPart x)
  have hclockAll : AnalyticAt ℂ
      (fun z : ComplexSpace (n + k) =>
        flagComplexClock E (A.clockExpression 0) Y.clock z) x := by
    unfold flagComplexClock
    exact hclockSum.add hclockRest
  have hboundedValues : AnalyticAt ℂ
      (fun z : ComplexSpace (n + k) =>
        fun j : Fin a => (Y.bounded j).value (complexOrdinaryPart z)) x := by
    apply analyticAt_pi_iff.mpr
    intro j
    have hj : complexOrdinaryPart x ∈ (Y.bounded j).domain := Set.mem_iInter.mp hbounded j
    exact ((Y.bounded j).analytic _ hj).comp (analyticAt_complexOrdinaryPart x)
  let layoutCLM : ComplexSpace a →L[ℂ] ℂ × LayerBoundedPoint S :=
    LinearMap.toContinuousLinearMap
      { toFun := layerComplexLayout C
        map_add' := by
          intro x y
          simp [layerComplexLayout, Finset.sum_add_distrib, add_smul]
        map_smul' := by
          intro c x
          simp [layerComplexLayout, Finset.smul_sum, smul_smul] }
  have hlayout : AnalyticAt ℂ
      (fun z : ComplexSpace (n + k) =>
        layerComplexLayout C (fun j => (Y.bounded j).value (complexOrdinaryPart z))) x :=
    layoutCLM.analyticAt _ |>.comp hboundedValues
  have hboundedPart : AnalyticAt ℂ
      (fun z : ComplexSpace (n + k) =>
        (layerComplexLayout C (fun j => (Y.bounded j).value (complexOrdinaryPart z))).2) x :=
    analyticAt_snd.comp hlayout
  change AnalyticAt ℂ
    (fun z : ComplexSpace (n + k) =>
      (flagComplexClock E (A.clockExpression 0) Y.clock z,
        (layerComplexLayout C (fun j => (Y.bounded j).value (complexOrdinaryPart z))).2)) x
  exact hclockAll.prod hboundedPart

private theorem analyticAt_layerComplexJet_outer (Φ : LayerComplexPassage B) (word : List (Fin a))
    (p : ℂ × LayerBoundedPoint S)
    (hp : p ∈ clockSector Φ.outerThreshold Φ.outerSlope ×ˢ
      layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius)) :
    AnalyticAt ℂ (fun z => layerComplexJet Φ C word z) p := by
  induction word with
  | nil =>
      change AnalyticAt ℂ (Function.uncurry Φ.output) p
      exact Φ.outer_analytic p hp
  | cons j rest ih =>
      have hrest := ih
      have hderiv : AnalyticAt ℂ
          (fderiv ℂ (fun z => layerComplexJet Φ C rest z)) p := hrest.fderiv
      have hOn : AnalyticOnNhd ℂ
          (fderiv ℂ (fun z => layerComplexJet Φ C rest z)) ({p} : Set (ℂ × LayerBoundedPoint S)) := by
        intro z hz
        have hzp : z = p := Set.mem_singleton_iff.mp hz
        subst z
        exact hderiv
      let evalCLM : ((ℂ × LayerBoundedPoint S) →L[ℂ] ℂ) →L[ℂ] ℂ :=
        ContinuousLinearMap.apply ℂ ℂ (layerDirection (C.layout (Pi.single j 1)))
      have hEval := evalCLM.comp_analyticOnNhd hOn
      change AnalyticAt ℂ (fun z => layerComplexJet Φ C (j :: rest) z) p
      have hEvalAt := hEval p (Set.mem_singleton p)
      have hEvalEq :
          (evalCLM ∘ fderiv ℂ (fun z => layerComplexJet Φ C rest z)) =
            (fun z => (fderiv ℂ (fun z => layerComplexJet Φ C rest z) z)
              (layerDirection (C.layout (Pi.single j 1)))) := by
        funext z
        simp [evalCLM]
      rw [hEvalEq] at hEvalAt
      exact hEvalAt

/- Proof sketch. As `Pending/LayerCentralAnalytic.lean` (`analyticOnNhd_layerCentral`) but with `Φ.outer_analytic` on the open set `clockSector Φ.outerThreshold Φ.outerSlope ×ˢ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius)` (open: `isOpen_clockSector Φ.outerThreshold_nonneg`, `isOpen_layerBoundedBox`): `layerComplexJet Φ C word` is analytic there (induction on `word`, `AnalyticOnNhd.fderiv`, evaluation at a fixed vector is continuous linear). `Y.point` is analytic at `x` because `complexOrdinaryPart x ∈ Y.ordinaryDomain` (open): flag scales are finite compositions of sums, products, `Complex.exp`, free coordinates and `E.background_analytic` (on `E.domain ⊇ Y.ordinaryDomain`), plus `Y.clock.analytic`, `(Y.bounded j).analytic` and the linear `layerComplexLayout`. Compose (`AnalyticAt.comp`). -/
/-- The central function of a layer jet is holomorphic at every point whose ordinary part lies in the chart data's domain and whose passage point lies in the wider passage domain. -/
theorem analyticAt_layerCentral_outer (Φ : LayerComplexPassage B) {A : PrimitiveFlagMap (.layer S C) D}
    {E : FlagChartExtension D} (Y : LayerChartData A E) (word : List (Fin a)) {x : ComplexSpace (n + k)}
    (hx : complexOrdinaryPart x ∈ Y.ordinaryDomain)
    (hp : Y.point x ∈ clockSector Φ.outerThreshold Φ.outerSlope ×ˢ
      layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius)) :
    AnalyticAt ℂ (fun y => layerComplexJet Φ C word (Y.point y)) x := by
  have hpoint := analyticAt_layerChartPoint Y x hx
  have hjet := analyticAt_layerComplexJet_outer (K := K) (C := C) Φ word (Y.point x) hp
  exact hjet.comp hpoint

end Hilbert16.OneRateLayers
