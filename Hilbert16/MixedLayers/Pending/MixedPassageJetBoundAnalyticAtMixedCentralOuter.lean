import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.Rooms
import Hilbert16.OneRateLayers.LayerRawDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/- Proof sketch. As `analyticAt_layerCentral_outer` (OneRateLayers/Pending/CentralAnalyticOuter.lean): by induction on
`word`, `mixedComplexJet P C word` is analytic at every point of the outer comparable domain times the doubled box
(`P.outer_analytic` there; `AnalyticAt.fderiv`, evaluation at a fixed vector is continuous linear; no openness is
needed pointwise). `X.point` is analytic at `x` since `complexOrdinaryPart x ∈ Y.ordinaryDomain` (open,
`isOpen_mixedChartData_ordinaryDomain`): flag scales (`analyticOnNhd_flagScales` on `E.domain ⊇ Y.ordinaryDomain`),
clock and bounded extensions, the linear `mixedComplexLayout`. Compose (`AnalyticAt.comp`). -/
/-- The passage jet at the chart point is analytic wherever the clocks lie in the outer comparable domain and the
coefficient point in the doubled box. -/
private theorem analyticAt_mixedComplexJet_outer (P : MixedComparablePassage G c₀)
    (word : List (Fin a)) (p : (ℂ × ℂ) × MixedCoefficientPoint S)
    (hp : p ∈ mixedComparableDomain c₀ P.outerThreshold P.outerSlope (2 * P.ratioRadius) ×ˢ
      mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude) (2 * (mixedTreeSize G).inputRadius)
        (2 * (mixedTreeSize G).parameterRadius)) :
    AnalyticAt ℂ (fun z => mixedComplexJet P C word z) p := by
  induction word with
  | nil =>
      change AnalyticAt ℂ (Function.uncurry P.output) p
      exact P.outer_analytic p hp
  | cons j rest ih =>
      have hrest := ih
      have hderiv : AnalyticAt ℂ
          (fderiv ℂ (fun z => mixedComplexJet P C rest z)) p := hrest.fderiv
      have hOn : AnalyticOnNhd ℂ
          (fderiv ℂ (fun z => mixedComplexJet P C rest z)) ({p} : Set ((ℂ × ℂ) × MixedCoefficientPoint S)) := by
        intro z hz
        have hzp : z = p := Set.mem_singleton_iff.mp hz
        subst z
        exact hderiv
      let evalCLM : (((ℂ × ℂ) × MixedCoefficientPoint S) →L[ℂ] ℂ) →L[ℂ] ℂ :=
        ContinuousLinearMap.apply ℂ ℂ (mixedDirection (C.layout (Pi.single j 1)))
      have hEval := evalCLM.comp_analyticOnNhd hOn
      change AnalyticAt ℂ (fun z => mixedComplexJet P C (j :: rest) z) p
      have hEvalAt := hEval p (Set.mem_singleton p)
      have hEvalEq :
          (evalCLM ∘ fderiv ℂ (fun z => mixedComplexJet P C rest z)) =
            (fun z => (fderiv ℂ (fun z => mixedComplexJet P C rest z) z)
              (mixedDirection (C.layout (Pi.single j 1)))) := by
        funext z
        simp [evalCLM]
      rw [hEvalEq] at hEvalAt
      exact hEvalAt

private theorem analyticAt_mixedComplexOrdinaryPart (x : ComplexSpace (n + k)) :
    AnalyticAt ℂ complexOrdinaryPart x := by
  apply analyticAt_pi_iff.mpr
  intro j
  exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + k) => ℂ)
    (Fin.castAdd k j)).analyticAt x

private theorem analyticAt_mixedComplexFreePart (x : ComplexSpace (n + k)) :
    AnalyticAt ℂ complexFreePart x := by
  apply analyticAt_pi_iff.mpr
  intro j
  exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + k) => ℂ)
    (Fin.natAdd n j)).analyticAt x

private theorem analyticAt_mixedFlagScaleTransition (F : FlagSignature m k)
    (q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m) :
    AnalyticAt ℂ (fun q => (q.1, flagScaleStep F q.1.1 q.1.2 q.2)) q := by
  apply AnalyticAt.prod
  · exact analyticAt_fst
  · apply analyticAt_pi_iff.mpr
    intro i
    change AnalyticAt ℂ (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
      flagScaleStep F q.1.1 q.1.2 q.2 i) q
    by_cases hi : i ∈ Set.range F.freeNode
    · have hX : AnalyticAt ℂ
          (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m => q.1.2) q :=
        analyticAt_snd.comp analyticAt_fst
      have hXi := (analyticAt_pi_iff.mp hX) (Classical.choose hi)
      simpa [flagScaleStep, hi] using hXi
    · have hB : AnalyticAt ℂ
          (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m => q.1.1) q :=
        analyticAt_fst.comp analyticAt_fst
      have hZ : AnalyticAt ℂ
          (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m => q.2) q := analyticAt_snd
      have hsum : AnalyticAt ℂ
          (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
            ∑ j : Fin m, (F.coefficient i j : ℂ) * q.2 j) q :=
        Finset.analyticAt_fun_sum _ fun j _ =>
          analyticAt_const.mul ((analyticAt_pi_iff.mp hZ) j)
      have hdep : AnalyticAt ℂ
          (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
            Complex.exp ((∑ j : Fin m, (F.coefficient i j : ℂ) * q.2 j) + q.1.1 i)) q := by
        exact (hsum.add ((analyticAt_pi_iff.mp hB) i)).cexp
      simpa [flagScaleStep, hi] using hdep

private theorem analyticAt_mixedFlagScaleTransition_iter (F : FlagSignature m k) (r : ℕ)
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
      exact (analyticAt_mixedFlagScaleTransition F (T^[r] q)).comp ih

private theorem mixedFlagScaleTransition_iter_fst (r : ℕ) (F : FlagSignature m k)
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

private theorem mixedFlagScaleTransition_iter_snd (r : ℕ) (F : FlagSignature m k)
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
      rw [mixedFlagScaleTransition_iter_fst r F p, ih]

private theorem analyticAt_mixedFlagScaleVector (F : FlagSignature m k)
    (p : ComplexSpace m × ComplexSpace k) :
    AnalyticAt ℂ (fun z => flagScaleVector F z.1 z.2) p := by
  let T : ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) →
      ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) := fun q =>
    (q.1, flagScaleStep F q.1.1 q.1.2 q.2)
  let embed : (ComplexSpace m × ComplexSpace k) →
      ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) := fun z => (z, 0)
  have hembed : AnalyticAt ℂ embed p := by
    change AnalyticAt ℂ (fun z => (z, (0 : ComplexSpace m))) p
    exact analyticAt_id.prod analyticAt_const
  have hiter := analyticAt_mixedFlagScaleTransition_iter F m (p, (0 : ComplexSpace m))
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
  have heq : (fun z : ComplexSpace m × ComplexSpace k => (T^[m] (z, 0)).2) =
      (fun z => flagScaleVector F z.1 z.2) := by
    funext z
    simpa [flagScaleVector] using mixedFlagScaleTransition_iter_snd m F z
  rw [← heq]
  exact hout

private theorem analyticAt_mixedFlagScales (E : FlagChartExtension D)
    (x : ComplexSpace (n + k)) (hx : complexOrdinaryPart x ∈ E.domain) :
    AnalyticAt ℂ (fun z => flagScales E z) x := by
  have hbackground : AnalyticAt ℂ (fun w : ComplexSpace n => E.background w)
      (complexOrdinaryPart x) := by
    apply analyticAt_pi_iff.mpr
    intro l
    exact E.background_analytic l _ hx
  have hinput : AnalyticAt ℂ
      (fun z : ComplexSpace (n + k) =>
        (E.background (complexOrdinaryPart z), complexFreePart z)) x :=
    (hbackground.comp (analyticAt_mixedComplexOrdinaryPart x)).prod
      (analyticAt_mixedComplexFreePart x)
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
      (analyticAt_mixedFlagScaleVector F z₀) hinput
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

private theorem analyticAt_mixedChartPoint {E : FlagChartExtension D}
    (Y : MixedChartData A E) (x : ComplexSpace (n + k))
    (hx : complexOrdinaryPart x ∈ Y.ordinaryDomain) :
    AnalyticAt ℂ (fun z => Y.point z) x := by
  change complexOrdinaryPart x ∈
    E.domain ∩ (Y.clock 0).domain ∩ (Y.clock 1).domain ∩ ⋂ j, (Y.bounded j).domain at hx
  rcases hx with ⟨⟨⟨hE, hclock0⟩, hclock1⟩, hbounded⟩
  have hscales : AnalyticAt ℂ (fun z => flagScales E z) x :=
    analyticAt_mixedFlagScales E x hE
  have hclockSum (i : Fin 2) : AnalyticAt ℂ
      (fun z : ComplexSpace (n + k) =>
        ∑ l : Fin m, (clockCoefficients (A.clockExpression i) l : ℂ) * flagScales E z l) x :=
    Finset.analyticAt_fun_sum _ fun l _ =>
      analyticAt_const.mul ((analyticAt_pi_iff.mp hscales) l)
  have hclockRest0 : AnalyticAt ℂ
      (fun z : ComplexSpace (n + k) => (Y.clock 0).value (complexOrdinaryPart z)) x :=
    ((Y.clock 0).analytic _ hclock0).comp (analyticAt_mixedComplexOrdinaryPart x)
  have hclockRest1 : AnalyticAt ℂ
      (fun z : ComplexSpace (n + k) => (Y.clock 1).value (complexOrdinaryPart z)) x :=
    ((Y.clock 1).analytic _ hclock1).comp (analyticAt_mixedComplexOrdinaryPart x)
  have hclockAll0 : AnalyticAt ℂ
      (fun z => flagComplexClock E (A.clockExpression 0) (Y.clock 0) z) x := by
    unfold flagComplexClock
    exact (hclockSum 0).add hclockRest0
  have hclockAll1 : AnalyticAt ℂ
      (fun z => flagComplexClock E (A.clockExpression 1) (Y.clock 1) z) x := by
    unfold flagComplexClock
    exact (hclockSum 1).add hclockRest1
  have hboundedValues : AnalyticAt ℂ
      (fun z : ComplexSpace (n + k) =>
        fun j : Fin a => (Y.bounded j).value (complexOrdinaryPart z)) x := by
    apply analyticAt_pi_iff.mpr
    intro j
    have hj : complexOrdinaryPart x ∈ (Y.bounded j).domain := Set.mem_iInter.mp hbounded j
    exact ((Y.bounded j).analytic _ hj).comp (analyticAt_mixedComplexOrdinaryPart x)
  let layoutCLM : ComplexSpace a →L[ℂ] ((ℂ × ℂ) × MixedCoefficientPoint S) :=
    LinearMap.toContinuousLinearMap
      { toFun := mixedComplexLayout C
        map_add' := by
          intro x y
          simp [mixedComplexLayout, Finset.sum_add_distrib, add_smul]
        map_smul' := by
          intro c x
          simp [mixedComplexLayout, Finset.smul_sum, smul_smul] }
  have hlayout : AnalyticAt ℂ
      (fun z : ComplexSpace (n + k) =>
        mixedComplexLayout C (fun j => (Y.bounded j).value (complexOrdinaryPart z))) x :=
    (layoutCLM.analyticAt _).comp hboundedValues
  have hboundedPart : AnalyticAt ℂ
      (fun z : ComplexSpace (n + k) =>
        (mixedComplexLayout C (fun j => (Y.bounded j).value (complexOrdinaryPart z))).2) x :=
    analyticAt_snd.comp hlayout
  change AnalyticAt ℂ
    (fun z : ComplexSpace (n + k) =>
      ((flagComplexClock E (A.clockExpression 0) (Y.clock 0) z,
        flagComplexClock E (A.clockExpression 1) (Y.clock 1) z),
        (mixedComplexLayout C (fun j => (Y.bounded j).value (complexOrdinaryPart z))).2)) x
  exact (hclockAll0.prod hclockAll1).prod hboundedPart
theorem analyticAt_mixedCentral_outer (P : MixedComparablePassage G c₀) {E : FlagChartExtension D}
    (Y : MixedChartData A E) (word : List (Fin a)) {x : ComplexSpace (n + k)}
    (hx : complexOrdinaryPart x ∈ Y.ordinaryDomain)
    (hp : (Y.point x).1 ∈ mixedComparableDomain c₀ P.outerThreshold P.outerSlope (2 * P.ratioRadius))
    (hb : (Y.point x).2 ∈ mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude) (2 * (mixedTreeSize G).inputRadius)
      (2 * (mixedTreeSize G).parameterRadius)) :
    AnalyticAt ℂ (fun y => mixedComplexJet P C word (Y.point y)) x := by
  have hpoint := analyticAt_mixedChartPoint Y x hx
  have hp : (Y.point x) ∈
      mixedComparableDomain c₀ P.outerThreshold P.outerSlope (2 * P.ratioRadius) ×ˢ
        mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude) (2 * (mixedTreeSize G).inputRadius)
          (2 * (mixedTreeSize G).parameterRadius) := ⟨hp, hb⟩
  have hjet := analyticAt_mixedComplexJet_outer (K := K) (C := C) P word (Y.point x) hp
  exact hjet.comp hpoint

end Hilbert16.MixedLayers
