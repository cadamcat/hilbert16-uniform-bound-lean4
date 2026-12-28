import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.BinCover
import Hilbert16.MixedLayers.Weighted.Pending.BinPartition
import Hilbert16.MixedLayers.Weighted.Pending.BinRangeContainment
import Hilbert16.MixedLayers.Weighted.Pending.BinWeightFar
import Hilbert16.MixedLayers.Weighted.Pending.BinWeightSmooth
import Hilbert16.MixedLayers.Weighted.Pending.BinWeightSupport
import Hilbert16.MixedLayers.Weighted.Pending.WeightedDomainOpen
import Hilbert16.MixedLayers.Weighted.Raw
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
/-!
# The weighted raw functions are smooth on open domains
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedWeightedChart

variable (X : MixedWeightedChart word A)

/-- The scales vary analytically on the ordinary chart domain. -/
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

private theorem analyticAt_flagScaleStep (E : FlagChartExtension D)
    (Z : ComplexSpace (n + k) → Fin m → ℂ) (x : ComplexSpace (n + k))
    (hZ : AnalyticAt ℂ Z x) (hE : complexOrdinaryPart x ∈ E.domain) :
    AnalyticAt ℂ (fun z => flagScaleStep F (E.background (complexOrdinaryPart z))
      (complexFreePart z) (Z z)) x := by
  apply analyticAt_pi_iff.mpr
  intro i
  by_cases hi : i ∈ Set.range F.freeNode
  · have heq : (fun z => flagScaleStep F (E.background (complexOrdinaryPart z))
        (complexFreePart z) (Z z) i) = fun z => complexFreePart z (Classical.choose hi) := by
      funext z
      simp [flagScaleStep, hi]
    rw [heq]
    exact (analyticAt_pi_iff.mp (analyticAt_complexFreePart x)) (Classical.choose hi)
  · have hprev := analyticAt_pi_iff.mp hZ
    have hsum : AnalyticAt ℂ (fun z => ∑ j : Fin m,
        (F.coefficient i j : ℂ) * Z z j) x :=
      Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (hprev j)
    have hB : AnalyticAt ℂ (fun z => E.background (complexOrdinaryPart z) i) x :=
      (E.background_analytic i (complexOrdinaryPart x) hE).comp
        (analyticAt_complexOrdinaryPart x)
    have hexp : AnalyticAt ℂ (fun z => Complex.exp
        ((∑ j : Fin m, (F.coefficient i j : ℂ) * Z z j) + E.background (complexOrdinaryPart z) i)) x :=
      (hsum.add hB).cexp
    have heq : (fun z => flagScaleStep F (E.background (complexOrdinaryPart z))
        (complexFreePart z) (Z z) i) = fun z => Complex.exp
        ((∑ j : Fin m, (F.coefficient i j : ℂ) * Z z j) + E.background (complexOrdinaryPart z) i) := by
      funext z
      simp [flagScaleStep, hi]
    rw [heq]
    exact hexp

private theorem analyticAt_flagScaleStep_iter (E : FlagChartExtension D) (r : ℕ)
    (x : ComplexSpace (n + k)) (hx : complexOrdinaryPart x ∈ E.domain) :
    AnalyticAt ℂ (fun z =>
      (flagScaleStep F (E.background (complexOrdinaryPart z)) (complexFreePart z))^[r]
        (0 : Fin m → ℂ)) x := by
  induction r with
  | zero =>
      simp only [Function.iterate_zero]
      exact analyticAt_const
  | succ r ih =>
      have hstep : AnalyticAt ℂ (fun z => flagScaleStep F
          (E.background (complexOrdinaryPart z)) (complexFreePart z)
          ((flagScaleStep F (E.background (complexOrdinaryPart z)) (complexFreePart z))^[r]
            (0 : Fin m → ℂ))) x := analyticAt_flagScaleStep E _ x ih hx
      have heq : (fun z => flagScaleStep F (E.background (complexOrdinaryPart z))
          (complexFreePart z)
          ((flagScaleStep F (E.background (complexOrdinaryPart z)) (complexFreePart z))^[r]
            (0 : Fin m → ℂ))) = fun z =>
          (flagScaleStep F (E.background (complexOrdinaryPart z)) (complexFreePart z))^[r.succ]
            (0 : Fin m → ℂ) := by
        funext z
        exact (Function.iterate_succ_apply'
          (flagScaleStep F (E.background (complexOrdinaryPart z)) (complexFreePart z)) r
          (0 : Fin m → ℂ)).symm
      exact heq ▸ hstep

private theorem analyticAt_flagScales (E : FlagChartExtension D) (x : ComplexSpace (n + k))
    (hx : complexOrdinaryPart x ∈ E.domain) :
    AnalyticAt ℂ (fun z => flagScales E z) x := by
  simpa [flagScales, flagScaleVector] using analyticAt_flagScaleStep_iter E m x hx

private def weightedValuePiece (X : MixedWeightedChart word A) (ν : ℝ) (hν : 0 ≤ ν)
    (s : Bool) (j : ℕ) (p : ℤ) : Set (ComplexSpace (n + k)) :=
  X.binAnnulus p ∩ (X.rawPres ν hν s (p - 1)).extractDomain j ∩
    (X.rawPres ν hν s p).extractDomain j ∩ (X.rawPres ν hν s (p + 1)).extractDomain j

private theorem isOpen_binAnnulus (X : MixedWeightedChart word A) (p : ℤ) :
    IsOpen (X.binAnnulus p) := by
  let U : Set (ComplexSpace (n + k)) := {x | complexOrdinaryPart x ∈ X.extension.domain}
  have hU : IsOpen U := X.extension.domain_open.preimage
    (continuous_pi fun i => continuous_apply (Fin.castAdd k i))
  have hmod : ContinuousOn (fun x : ComplexSpace (n + k) =>
      binModulus X.extension X.binNode x) U := by
    intro x hx
    have hscales := analyticAt_flagScales X.extension x hx
    have hZ : AnalyticAt ℂ (fun z => flagScales X.extension z X.binNode) x :=
      (analyticAt_pi_iff.mp hscales) X.binNode
    exact hZ.continuousAt.norm.continuousWithinAt
  have hbinOpen : IsOpen (binOpen p) := by
    simpa [binOpen] using
      (isOpen_Ioo : IsOpen (Set.Ioo ((2 : ℝ) ^ (p - 1)) ((2 : ℝ) ^ (p + 1))))
  have hopen : IsOpen (U ∩ (fun x => binModulus X.extension X.binNode x) ⁻¹' binOpen p) :=
    hmod.isOpen_inter_preimage hU hbinOpen
  have heq : U ∩ (fun x => binModulus X.extension X.binNode x) ⁻¹' binOpen p =
      X.binAnnulus p := rfl
  rw [← heq]
  exact hopen

private theorem contDiffOn_weightedValuePiece (X : MixedWeightedChart word A) (ν : ℝ)
    (hν : 0 ≤ ν) (s : Bool) (j : ℕ) (hj : j ≤ m) (α : Space j) (p : ℤ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (X.weightedValue ν hν s j hj α)
      (weightedValuePiece X ν hν s j p) := by
  classical
  let bins : Finset ℤ := {p - 1, p, p + 1}
  have hterms : ∀ q ∈ bins, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => (X.weight q x : ℂ) * (X.rawPres ν hν s q).extract j hj α x)
      (weightedValuePiece X ν hν s j p) := by
    intro q hq
    have hweight : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (X.weight q x : ℂ))
        (weightedValuePiece X ν hν s j p) := by
      intro x hx
      simp only [weightedValuePiece, Set.mem_inter_iff] at hx
      rcases hx with ⟨⟨⟨hxann, _⟩, _⟩, _⟩
      have hxord : complexOrdinaryPart x ∈ X.extension.domain := hxann.1
      have hmodpos : 0 < binModulus X.extension X.binNode x := by
        rcases hxann.2 with ⟨hlo, _⟩
        exact lt_trans (by positivity) hlo
      have hscales := analyticAt_flagScales X.extension x hxord
      have hZ : AnalyticAt ℂ (fun z => flagScales X.extension z X.binNode) x :=
        (analyticAt_pi_iff.mp hscales) X.binNode
      have hZsmooth : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun z => flagScales X.extension z X.binNode) x :=
        (hZ.restrictScalars (𝕜 := ℝ)).contDiffAt
      have hZne : flagScales X.extension x X.binNode ≠ 0 := by
        intro hz
        have hmodzero : binModulus X.extension X.binNode x = 0 := by
          simp [binModulus, hz]
        linarith
      have hRe : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun z => (flagScales X.extension z X.binNode).re) x := by
        simpa [Complex.reCLM_apply, Function.comp_def] using
          Complex.reCLM.contDiff.comp_contDiffAt x hZsmooth
      have hIm : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun z => (flagScales X.extension z X.binNode).im) x := by
        simpa [Complex.imCLM_apply, Function.comp_def] using
          Complex.imCLM.contDiff.comp_contDiffAt x hZsmooth
      have hnormSq : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun z => Complex.normSq (flagScales X.extension z X.binNode)) x := by
        simpa [Complex.normSq_apply, pow_two] using (hRe.pow 2).add (hIm.pow 2)
      have hnormSq_ne : Complex.normSq (flagScales X.extension x X.binNode) ≠ 0 :=
        (Complex.normSq_pos.mpr hZne).ne'
      have hsqrt : ContDiffAt ℝ (⊤ : ℕ∞) Real.sqrt
          (Complex.normSq (flagScales X.extension x X.binNode)) :=
        Real.contDiffAt_sqrt hnormSq_ne
      have hnorm : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun z => ‖flagScales X.extension z X.binNode‖) x := by
        simpa [Complex.norm_def, Function.comp_def] using hsqrt.comp x hnormSq
      have hbinAt : ContDiffAt ℝ (⊤ : ℕ∞) (binWeight q)
          (binModulus X.extension X.binNode x) :=
        (contDiffOn_binWeight q).contDiffAt (isOpen_Ioi.mem_nhds hmodpos)
      have hbin : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun z => binWeight q (binModulus X.extension X.binNode z)) x :=
        hbinAt.comp x hnorm
      have hcast : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun z => (binWeight q (binModulus X.extension X.binNode z) : ℂ)) x :=
        Complex.ofRealCLM.contDiff.comp_contDiffAt x hbin
      simpa [MixedWeightedChart.weight, binModulus] using hcast.contDiffWithinAt
    have hextract : ContDiffOn ℝ (⊤ : ℕ∞) ((X.rawPres ν hν s q).extract j hj α)
        (weightedValuePiece X ν hν s j p) := by
      have hanalytic := (X.rawPres ν hν s q).analyticOnNhd_extract j hj α
      exact ((hanalytic.restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace).mono
        (fun x hx => by
          simp only [weightedValuePiece, Set.mem_inter_iff] at hx
          rcases hx with ⟨⟨⟨_, hdom₁⟩, hdom₂⟩, hdom₃⟩
          have hq' : q = p - 1 ∨ q = p ∨ q = p + 1 := by
            simpa [bins, Finset.mem_insert, Finset.mem_singleton] using hq
          rcases hq' with hq' | hq' | hq'
          · subst q
            exact hdom₁
          · subst q
            exact hdom₂
          · subst q
            exact hdom₃)
    exact hweight.mul hextract
  have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => ∑ q ∈ bins,
        (X.weight q x : ℂ) * (X.rawPres ν hν s q).extract j hj α x)
      (weightedValuePiece X ν hν s j p) := ContDiffOn.sum hterms
  apply hsmooth.congr
  intro x hx
  unfold MixedWeightedChart.weightedValue
  simp only [weightedValuePiece, Set.mem_inter_iff] at hx
  rcases hx with ⟨⟨⟨hxann, _⟩, _⟩, _⟩
  have hsupport : Function.support (fun q : ℤ =>
      (X.weight q x : ℂ) * (X.rawPres ν hν s q).extract j hj α x) ⊆ bins := by
    intro q hq
    simp only [Function.mem_support] at hq
    by_contra hnot
    have hfar : q < p - 1 ∨ p + 1 < q := by
      have hne : q ≠ p - 1 ∧ q ≠ p ∧ q ≠ p + 1 := by
        simpa [bins] using hnot
      omega
    have hzero : X.weight q x = 0 := by
      change binWeight q (binModulus X.extension X.binNode x) = 0
      exact binWeight_eq_zero_of_far hxann.2 hfar
    apply hq
    simp [hzero]
  exact finsum_eq_sum_of_support_subset _ hsupport

private theorem isOpen_weightedValuePiece (X : MixedWeightedChart word A) (ν : ℝ)
    (hν : 0 ≤ ν) (s : Bool) (j : ℕ) (p : ℤ) :
    IsOpen (weightedValuePiece X ν hν s j p) := by
  unfold weightedValuePiece
  exact IsOpen.inter
    (IsOpen.inter
      (IsOpen.inter (isOpen_binAnnulus X p)
        ((X.rawPres ν hν s (p - 1)).isOpen_extractDomain j))
      ((X.rawPres ν hν s p).isOpen_extractDomain j))
    ((X.rawPres ν hν s (p + 1)).isOpen_extractDomain j)

/- Proof sketch. Local statement: `ContDiffOn` is local (`contDiffOn_of_locally_contDiffOn`). At `x₀` in the piece of annulus `p`,
on the open neighbourhood `U := X.binAnnulus p ∩ (three extraction domains)`: every bin `q ∉ {p-1, p, p+1}` has weight `0` on
`X.binAnnulus p` (`binWeight_eq_zero_of_far`), so the finsum equals the finite sum over `q ∈ {p - 1, p, p + 1}`
(`finsum_eq_sum_of_support_subset`). Each extraction is analytic on its extraction domain
(`FlagPresentation.analyticOnNhd_extract`), hence real-smooth (`AnalyticOnNhd.restrictScalars`, `contDiffOn_of_completeSpace`);
each weight `x ↦ binWeight q ‖Z_k x‖` is smooth on `U`: `‖Z_k x‖ > 0` there (`binOpen` lies in `(0, ∞)`), the norm is smooth
away from `0` (`contDiffAt_norm` for the real inner product space `ℂ`), `Z_k` is holomorphic in `x` on the chart domain
(the backgrounds are), and `contDiffOn_binWeight`. Products and sums of smooth functions are smooth, the cast `ℝ → ℂ` is linear. -/
/-- The weighted value is smooth on the weighted domain.
Source: `08-mixed.tex:1138–1225`; smooth partitions: `:1216–1222`. -/
theorem contDiffOn_weightedValue (ν : ℝ) (hν : 0 ≤ ν) (s : Bool) (j : ℕ) (hj : j ≤ m) (α : Space j) :
    ContDiffOn ℝ (⊤ : ℕ∞) (X.weightedValue ν hν s j hj α) (X.weightedDomain ν hν s j) := by
  change ContDiffOn ℝ (⊤ : ℕ∞) (X.weightedValue ν hν s j hj α)
    (⋃ p : ℤ, weightedValuePiece X ν hν s j p)
  exact ContDiffOn.iUnion_of_isOpen
    (fun p => contDiffOn_weightedValuePiece X ν hν s j hj α p)
    (fun p => isOpen_weightedValuePiece X ν hν s j p)


end MixedWeightedChart

end Hilbert16.MixedLayers
