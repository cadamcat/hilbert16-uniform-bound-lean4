import Hilbert16.AdditiveA.Pending.PrefixLaterJets.ExtractBridge
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.FlagTransition
/-! # The transition of one prefactor term of a prefix value -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Classical

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-! ### Auxiliary lemmas -/

/-- The shift monomial at node `j` splits off the node-`j` factor. -/
private theorem word_flagShiftFrom_succ {E : FlagChartExtension D} {j : ℕ} (hj : j < m)
    (ν : Space m) (x : ComplexSpace (n + k)) :
    flagShiftFrom E j ν x =
      Complex.exp (-((ν ⟨j, hj⟩ : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩) *
        flagShiftFrom E (j + 1) ν x := by
  classical
  set a : Fin m → ℂ := fun l => (ν l : ℂ) * flagScales E x l with ha
  have hsplit : (∑ l : Fin m, if j ≤ l.val then a l else 0) =
      a ⟨j, hj⟩ + ∑ l : Fin m, if j + 1 ≤ l.val then a l else 0 := by
    have hpoint : ∀ l : Fin m,
        (if j ≤ l.val then a l else 0) =
          (if l = (⟨j, hj⟩ : Fin m) then a l else 0) +
            (if j + 1 ≤ l.val then a l else 0) := by
      intro l
      by_cases hl : l = (⟨j, hj⟩ : Fin m)
      · subst hl
        simp
      · have hval : l.val ≠ j := fun h => hl (Fin.ext h)
        by_cases hge : j ≤ l.val
        · have hgt : j + 1 ≤ l.val := by omega
          simp [hl, hge, hgt]
        · have hlt : l.val < j := by omega
          have hnot : ¬ j + 1 ≤ l.val := by omega
          simp [hl, hge, hnot]
    rw [Finset.sum_congr rfl fun l _ => hpoint l, Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ (⟨j, hj⟩ : Fin m) a]
    simp
  unfold flagShiftFrom
  rw [hsplit, neg_add, Complex.exp_add]
  have h2 : (∑ l : Fin m, if j + 1 ≤ l.val then a l else 0) =
      ∑ l : Fin m, if 1 + j ≤ l.val then a l else 0 := by
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : j + 1 ≤ l.val
    · have hl' : 1 + j ≤ l.val := by omega
      simp [hl, hl']
    · have hl' : ¬ 1 + j ≤ l.val := by omega
      simp [hl, hl']
  rw [h2, ← neg_mul]

/-- A small argument of first index `j` is not extracted at band `j`. -/
private theorem word_not_early_of_current {E : FlagChartExtension D}
    (P : FlagPresentation E) (j : ℕ) (t : Fin P.count) (h : P.Current j t) :
    ¬ P.Early j t := by
  unfold FlagPresentation.Early FlagPresentation.Current at *
  omega

/-- Extraction at band `j + 1` is extraction at band `j` together with the arguments whose
first index is `j`. -/
private theorem word_early_succ_iff {E : FlagChartExtension D}
    (P : FlagPresentation E) (j : ℕ) (t : Fin P.count) :
    P.Early (j + 1) t ↔ P.Early j t ∨ P.Current j t := by
  unfold FlagPresentation.Early FlagPresentation.Current
  omega

/-- The evaluation point at band `j` is the evaluation point at band `j + 1` displaced by the
current arguments. -/
private theorem word_pointAt_succ_displace {E : FlagChartExtension D}
    (P : FlagPresentation E) (j : ℕ) (x : ComplexSpace (n + k)) :
    P.pointAt j x =
      ((P.pointAt (j + 1) x).1 +
          fun t => if P.Current j t then P.argument t x else 0,
        (P.pointAt (j + 1) x).2) := by
  classical
  simp only [FlagPresentation.pointAt]
  apply Prod.ext
  · funext t
    by_cases hE : P.Early j t
    · have hC : ¬ P.Current j t := fun h => word_not_early_of_current P j t h hE
      have hE1 : P.Early (j + 1) t := (word_early_succ_iff P j t).mpr (Or.inl hE)
      simp [hE, hC, hE1, Pi.add_apply]
    · by_cases hC : P.Current j t
      · have hE1 : P.Early (j + 1) t := (word_early_succ_iff P j t).mpr (Or.inr hC)
        simp [hE, hC, hE1, Pi.add_apply]
      · have hE1 : ¬ P.Early (j + 1) t := by
          rw [word_early_succ_iff P j t]
          exact not_or.mpr ⟨hE, hC⟩
        simp [hE, hC, hE1, Pi.add_apply]
  · rfl

/-- Taylor coefficients are unchanged when a function of the small arguments and the ordinary
inputs is obtained from a function of the small arguments, the middle complex slot and the
ordinary inputs by fixing the middle slot at `c`. -/
private lemma word_smallTaylorCoeffParam_slice {p : ℕ}
    (f : (Fin p → ℂ) × (ℂ × ComplexSpace n) → ℂ) {U : Set ((Fin p → ℂ) × (ℂ × ComplexSpace n))}
    (hU : IsOpen U) (hfU : AnalyticOnNhd ℂ f U) (c : ℂ) (y : (Fin p → ℂ) × ComplexSpace n)
    (hy : (y.1, (c, y.2)) ∈ U) (β : Fin p → ℕ) :
    smallTaylorCoeffParam f (y.1, (c, y.2)) β =
      smallTaylorCoeff (fun z => f (z.1, (c, z.2))) y β := by
  let L : ((Fin p → ℂ) × ComplexSpace n) →L[ℂ] ((Fin p → ℂ) × (ℂ × ComplexSpace n)) :=
    (ContinuousLinearMap.id ℂ (Fin p → ℂ)).prodMap (ContinuousLinearMap.inr ℂ ℂ (ComplexSpace n))
  have hL : ∀ z, L z = (z.1, (0, z.2)) := fun z => rfl
  let b : (Fin p → ℂ) × (ℂ × ComplexSpace n) := (0, (c, 0))
  have hLb : ∀ z, L z + b = (z.1, (c, z.2)) := by
    intro z
    rw [hL z]
    simp [b]
  let V : Set ((Fin p → ℂ) × (ℂ × ComplexSpace n)) := (fun w => w + b) ⁻¹' U
  have hV : IsOpen V := hU.preimage (continuous_id.add continuous_const)
  have hLV : IsOpen (L ⁻¹' V) := hV.preimage L.continuous
  have hadd : ContDiff ℂ ⊤ (fun w : (Fin p → ℂ) × (ℂ × ComplexSpace n) => w + b) := by
    fun_prop
  have hcd : ContDiffOn ℂ ⊤ (fun w => f (w + b)) V :=
    (hfU.contDiffOn (n := ⊤) hU.uniqueDiffOn).comp hadd.contDiffOn (fun _ hz => hz)
  have hLy : L y ∈ V := by
    show L y + b ∈ U
    rw [hLb y]
    exact hy
  have hyL : y ∈ L ⁻¹' V := hLy
  have hfun : (fun z : (Fin p → ℂ) × ComplexSpace n => f (z.1, (c, z.2))) =
      (fun w => f (w + b)) ∘ L := by
    funext z
    simp only [Function.comp_apply]
    rw [← hLb z]
  have key : ∀ r : ℕ,
      iteratedFDeriv ℂ r (fun z : (Fin p → ℂ) × ComplexSpace n => f (z.1, (c, z.2))) y =
        (iteratedFDeriv ℂ r f (y.1, (c, y.2))).compContinuousLinearMap (fun _ => L) := by
    intro r
    have h1 : iteratedFDeriv ℂ r ((fun w => f (w + b)) ∘ L) y =
        iteratedFDerivWithin ℂ r ((fun w => f (w + b)) ∘ L) (L ⁻¹' V) y :=
      (iteratedFDerivWithin_of_isOpen r hLV hyL).symm
    have h2 : iteratedFDerivWithin ℂ r ((fun w => f (w + b)) ∘ L) (L ⁻¹' V) y =
        (iteratedFDerivWithin ℂ r (fun w => f (w + b)) V (L y)).compContinuousLinearMap
          (fun _ => L) :=
      ContinuousLinearMap.iteratedFDerivWithin_comp_right L hcd hV.uniqueDiffOn
        hLV.uniqueDiffOn hLy le_top
    have h3 : iteratedFDerivWithin ℂ r (fun w => f (w + b)) V (L y) =
        iteratedFDeriv ℂ r (fun w => f (w + b)) (L y) :=
      iteratedFDerivWithin_of_isOpen r hV hLy
    have h4 : iteratedFDeriv ℂ r (fun w => f (w + b)) (L y) =
        iteratedFDeriv ℂ r f (L y + b) :=
      iteratedFDeriv_comp_add_right r b (L y)
    rw [hfun, h1, h2, h3, h4, hLb y]
  unfold smallTaylorCoeffParam smallTaylorCoeff
  congr 1
  rw [key, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1

/-- At a point `x`, the parameterized extraction of `f` with the parameter `qFn x` is the extraction
of the presentation `P` with the value `y ↦ f (y.1, (qFn x, y.2))`. -/
private theorem word_paramExtract_eq_extract {E : FlagChartExtension D} (P : FlagPresentation E)
    (hcount : 0 < P.count) (f : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) → ℂ)
    (qFn : ComplexSpace (n + k) → ℂ) (j : ℕ) (hj : j ≤ m) (α : Space j) (x : ComplexSpace (n + k))
    (hv : AnalyticOnNhd ℂ (fun y : (Fin P.count → ℂ) × ComplexSpace n => f (y.1, (qFn x, y.2))) P.room)
    {U : Set ((Fin P.count → ℂ) × (ℂ × ComplexSpace n))} (hU : IsOpen U) (hfU : AnalyticOnNhd ℂ f U)
    (hpt : ((P.pointAt j x).1, (qFn x, complexOrdinaryPart x)) ∈ U) :
    paramExtract P f qFn j hj α x =
      (P.withValue (fun y => f (y.1, (qFn x, y.2))) hv).extract j hj α x := by
  unfold paramExtract FlagPresentation.extract
  refine Eq.trans ?_ (finsum_eq_sum_of_support_subset _ (s := matchingFinset P j hj α) ?_).symm
  · apply Finset.sum_congr rfl
    intro β hβ
    have hM : (P.withValue (fun y => f (y.1, (qFn x, y.2))) hv).Matches j hj α β :=
      (mem_matchingFinset_iff P j hj α hcount β).mp hβ
    simp only [hM, ↓reduceIte]
    exact congrArg (fun z => z * ∏ t, P.shifted j t x ^ β t)
      (word_smallTaylorCoeffParam_slice f hU hfU (qFn x) (P.pointAt j x) hpt β)
  · intro β hβ
    rw [Finset.mem_coe, mem_matchingFinset_iff P j hj α hcount]
    by_contra hM
    have hM' : ¬ (P.withValue (fun y => f (y.1, (qFn x, y.2))) hv).Matches j hj α β := hM
    exact hβ (by simp only [hM', ↓reduceIte])

/-- The transition at band `j` of one prefactor term `exp (-Σ_{l ≥ j} ν_l Z_l) · paramExtract_j (α − ν|_j)` of
a prefix value against its children `exp (-c Z_j) · exp (-Σ_{l > j} ν_l Z_l) · paramExtract_{j+1} (snoc α c − ν|_{j+1})`:
the shift from node `j + 1` on times the extraction transition of the kernel `y ↦ f (y.1, (qFn x, y.2))` at the
label `α − ν|_j` with the cutoff `cut − ν_j`; every dropped pair has node exponent at least `cut − ν_j`.

Proof sketch: the first conjunct is the first conjunct of `FlagPresentation.extract_transition_bound`
(`OneRateLayers/Pending/FlagTransition.lean:1718`) at `α' := α − restrictSpacePrefix j _ ν`, cutoff
`cut − ν ⟨j, hj⟩`; take its `Cst`. For the bound: `flagShiftFrom E j ν x = exp (-ν_j Z_j) ·
flagShiftFrom E (j+1) ν x` (unfold `flagShiftFrom`, split the term `l = j`, `Complex.exp_add`);
`Fin.snoc α c − restrictSpacePrefix (j+1) hj ν = Fin.snoc α' (c − ν_j)` (`funext`, `Fin.lastCases`,
`Fin.snoc_castSucc`, `Fin.snoc_last`, `restrictSpacePrefix`); reindex the children by `a := c − ν_j`
(`Finset.sum_image`, injective); then `exp (-c Z_j) = exp (-ν_j Z_j) exp (-a Z_j)`, factor out
`exp (-ν_j Z_j) flagShiftFrom E (j+1) ν x` (`Finset.mul_sum`, `norm_mul`) and use the bridge
`paramExtract_eq_extract_withValue` (`ExtractBridge.lean`) at bands `j` and `j + 1` with
`v := fun y => f (y.1, (qFn x, y.2))` (analytic on `P.room` by `hfU`, `hroom` and composition with the
affine map; the band-`j` and band-`j+1` points lie in `P.room` by `hpoly`: the band-`j` point is the
band-`j+1` point plus the current arguments, of size `≤ ρ/4`, as `transition_pointAt_succ_displace` in
`FlagTransition.lean`). The hypotheses `hterms`, `hcover` are those of `extract_transition_bound` for the
reindexed terms. The factor `exp (-ν_j Z_j)` combines with `exp (-nodeExponent Z_j)`
(`Complex.exp_add`, `norm_mul`). Source: `07-regular.tex:478–509`; `06-additive.tex:1366–1434`. -/
theorem paramExtract_term_transition {E : FlagChartExtension D} (P : FlagPresentation E)
    (hcount : 0 < P.count) (j : ℕ) (hj : j < m) (α : Space j) (ν : Space m) (cut : ℝ) :
    (∀ p ∈ P.droppedPairs j hj (α - restrictSpacePrefix j hj.le ν) (cut - ν ⟨j, hj⟩)
        (P.transitionDegree j hj (α - restrictSpacePrefix j hj.le ν) (cut - ν ⟨j, hj⟩)),
      cut ≤ ν ⟨j, hj⟩ + P.nodeExponent j hj (p.1 + p.2)) ∧
    ∃ Cst : ℝ, 0 ≤ Cst ∧
      ∀ (f : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) → ℂ) (qFn : ComplexSpace (n + k) → ℂ)
        (x : ComplexSpace (n + k)) {U : Set ((Fin P.count → ℂ) × (ℂ × ComplexSpace n))},
        IsOpen U → AnalyticOnNhd ℂ f U → (∀ y ∈ P.room, (y.1, (qFn x, y.2)) ∈ U) →
        ∀ (terms : Finset ℝ) (M ρ W : ℝ), (∀ c ∈ terms, c < cut) →
        (∀ a, a < cut - ν ⟨j, hj⟩ →
          (∃ β, P.Matches (j + 1) hj (Fin.snoc (α - restrictSpacePrefix j hj.le ν) a) β) →
          a + ν ⟨j, hj⟩ ∈ terms) →
        0 < ρ → ρ ≤ 1 → 1 ≤ W →
        (∀ y : (Fin P.count → ℂ) × ComplexSpace n, y.2 = (P.pointAt (j + 1) x).2 →
          (∀ t, ‖y.1 t - (P.pointAt (j + 1) x).1 t‖ ≤ ρ) →
            y ∈ P.room ∧ ‖f (y.1, (qFn x, y.2))‖ ≤ M) →
        (∀ t, P.Current j t → ‖P.argument t x‖ ≤ ρ / 4) →
        (∀ t, ‖P.shifted (j + 1) t x‖ ≤ W) →
        ‖flagShiftFrom E j ν x *
              paramExtract P f qFn j hj.le (α - restrictSpacePrefix j hj.le ν) x -
            ∑ c ∈ terms, Complex.exp (-(c : ℂ) * flagScales E x ⟨j, hj⟩) *
              (flagShiftFrom E (j + 1) ν x *
                paramExtract P f qFn (j + 1) hj
                  ((Fin.snoc α c : Space (j + 1)) - restrictSpacePrefix (j + 1) hj ν) x)‖ ≤
          ‖flagShiftFrom E (j + 1) ν x‖ *
            (Cst * M * (W / ρ) ^ (P.matchDegree j hj.le (α - restrictSpacePrefix j hj.le ν) +
                P.transitionDegree j hj (α - restrictSpacePrefix j hj.le ν) (cut - ν ⟨j, hj⟩) + 1) *
              ∑ p ∈ P.droppedPairs j hj (α - restrictSpacePrefix j hj.le ν) (cut - ν ⟨j, hj⟩)
                  (P.transitionDegree j hj (α - restrictSpacePrefix j hj.le ν) (cut - ν ⟨j, hj⟩)),
                ‖Complex.exp (-((ν ⟨j, hj⟩ + P.nodeExponent j hj (p.1 + p.2) : ℝ) : ℂ) *
                  flagScales E x ⟨j, hj⟩)‖) := by
  classical
  set νj : ℝ := ν ⟨j, hj⟩ with hνj
  set α' : Space j := α - restrictSpacePrefix j hj.le ν with hα'
  set cut' : ℝ := cut - νj with hcut'
  obtain ⟨hdrop, Cst, hCst0, hCst⟩ :=
    FlagPresentation.extract_transition_bound P j hj α' cut'
  refine ⟨?_, Cst, hCst0, ?_⟩
  · intro p hp
    have h := hdrop p hp
    have h2 : cut ≤ ν ⟨j, hj⟩ + P.nodeExponent j hj (p.1 + p.2) := by linarith
    exact h2
  intro f qFn x U hU hfU hroomU terms M ρ W htermsCut htermsCover hρ hρle hW hpoly harg hshift
  set Z : ℂ := flagScales E x ⟨j, hj⟩ with hZ
  set shift1 : ℂ := flagShiftFrom E (j + 1) ν x with hshift1
  set v : (Fin P.count → ℂ) × ComplexSpace n → ℂ := fun y => f (y.1, (qFn x, y.2)) with hv_def
  set terms' : Finset ℝ := terms.image (fun c => c - νj) with hterms'
  -- the value is analytic on the room
  have hv : AnalyticOnNhd ℂ v P.room := by
    have hA : AnalyticOnNhd ℂ
        (fun y : (Fin P.count → ℂ) × ComplexSpace n => (y.1, (qFn x, y.2))) Set.univ := by
      have h1 : AnalyticOnNhd ℂ
          (fun y : (Fin P.count → ℂ) × ComplexSpace n => y.1) Set.univ := analyticOnNhd_fst
      have h2 : AnalyticOnNhd ℂ
          (fun y : (Fin P.count → ℂ) × ComplexSpace n => ((qFn x, y.2) : ℂ × ComplexSpace n)) Set.univ :=
        AnalyticOnNhd.prod analyticOnNhd_const analyticOnNhd_snd
      exact AnalyticOnNhd.prod h1 h2
    have hcomp := AnalyticOnNhd.comp hfU (hA.mono (Set.subset_univ _)) (fun y hy => hroomU y hy)
    simpa [v, Function.comp_def] using hcomp
  -- the evaluation points of bands `j + 1` and `j` lie in the room
  have hroom1 : P.pointAt (j + 1) x ∈ P.room :=
    (hpoly _ rfl (fun t => by simpa using hρ.le)).1
  have hu_le : ∀ t, ‖(if P.Current j t then P.argument t x else (0 : ℂ))‖ ≤ ρ / 4 := by
    intro t
    by_cases ht : P.Current j t
    · simp only [ht, ite_true]
      exact harg t ht
    · simp only [ht, ite_false, norm_zero]
      linarith
  have hu_rho : ∀ t, ‖(if P.Current j t then P.argument t x else (0 : ℂ))‖ ≤ ρ := by
    intro t
    linarith [hu_le t]
  have hroom0 : P.pointAt j x ∈ P.room := by
    have hmem : ((P.pointAt (j + 1) x).1 +
          fun t => (if P.Current j t then P.argument t x else (0 : ℂ)),
        (P.pointAt (j + 1) x).2) ∈ P.room :=
      (hpoly ((P.pointAt (j + 1) x).1 +
          fun t => (if P.Current j t then P.argument t x else (0 : ℂ)),
        (P.pointAt (j + 1) x).2) rfl (fun t => by
          simpa [Pi.add_apply] using hu_rho t)).1
    rwa [word_pointAt_succ_displace P j x]
  have hpt0 : ((P.pointAt j x).1, (qFn x, complexOrdinaryPart x)) ∈ U :=
    hroomU (P.pointAt j x) hroom0
  have hpt1 : ((P.pointAt (j + 1) x).1, (qFn x, complexOrdinaryPart x)) ∈ U :=
    hroomU (P.pointAt (j + 1) x) hroom1
  -- the extraction bridge at the two bands
  have hbj : paramExtract P f qFn j hj.le α' x = (P.withValue v hv).extract j hj.le α' x :=
    word_paramExtract_eq_extract P hcount f qFn j hj.le α' x hv hU hfU hpt0
  have hbj1 : ∀ a : Space (j + 1),
      paramExtract P f qFn (j + 1) hj a x = (P.withValue v hv).extract (j + 1) hj a x :=
    fun a => word_paramExtract_eq_extract P hcount f qFn (j + 1) hj a x hv hU hfU hpt1
  -- the labels of the children
  have hlabel : ∀ c : ℝ,
      ((Fin.snoc α c : Space (j + 1)) - restrictSpacePrefix (j + 1) hj ν) =
        Fin.snoc α' (c - νj) := by
    intro c
    funext l
    refine Fin.lastCases ?_ ?_ l
    · simp only [Pi.sub_apply, Fin.snoc_last, restrictSpacePrefix, hνj]
      congr 1
    · intro i
      simp only [Pi.sub_apply, Fin.snoc_castSucc, restrictSpacePrefix, hα']
      congr 1
  -- the exponential of a sum of real exponents
  have hexp_add : ∀ a b : ℝ, Complex.exp (-(((a + b : ℝ)) : ℂ) * Z) =
      Complex.exp (-(a : ℂ) * Z) * Complex.exp (-(b : ℂ) * Z) := by
    intro a b
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hshift0 : flagShiftFrom E j ν x = Complex.exp (-(νj : ℂ) * Z) * shift1 := by
    rw [word_flagShiftFrom_succ hj, hνj, hZ, hshift1]
  -- the summands relabelled and rewritten through the bridge
  have hS1 : ∑ c ∈ terms, Complex.exp (-(c : ℂ) * Z) *
      (shift1 * paramExtract P f qFn (j + 1) hj
        (Fin.snoc α c - restrictSpacePrefix (j + 1) hj ν) x)
      = ∑ c ∈ terms, Complex.exp (-(c : ℂ) * Z) *
        (shift1 * (P.withValue v hv).extract (j + 1) hj (Fin.snoc α' (c - νj)) x) := by
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hlabel c, hbj1]
  -- reindex by `a = c - νj`
  have hS2 : ∑ c ∈ terms, Complex.exp (-(c : ℂ) * Z) *
      (shift1 * (P.withValue v hv).extract (j + 1) hj (Fin.snoc α' (c - νj)) x)
      = ∑ a ∈ terms', Complex.exp (-((a + νj : ℝ) : ℂ) * Z) *
        (shift1 * (P.withValue v hv).extract (j + 1) hj (Fin.snoc α' a) x) := by
    rw [hterms']
    rw [Finset.sum_image (g := fun c => c - νj) (fun a _ b _ hab => by linarith)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [sub_add_cancel]
  -- factor out the node-`j` exponential
  have hS3 : ∑ a ∈ terms', Complex.exp (-((a + νj : ℝ) : ℂ) * Z) *
      (shift1 * (P.withValue v hv).extract (j + 1) hj (Fin.snoc α' a) x)
      = (Complex.exp (-(νj : ℂ) * Z) * shift1) *
        ∑ a ∈ terms', Complex.exp (-(a : ℂ) * Z) *
          (P.withValue v hv).extract (j + 1) hj (Fin.snoc α' a) x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hexp_add a νj]
    ring
  have hS : (∑ c ∈ terms, Complex.exp (-(c : ℂ) * Z) *
      (shift1 * paramExtract P f qFn (j + 1) hj
        (Fin.snoc α c - restrictSpacePrefix (j + 1) hj ν) x))
      = (Complex.exp (-(νj : ℂ) * Z) * shift1) *
        ∑ a ∈ terms', Complex.exp (-(a : ℂ) * Z) *
          (P.withValue v hv).extract (j + 1) hj (Fin.snoc α' a) x :=
    hS1.trans (hS2.trans hS3)
  have hbracket : flagShiftFrom E j ν x * paramExtract P f qFn j hj.le α' x -
      ∑ c ∈ terms, Complex.exp (-(c : ℂ) * Z) *
        (shift1 * paramExtract P f qFn (j + 1) hj
          (Fin.snoc α c - restrictSpacePrefix (j + 1) hj ν) x)
      = (Complex.exp (-(νj : ℂ) * Z) * shift1) *
        ((P.withValue v hv).extract j hj.le α' x -
          ∑ a ∈ terms', Complex.exp (-(a : ℂ) * Z) *
            (P.withValue v hv).extract (j + 1) hj (Fin.snoc α' a) x) := by
    rw [hshift0, hbj, hS]
    ring
  rw [hbracket, norm_mul, norm_mul]
  -- the terms set for the transition bound
  have htermsCut' : ∀ a ∈ terms', a < cut' := by
    intro a ha
    rw [hterms'] at ha
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp ha
    have h := htermsCut c hc
    rw [hcut']
    linarith
  have hcover' : ∀ a, a < cut' →
      (∃ β, P.Matches (j + 1) hj (Fin.snoc α' a) β) → a ∈ terms' := by
    intro a ha hβ
    have hac : a < cut - ν ⟨j, hj⟩ := by
      rw [← hνj, ← hcut']
      exact ha
    have hmem : a + νj ∈ terms := htermsCover a hac hβ
    rw [hterms']
    exact Finset.mem_image.mpr ⟨a + νj, hmem, by ring⟩
  have hbound := hCst v hv terms' htermsCut' hcover' x M ρ W hρ hρle hW hpoly harg hshift
  have hexp_norm : ∀ e : ℝ, ‖Complex.exp (-(((νj + e : ℝ)) : ℂ) * Z)‖ =
      ‖Complex.exp (-(νj : ℂ) * Z)‖ * ‖Complex.exp (-(e : ℂ) * Z)‖ := by
    intro e
    rw [hexp_add νj e, norm_mul]
  have hsum_norm : (∑ p ∈ P.droppedPairs j hj α' cut' (P.transitionDegree j hj α' cut'),
      ‖Complex.exp (-(((νj + P.nodeExponent j hj (p.1 + p.2) : ℝ)) : ℂ) * Z)‖)
      = ‖Complex.exp (-(νj : ℂ) * Z)‖ *
        ∑ p ∈ P.droppedPairs j hj α' cut' (P.transitionDegree j hj α' cut'),
          ‖Complex.exp (-((P.nodeExponent j hj (p.1 + p.2) : ℝ) : ℂ) * Z)‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact hexp_norm (P.nodeExponent j hj (p.1 + p.2))
  calc ‖Complex.exp (-(νj : ℂ) * Z)‖ * ‖shift1‖ *
        ‖(P.withValue v hv).extract j hj.le α' x -
          ∑ a ∈ terms', Complex.exp (-(a : ℂ) * Z) *
            (P.withValue v hv).extract (j + 1) hj (Fin.snoc α' a) x‖
      ≤ ‖Complex.exp (-(νj : ℂ) * Z)‖ * ‖shift1‖ *
          (Cst * M * (W / ρ) ^ (P.matchDegree j hj.le α' +
              P.transitionDegree j hj α' cut' + 1) *
            ∑ p ∈ P.droppedPairs j hj α' cut' (P.transitionDegree j hj α' cut'),
              ‖Complex.exp (-((P.nodeExponent j hj (p.1 + p.2) : ℝ) : ℂ) * Z)‖) := by
        gcongr
    _ = ‖shift1‖ *
          (Cst * M * (W / ρ) ^ (P.matchDegree j hj.le α' +
              P.transitionDegree j hj α' cut' + 1) *
            ∑ p ∈ P.droppedPairs j hj α' cut' (P.transitionDegree j hj α' cut'),
              ‖Complex.exp (-(((νj + P.nodeExponent j hj (p.1 + p.2) : ℝ)) : ℂ) * Z)‖) := by
        rw [hsum_norm]
        ring

end Hilbert16.AdditiveA
