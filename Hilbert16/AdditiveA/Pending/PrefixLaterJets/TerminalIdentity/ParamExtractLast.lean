import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.EvalBasics
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagEvaluation
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.FlagEvaluationCoeff
import Hilbert16.Retest.FormalArray
/-! # Parameterized extraction at the last band as a coefficient of a flag evaluation -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Discarding a middle slot: for `f` analytic on an open set `U` containing `z`, the Taylor
coefficients of `y ↦ f (y.1, y.2.2)` at `(z.1, (c, z.2))` are those of `f` at `z`, for every
middle value `c`. The map `y ↦ (y.1, y.2.2)` is a continuous linear projection that sends the
unit directions of the small arguments to themselves and the middle direction to zero. -/
private lemma smallTaylorCoeffParam_drop_middle {p : ℕ} (f : (Fin p → ℂ) × ComplexSpace n → ℂ)
    {U : Set ((Fin p → ℂ) × ComplexSpace n)} (hU : IsOpen U) (hfU : AnalyticOnNhd ℂ f U)
    (c : ℂ) {z : (Fin p → ℂ) × ComplexSpace n} (hz : z ∈ U) (β : Fin p → ℕ) :
    smallTaylorCoeffParam (fun y : (Fin p → ℂ) × (ℂ × ComplexSpace n) => f (y.1, y.2.2))
        (z.1, (c, z.2)) β = smallTaylorCoeff f z β := by
  let Q : ((Fin p → ℂ) × (ℂ × ComplexSpace n)) →L[ℂ] ((Fin p → ℂ) × ComplexSpace n) :=
    (ContinuousLinearMap.fst ℂ (Fin p → ℂ) (ℂ × ComplexSpace n)).prod
      ((ContinuousLinearMap.snd ℂ ℂ (ComplexSpace n)).comp
        (ContinuousLinearMap.snd ℂ (Fin p → ℂ) (ℂ × ComplexSpace n)))
  have hQ : ∀ y, Q y = (y.1, y.2.2) := fun y => rfl
  have hfun : (fun y : (Fin p → ℂ) × (ℂ × ComplexSpace n) => f (y.1, y.2.2)) = f ∘ Q := by
    funext y
    rw [Function.comp_apply, hQ]
  have hQz0 : Q (z.1, (c, z.2)) = z := rfl
  have hQz0U : Q (z.1, (c, z.2)) ∈ U := by
    rw [hQz0]
    exact hz
  have hy0 : (z.1, (c, z.2)) ∈ Q ⁻¹' U := hQz0U
  have hcd : ContDiffOn ℂ ⊤ f U := hfU.contDiffOn hU.uniqueDiffOn
  have hQU : IsOpen (Q ⁻¹' U) := hU.preimage Q.continuous
  have key : ∀ r : ℕ,
      iteratedFDeriv ℂ r (fun y : (Fin p → ℂ) × (ℂ × ComplexSpace n) => f (y.1, y.2.2))
          (z.1, (c, z.2)) = (iteratedFDeriv ℂ r f z).compContinuousLinearMap (fun _ => Q) := by
    intro r
    have h1 : iteratedFDeriv ℂ r (f ∘ Q) (z.1, (c, z.2)) =
        iteratedFDerivWithin ℂ r (f ∘ Q) (Q ⁻¹' U) (z.1, (c, z.2)) :=
      (iteratedFDerivWithin_of_isOpen r hQU hy0).symm
    have h2 := ContinuousLinearMap.iteratedFDerivWithin_comp_right (f := f) Q hcd hU.uniqueDiffOn
      hQU.uniqueDiffOn hQz0U (i := r) le_top
    have h3 : iteratedFDerivWithin ℂ r f U z = iteratedFDeriv ℂ r f z :=
      iteratedFDerivWithin_of_isOpen r hU hz
    rw [hfun, h1, h2, hQz0, h3]
  unfold smallTaylorCoeffParam smallTaylorCoeff
  congr 1
  rw [key, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1

open Classical in
/-- A sum over the matching exponent tuples is the `finsum` of the matching predicate. -/
private lemma paramLast_finsum_matching {E : FlagChartExtension D} (P : FlagPresentation E)
    (hcount : 0 < P.count) (α : Space m) (X : (Fin P.count → ℕ) → ℂ) :
    (∑ᶠ β : Fin P.count → ℕ, if P.Matches m le_rfl α β then X β else 0) =
      ∑ β ∈ matchingFinset P m le_rfl α, X β := by
  refine (finsum_eq_sum_of_support_subset _ (s := matchingFinset P m le_rfl α) ?_).trans ?_
  · intro β hβ
    rw [Finset.mem_coe, mem_matchingFinset_iff P m le_rfl α hcount]
    by_contra hM
    exact (Function.mem_support.mp hβ) (if_neg hM)
  · exact Finset.sum_congr rfl fun β hβ =>
      if_pos ((mem_matchingFinset_iff P m le_rfl α hcount β).mp hβ)

/-- The last-band extraction point: the complex ordinary part of the extended point is the
complexified real point. -/
private lemma paramLast_complexOrdinaryPart (t : Space n) :
    complexOrdinaryPart (Fin.append (complexify t) (fun _ : Fin k => (1 : ℂ))) =
      complexify t := by
  funext j
  simp [complexOrdinaryPart, Fin.append_left]

/-- The complexified real point with all free coordinates equal to `1` is real analytic in the
real point. -/
private lemma paramLast_analyticAt_append :
    AnalyticAt ℝ (fun t : Space n =>
      (Fin.append (complexify t) (fun _ : Fin k => (1 : ℂ)) : ComplexSpace (n + k))) b := by
  have hC : AnalyticAt ℝ (fun t : Space n => complexify t) b :=
    ((teComplexifyCLM n).analyticAt b).congr
      (Filter.Eventually.of_forall fun t => teComplexifyCLM_apply t)
  refine analyticAt_pi_iff.mpr fun i => ?_
  induction i using Fin.addCases with
  | left j =>
    simp only [Fin.append_left]
    exact analyticAt_pi_iff.mp hC j
  | right j =>
    simp only [Fin.append_right]
    exact analyticAt_const

/-- A real flag shift from band `m` is trivial: every exponent index lies before `m`. -/
private lemma paramLast_flagShift {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    (ν : Space m) (x : ComplexSpace (n + k)) : flagShiftFrom E m ν x = 1 := by
  have h0 : ∀ l : Fin m, ¬ (m ≤ l.val) := fun l => not_le.mpr l.isLt
  simp [flagShiftFrom, h0]

/-- At the last band the extracted power bases are the ordinary factors. -/
private lemma paramLast_shifted {E : FlagChartExtension D} (P : FlagPresentation E)
    (s : Fin P.count) (t : Space n) :
    P.shifted m s (Fin.append (complexify t) (fun _ : Fin k => (1 : ℂ))) =
      P.factor s (complexify t) := by
  unfold FlagPresentation.shifted
  rw [paramLast_flagShift, paramLast_complexOrdinaryPart, one_mul]

/-- At the last band every small argument is early, so the evaluation point has zero small
arguments. -/
private lemma paramLast_pointAt_fst {E : FlagChartExtension D} (P : FlagPresentation E)
    (x : ComplexSpace (n + k)) : (P.pointAt m x).1 = 0 := by
  have hE : ∀ s : Fin P.count, P.Early m s := fun s =>
    flagFirstIndex_lt_of_pos_local (P.exponent_positive s)
  funext s
  unfold FlagPresentation.pointAt
  simp [hE s]

/-- At the last band every small argument is extracted, so the parameterized extraction of a
function of the small arguments and of the ordinary inputs, read at the real ordinary points with
free coordinates `1`, is real analytic at the base point and its germ is the coefficient of the
flag evaluation at the exponent of the prefix.

Proof sketch. Write `x t := Fin.append (complexify t) (fun _ => 1)`; `complexOrdinaryPart (x t) =
complexify t` (`Fin.append_left`). Every slot is early at band `m` (`P.exponent_positive t` and
`flagFirstIndex_lt_of_pos_local`, `PrefixShiftsBase.lean:552`), so `P.pointAt m (x t) =
(0, complexify t)` and `P.shifted m s (x t) = P.factor s (complexify t)` (`flagShiftFrom E m ν z = 1`:
the sum in `flagShiftFrom` is empty since `l.val < m`). For `t` near `b`, `complexify t` lies in the
open set `V` of `hf : P.SmallAnalytic f` (`teComplexify_eventually`), and
`smallTaylorCoeffParam (fun y => f (y.1, y.2.2)) (0, (0, w)) β = smallTaylorCoeff f (0, w) β`: the map
`y ↦ (y.1, y.2.2)` is a continuous linear projection sending the directions `(e, (0, 0))` to `(e, 0)`
(as `smallTaylorCoeffParam_eq_smallTaylorCoeff_slice`, `PrefixLaterJets/ExtractBridge.lean:19`, by
`ContinuousLinearMap.iteratedFDeriv_comp_right` near the point, where `f` is analytic). With
`mem_matchingFinset_iff` (`PrefixShiftsBase.lean:1925`) the sum over `matchingFinset` is the `finsum`
over `P.Matches m le_rfl α`, so near `b` the function equals
`t ↦ ∑ᶠ β, if P.Matches m le_rfl α β then smallTaylorCoeff f (0, complexify t) β *
∏ s, P.factor s (complexify t) ^ β s else 0`, whose germ is the coefficient by `flagEvaluation_coeff`
(`OneRateLayers/Pending/FlagEvaluationCoeff.lean:939`); conclude with `teGerm_congr`. Analyticity:
the matching set is finite, `teTaylor_analytic` gives each Taylor coefficient, and each factor is
holomorphic on `P.ordinaryDomain ∋ complexify t` (`P.factor_analytic`,
`teAnalyticAt_comp_complexify`); transport along the eventual equality (`AnalyticAt.congr`).
Source: `07-regular.tex:478–509`. -/
theorem paramExtract_last_germ {E : FlagChartExtension D} (P : FlagPresentation E)
    (hcount : 0 < P.count) {f : (Fin P.count → ℂ) × ComplexSpace n → ℂ} (hf : P.SmallAnalytic f)
    (hb : complexify b ∈ P.ordinaryDomain) (α : Space m) :
    AnalyticAt ℝ (fun t : Space n => paramExtract P (fun y => f (y.1, y.2.2)) (fun _ => 0) m le_rfl α
        (Fin.append (complexify t) (fun _ : Fin k => (1 : ℂ)))) b ∧
      ordinaryGermAt b (fun t : Space n => paramExtract P (fun y => f (y.1, y.2.2)) (fun _ => 0) m
          le_rfl α (Fin.append (complexify t) (fun _ : Fin k => (1 : ℂ)))) =
        (P.flagEvaluation f).coeff (exponentOfCoordinates m α) := by
  obtain ⟨ρ, V, hρ, hV, hbV, hfA⟩ := id hf
  have hS : IsOpen (Metric.ball (0 : Fin P.count → ℂ) ρ ×ˢ V) := Metric.isOpen_ball.prod hV
  have hLc : Continuous (fun y : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) => (y.1, y.2.2)) :=
    continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have hgA : AnalyticOnNhd ℂ (fun y : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) => f (y.1, y.2.2))
      ((fun y : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) => (y.1, y.2.2)) ⁻¹'
        (Metric.ball (0 : Fin P.count → ℂ) ρ ×ˢ V)) := by
    intro y hy
    have hL : AnalyticAt ℂ (fun y : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) => (y.1, y.2.2)) y :=
      AnalyticAt.prod analyticAt_fst (analyticAt_snd.comp analyticAt_snd)
    exact AnalyticAt.comp (f := fun y : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) =>
      (y.1, y.2.2)) (x := y) (hfA (y.1, y.2.2) hy) hL
  have hpa : AnalyticAt ℂ
      (paramExtract P (fun y : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) => f (y.1, y.2.2))
        (fun _ => (0 : ℂ)) m le_rfl α)
      (Fin.append (complexify b) (fun _ : Fin k => (1 : ℂ))) := by
    refine analyticAt_paramExtract P hgA m le_rfl α ?_ analyticAt_const ?_
    · rw [paramLast_complexOrdinaryPart]
      exact hb
    · rw [paramLast_pointAt_fst, paramLast_complexOrdinaryPart]
      exact ⟨Metric.mem_ball_self hρ, hbV⟩
  have hanal : AnalyticAt ℝ (fun t : Space n =>
      paramExtract P (fun y : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) => f (y.1, y.2.2))
        (fun _ => (0 : ℂ)) m le_rfl α (Fin.append (complexify t) (fun _ : Fin k => (1 : ℂ)))) b :=
    AnalyticAt.comp (f := fun t : Space n =>
      (Fin.append (complexify t) (fun _ : Fin k => (1 : ℂ)) : ComplexSpace (n + k))) (x := b)
      hpa.restrictScalars paramLast_analyticAt_append
  refine ⟨hanal, ?_⟩
  rw [FlagPresentation.flagEvaluation_coeff P hf hb α]
  apply teGerm_congr
  filter_upwards [teComplexify_eventually hV hbV] with t ht
  have hz : ((0 : Fin P.count → ℂ), complexify t) ∈ Metric.ball (0 : Fin P.count → ℂ) ρ ×ˢ V :=
    ⟨Metric.mem_ball_self hρ, ht⟩
  rw [paramLast_finsum_matching P hcount α]
  unfold paramExtract
  refine Finset.sum_congr rfl fun β _ => ?_
  have hdrop : smallTaylorCoeffParam
      (fun y : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) => f (y.1, y.2.2))
      ((0 : Fin P.count → ℂ), ((0 : ℂ), complexify t)) β =
        smallTaylorCoeff f (0, complexify t) β :=
    smallTaylorCoeffParam_drop_middle f hS hfA 0 hz β
  simp only [paramLast_pointAt_fst, paramLast_complexOrdinaryPart, paramLast_shifted]
  rw [hdrop]

end Hilbert16.AdditiveA
