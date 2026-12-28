import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixBallFormal
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.LastValues
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P45Family
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P4Truncation
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P5Family
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P5Truncation
import Hilbert16.AdditiveA.Pending.PrefixWeightedScale
import Hilbert16.AdditiveA.PrefixBallDefs
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
/-! # The transition at the inner first index with prefix-value children up to the last band -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The bounds of the matched multi-indices are monotone in the order index. -/
private theorem matchesBoundAux_le_of_le_p45l {E : FlagChartExtension D} (P : FlagPresentation E)
    (hp : 0 < P.count) (j : ℕ) (hj : j ≤ m) (α : Space j) {u v : ℕ} (h : u ≤ v) :
    matchesBoundAux P j hj α u ≤ matchesBoundAux P j hj α v :=
  monotone_nat_of_le_succ (matchesBoundAux_mono P j hj α hp) h

/-- Appending a coordinate beyond the outer leading index does not change the ordinary charge. -/
private theorem additiveCharge_snoc_p45l (hmodel : IsAdditiveModel model) (G : PrimitiveFlagMap model D)
    {j : ℕ} (α : Space j) (c : ℝ) (hv : (additiveOuterLeadNode hmodel G).val < j) :
    additiveCharge hmodel G (Fin.snoc α c : Space (j + 1)) = additiveCharge hmodel G α := by
  unfold additiveCharge
  rw [dif_pos (show (additiveOuterLeadNode hmodel G).val < j + 1 by omega), dif_pos hv]
  congr 1
  simp [Fin.snoc, hv]

/-- The prefix value of a primary clock on the branch where the primary first index is not below the band. -/
private theorem additivePrefixValue_primary_p45l (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (sign : Bool) {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (j : ℕ) (hj : j ≤ m)
    (hA : ¬ j ≤ min (primaryLead (G.primary r0)).val
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0)))))
    (hB : ¬ ((primaryLead (G.primary r0)).val < j ∧
      j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))))
    (hC : ¬ j ≤ (primaryLead (G.primary r0)).val)
    (hD : j ≤ flagFirstIndex (F.coefficient (primaryLead (G.primary r0))))
    (α : Space j) (x : ComplexSpace (n + k)) :
    additivePrefixValue hmodel X G word sign j hj α x =
      ∑ᶠ p' : ℤ, (binBump (16 * (innerLeadLog G r0 x).re - p') : ℂ) *
        ∑ π ∈ X.prefactors word sign (additiveCharge hmodel G α),
          ∑ γ : Fin π.2.2.1 → Option (Fin m), ∑ δ : Fin π.2.2.2 → Option (Fin m),
            flagShiftFrom (additiveChartExtension G) j
                (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) π γ δ) x *
              largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G α) π γ δ
                (complexOrdinaryPart x) *
              paramExtract (additiveGeomPresentation hmodel X G)
                (additivePrefix_innerFormalKernel hmodel X G word sign (additiveCharge hmodel G α) π r0
                  (logChoiceUnitCount γ) (logChoiceUnitCount δ)
                  (matchesBoundAux (additiveGeomPresentation hmodel X G) j hj
                    (α - restrictSpacePrefix j hj
                      (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) π γ δ)) j + 1) p')
                (fun _ => 0) j hj
                (α - restrictSpacePrefix j hj
                  (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) π γ δ)) x := by
  unfold additivePrefixValue
  simp only [hc]
  rw [if_neg hA, if_neg hB, if_neg hC, if_pos hD]
  rfl

/-- The prefix value of a primary clock on the branch where the primary first index lies below the band,
as a finite sum over the prefactor terms. -/
private theorem additivePrefixValue_primaryLast_p45l (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (word : List (Fin a)) (sign : Bool) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (hlj : (primaryLead (G.primary r0)).val < j)
    (hsj : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < j)
    (hslj : flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) < j) :
    additivePrefixValue hmodel X G word sign j hj α =
      fun x => ∑ π ∈ X.prefactors word sign (additiveCharge hmodel G α),
        ∑ γ : Fin π.2.2.1 → Option (Fin m), ∑ δ : Fin π.2.2.2 → Option (Fin m),
          flagShiftFrom (additiveChartExtension G) j
              (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) π γ δ) x *
            largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G α) π γ δ
              (complexOrdinaryPart x) *
            paramExtract (additiveGeomPresentation hmodel X G)
              (additiveFormalInner hmodel X G r0 word sign (additiveCharge hmodel G α) π
                (logChoiceUnitCount γ) (logChoiceUnitCount δ)
                (matchesBoundAux (additiveGeomPresentation hmodel X G) j hj
                  (α - restrictSpacePrefix j hj
                    (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) π γ δ)) j + 1))
              (fun _ => 0) j hj
              (α - restrictSpacePrefix j hj
                (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) π γ δ)) x := by
  have h1 : ¬ j ≤ min (primaryLead (G.primary r0)).val
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0)))) :=
    fun h => (not_le.mpr hlj) (h.trans (min_le_left _ _))
  have h2 : ¬ ((primaryLead (G.primary r0)).val < j ∧
      j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))) :=
    fun h => (not_le.mpr hsj) h.2
  have h3 : ¬ j ≤ (primaryLead (G.primary r0)).val := not_le.mpr hlj
  have h4 : ¬ j ≤ flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) :=
    not_le.mpr hslj
  unfold additivePrefixValue
  dsimp only
  rw [hc]
  dsimp only
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
  rfl

/-- The inner-binned formal kernel is holomorphic at a point whose small arguments lie in the wide room. -/
private theorem analyticAt_innerKernel_p45l (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
    (r₀ : Fin G.primaryCount) (uExp vExp B : ℕ) (p : ℤ)
    {y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)}
    (hy : (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G) :
    AnalyticAt ℂ (additivePrefix_innerFormalKernel hmodel X G word sign n' π r₀ uExp vExp B p) y := by
  unfold additivePrefix_innerFormalKernel
  refine (analyticAt_largePrefactorUnit hmodel X G r₀ π uExp vExp hy).mul
    (Finset.analyticAt_fun_sum _ fun r _ => Finset.analyticAt_fun_sum _ fun q _ => ?_)
  exact (((analyticOnNhd_formalSeries hmodel X G word sign n' π r q y hy).mul
    ((analyticAt_invClockQ hmodel X G hy).pow r)).mul
    ((analyticAt_invClockInner hmodel X G hy).pow q))

/-- The formal inner kernel is holomorphic at a point whose small arguments lie in the wide room. -/
private theorem analyticAt_formalInner_p45l (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (r0 : Fin G.primaryCount) (word : List (Fin a)) (sign : Bool) (n' : ℕ)
    (π : ℤ × ℤ × ℕ × ℕ) (uExp vExp B : ℕ)
    {y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)}
    (hy : (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G) :
    AnalyticAt ℂ (additiveFormalInner hmodel X G r0 word sign n' π uExp vExp B) y := by
  unfold additiveFormalInner
  refine (analyticAt_largePrefactorUnit hmodel X G r0 π uExp vExp hy).mul ?_
  refine Finset.analyticAt_fun_sum _ fun jQ _ => Finset.analyticAt_fun_sum _ fun jq _ => ?_
  exact (((analyticOnNhd_formalSeries hmodel X G word sign n' π jQ jq y hy).mul
    ((analyticAt_invClockQ hmodel X G hy).pow jQ)).mul
    ((analyticAt_invClockInner hmodel X G hy).pow jq))

/-- The parameterized extraction is additive in the kernel, at a point where both kernels are holomorphic. -/
private theorem paramExtract_sub_p45l {E : FlagChartExtension D} (P : FlagPresentation E)
    (f g : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) → ℂ) (qFn : ComplexSpace (n + k) → ℂ)
    (j : ℕ) (hj : j ≤ m) (α : Space j) (x : ComplexSpace (n + k))
    (hf : AnalyticAt ℂ f ((P.pointAt j x).1, (qFn x, complexOrdinaryPart x)))
    (hg : AnalyticAt ℂ g ((P.pointAt j x).1, (qFn x, complexOrdinaryPart x))) :
    paramExtract P (fun y => f y - g y) qFn j hj α x =
      paramExtract P f qFn j hj α x - paramExtract P g qFn j hj α x := by
  unfold paramExtract
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  have hd : smallTaylorCoeffParam (fun y => f y - g y) ((P.pointAt j x).1, (qFn x, complexOrdinaryPart x)) β =
      smallTaylorCoeffParam f ((P.pointAt j x).1, (qFn x, complexOrdinaryPart x)) β -
        smallTaylorCoeffParam g ((P.pointAt j x).1, (qFn x, complexOrdinaryPart x)) β := by
    unfold smallTaylorCoeffParam
    rw [show (fun y => f y - g y) = f - g from rfl,
      iteratedFDeriv_sub_apply (i := (multiIndexList β).length) hf.contDiffAt hg.contDiffAt,
      ContinuousMultilinearMap.sub_apply, sub_div]
  rw [hd, sub_mul]

/-- The parameterized extraction of the difference of the inner-binned kernel and the formal kernel is the
difference of the two extractions. -/
private theorem paramExtract_innerKernel_split_p45l (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a)) (sign : Bool)
    (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (r₀ : Fin G.primaryCount) (uExp vExp B : ℕ) (p : ℤ)
    (j' : ℕ) (hj' : j' ≤ m) (γ : Space j') (qFn : ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k))
    (hroom : (((additiveGeomPresentation hmodel X G).pointAt j' x).1, complexOrdinaryPart x) ∈
      additiveGeomWideRoom hmodel X G) :
    paramExtract (additiveGeomPresentation hmodel X G)
        (fun y => additivePrefix_innerFormalKernel hmodel X G word sign n' π r₀ uExp vExp B p y -
          additiveFormalInner hmodel X G r₀ word sign n' π uExp vExp B y) qFn j' hj' γ x =
      paramExtract (additiveGeomPresentation hmodel X G)
        (additivePrefix_innerFormalKernel hmodel X G word sign n' π r₀ uExp vExp B p) qFn j' hj' γ x -
      paramExtract (additiveGeomPresentation hmodel X G)
        (additiveFormalInner hmodel X G r₀ word sign n' π uExp vExp B) qFn j' hj' γ x :=
  paramExtract_sub_p45l (additiveGeomPresentation hmodel X G) _ _ qFn j' hj' γ x
    (analyticAt_innerKernel_p45l hmodel X G word sign n' π r₀ uExp vExp B p hroom)
    (analyticAt_formalInner_p45l hmodel X G r₀ word sign n' π uExp vExp B hroom)

/-- The inner-binned kernel of the parent does not depend on the outer order once that order is at least the
degree bound of the matched multi-indices at the outer first index. -/
private theorem parent_order_trunc_p45l (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a)) (sign : Bool)
    (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (r₀ : Fin G.primaryCount) (uExp vExp : ℕ) (p : ℤ)
    (j' : ℕ) (hj' : j' ≤ m) (hs : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < j')
    (γ : Space j') (B : ℕ)
    (hB : matchesBoundAux (additiveGeomPresentation hmodel X G) j' hj' γ
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1) ≤ B)
    (qFn : ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k))
    (hroom : (((additiveGeomPresentation hmodel X G).pointAt j' x).1, complexOrdinaryPart x) ∈
      additiveGeomWideRoom hmodel X G) :
    paramExtract (additiveGeomPresentation hmodel X G)
        (additivePrefix_innerFormalKernel hmodel X G word sign n' π r₀ uExp vExp
          (matchesBoundAux (additiveGeomPresentation hmodel X G) j' hj' γ j' + 1) p) qFn j' hj' γ x =
      paramExtract (additiveGeomPresentation hmodel X G)
        (additivePrefix_innerFormalKernel hmodel X G word sign n' π r₀ uExp vExp B p) qFn j' hj' γ x := by
  have hpos : 0 < (additiveGeomPresentation hmodel X G).count := by
    show 0 < 5 + 6 * m
    omega
  refine paramExtract_additivePrefix_innerFormalKernel_truncation hmodel X G word sign n' π r₀ uExp vExp p
    j' hj' hs γ _ B ?_ hB qFn x hroom
  exact le_trans (matchesBoundAux_le_of_le_p45l _ hpos j' hj' γ
    (show flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1 ≤ j' by omega))
    (Nat.le_succ _)

/-- The formal inner kernel of the children does not depend on the outer order once that order is at least the
degree bounds of the matched multi-indices at both the outer and the inner first index. -/
private theorem child_order_trunc_p45l (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (uExp vExp : ℕ)
    (j' : ℕ) (hj' : j' ≤ m) (hs : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < j')
    (hsl : flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) < j')
    (γ : Space j') (B : ℕ)
    (hB : matchesBoundAux (additiveGeomPresentation hmodel X G) j' hj' γ
        (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1) ≤ B ∧
      matchesBoundAux (additiveGeomPresentation hmodel X G) j' hj' γ
        (flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) + 1) ≤ B)
    (qFn : ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k))
    (hroom : (((additiveGeomPresentation hmodel X G).pointAt j' x).1, complexOrdinaryPart x) ∈
      additiveGeomWideRoom hmodel X G) :
    paramExtract (additiveGeomPresentation hmodel X G)
        (additiveFormalInner hmodel X G r0 word sign n' π uExp vExp
          (matchesBoundAux (additiveGeomPresentation hmodel X G) j' hj' γ j' + 1)) qFn j' hj' γ x =
      paramExtract (additiveGeomPresentation hmodel X G)
        (additiveFormalInner hmodel X G r0 word sign n' π uExp vExp B) qFn j' hj' γ x := by
  have hpos : 0 < (additiveGeomPresentation hmodel X G).count := by
    show 0 < 5 + 6 * m
    omega
  refine paramExtract_additiveFormalInner_truncation hmodel X G hc word sign n' π uExp vExp j' hj' hs hsl
    γ _ B ?_ hB qFn x hroom
  exact ⟨le_trans (matchesBoundAux_le_of_le_p45l _ hpos j' hj' γ
      (show flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1 ≤ j' by omega)) (Nat.le_succ _),
    le_trans (matchesBoundAux_le_of_le_p45l _ hpos j' hj' γ
      (show flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) + 1 ≤ j' by omega)) (Nat.le_succ _)⟩

/-- A finite sum of binned terms: the infinite sum over the bins is a sum over the four bins near `u`. -/
private theorem finsum_binBump_mul_complex_p45l (u : ℝ) (f : ℤ → ℂ) :
    (∑ᶠ p : ℤ, (binBump (u - p) : ℂ) * f p) =
      ∑ p ∈ Finset.Icc (⌊u⌋ - 1) (⌊u⌋ + 2), (binBump (u - p) : ℂ) * f p := by
  have h := finsum_binBump_mul u f
  simpa only [Complex.real_smul] using h

/-- Bin sums of a family that differs from a constant by a bin-independent term: the constant part and the
subtracted term are weighted by the total bin weight `1`. -/
private theorem binBump_sub_identity_p45l (u : ℝ) (Pa Tail : ℤ → ℂ) (F K : ℂ)
    (hpar : ∀ p, Pa p = F + Tail p) :
    (∑ᶠ p : ℤ, (binBump (u - p) : ℂ) * Pa p) - K =
      ∑ᶠ p : ℤ, (binBump (u - p) : ℂ) * ((F - K) + Tail p) := by
  have hI : ∑ p ∈ Finset.Icc (⌊u⌋ - 1) (⌊u⌋ + 2), (binBump (u - p) : ℂ) = 1 := by
    have h1 := finsum_binBump_mul u (fun _ => (1 : ℝ))
    simp only [smul_eq_mul, mul_one] at h1
    have h3 : ∑ p ∈ Finset.Icc (⌊u⌋ - 1) (⌊u⌋ + 2), binBump (u - p) = 1 := by
      rw [← h1, finsum_binBump_eq_one u]
    exact_mod_cast h3
  have hpar' : ∀ p, (F - K) + Tail p = Pa p - K := fun p => by rw [hpar p]; ring
  rw [finsum_binBump_mul_complex_p45l, finsum_binBump_mul_complex_p45l]
  simp only [hpar', mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hI, one_mul]

/-- `additiveTransitionFun_P4P5_family` (`P45Family.lean`) for the transition function with prefix-value children
(`additivePrefixTransitionFun`, `LastValues.lean`), for every band `j + 1 ≤ m`.

Proof sketch: the proof of `additiveTransitionFun_P4P5_family` without its first step `additiveTransitionFun_later_eq`
(`unfold additivePrefixTransitionFun` instead; `le_of_lt hlast` becomes `hlast`). Source: `06-additive.tex:1389–1434`. -/
theorem additivePrefixTransitionFun_P4P5_family (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (t : TransitionRequest m) (hband : additiveOuterLeadNode hmodel G < t.band)
    (hpres : ¬ labelAbsent_local (additiveTree X G word (additivePrefixData_mk hmodel X G word))
      t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hl : (primaryLead (G.primary r0)).val < t.band.val)
    (hs : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < t.band.val)
    (hsl : t.band.val = flagFirstIndex (F.coefficient (primaryLead (G.primary r0))))
    (hlast : t.band.val + 1 ≤ m) (terms : Finset ℝ)
    (hterms : ∀ c ∈ terms, c ∈ (additiveTree X G word (additivePrefixData_mk hmodel X G word)).children
      t.sign t.band t.prefixValues)
    (Nn : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) → ℕ)
    (hNpar : ∀ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
      matchesBoundAux (additiveGeomPresentation hmodel X G) t.band.val t.band.isLt.le
        (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2))
        (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1) ≤ Nn e)
    (hNch : ∀ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues), ∀ c ∈ terms,
      matchesBoundAux (additiveGeomPresentation hmodel X G) (t.band.val + 1) t.band.isLt
          ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
            restrictSpacePrefix (t.band.val + 1) t.band.isLt (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2))
          (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1) ≤ Nn e ∧
        matchesBoundAux (additiveGeomPresentation hmodel X G) (t.band.val + 1) t.band.isLt
          ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
            restrictSpacePrefix (t.band.val + 1) t.band.isLt (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2))
          (flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) + 1) ≤ Nn e)
    (x : ComplexSpace (n + k))
    (hroom₀ : (((additiveGeomPresentation hmodel X G).pointAt t.band.val x).1, complexOrdinaryPart x) ∈
      additiveGeomWideRoom hmodel X G)
    (hroom₁ : (((additiveGeomPresentation hmodel X G).pointAt (t.band.val + 1) x).1,
      complexOrdinaryPart x) ∈ additiveGeomWideRoom hmodel X G) :
    additivePrefixTransitionFun hmodel X G word t hlast terms x =
      ∑ᶠ p : ℤ, (binBump (16 * (innerLeadLog G r0 x).re - p) : ℂ) *
        ((((∑ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
          largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2
              (complexOrdinaryPart x) *
            (flagShiftFrom (additiveChartExtension G) t.band.val (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2) x *
              paramExtract (additiveGeomPresentation hmodel X G)
                  (additiveFormalInner hmodel X G r0 word t.sign (additiveCharge hmodel G t.prefixValues) e.1
                    (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Nn e))
                  (fun _ => 0) t.band.val t.band.isLt.le
                  (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2)) x)) -
        (∑ c ∈ terms, Complex.exp (-(c : ℂ) * flagScales (additiveChartExtension G) x ⟨t.band.val, t.band.isLt⟩) *
          ∑ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
            largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2
                (complexOrdinaryPart x) *
              (flagShiftFrom (additiveChartExtension G) (t.band.val + 1) (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2) x *
                paramExtract (additiveGeomPresentation hmodel X G)
                  (additiveFormalInner hmodel X G r0 word t.sign (additiveCharge hmodel G t.prefixValues) e.1
                    (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Nn e))
                  (fun _ => 0) (t.band.val + 1) t.band.isLt
                  ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
                    restrictSpacePrefix (t.band.val + 1) t.band.isLt (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2)) x)))) +
          ∑ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
            largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2
                (complexOrdinaryPart x) *
              (flagShiftFrom (additiveChartExtension G) t.band.val (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2) x *
                paramExtract (additiveGeomPresentation hmodel X G)
                (fun y => additivePrefix_innerFormalKernel hmodel X G word t.sign (additiveCharge hmodel G t.prefixValues)
                    e.1 r0 (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Nn e) p y -
                  additiveFormalInner hmodel X G r0 word t.sign (additiveCharge hmodel G t.prefixValues) e.1
                    (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Nn e) y)
                (fun _ => 0) t.band.val t.band.isLt.le
                (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2)) x)) := by
  have hm0 : t.band.val ≤ m := t.band.isLt.le
  have hm1 : t.band.val + 1 ≤ m := hlast
  have hv : (additiveOuterLeadNode hmodel G).val < t.band.val := hband
  have hl' : (primaryLead (G.primary r0)).val < t.band.val := hl
  have hs' : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < t.band.val := hs
  have hA0 : ¬ t.band.val ≤ min (primaryLead (G.primary r0)).val
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0)))) :=
    fun h => not_le.mpr hl' (h.trans (min_le_left _ _))
  have hB0 : ¬ ((primaryLead (G.primary r0)).val < t.band.val ∧
      t.band.val ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))) :=
    fun h => not_le.mpr hs' h.2
  have hC0 : ¬ t.band.val ≤ (primaryLead (G.primary r0)).val := not_le.mpr hl'
  have hD0 : t.band.val ≤ flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) := hsl.le
  have hlj1 : (primaryLead (G.primary r0)).val < t.band.val + 1 := by omega
  have hsj1 : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < t.band.val + 1 := by
    omega
  have hslj1 : flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) < t.band.val + 1 := by
    omega
  have hmem : ∀ (π : ℤ × ℤ × ℕ × ℕ) (γ : Fin π.2.2.1 → Option (Fin m))
      (δ : Fin π.2.2.2 → Option (Fin m)),
      π ∈ X.prefactors word t.sign (additiveCharge hmodel G t.prefixValues) →
      (⟨π, (γ, δ)⟩ : Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) ∈
        largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues) := by
    intro π γ δ hπ
    unfold largeTermIndex
    exact Finset.mem_sigma.mpr ⟨hπ, Finset.mem_univ _⟩
  unfold additivePrefixTransitionFun
  rw [additivePrefixValue_primary_p45l hmodel X G word t.sign hc t.band.val hm0 hA0 hB0 hC0 hD0
    t.prefixValues x]
  have hchild : ∀ c ∈ terms,
      Complex.exp (-(c : ℂ) * flagScales (additiveChartExtension G) x t.band) *
        additivePrefixValue hmodel X G word t.sign (t.band.val + 1) hlast
          (Fin.snoc t.prefixValues c : Space (t.band.val + 1)) x =
      Complex.exp (-(c : ℂ) * flagScales (additiveChartExtension G) x ⟨t.band.val, t.band.isLt⟩) *
        ∑ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
          largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2
              (complexOrdinaryPart x) *
            (flagShiftFrom (additiveChartExtension G) (t.band.val + 1)
                (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2) x *
              paramExtract (additiveGeomPresentation hmodel X G)
                (additiveFormalInner hmodel X G r0 word t.sign (additiveCharge hmodel G t.prefixValues) e.1
                  (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Nn e))
                (fun _ => 0) (t.band.val + 1) t.band.isLt
                ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
                  restrictSpacePrefix (t.band.val + 1) t.band.isLt
                    (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2)) x) := by
    intro c hc'
    congr 1
    rw [congrFun (additivePrefixValue_primaryLast_p45l hmodel X G hc word t.sign (t.band.val + 1) hlast
      (Fin.snoc t.prefixValues c : Space (t.band.val + 1)) hlj1 hsj1 hslj1) x,
      additiveCharge_snoc_p45l hmodel G t.prefixValues c hv]
    unfold largeTermIndex
    rw [Finset.sum_sigma]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun π hπ => Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
    rw [child_order_trunc_p45l hmodel X G hc word t.sign (additiveCharge hmodel G t.prefixValues) π
      (logChoiceUnitCount γ) (logChoiceUnitCount δ) (t.band.val + 1) hm1 hsj1 hslj1 _ (Nn ⟨π, (γ, δ)⟩)
      (hNch ⟨π, (γ, δ)⟩ (hmem π γ δ hπ) c hc') (fun _ => 0) x hroom₁]
    ring
  rw [Finset.sum_congr rfl hchild]
  refine binBump_sub_identity_p45l _ _ _ _ _ ?_
  intro p
  try dsimp only
  rw [← Finset.sum_add_distrib]
  unfold largeTermIndex
  rw [Finset.sum_sigma]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun π hπ => Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
  rw [parent_order_trunc_p45l hmodel X G word t.sign (additiveCharge hmodel G t.prefixValues) π r0
    (logChoiceUnitCount γ) (logChoiceUnitCount δ) p t.band.val hm0 hs' _ (Nn ⟨π, (γ, δ)⟩)
    (hNpar ⟨π, (γ, δ)⟩ (hmem π γ δ hπ)) (fun _ => 0) x hroom₀]
  rw [paramExtract_innerKernel_split_p45l hmodel X G word t.sign (additiveCharge hmodel G t.prefixValues) π r0
    (logChoiceUnitCount γ) (logChoiceUnitCount δ) (Nn ⟨π, (γ, δ)⟩) p t.band.val hm0
    (t.prefixValues - restrictSpacePrefix t.band.val hm0
      (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) π γ δ)) (fun _ => 0) x hroom₀]
  ring

end Hilbert16.AdditiveA
