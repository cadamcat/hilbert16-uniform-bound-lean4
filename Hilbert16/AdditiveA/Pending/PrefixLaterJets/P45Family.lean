import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixBallFormal
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.LaterValues
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P4Truncation
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P5Family
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P5Truncation
import Hilbert16.AdditiveA.Pending.PrefixWeightedScale
import Hilbert16.AdditiveA.PrefixBallDefs
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixTransitionDefs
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
/-! # The transition at the inner first index for a primary inner clock -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Appending a coordinate does not change the charge when the outer lead coordinate is earlier. -/
private theorem additiveCharge_snoc_local (hmodel : IsAdditiveModel model) (G : PrimitiveFlagMap model D)
    {j : ℕ} (α : Space j) (c : ℝ) (hi : (additiveOuterLeadNode hmodel G).val < j) :
    additiveCharge hmodel G (Fin.snoc α c : Space (j + 1)) = additiveCharge hmodel G α := by
  have h' : (additiveOuterLeadNode hmodel G).val < j + 1 := Nat.lt_succ_of_lt hi
  have hidx : (⟨(additiveOuterLeadNode hmodel G).val, h'⟩ : Fin (j + 1)) =
      Fin.castSucc ⟨(additiveOuterLeadNode hmodel G).val, hi⟩ := rfl
  unfold additiveCharge
  rw [dif_pos h', dif_pos hi, hidx, Fin.snoc_castSucc]

/-- The bounds of `matchesBoundAux` are monotone in the order index. -/
private theorem matchesBoundAux_le_local {E : FlagChartExtension D} (P : FlagPresentation E)
    (hp : 0 < P.count) (j : ℕ) (hj : j ≤ m) (α : Space j) {u v : ℕ} (h : u ≤ v) :
    matchesBoundAux P j hj α u ≤ matchesBoundAux P j hj α v :=
  monotone_nat_of_le_succ (matchesBoundAux_mono P j hj α hp) h

/-- The inner-binned formal kernel is analytic on the wide room. -/
private theorem analyticAt_kernel_local (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
    (r₀ : Fin G.primaryCount) (uExp vExp B : ℕ) (p : ℤ)
    {y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)} (hy : (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G) :
    AnalyticAt ℂ (additivePrefix_innerFormalKernel hmodel X G word sign n' π r₀ uExp vExp B p) y := by
  unfold additivePrefix_innerFormalKernel
  refine (analyticAt_largePrefactorUnit hmodel X G r₀ π uExp vExp hy).mul
    (Finset.analyticAt_fun_sum _ fun r _ => Finset.analyticAt_fun_sum _ fun q _ => ?_)
  exact (((analyticOnNhd_formalSeries hmodel X G word sign n' π r q y hy).mul
    ((analyticAt_invClockQ hmodel X G hy).pow r)).mul
    ((analyticAt_invClockInner hmodel X G hy).pow q))

/-- The formal inner kernel of common order is analytic on the wide room. -/
private theorem analyticAt_formalInner_local (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (r₀ : Fin G.primaryCount) (word : List (Fin a)) (sign : Bool) (n' : ℕ)
    (π : ℤ × ℤ × ℕ × ℕ) (uExp vExp B : ℕ)
    {y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)} (hy : (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G) :
    AnalyticAt ℂ (additiveFormalInner hmodel X G r₀ word sign n' π uExp vExp B) y := by
  unfold additiveFormalInner
  refine (analyticAt_largePrefactorUnit hmodel X G r₀ π uExp vExp hy).mul
    (Finset.analyticAt_fun_sum _ fun r _ => Finset.analyticAt_fun_sum _ fun q _ => ?_)
  exact (((analyticOnNhd_formalSeries hmodel X G word sign n' π r q y hy).mul
    ((analyticAt_invClockQ hmodel X G hy).pow r)).mul
    ((analyticAt_invClockInner hmodel X G hy).pow q))

/-- The Taylor coefficient of a difference is the difference of the Taylor coefficients. -/
private theorem smallTaylorCoeffParam_sub_local {p : ℕ} (f g : (Fin p → ℂ) × (ℂ × ComplexSpace n) → ℂ)
    (y : (Fin p → ℂ) × (ℂ × ComplexSpace n)) (β : Fin p → ℕ)
    (hf : ContDiffAt ℂ (multiIndexList β).length f y) (hg : ContDiffAt ℂ (multiIndexList β).length g y) :
    smallTaylorCoeffParam (fun z => f z - g z) y β =
      smallTaylorCoeffParam f y β - smallTaylorCoeffParam g y β := by
  unfold smallTaylorCoeffParam
  have hsub : iteratedFDeriv ℂ (multiIndexList β).length (fun z => f z - g z) y =
      iteratedFDeriv ℂ (multiIndexList β).length f y - iteratedFDeriv ℂ (multiIndexList β).length g y :=
    iteratedFDeriv_sub_apply hf hg
  rw [hsub, ContinuousMultilinearMap.sub_apply, sub_div]

/-- The parameterized extraction is linear in analytic functions at the extraction point. -/
private theorem paramExtract_sub_local (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D)
    (f g : (Fin (additiveGeomPresentation hmodel X G).count → ℂ) × (ℂ × ComplexSpace n) → ℂ)
    (qFn : ComplexSpace (n + k) → ℂ) (j : ℕ) (hj : j ≤ m) (α : Space j) (x : ComplexSpace (n + k))
    (hf : AnalyticAt ℂ f (((additiveGeomPresentation hmodel X G).pointAt j x).1, (qFn x, complexOrdinaryPart x)))
    (hg : AnalyticAt ℂ g (((additiveGeomPresentation hmodel X G).pointAt j x).1, (qFn x, complexOrdinaryPart x))) :
    paramExtract (additiveGeomPresentation hmodel X G) (fun z => f z - g z) qFn j hj α x =
      paramExtract (additiveGeomPresentation hmodel X G) f qFn j hj α x -
        paramExtract (additiveGeomPresentation hmodel X G) g qFn j hj α x := by
  unfold paramExtract
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [smallTaylorCoeffParam_sub_local f g _ β hf.contDiffAt hg.contDiffAt, sub_mul]

/-- Splitting a formal inner kernel into the formal kernel of common order plus the tail. -/
private theorem paramExtract_kernel_split_local (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a)) (sign : Bool)
    (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (r₀ : Fin G.primaryCount) (uExp vExp Nn : ℕ) (p : ℤ)
    (j : ℕ) (hj : j ≤ m) (α : Space j) (x : ComplexSpace (n + k))
    (hroom : (((additiveGeomPresentation hmodel X G).pointAt j x).1, complexOrdinaryPart x) ∈
      additiveGeomWideRoom hmodel X G) :
    paramExtract (additiveGeomPresentation hmodel X G)
        (additivePrefix_innerFormalKernel hmodel X G word sign n' π r₀ uExp vExp Nn p) (fun _ => 0) j hj α x =
      paramExtract (additiveGeomPresentation hmodel X G)
          (additiveFormalInner hmodel X G r₀ word sign n' π uExp vExp Nn) (fun _ => 0) j hj α x +
        paramExtract (additiveGeomPresentation hmodel X G)
          (fun y => additivePrefix_innerFormalKernel hmodel X G word sign n' π r₀ uExp vExp Nn p y -
            additiveFormalInner hmodel X G r₀ word sign n' π uExp vExp Nn y)
          (fun _ => 0) j hj α x := by
  have hK := analyticAt_kernel_local hmodel X G word sign n' π r₀ uExp vExp Nn p
    (y := (((additiveGeomPresentation hmodel X G).pointAt j x).1, ((0 : ℂ), complexOrdinaryPart x))) hroom
  have hF := analyticAt_formalInner_local hmodel X G r₀ word sign n' π uExp vExp Nn
    (y := (((additiveGeomPresentation hmodel X G).pointAt j x).1, ((0 : ℂ), complexOrdinaryPart x))) hroom
  rw [paramExtract_sub_local hmodel X G _ _ (fun _ => 0) j hj α x hK hF]
  ring

/-- A sum over a finset splits as the sum of the two summands. -/
private theorem sum_split_local {ι : Type*} (s : Finset ι) (f g h : ι → ℂ)
    (hfgh : ∀ i ∈ s, f i = g i + h i) :
    ∑ i ∈ s, f i = ∑ i ∈ s, g i + ∑ i ∈ s, h i := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl hfgh

/-- The finite support of the bin bumps, with the complex values. -/
private theorem finsum_bump_Icc_local (u : ℝ) (f : ℤ → ℂ) :
    (∑ᶠ p : ℤ, (binBump (u - p) : ℂ) * f p) =
      ∑ p ∈ Finset.Icc (⌊u⌋ - 1) (⌊u⌋ + 2), (binBump (u - p) : ℂ) * f p := by
  have h := finsum_binBump_mul u f
  simpa [Complex.real_smul] using h

/-- The bin bumps sum to one on their support. -/
private theorem sum_bump_Icc_local (u : ℝ) :
    ∑ p ∈ Finset.Icc (⌊u⌋ - 1) (⌊u⌋ + 2), (binBump (u - p) : ℂ) = 1 := by
  have h1 : ∑ p ∈ Finset.Icc (⌊u⌋ - 1) (⌊u⌋ + 2), binBump (u - p) = 1 := by
    have h := finsum_binBump_mul u (fun _ : ℤ => (1 : ℝ))
    simp only [smul_eq_mul, mul_one] at h
    rw [← h]
    exact finsum_binBump_eq_one u
  have hc : (∑ p ∈ Finset.Icc (⌊u⌋ - 1) (⌊u⌋ + 2), (binBump (u - p) : ℂ)) =
      ((∑ p ∈ Finset.Icc (⌊u⌋ - 1) (⌊u⌋ + 2), binBump (u - p) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hc, h1]
  simp

/-- The bin sum of an affine family, moved past the children term. -/
private theorem assembly_local (u : ℝ) (Bp T : ℤ → ℂ) (A Cl Cr : ℂ)
    (hB : ∀ p : ℤ, Bp p = A + T p) (hC : Cl = Cr) :
    (∑ᶠ p : ℤ, (binBump (u - p) : ℂ) * Bp p) - Cl =
      ∑ᶠ p : ℤ, (binBump (u - p) : ℂ) * ((A - Cr) + T p) := by
  have key : ∀ K : ℂ, ∀ S : ℤ → ℂ,
      ∑ p ∈ Finset.Icc (⌊u⌋ - 1) (⌊u⌋ + 2), (binBump (u - p) : ℂ) * (K + S p) =
        K + ∑ p ∈ Finset.Icc (⌊u⌋ - 1) (⌊u⌋ + 2), (binBump (u - p) : ℂ) * S p := by
    intro K S
    simp only [mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, sum_bump_Icc_local u, one_mul]
  rw [finsum_bump_Icc_local u Bp, finsum_bump_Icc_local u (fun p => (A - Cr) + T p), hC]
  have hB' : ∑ p ∈ Finset.Icc (⌊u⌋ - 1) (⌊u⌋ + 2), (binBump (u - p) : ℂ) * Bp p =
      ∑ p ∈ Finset.Icc (⌊u⌋ - 1) (⌊u⌋ + 2), (binBump (u - p) : ℂ) * (A + T p) :=
    Finset.sum_congr rfl fun p _ => by rw [hB p]
  rw [hB', key A T]
  rw [key (A - Cr) T]
  ring

/-- The parent term at one prefactor index: the order is replaced by the common order, and the
kernel is split into the formal part and the tail. -/
private theorem parent_term_local (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) (sign : Bool) (n' : ℕ)
    (π : ℤ × ℤ × ℕ × ℕ) (γ : Fin π.2.2.1 → Option (Fin m)) (δ : Fin π.2.2.2 → Option (Fin m))
    (r0 : Fin G.primaryCount) (j : ℕ) (hj : j ≤ m) (α : Space j) (Nn : ℕ) (p : ℤ)
    (x : ComplexSpace (n + k))
    (hs : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < j)
    (hNe : matchesBoundAux (additiveGeomPresentation hmodel X G) j hj
        (α - restrictSpacePrefix j hj (largePrefactorShift hmodel X G r0 n' π γ δ))
        (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1) ≤ Nn)
    (hroom : (((additiveGeomPresentation hmodel X G).pointAt j x).1, complexOrdinaryPart x) ∈
      additiveGeomWideRoom hmodel X G) :
    flagShiftFrom (additiveChartExtension G) j (largePrefactorShift hmodel X G r0 n' π γ δ) x *
        largePrefactorOrd hmodel X G r0 n' π γ δ (complexOrdinaryPart x) *
        paramExtract (additiveGeomPresentation hmodel X G)
          (additivePrefix_innerFormalKernel hmodel X G word sign n' π r0 (logChoiceUnitCount γ)
            (logChoiceUnitCount δ)
            (matchesBoundAux (additiveGeomPresentation hmodel X G) j hj
              (α - restrictSpacePrefix j hj (largePrefactorShift hmodel X G r0 n' π γ δ)) j + 1) p)
          (fun _ => 0) j hj (α - restrictSpacePrefix j hj (largePrefactorShift hmodel X G r0 n' π γ δ)) x =
      largePrefactorOrd hmodel X G r0 n' π γ δ (complexOrdinaryPart x) *
          (flagShiftFrom (additiveChartExtension G) j (largePrefactorShift hmodel X G r0 n' π γ δ) x *
            paramExtract (additiveGeomPresentation hmodel X G)
              (additiveFormalInner hmodel X G r0 word sign n' π (logChoiceUnitCount γ)
                (logChoiceUnitCount δ) Nn)
              (fun _ => 0) j hj (α - restrictSpacePrefix j hj (largePrefactorShift hmodel X G r0 n' π γ δ)) x) +
        largePrefactorOrd hmodel X G r0 n' π γ δ (complexOrdinaryPart x) *
          (flagShiftFrom (additiveChartExtension G) j (largePrefactorShift hmodel X G r0 n' π γ δ) x *
            paramExtract (additiveGeomPresentation hmodel X G)
              (fun y => additivePrefix_innerFormalKernel hmodel X G word sign n' π r0 (logChoiceUnitCount γ)
                  (logChoiceUnitCount δ) Nn p y -
                additiveFormalInner hmodel X G r0 word sign n' π (logChoiceUnitCount γ)
                  (logChoiceUnitCount δ) Nn y)
              (fun _ => 0) j hj (α - restrictSpacePrefix j hj (largePrefactorShift hmodel X G r0 n' π γ δ)) x) := by
  have hp : 0 < (additiveGeomPresentation hmodel X G).count := by
    show 0 < 5 + 6 * m
    omega
  have h₁ : matchesBoundAux (additiveGeomPresentation hmodel X G) j hj
      (α - restrictSpacePrefix j hj (largePrefactorShift hmodel X G r0 n' π γ δ))
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1) ≤
      matchesBoundAux (additiveGeomPresentation hmodel X G) j hj
        (α - restrictSpacePrefix j hj (largePrefactorShift hmodel X G r0 n' π γ δ)) j + 1 :=
    le_trans (matchesBoundAux_le_local (additiveGeomPresentation hmodel X G) hp j hj _
      (show flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1 ≤ j by omega))
      (Nat.le_succ _)
  have htr := paramExtract_additivePrefix_innerFormalKernel_truncation hmodel X G word sign n' π r0
    (logChoiceUnitCount γ) (logChoiceUnitCount δ) p j hj hs
    (α - restrictSpacePrefix j hj (largePrefactorShift hmodel X G r0 n' π γ δ))
    (matchesBoundAux (additiveGeomPresentation hmodel X G) j hj
      (α - restrictSpacePrefix j hj (largePrefactorShift hmodel X G r0 n' π γ δ)) j + 1) Nn h₁ hNe
    (fun _ => 0) x hroom
  rw [htr, paramExtract_kernel_split_local hmodel X G word sign n' π r0 (logChoiceUnitCount γ)
    (logChoiceUnitCount δ) Nn p j hj _ x hroom]
  ring

/-- The children term at one prefactor index: the order is replaced by the common order. -/
private theorem child_term_local (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) (sign : Bool) (n' : ℕ)
    (π : ℤ × ℤ × ℕ × ℕ) (γ : Fin π.2.2.1 → Option (Fin m)) (δ : Fin π.2.2.2 → Option (Fin m))
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (j : ℕ) (hj : j ≤ m) (β : Space j) (Nn : ℕ) (x : ComplexSpace (n + k))
    (hs : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < j)
    (hsl : flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) < j)
    (hNc : matchesBoundAux (additiveGeomPresentation hmodel X G) j hj
        (β - restrictSpacePrefix j hj (largePrefactorShift hmodel X G r0 n' π γ δ))
        (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1) ≤ Nn ∧
      matchesBoundAux (additiveGeomPresentation hmodel X G) j hj
        (β - restrictSpacePrefix j hj (largePrefactorShift hmodel X G r0 n' π γ δ))
        (flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) + 1) ≤ Nn)
    (hroom : (((additiveGeomPresentation hmodel X G).pointAt j x).1, complexOrdinaryPart x) ∈
      additiveGeomWideRoom hmodel X G) :
    flagShiftFrom (additiveChartExtension G) j (largePrefactorShift hmodel X G r0 n' π γ δ) x *
        largePrefactorOrd hmodel X G r0 n' π γ δ (complexOrdinaryPart x) *
        paramExtract (additiveGeomPresentation hmodel X G)
          (additiveFormalInner hmodel X G r0 word sign n' π (logChoiceUnitCount γ)
            (logChoiceUnitCount δ)
            (matchesBoundAux (additiveGeomPresentation hmodel X G) j hj
              (β - restrictSpacePrefix j hj (largePrefactorShift hmodel X G r0 n' π γ δ)) j + 1))
          (fun _ => 0) j hj (β - restrictSpacePrefix j hj (largePrefactorShift hmodel X G r0 n' π γ δ)) x =
      largePrefactorOrd hmodel X G r0 n' π γ δ (complexOrdinaryPart x) *
        (flagShiftFrom (additiveChartExtension G) j (largePrefactorShift hmodel X G r0 n' π γ δ) x *
          paramExtract (additiveGeomPresentation hmodel X G)
            (additiveFormalInner hmodel X G r0 word sign n' π (logChoiceUnitCount γ)
              (logChoiceUnitCount δ) Nn)
            (fun _ => 0) j hj (β - restrictSpacePrefix j hj (largePrefactorShift hmodel X G r0 n' π γ δ)) x) := by
  have hp : 0 < (additiveGeomPresentation hmodel X G).count := by
    show 0 < 5 + 6 * m
    omega
  have h₁ : matchesBoundAux (additiveGeomPresentation hmodel X G) j hj
      (β - restrictSpacePrefix j hj (largePrefactorShift hmodel X G r0 n' π γ δ))
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1) ≤
      matchesBoundAux (additiveGeomPresentation hmodel X G) j hj
        (β - restrictSpacePrefix j hj (largePrefactorShift hmodel X G r0 n' π γ δ)) j + 1 ∧
    matchesBoundAux (additiveGeomPresentation hmodel X G) j hj
      (β - restrictSpacePrefix j hj (largePrefactorShift hmodel X G r0 n' π γ δ))
      (flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) + 1) ≤
      matchesBoundAux (additiveGeomPresentation hmodel X G) j hj
        (β - restrictSpacePrefix j hj (largePrefactorShift hmodel X G r0 n' π γ δ)) j + 1 :=
    ⟨le_trans (matchesBoundAux_le_local (additiveGeomPresentation hmodel X G) hp j hj _
        (show flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1 ≤ j by omega))
        (Nat.le_succ _),
      le_trans (matchesBoundAux_le_local (additiveGeomPresentation hmodel X G) hp j hj _
        (show flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) + 1 ≤ j by omega))
        (Nat.le_succ _)⟩
  have htr := paramExtract_additiveFormalInner_truncation hmodel X G hc word sign n' π
    (logChoiceUnitCount γ) (logChoiceUnitCount δ) j hj hs hsl
    (β - restrictSpacePrefix j hj (largePrefactorShift hmodel X G r0 n' π γ δ))
    (matchesBoundAux (additiveGeomPresentation hmodel X G) j hj
      (β - restrictSpacePrefix j hj (largePrefactorShift hmodel X G r0 n' π γ δ)) j + 1) Nn h₁ hNc
    (fun _ => 0) x hroom
  rw [htr]
  ring

/-- The prefix value of a primary inner clock at a band `j ≤ σ(l)` (the parent branch). -/
private theorem additivePrefixValue_sl_local (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a)) (sign : Bool)
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (j : ℕ) (hj : j ≤ m) (α : Space j)
    (hl : (primaryLead (G.primary r0)).val < j)
    (hs : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < j)
    (hsl : j ≤ flagFirstIndex (F.coefficient (primaryLead (G.primary r0))))
    (x : ComplexSpace (n + k)) :
    additivePrefixValue hmodel X G word sign j hj α x =
      ∑ᶠ p : ℤ, (binBump (16 * (innerLeadLog G r0 x).re - p) : ℂ) *
        ∑ π ∈ X.prefactors word sign (additiveCharge hmodel G α),
          ∑ γ : Fin π.2.2.1 → Option (Fin m), ∑ δ : Fin π.2.2.2 → Option (Fin m),
            flagShiftFrom (additiveChartExtension G) j
                (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) π γ δ) x *
              largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G α) π γ δ (complexOrdinaryPart x) *
              paramExtract (additiveGeomPresentation hmodel X G)
                (additivePrefix_innerFormalKernel hmodel X G word sign (additiveCharge hmodel G α) π r0
                  (logChoiceUnitCount γ) (logChoiceUnitCount δ)
                  (matchesBoundAux (additiveGeomPresentation hmodel X G) j hj
                    (α - restrictSpacePrefix j hj
                      (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) π γ δ)) j + 1) p)
                (fun _ => 0) j hj
                (α - restrictSpacePrefix j hj
                  (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) π γ δ)) x := by
  unfold additivePrefixValue
  rw [hc]
  dsimp only
  have h1 : ¬ (j ≤ min (primaryLead (G.primary r0)).val
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0))))) :=
    fun h => absurd (le_trans h (min_le_left _ _)) (not_le.mpr hl)
  have h2 : ¬ ((primaryLead (G.primary r0)).val < j ∧
      j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))) :=
    fun h => absurd h.2 (not_le.mpr hs)
  have h3 : ¬ (j ≤ (primaryLead (G.primary r0)).val) := not_le.mpr hl
  rw [if_neg h1, if_neg h2, if_neg h3, if_pos hsl]
  rfl

/-- The prefix value of a primary inner clock at a band after `σ(l)` (the last branch). -/
private theorem additivePrefixValue_last_local (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a)) (sign : Bool)
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (j : ℕ) (hj : j ≤ m) (α : Space j)
    (hl : (primaryLead (G.primary r0)).val < j)
    (hs : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < j)
    (hsl : flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) < j)
    (x : ComplexSpace (n + k)) :
    additivePrefixValue hmodel X G word sign j hj α x =
      ∑ π ∈ X.prefactors word sign (additiveCharge hmodel G α),
        ∑ γ : Fin π.2.2.1 → Option (Fin m), ∑ δ : Fin π.2.2.2 → Option (Fin m),
          flagShiftFrom (additiveChartExtension G) j
              (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) π γ δ) x *
            largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G α) π γ δ (complexOrdinaryPart x) *
            paramExtract (additiveGeomPresentation hmodel X G)
              (additiveFormalInner hmodel X G r0 word sign (additiveCharge hmodel G α) π
                (logChoiceUnitCount γ) (logChoiceUnitCount δ)
                (matchesBoundAux (additiveGeomPresentation hmodel X G) j hj
                  (α - restrictSpacePrefix j hj
                    (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) π γ δ)) j + 1))
              (fun _ => 0) j hj
              (α - restrictSpacePrefix j hj
                (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) π γ δ)) x := by
  unfold additivePrefixValue
  rw [hc]
  dsimp only
  have h1 : ¬ (j ≤ min (primaryLead (G.primary r0)).val
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0))))) :=
    fun h => absurd (le_trans h (min_le_left _ _)) (not_le.mpr hl)
  have h2 : ¬ ((primaryLead (G.primary r0)).val < j ∧
      j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))) :=
    fun h => absurd h.2 (not_le.mpr hs)
  have h3 : ¬ (j ≤ (primaryLead (G.primary r0)).val) := not_le.mpr hl
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg (not_le.mpr hsl)]
  rfl

/-- For a primary inner clock after `σ(i)` and `l`, at the band `j = σ(l)`, at an input of the ordinary ball whose
band-`j` and band-`(j+1)` points lie in the wide room, and for orders `Nn e` above the matched bounds of the parent
(outer slot) and of every child (outer and inner slots), the transition function is the inner bin series of the family
transition of the large prefactor terms with the formal kernels of common order `Nn e`, plus in bin `p` the band-`j`
extraction of the tails `innerFormalKernel (Nn e) p − additiveFormalInner (Nn e)`.

Proof sketch: `additiveTransitionFun_later_eq` (`LaterValues.lean`); the parent `additivePrefixValue`
(`PrefixShifts.lean:2705`) is at the `j ≤ sl` branch (`rw hc`; `¬ j ≤ min l r` as `l < j`, `¬ (l < j ∧ j ≤ s)` as
`s < j`, `¬ j ≤ l`, `j ≤ sl`) and the children at the last branch (`j + 1 > sl`). In the parent replace the outer order
`matchesBoundAux … j + 1` by `Nn e` (`paramExtract_additivePrefix_innerFormalKernel_truncation`, `P4Truncation.lean`;
`matchesBoundAux_mono` for `s + 1 ≤ j`), then split the kernel as `additiveFormalInner (Nn e) + tail`
(`paramExtract` is additive in analytic kernels: `smallTaylorCoeffParam` of a sum, `iteratedFDeriv_add_apply` with
`ContDiffAt` from `analyticOnNhd_additiveFormalInner_wideRoom` (`P5Kernel.lean`) and
`analyticOnNhd_additivePrefix_innerFormalKernel_wideRoom` (`P4Kernel.lean`) at the wide-room point `hroom₀`). In
the children replace `matchesBoundAux … (j+1) + 1` by `Nn e` (`paramExtract_additiveFormalInner_truncation`,
`P5Truncation.lean`, at `j' = j + 1`, using `hNch` and `matchesBoundAux_mono`). The children do not depend on `p`:
`∑ᶠ p, ψ_p = 1` (`finsum_binBump_eq_one`, `PrefixShifts.lean:236`) puts them in every bin; expand the bins with
`finsum_binBump_mul` (`PrefixShifts.lean:223`) and the sums over `π, γ, δ` as the sum over `largeTermIndex`
(`P5Family.lean`, `Finset.sum_sigma`). Source: `06-additive.tex:1389–1434`. -/
theorem additiveTransitionFun_P4P5_family (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (t : TransitionRequest m) (hband : additiveOuterLeadNode hmodel G < t.band)
    (hpres : ¬ labelAbsent_local (additiveTree X G word (additivePrefixData_mk hmodel X G word))
      t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hl : (primaryLead (G.primary r0)).val < t.band.val)
    (hs : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < t.band.val)
    (hsl : t.band.val = flagFirstIndex (F.coefficient (primaryLead (G.primary r0))))
    (hlast : t.band.val + 1 < m) (terms : Finset ℝ)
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
    additiveTransitionFun hmodel X G word t terms x =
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
  have hlj : (primaryLead (G.primary r0)).val < t.band.val := hl
  have hsj : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < t.band.val := hs
  have hslj : t.band.val ≤ flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) := hsl.le
  have hlj1 : (primaryLead (G.primary r0)).val < t.band.val + 1 := by omega
  have hsj1 : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < t.band.val + 1 := by omega
  have hslj1 : flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) < t.band.val + 1 := by omega
  have hi : (additiveOuterLeadNode hmodel G).val < t.band.val := hband
  have hchild := fun (c : ℝ) => additivePrefixValue_last_local hmodel X G word t.sign hc (t.band.val + 1)
    (le_of_lt hlast) (Fin.snoc t.prefixValues c : Space (t.band.val + 1)) hlj1 hsj1 hslj1 x
  have hcharge := fun (c : ℝ) => additiveCharge_snoc_local hmodel G t.prefixValues c hi
  have hmem : ∀ π : ℤ × ℤ × ℕ × ℕ, π ∈ X.prefactors word t.sign (additiveCharge hmodel G t.prefixValues) →
      ∀ (γ : Fin π.2.2.1 → Option (Fin m)) (δ : Fin π.2.2.2 → Option (Fin m)),
        (⟨π, (γ, δ)⟩ : Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) ∈
          largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues) := by
    intro π hπ γ δ
    unfold largeTermIndex
    exact Finset.mem_sigma.mpr ⟨hπ, Finset.mem_univ _⟩
  rw [additiveTransitionFun_later_eq hmodel X G word t hband hpres terms hterms hlast x,
    additivePrefixValue_sl_local hmodel X G word t.sign hc t.band.val t.band.isLt.le t.prefixValues hlj hsj
      hslj x]
  simp only [hchild, hcharge]
  simp only [largeTermIndex, Finset.sum_sigma, Fintype.sum_prod_type]
  refine assembly_local _ _ _ _ _ _ (fun p => ?_) ?_
  · refine sum_split_local _ _ _ _ (fun π hπ => ?_)
    refine sum_split_local _ _ _ _ (fun γ _ => ?_)
    refine sum_split_local _ _ _ _ (fun δ _ => ?_)
    exact parent_term_local hmodel X G word t.sign (additiveCharge hmodel G t.prefixValues) π γ δ r0
      t.band.val t.band.isLt.le t.prefixValues (Nn ⟨π, (γ, δ)⟩) p x hsj
      (hNpar ⟨π, (γ, δ)⟩ (hmem π hπ γ δ)) hroom₀
  · refine Finset.sum_congr rfl fun c hc' => ?_
    congr 1
    refine Finset.sum_congr rfl fun π hπ => Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
    exact child_term_local hmodel X G word t.sign _ π γ δ hc (t.band.val + 1) (le_of_lt hlast)
      (Fin.snoc t.prefixValues c : Space (t.band.val + 1)) _ x hsj1 hslj1
      (hNch _ (hmem π hπ γ δ) c hc') hroom₁

end Hilbert16.AdditiveA
