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
/-! # The outer retirement at the inner first index for a primary inner clock -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-! ### Auxiliary lemmas -/

private theorem mul_three_comm_aux (a b c : ℂ) : a * b * c = b * (a * c) := by ring

/-- Appending a coordinate does not change the charge when the outer lead coordinate is earlier. -/
private theorem additiveCharge_snoc_aux (hmodel : IsAdditiveModel model) (G : PrimitiveFlagMap model D)
    {j : ℕ} (α : Space j) (c : ℝ) (hi : (additiveOuterLeadNode hmodel G).val < j) :
    additiveCharge hmodel G (Fin.snoc α c : Space (j + 1)) = additiveCharge hmodel G α := by
  have h' : (additiveOuterLeadNode hmodel G).val < j + 1 := Nat.lt_succ_of_lt hi
  have hidx : (⟨(additiveOuterLeadNode hmodel G).val, h'⟩ : Fin (j + 1)) =
      Fin.castSucc ⟨(additiveOuterLeadNode hmodel G).val, hi⟩ := rfl
  unfold additiveCharge
  rw [dif_pos h', dif_pos hi, hidx, Fin.snoc_castSucc]

/-- The formal inner kernel is holomorphic at points whose wide-room coordinates lie in the wide room. -/
private theorem analyticAt_formalInner_room (hmodel : IsAdditiveModel model)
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

/-- The double formal kernel is holomorphic at points whose wide-room coordinates lie in the wide room. -/
private theorem analyticAt_doubleKernel_room (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
    (r0 : Fin G.primaryCount) (uExp vExp : ℕ) (p p' : ℤ)
    {y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)}
    (hy : (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G) :
    AnalyticAt ℂ (additivePrefix_doubleFormalKernel hmodel X G word sign n' π r0 uExp vExp p p') y := by
  unfold additivePrefix_doubleFormalKernel
  refine (analyticAt_largePrefactorUnit hmodel X G r0 π uExp vExp hy).mul ?_
  refine Finset.analyticAt_fun_sum _ fun r _ => Finset.analyticAt_fun_sum _ fun q _ => ?_
  exact (((analyticOnNhd_formalSeries hmodel X G word sign n' π r q y hy).mul
    ((analyticAt_invClockQ hmodel X G hy).pow r)).mul
    ((analyticAt_invClockInner hmodel X G hy).pow q))

/-- Taylor coefficients are additive for functions that are smooth at the expansion point. -/
private theorem smallTaylorCoeffParam_add_of_contDiffAt {p : ℕ}
    (f g : (Fin p → ℂ) × (ℂ × ComplexSpace n) → ℂ)
    (y : (Fin p → ℂ) × (ℂ × ComplexSpace n)) (β : Fin p → ℕ)
    (hf : ContDiffAt ℂ (multiIndexList β).length f y)
    (hg : ContDiffAt ℂ (multiIndexList β).length g y) :
    smallTaylorCoeffParam (fun z => f z + g z) y β =
      smallTaylorCoeffParam f y β + smallTaylorCoeffParam g y β := by
  unfold smallTaylorCoeffParam
  have h := iteratedFDeriv_add_apply (𝕜 := ℂ) hf hg
  rw [show (fun z => f z + g z) = f + g from rfl, h, ContinuousMultilinearMap.add_apply, add_div]

/-- The parametrized extraction is additive in the kernel when the kernels are analytic at the
expansion point. -/
private theorem paramExtract_add_of_analyticAt {E : FlagChartExtension D}
    (P : FlagPresentation E)
    (f g h : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) → ℂ)
    (hsum : ∀ z, h z = f z + g z)
    (qFn : ComplexSpace (n + k) → ℂ) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (x : ComplexSpace (n + k))
    (hf : AnalyticAt ℂ f ((P.pointAt j x).1, (qFn x, complexOrdinaryPart x)))
    (hg : AnalyticAt ℂ g ((P.pointAt j x).1, (qFn x, complexOrdinaryPart x))) :
    paramExtract P h qFn j hj α x =
      paramExtract P f qFn j hj α x + paramExtract P g qFn j hj α x := by
  have hfun : h = fun z => f z + g z := funext hsum
  unfold paramExtract
  rw [hfun, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [smallTaylorCoeffParam_add_of_contDiffAt f g _ β hf.contDiffAt hg.contDiffAt]
  ring

/-- Splitting the double formal kernel into the formal inner kernel plus the tail. -/
private theorem paramExtract_double_split (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (r0 : Fin G.primaryCount) (uExp vExp : ℕ)
    (p q : ℤ) (B j : ℕ) (hj : j ≤ m) (α : Space j) (x : ComplexSpace (n + k))
    (hroom : (((additiveGeomPresentation hmodel X G).pointAt j x).1, complexOrdinaryPart x) ∈
      additiveGeomWideRoom hmodel X G) :
    paramExtract (additiveGeomPresentation hmodel X G)
        (additivePrefix_doubleFormalKernel hmodel X G word sign n' π r0 uExp vExp p q) (fun _ => 0) j hj α x =
      paramExtract (additiveGeomPresentation hmodel X G)
          (additiveFormalInner hmodel X G r0 word sign n' π uExp vExp B) (fun _ => 0) j hj α x +
        paramExtract (additiveGeomPresentation hmodel X G)
          (fun y => additivePrefix_doubleFormalKernel hmodel X G word sign n' π r0 uExp vExp p q y -
            additiveFormalInner hmodel X G r0 word sign n' π uExp vExp B y) (fun _ => 0) j hj α x := by
  have hF : AnalyticAt ℂ (additiveFormalInner hmodel X G r0 word sign n' π uExp vExp B)
      ((((additiveGeomPresentation hmodel X G).pointAt j x).1), ((0 : ℂ), complexOrdinaryPart x)) :=
    analyticAt_formalInner_room hmodel X G r0 word sign n' π uExp vExp B hroom
  have hD : AnalyticAt ℂ (additivePrefix_doubleFormalKernel hmodel X G word sign n' π r0 uExp vExp p q)
      ((((additiveGeomPresentation hmodel X G).pointAt j x).1), ((0 : ℂ), complexOrdinaryPart x)) :=
    analyticAt_doubleKernel_room hmodel X G word sign n' π r0 uExp vExp p q hroom
  refine paramExtract_add_of_analyticAt (additiveGeomPresentation hmodel X G) _ _ _
    (fun z => by ring) (fun _ => 0) j hj α x ?_ ?_
  · exact hF
  · exact hD.sub hF

/-- The integer-indexed bin sums of the transition bins are finite sums over a window. -/
private theorem finsum_bump_complex (u : ℝ) (f : ℤ → ℂ) :
    (∑ᶠ p : ℤ, (binBump (u - p) : ℂ) * f p) =
      ∑ p ∈ Finset.Icc (⌊u⌋ - 1) (⌊u⌋ + 2), (binBump (u - p) : ℂ) * f p := by
  have h := finsum_binBump_mul u f
  simp only [Complex.real_smul] at h
  exact h

/-- The bins sum to one over their window. -/
private theorem sum_bump_complex (u : ℝ) :
    ∑ p ∈ Finset.Icc (⌊u⌋ - 1) (⌊u⌋ + 2), (binBump (u - p) : ℂ) = 1 := by
  have h1 := finsum_binBump_mul u (fun _ => (1 : ℝ))
  simp only [smul_eq_mul, mul_one] at h1
  rw [finsum_binBump_eq_one] at h1
  exact_mod_cast h1.symm

/-- A constant added inside the binned double sum is added once. -/
private theorem bump_sum_add_const (u v : ℝ) (g : ℤ → ℤ → ℂ) (D : ℂ) :
    (∑ᶠ p : ℤ, (binBump (u - p) : ℂ) * ∑ᶠ q : ℤ, (binBump (v - q) : ℂ) * (g p q + D)) =
      (∑ᶠ p : ℤ, (binBump (u - p) : ℂ) * ∑ᶠ q : ℤ, (binBump (v - q) : ℂ) * g p q) + D := by
  have hI := sum_bump_complex u
  have hJ := sum_bump_complex v
  have hinner : ∀ p : ℤ, (∑ q ∈ Finset.Icc (⌊v⌋ - 1) (⌊v⌋ + 2), (binBump (v - q) : ℂ) * (g p q + D)) =
      (∑ q ∈ Finset.Icc (⌊v⌋ - 1) (⌊v⌋ + 2), (binBump (v - q) : ℂ) * g p q) + D := by
    intro p
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hJ, one_mul]
  simp only [finsum_bump_complex u, finsum_bump_complex v, hinner]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hI, one_mul]

/-- Assembly of the binned sums: the constant children come out once, and the parent kernel
matches the split. -/
private theorem bump_assembly (u v : ℝ) (A C : ℂ) (T Q : ℤ → ℤ → ℂ)
    (hQ : ∀ p q, Q p q = A + T p q) :
    (∑ᶠ p : ℤ, (binBump (u - p) : ℂ) * ∑ᶠ q : ℤ, (binBump (v - q) : ℂ) * Q p q) - C =
      ∑ᶠ p : ℤ, (binBump (u - p) : ℂ) * ∑ᶠ q : ℤ, (binBump (v - q) : ℂ) * ((A - C) + T p q) := by
  simp only [hQ]
  have hR : ∀ p q : ℤ, (A - C) + T p q = (A + T p q) + (-C) := fun p q => by ring
  simp only [hR]
  rw [sub_eq_add_neg]
  exact (bump_sum_add_const u v (fun p q => A + T p q) (-C)).symm

/-- The parent value in the double-bin branch of `additivePrefixValue`. -/
private theorem additivePrefixValue_double_eq (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (sign : Bool) {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (j : ℕ) (hj : j ≤ m) (α : Space j) (x : ComplexSpace (n + k))
    (hl : (primaryLead (G.primary r0)).val < j)
    (hs : j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))) :
    additivePrefixValue hmodel X G word sign j hj α x =
      ∑ᶠ p : ℤ, (binBump (16 * (outerLeadLog hmodel G x).re - p) : ℂ) *
        ∑ᶠ q : ℤ, (binBump (16 * (innerLeadLog G r0 x).re - q) : ℂ) *
          ∑ e ∈ largeTermIndex X word sign (additiveCharge hmodel G α),
            largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G α) e.1 e.2.1 e.2.2
                (complexOrdinaryPart x) *
              (flagShiftFrom (additiveChartExtension G) j
                  (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) e.1 e.2.1 e.2.2) x *
                paramExtract (additiveGeomPresentation hmodel X G)
                  (additivePrefix_doubleFormalKernel hmodel X G word sign (additiveCharge hmodel G α)
                    e.1 r0 (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) p q)
                  (fun _ => 0) j hj
                  (α - restrictSpacePrefix j hj
                    (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) e.1 e.2.1 e.2.2)) x) := by
  have h1 : ¬ j ≤ min (primaryLead (G.primary r0)).val
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0)))) :=
    fun h => absurd (le_trans h (min_le_left _ _)) (not_le.mpr hl)
  have h2 : (primaryLead (G.primary r0)).val < j ∧
      j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) := ⟨hl, hs⟩
  unfold additivePrefixValue
  simp only [hc, if_neg h1, if_pos h2]
  refine finsum_congr fun p => ?_
  congr 1
  refine finsum_congr fun q => ?_
  congr 1
  simp only [largeTermIndex, Finset.sum_sigma, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
  exact mul_three_comm_aux _ _ _

/-- The last branch of `additivePrefixValue` for a primary inner clock, as a sum over the large
term index with the formal inner kernel of the parent's order. -/
private theorem additivePrefixValue_last_eq (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (sign : Bool) {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (j : ℕ) (hj : j ≤ m) (α : Space j) (x : ComplexSpace (n + k))
    (hl : (primaryLead (G.primary r0)).val < j)
    (hsj : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < j)
    (hsl : flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) < j) :
    additivePrefixValue hmodel X G word sign j hj α x =
      ∑ e ∈ largeTermIndex X word sign (additiveCharge hmodel G α),
        largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G α) e.1 e.2.1 e.2.2
            (complexOrdinaryPart x) *
          (flagShiftFrom (additiveChartExtension G) j
              (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) e.1 e.2.1 e.2.2) x *
            paramExtract (additiveGeomPresentation hmodel X G)
              (additiveFormalInner hmodel X G r0 word sign (additiveCharge hmodel G α) e.1
                (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2)
                (matchesBoundAux (additiveGeomPresentation hmodel X G) j hj
                  (α - restrictSpacePrefix j hj
                    (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) e.1 e.2.1 e.2.2)) j + 1))
              (fun _ => 0) j hj
              (α - restrictSpacePrefix j hj
                (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) e.1 e.2.1 e.2.2)) x) := by
  have h1 : ¬ j ≤ min (primaryLead (G.primary r0)).val
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0)))) :=
    fun h => absurd (le_trans h (min_le_left _ _)) (not_le.mpr hl)
  have h2 : ¬ ((primaryLead (G.primary r0)).val < j ∧
      j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))) :=
    fun h => absurd h.2 (not_le.mpr hsj)
  have h3 : ¬ j ≤ (primaryLead (G.primary r0)).val := not_le.mpr hl
  have h4 : ¬ j ≤ flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) := not_le.mpr hsl
  unfold additivePrefixValue
  simp only [hc, if_neg h1, if_neg h2, if_neg h3, if_neg h4]
  simp only [largeTermIndex, Finset.sum_sigma, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
  exact mul_three_comm_aux _ _ _

/-- A child at the band `j + 1` after the parent's first indices: the truncation order is replaced by
the given order `Nn` at every large term. -/
private theorem additivePrefixValue_child_nn (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (sign : Bool) {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (j : ℕ) (hj1 : j + 1 ≤ m) (α : Space j) (c : ℝ) (x : ComplexSpace (n + k))
    (Nn : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) → ℕ)
    (hi : (additiveOuterLeadNode hmodel G).val < j)
    (hl : (primaryLead (G.primary r0)).val < j)
    (hs : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) = j)
    (hsl : flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) = j)
    (hNch : ∀ e ∈ largeTermIndex X word sign (additiveCharge hmodel G α),
      matchesBoundAux (additiveGeomPresentation hmodel X G) (j + 1) hj1
          ((Fin.snoc α c : Space (j + 1)) - restrictSpacePrefix (j + 1) hj1
            (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) e.1 e.2.1 e.2.2))
          (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1) ≤ Nn e ∧
        matchesBoundAux (additiveGeomPresentation hmodel X G) (j + 1) hj1
          ((Fin.snoc α c : Space (j + 1)) - restrictSpacePrefix (j + 1) hj1
            (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) e.1 e.2.1 e.2.2))
          (flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) + 1) ≤ Nn e)
    (hroom : (((additiveGeomPresentation hmodel X G).pointAt (j + 1) x).1, complexOrdinaryPart x) ∈
      additiveGeomWideRoom hmodel X G) :
    additivePrefixValue hmodel X G word sign (j + 1) hj1 (Fin.snoc α c : Space (j + 1)) x =
      ∑ e ∈ largeTermIndex X word sign (additiveCharge hmodel G α),
        largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G α) e.1 e.2.1 e.2.2
            (complexOrdinaryPart x) *
          (flagShiftFrom (additiveChartExtension G) (j + 1)
              (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) e.1 e.2.1 e.2.2) x *
            paramExtract (additiveGeomPresentation hmodel X G)
              (additiveFormalInner hmodel X G r0 word sign (additiveCharge hmodel G α) e.1
                (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Nn e))
              (fun _ => 0) (j + 1) hj1
              ((Fin.snoc α c : Space (j + 1)) - restrictSpacePrefix (j + 1) hj1
                (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) e.1 e.2.1 e.2.2)) x) := by
  have hsj' : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < j + 1 := by omega
  have hsl' : flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) < j + 1 := by omega
  have hl' : (primaryLead (G.primary r0)).val < j + 1 := by omega
  rw [additivePrefixValue_last_eq hmodel X G word sign hc (j + 1) hj1 (Fin.snoc α c : Space (j + 1)) x
    hl' hsj' hsl', additiveCharge_snoc_aux hmodel G α c hi]
  refine Finset.sum_congr rfl fun e he => ?_
  have hN := hNch e he
  have htr := paramExtract_additiveFormalInner_truncation hmodel X G hc word sign
    (additiveCharge hmodel G α) e.1 (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (j + 1) hj1
    hsj' hsl'
    ((Fin.snoc α c : Space (j + 1)) - restrictSpacePrefix (j + 1) hj1
      (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) e.1 e.2.1 e.2.2))
    (matchesBoundAux (additiveGeomPresentation hmodel X G) (j + 1) hj1
      ((Fin.snoc α c : Space (j + 1)) - restrictSpacePrefix (j + 1) hj1
        (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) e.1 e.2.1 e.2.2)) (j + 1) + 1)
    (Nn e)
    ⟨by rw [hs]; exact Nat.le_succ _, by rw [hsl]; exact Nat.le_succ _⟩ hN
    (fun _ => 0) x hroom
  rw [htr]

/-- For a primary inner clock at the band `j = σ(i)` after `l`, with `σ(l) = j` (children at the last branch), at an input of the ordinary
ball whose band-`j` and band-`(j+1)` points lie in the wide room, and for orders `Nn e` above the matched bounds of
every child, the transition function is the double bin series (outer bins in `outerLeadLog`, inner bins in
`innerLeadLog`) of the family transition of the large prefactor terms with the kernels `additiveFormalInner (Nn e)` (common order `Nn e`), plus in bins
`p, q` the band-`j` extraction of the tails `doubleFormalKernel p q − ` that kernel.

Proof sketch: `additiveTransitionFun_later_eq` (`LaterValues.lean`); the parent `additivePrefixValue`
(`PrefixShifts.lean:2705`) is at the double-bin branch (`rw hc`; `¬ j ≤ min l r` as `l < j`, `l < j ∧ j ≤ s`) with the
kernel `additivePrefix_doubleFormalKernel … p q` (`Pending/PrefixWeightedScale.lean:1346`); the children at `j + 1` are at the last branch with the kernel `additiveFormalInner … (B_c)`; replace `B_c` by
`Nn e` (`paramExtract_additiveFormalInner_truncation`, `P5Truncation.lean`, at `j' = j + 1`, using `hNch` and
`matchesBoundAux_mono`).
Split the parent kernel as the new kernel plus the tail (`paramExtract` is additive in analytic kernels:
`smallTaylorCoeffParam` of a sum, `iteratedFDeriv_add_apply`, with analyticity on the wide room from
`analyticOnNhd_additivePrefix_doubleFormalKernel_wideRoom` (`P2Case.lean`) and `P4Kernel.lean`/`P5Kernel.lean`). The
children do not depend on the outer bin: `finsum_binBump_eq_one` (`PrefixShifts.lean:236`) puts them in every outer bin;
expand the bins with `finsum_binBump_mul` (`PrefixShifts.lean:223`) and the sums over `π, γ, δ` as the sum over
`largeTermIndex` (`P5Family.lean`, `Finset.sum_sigma`). Source: `06-additive.tex:1400–1434`. -/
theorem additiveTransitionFun_P2P5_family (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (t : TransitionRequest m) (hband : additiveOuterLeadNode hmodel G < t.band)
    (hpres : ¬ labelAbsent_local (additiveTree X G word (additivePrefixData_mk hmodel X G word))
      t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hl : (primaryLead (G.primary r0)).val < t.band.val)
    (hs : t.band.val = flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)))
    (hsl : t.band.val = flagFirstIndex (F.coefficient (primaryLead (G.primary r0))))
    (hlast : t.band.val + 1 < m) (terms : Finset ℝ)
    (hterms : ∀ c ∈ terms, c ∈ (additiveTree X G word (additivePrefixData_mk hmodel X G word)).children
      t.sign t.band t.prefixValues)
    (Nn : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) → ℕ)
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
      ∑ᶠ p : ℤ, (binBump (16 * (outerLeadLog hmodel G x).re - p) : ℂ) *
        ∑ᶠ q : ℤ, (binBump (16 * (innerLeadLog G r0 x).re - q) : ℂ) *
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
                (fun y => additivePrefix_doubleFormalKernel hmodel X G word t.sign (additiveCharge hmodel G t.prefixValues)
                    e.1 r0 (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) p q y -
                  additiveFormalInner hmodel X G r0 word t.sign (additiveCharge hmodel G t.prefixValues) e.1
                    (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Nn e) y)
                (fun _ => 0) t.band.val t.band.isLt.le
                (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2)) x)) := by
  have hchild : (∑ c ∈ terms, Complex.exp (-(c : ℂ) * flagScales (additiveChartExtension G) x t.band) *
      additivePrefixValue hmodel X G word t.sign (t.band.val + 1) (le_of_lt hlast)
        (Fin.snoc t.prefixValues c : Space (t.band.val + 1)) x) =
      ∑ c ∈ terms, Complex.exp (-(c : ℂ) * flagScales (additiveChartExtension G) x ⟨t.band.val, t.band.isLt⟩) *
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
    refine Finset.sum_congr rfl fun c hc' => ?_
    rw [additivePrefixValue_child_nn hmodel X G word t.sign hc t.band.val (le_of_lt hlast) t.prefixValues c x
      Nn hband hl (hs.symm) (hsl.symm) (fun e he => hNch e he c hc') hroom₁]
  rw [additiveTransitionFun_later_eq hmodel X G word t hband hpres terms hterms hlast x,
    additivePrefixValue_double_eq hmodel X G word t.sign hc t.band.val t.band.isLt.le t.prefixValues x hl
      hs.le, hchild]
  refine bump_assembly _ _ _ _ _ _ (fun p q => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [paramExtract_double_split hmodel X G word t.sign (additiveCharge hmodel G t.prefixValues) e.1 r0
    (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) p q (Nn e) t.band.val t.band.isLt.le _ x hroom₀]
  ring

end Hilbert16.AdditiveA
