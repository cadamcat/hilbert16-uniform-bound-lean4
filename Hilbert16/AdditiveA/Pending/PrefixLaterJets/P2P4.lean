import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.LaterValues
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P4Truncation
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P5Family
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P5Truncation
import Hilbert16.AdditiveA.Pending.PrefixWeightedScale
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
/-! # The outer retirement before the inner first index for a primary inner clock -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The bin sum with complex coefficients is a finite sum over the window of the outer bins. -/
private lemma finsum_binBump_mul_complex (u : ℝ) (f : ℤ → ℂ) :
    (∑ᶠ p : ℤ, (binBump (u - p) : ℂ) * f p) =
      ∑ p ∈ Finset.Icc (⌊u⌋ - 1) (⌊u⌋ + 2), (binBump (u - p) : ℂ) * f p := by
  have hu1 : (⌊u⌋ : ℝ) - 1 / 2 < u := by linarith [Int.floor_le u]
  have hu2 : u < (⌊u⌋ : ℝ) + 3 / 2 := by linarith [Int.lt_floor_add_one u]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.Icc (⌊u⌋ - 1) (⌊u⌋ + 2))]
  intro p hp
  rw [Function.mem_support] at hp
  by_contra hnot
  rw [binBump_eq_zero_outside_window hu1 hu2 hnot, Complex.ofReal_zero, zero_mul] at hp
  exact hp rfl

/-- The complex bin weights of one window sum to one. -/
private lemma sum_binBump_Icc_complex_eq_one (u : ℝ) :
    ∑ p ∈ Finset.Icc (⌊u⌋ - 1) (⌊u⌋ + 2), (binBump (u - p) : ℂ) = 1 := by
  have h1 : ∑ p ∈ Finset.Icc (⌊u⌋ - 1) (⌊u⌋ + 2), binBump (u - p) = 1 := by
    have h := finsum_binBump_mul u (fun _ => (1 : ℝ))
    simp only [smul_eq_mul, mul_one] at h
    rw [← h]
    exact finsum_binBump_eq_one u
  have h2 : ∑ p ∈ Finset.Icc (⌊u⌋ - 1) (⌊u⌋ + 2), (binBump (u - p) : ℂ) =
      ((∑ p ∈ Finset.Icc (⌊u⌋ - 1) (⌊u⌋ + 2), binBump (u - p) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
  rw [h2, h1, Complex.ofReal_one]

/-- The parameterized extraction is additive in the kernel where both kernels are analytic. -/
private lemma paramExtract_sub_of_analytic {E : FlagChartExtension D} (P : FlagPresentation E)
    {f g : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) → ℂ}
    (qFn : ComplexSpace (n + k) → ℂ) (j : ℕ) (hj : j ≤ m) (α : Space j) (x : ComplexSpace (n + k))
    (hf : AnalyticAt ℂ f ((P.pointAt j x).1, (qFn x, complexOrdinaryPart x)))
    (hg : AnalyticAt ℂ g ((P.pointAt j x).1, (qFn x, complexOrdinaryPart x))) :
    paramExtract P (fun y => f y - g y) qFn j hj α x =
      paramExtract P f qFn j hj α x - paramExtract P g qFn j hj α x := by
  unfold paramExtract
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  unfold smallTaylorCoeffParam
  have hsub : iteratedFDeriv ℂ (multiIndexList β).length (fun y => f y - g y)
      ((P.pointAt j x).1, (qFn x, complexOrdinaryPart x)) =
      iteratedFDeriv ℂ (multiIndexList β).length f ((P.pointAt j x).1, (qFn x, complexOrdinaryPart x)) -
      iteratedFDeriv ℂ (multiIndexList β).length g ((P.pointAt j x).1, (qFn x, complexOrdinaryPart x)) :=
    iteratedFDeriv_sub_apply hf.contDiffAt hg.contDiffAt
  rw [hsub, sub_apply, sub_div, sub_mul]

/-- The sum over the large prefactor index is the triple sum over prefactors and both sign patterns. -/
private lemma sum_prefactors_triple_eq_largeTermIndex {β : Type*} [AddCommMonoid β]
    (X : AdditiveChargeData K model) (word : List (Fin a)) (sign : Bool) (n' : ℕ)
    (g : (π : ℤ × ℤ × ℕ × ℕ) → (Fin π.2.2.1 → Option (Fin m)) → (Fin π.2.2.2 → Option (Fin m)) → β) :
    ∑ π ∈ X.prefactors word sign n', ∑ γ : Fin π.2.2.1 → Option (Fin m),
        ∑ δ : Fin π.2.2.2 → Option (Fin m), g π γ δ =
      ∑ e ∈ largeTermIndex X word sign n', g e.1 e.2.1 e.2.2 := by
  unfold largeTermIndex
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Fintype.sum_prod_type]

/-- Appending a coordinate does not change the charge when the outer lead coordinate is earlier. -/
private theorem additiveCharge_snoc_of_lt' (hmodel : IsAdditiveModel model) (G : PrimitiveFlagMap model D)
    {j : ℕ} (α : Space j) (c : ℝ) (hi : (additiveOuterLeadNode hmodel G).val < j) :
    additiveCharge hmodel G (Fin.snoc α c : Space (j + 1)) = additiveCharge hmodel G α := by
  have h' : (additiveOuterLeadNode hmodel G).val < j + 1 := Nat.lt_succ_of_lt hi
  have hidx : (⟨(additiveOuterLeadNode hmodel G).val, h'⟩ : Fin (j + 1)) =
      Fin.castSucc ⟨(additiveOuterLeadNode hmodel G).val, hi⟩ := rfl
  unfold additiveCharge
  rw [dif_pos h', dif_pos hi, hidx, Fin.snoc_castSucc]

/-- The algebra of the double bin split: the parent carries `A q + C p q`, the children carry `B q`. -/
private lemma sum_bins_split {I J : Finset ℤ} (bo bi A B : ℤ → ℂ) (C : ℤ → ℤ → ℂ)
    (hI : ∑ p ∈ I, bo p = 1) :
    ∑ p ∈ I, bo p * ∑ q ∈ J, bi q * (A q + C p q) - ∑ q ∈ J, bi q * B q =
      ∑ p ∈ I, bo p * ∑ q ∈ J, bi q * ((A q - B q) + C p q) := by
  have hL : ∀ p, ∑ q ∈ J, bi q * (A q + C p q) = (∑ q ∈ J, bi q * A q) + ∑ q ∈ J, bi q * C p q := by
    intro p
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  have hR : ∀ p, ∑ q ∈ J, bi q * ((A q - B q) + C p q) =
      (∑ q ∈ J, bi q * A q - ∑ q ∈ J, bi q * B q) + ∑ q ∈ J, bi q * C p q := by
    intro p
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => by ring
  have hLeft : ∑ p ∈ I, bo p * ∑ q ∈ J, bi q * (A q + C p q) =
      (∑ q ∈ J, bi q * A q) + ∑ p ∈ I, bo p * ∑ q ∈ J, bi q * C p q := by
    have e1 : ∑ p ∈ I, bo p * ∑ q ∈ J, bi q * (A q + C p q) =
        ∑ p ∈ I, (bo p * ∑ q ∈ J, bi q * A q + bo p * ∑ q ∈ J, bi q * C p q) :=
      Finset.sum_congr rfl fun p _ => by rw [hL p, mul_add]
    rw [e1, Finset.sum_add_distrib, ← Finset.sum_mul, hI, one_mul]
  have hRight : ∑ p ∈ I, bo p * ∑ q ∈ J, bi q * ((A q - B q) + C p q) =
      (∑ q ∈ J, bi q * A q - ∑ q ∈ J, bi q * B q) + ∑ p ∈ I, bo p * ∑ q ∈ J, bi q * C p q := by
    have e1 : ∑ p ∈ I, bo p * ∑ q ∈ J, bi q * ((A q - B q) + C p q) =
        ∑ p ∈ I, (bo p * (∑ q ∈ J, bi q * A q - ∑ q ∈ J, bi q * B q) + bo p * ∑ q ∈ J, bi q * C p q) :=
      Finset.sum_congr rfl fun p _ => by rw [hR p, mul_add]
    rw [e1, Finset.sum_add_distrib, ← Finset.sum_mul, hI, one_mul]
  rw [hLeft, hRight]
  ring

/-- The parent at the double-bin branch of the primary case, as the double bin series. -/
private lemma additivePrefixValue_double_branch (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (sign : Bool) {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (j : ℕ) (hj : j ≤ m) (α : Space j)
    (hlj : (primaryLead (G.primary r0)).val < j)
    (hjs : j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)))
    (x : ComplexSpace (n + k)) :
    additivePrefixValue hmodel X G word sign j hj α x =
      ∑ᶠ p : ℤ, (binBump (16 * (outerLeadLog hmodel G x).re - p) : ℂ) *
        ∑ᶠ q : ℤ, (binBump (16 * (innerLeadLog G r0 x).re - q) : ℂ) *
          ∑ π ∈ X.prefactors word sign (additiveCharge hmodel G α), ∑ γ : Fin π.2.2.1 → Option (Fin m),
            ∑ δ : Fin π.2.2.2 → Option (Fin m),
              flagShiftFrom (additiveChartExtension G) j (largePrefactorShift hmodel X G r0
                  (additiveCharge hmodel G α) π γ δ) x *
                largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G α) π γ δ (complexOrdinaryPart x) *
                paramExtract (additiveGeomPresentation hmodel X G)
                  (additivePrefix_doubleFormalKernel hmodel X G word sign (additiveCharge hmodel G α) π r0
                    (logChoiceUnitCount γ) (logChoiceUnitCount δ) p q)
                  (fun _ => 0) j hj
                  (α - restrictSpacePrefix j hj (largePrefactorShift hmodel X G r0
                    (additiveCharge hmodel G α) π γ δ)) x := by
  classical
  have hnle : ¬ (j ≤ min (primaryLead (G.primary r0)).val
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) - F.coefficient (primaryLead (G.primary r0))))) := by
    intro h
    have := le_trans h (min_le_left _ _)
    omega
  unfold additivePrefixValue
  dsimp only
  rw [hc]
  dsimp only
  rw [if_neg hnle, if_pos ⟨hlj, hjs⟩]
  rfl

/-- The child at a band after the outer first index and before the inner first index, as the inner bin series
with the matched bound of each term as the outer order. -/
private lemma additivePrefixValue_inner_branch (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (sign : Bool) {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (j : ℕ) (hj : j ≤ m) (α : Space j)
    (hlj : (primaryLead (G.primary r0)).val < j)
    (hjs : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < j)
    (hjl : j ≤ flagFirstIndex (F.coefficient (primaryLead (G.primary r0))))
    (x : ComplexSpace (n + k)) :
    additivePrefixValue hmodel X G word sign j hj α x =
      ∑ᶠ p : ℤ, (binBump (16 * (innerLeadLog G r0 x).re - p) : ℂ) *
        ∑ π ∈ X.prefactors word sign (additiveCharge hmodel G α), ∑ γ : Fin π.2.2.1 → Option (Fin m),
          ∑ δ : Fin π.2.2.2 → Option (Fin m),
            flagShiftFrom (additiveChartExtension G) j
                (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) π γ δ) x *
              largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G α) π γ δ (complexOrdinaryPart x) *
              paramExtract (additiveGeomPresentation hmodel X G)
                (additivePrefix_innerFormalKernel hmodel X G word sign (additiveCharge hmodel G α) π r0
                  (logChoiceUnitCount γ) (logChoiceUnitCount δ)
                  (matchesBoundAux (additiveGeomPresentation hmodel X G) j hj
                    (α - restrictSpacePrefix j hj (largePrefactorShift hmodel X G r0
                      (additiveCharge hmodel G α) π γ δ)) j + 1) p)
                (fun _ => 0) j hj
                (α - restrictSpacePrefix j hj (largePrefactorShift hmodel X G r0
                  (additiveCharge hmodel G α) π γ δ)) x := by
  classical
  have hnle : ¬ (j ≤ min (primaryLead (G.primary r0)).val
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) - F.coefficient (primaryLead (G.primary r0))))) := by
    intro h
    have := le_trans h (min_le_left _ _)
    omega
  have h2 : ¬ ((primaryLead (G.primary r0)).val < j ∧
      j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))) :=
    fun h => absurd h.2 (not_le.mpr hjs)
  have h3 : ¬ j ≤ (primaryLead (G.primary r0)).val := not_le.mpr hlj
  unfold additivePrefixValue
  dsimp only
  rw [hc]
  dsimp only
  rw [if_neg hnle, if_neg h2, if_neg h3, if_pos hjl]
  rfl

/-- The child coefficient sum commutes with the inner bin sum. -/
private lemma sum_exp_mul_bins {J : Finset ℤ} (terms : Finset ℝ) (E : ℝ → ℂ) (w : ℤ → ℂ)
    (T : ℝ → ℤ → ℂ) :
    ∑ c ∈ terms, E c * ∑ q ∈ J, w q * T c q = ∑ q ∈ J, w q * ∑ c ∈ terms, E c * T c q := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun c _ => by ring

/-- The rectangular formal kernel is holomorphic where its small arguments lie in the wide room. -/
private theorem analyticOnNhd_double_kernel_local (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
    (r₀ : Fin G.primaryCount) (uExp vExp : ℕ) (p p' : ℤ) :
    AnalyticOnNhd ℂ (additivePrefix_doubleFormalKernel hmodel X G word sign n' π r₀ uExp vExp p p')
      {y | (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G} := by
  intro y hy
  unfold additivePrefix_doubleFormalKernel
  refine (analyticAt_largePrefactorUnit hmodel X G r₀ π uExp vExp hy).mul
    (Finset.analyticAt_fun_sum _ fun r _ => Finset.analyticAt_fun_sum _ fun q _ => ?_)
  exact (((analyticOnNhd_formalSeries hmodel X G word sign n' π r q y hy).mul
    ((analyticAt_invClockQ hmodel X G hy).pow r)).mul
    ((analyticAt_invClockInner hmodel X G hy).pow q))

/-- The inner-binned formal kernel is holomorphic where its small arguments lie in the wide room. -/
private theorem analyticOnNhd_inner_kernel_local (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
    (r₀ : Fin G.primaryCount) (uExp vExp B : ℕ) (p : ℤ) :
    AnalyticOnNhd ℂ (additivePrefix_innerFormalKernel hmodel X G word sign n' π r₀ uExp vExp B p)
      {y | (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G} := by
  intro y hy
  unfold additivePrefix_innerFormalKernel
  refine (analyticAt_largePrefactorUnit hmodel X G r₀ π uExp vExp hy).mul
    (Finset.analyticAt_fun_sum _ fun r _ => Finset.analyticAt_fun_sum _ fun q _ => ?_)
  exact (((analyticOnNhd_formalSeries hmodel X G word sign n' π r q y hy).mul
    ((analyticAt_invClockQ hmodel X G hy).pow r)).mul
    ((analyticAt_invClockInner hmodel X G hy).pow q))

/-- For a primary inner clock at the band `j = σ(i)` after `l`, with `j + 1 ≤ σ(l)` (children at the inner-bin branch), at an input of the ordinary
ball whose band-`j` and band-`(j+1)` points lie in the wide room, and for orders `Nn e` above the matched bounds of
every child, the transition function is the double bin series (outer bins in `outerLeadLog`, inner bins in
`innerLeadLog`) of the family transition of the large prefactor terms with the kernels `innerFormalKernel (Nn e) q` (inner bins, outer order `Nn e`), plus in bins
`p, q` the band-`j` extraction of the tails `doubleFormalKernel p q − ` that kernel.

Proof sketch: `additiveTransitionFun_later_eq` (`LaterValues.lean`); the parent `additivePrefixValue`
(`PrefixShifts.lean:2705`) is at the double-bin branch (`rw hc`; `¬ j ≤ min l r` as `l < j`, `l < j ∧ j ≤ s`) with the
kernel `additivePrefix_doubleFormalKernel … p q` (`Pending/PrefixWeightedScale.lean:1346`); the children at `j + 1` are at the `j ≤ sl` branch with the kernel `additivePrefix_innerFormalKernel … (B_c) q`; replace
`B_c` by `Nn e` (`paramExtract_additivePrefix_innerFormalKernel_truncation`, `P4Truncation.lean`, at `j' = j + 1`, using
`hNch` and `matchesBoundAux_mono`).
Split the parent kernel as the new kernel plus the tail (`paramExtract` is additive in analytic kernels:
`smallTaylorCoeffParam` of a sum, `iteratedFDeriv_add_apply`, with analyticity on the wide room from
`analyticOnNhd_additivePrefix_doubleFormalKernel_wideRoom` (`P2Case.lean`) and `P4Kernel.lean`/`P5Kernel.lean`). The
children do not depend on the outer bin: `finsum_binBump_eq_one` (`PrefixShifts.lean:236`) puts them in every outer bin;
expand the bins with `finsum_binBump_mul` (`PrefixShifts.lean:223`) and the sums over `π, γ, δ` as the sum over
`largeTermIndex` (`P5Family.lean`, `Finset.sum_sigma`). Source: `06-additive.tex:1400–1434`. -/
theorem additiveTransitionFun_P2P4_family (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (t : TransitionRequest m) (hband : additiveOuterLeadNode hmodel G < t.band)
    (hpres : ¬ labelAbsent_local (additiveTree X G word (additivePrefixData_mk hmodel X G word))
      t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hl : (primaryLead (G.primary r0)).val < t.band.val)
    (hs : t.band.val = flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)))
    (hsl : t.band.val + 1 ≤ flagFirstIndex (F.coefficient (primaryLead (G.primary r0))))
    (hlast : t.band.val + 1 < m) (terms : Finset ℝ)
    (hterms : ∀ c ∈ terms, c ∈ (additiveTree X G word (additivePrefixData_mk hmodel X G word)).children
      t.sign t.band t.prefixValues)
    (Nn : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) → ℕ)
    (hNch : ∀ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues), ∀ c ∈ terms,
      matchesBoundAux (additiveGeomPresentation hmodel X G) (t.band.val + 1) t.band.isLt
          ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
            restrictSpacePrefix (t.band.val + 1) t.band.isLt (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2))
          (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1) ≤ Nn e)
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
                  (additivePrefix_innerFormalKernel hmodel X G word t.sign (additiveCharge hmodel G t.prefixValues) e.1 r0
                    (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Nn e) q)
                  (fun _ => 0) t.band.val t.band.isLt.le
                  (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2)) x)) -
        (∑ c ∈ terms, Complex.exp (-(c : ℂ) * flagScales (additiveChartExtension G) x ⟨t.band.val, t.band.isLt⟩) *
          ∑ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
            largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2
                (complexOrdinaryPart x) *
              (flagShiftFrom (additiveChartExtension G) (t.band.val + 1) (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2) x *
                paramExtract (additiveGeomPresentation hmodel X G)
                  (additivePrefix_innerFormalKernel hmodel X G word t.sign (additiveCharge hmodel G t.prefixValues) e.1 r0
                    (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Nn e) q)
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
                  additivePrefix_innerFormalKernel hmodel X G word t.sign (additiveCharge hmodel G t.prefixValues) e.1 r0
                    (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Nn e) q y)
                (fun _ => 0) t.band.val t.band.isLt.le
                (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2)) x)) := by
  classical
  have hpos : 0 < (additiveGeomPresentation hmodel X G).count := by
    show 0 < 5 + 6 * m
    omega
  have hjs : t.band.val ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) :=
    le_of_eq hs
  have hcs : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < t.band.val + 1 := by
    omega
  have hl1 : (primaryLead (G.primary r0)).val < t.band.val + 1 := by
    omega
  have hsl' : t.band.val + 1 ≤ flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) := hsl
  have hcharge : ∀ c : ℝ, additiveCharge hmodel G (Fin.snoc t.prefixValues c : Space (t.band.val + 1)) =
      additiveCharge hmodel G t.prefixValues := fun c =>
    additiveCharge_snoc_of_lt' hmodel G t.prefixValues c hband
  -- the parent at the band `j`, split into the truncated part and the tail
  have hsplit : ∀ p q : ℤ,
      (∑ π ∈ X.prefactors word t.sign (additiveCharge hmodel G t.prefixValues),
        ∑ γ : Fin π.2.2.1 → Option (Fin m), ∑ δ : Fin π.2.2.2 → Option (Fin m),
          flagShiftFrom (additiveChartExtension G) t.band.val
              (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) π γ δ) x *
            largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G t.prefixValues) π γ δ (complexOrdinaryPart x) *
            paramExtract (additiveGeomPresentation hmodel X G)
              (additivePrefix_doubleFormalKernel hmodel X G word t.sign (additiveCharge hmodel G t.prefixValues) π r0
                (logChoiceUnitCount γ) (logChoiceUnitCount δ) p q)
              (fun _ => 0) t.band.val (le_of_lt t.band.isLt)
              (t.prefixValues - restrictSpacePrefix t.band.val (le_of_lt t.band.isLt)
                (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) π γ δ)) x) =
      (∑ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
          largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2
              (complexOrdinaryPart x) *
            (flagShiftFrom (additiveChartExtension G) t.band.val
                (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2) x *
              paramExtract (additiveGeomPresentation hmodel X G)
                (additivePrefix_innerFormalKernel hmodel X G word t.sign (additiveCharge hmodel G t.prefixValues) e.1 r0
                  (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Nn e) q)
                (fun _ => 0) t.band.val (le_of_lt t.band.isLt)
                (t.prefixValues - restrictSpacePrefix t.band.val (le_of_lt t.band.isLt)
                  (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2)) x)) +
      ∑ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
          largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2
              (complexOrdinaryPart x) *
            (flagShiftFrom (additiveChartExtension G) t.band.val
                (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2) x *
              paramExtract (additiveGeomPresentation hmodel X G)
                (fun y => additivePrefix_doubleFormalKernel hmodel X G word t.sign
                    (additiveCharge hmodel G t.prefixValues) e.1 r0 (logChoiceUnitCount e.2.1)
                    (logChoiceUnitCount e.2.2) p q y -
                  additivePrefix_innerFormalKernel hmodel X G word t.sign (additiveCharge hmodel G t.prefixValues) e.1 r0
                    (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Nn e) q y)
                (fun _ => 0) t.band.val (le_of_lt t.band.isLt)
                (t.prefixValues - restrictSpacePrefix t.band.val (le_of_lt t.band.isLt)
                  (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2)) x) := by
    intro p q
    rw [sum_prefactors_triple_eq_largeTermIndex, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hfA := analyticOnNhd_double_kernel_local hmodel X G word t.sign
      (additiveCharge hmodel G t.prefixValues) e.1 r0 (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) p q
      (((additiveGeomPresentation hmodel X G).pointAt t.band.val x).1, (0, complexOrdinaryPart x)) hroom₀
    have hfB := analyticOnNhd_inner_kernel_local hmodel X G word t.sign
      (additiveCharge hmodel G t.prefixValues) e.1 r0 (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Nn e) q
      (((additiveGeomPresentation hmodel X G).pointAt t.band.val x).1, (0, complexOrdinaryPart x)) hroom₀
    have hlin := paramExtract_sub_of_analytic (additiveGeomPresentation hmodel X G) (fun _ => (0 : ℂ))
      t.band.val (le_of_lt t.band.isLt)
      (t.prefixValues - restrictSpacePrefix t.band.val (le_of_lt t.band.isLt)
        (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2)) x hfA hfB
    rw [hlin]
    ring
  -- the children, with the outer order of every term replaced by `Nn e`
  have hchild : ∀ c ∈ terms, additivePrefixValue hmodel X G word t.sign (t.band.val + 1) (le_of_lt hlast)
      (Fin.snoc t.prefixValues c : Space (t.band.val + 1)) x =
      ∑ᶠ q : ℤ, (binBump (16 * (innerLeadLog G r0 x).re - q) : ℂ) *
        ∑ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
          largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2
              (complexOrdinaryPart x) *
            (flagShiftFrom (additiveChartExtension G) (t.band.val + 1)
                (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2) x *
              paramExtract (additiveGeomPresentation hmodel X G)
                (additivePrefix_innerFormalKernel hmodel X G word t.sign (additiveCharge hmodel G t.prefixValues) e.1 r0
                  (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Nn e) q)
                (fun _ => 0) (t.band.val + 1) (le_of_lt hlast)
                ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
                  restrictSpacePrefix (t.band.val + 1) (le_of_lt hlast)
                    (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2)) x) := by
    intro c hc'
    rw [additivePrefixValue_inner_branch hmodel X G word t.sign hc (t.band.val + 1) (le_of_lt hlast)
      (Fin.snoc t.prefixValues c : Space (t.band.val + 1)) hl1 hcs hsl' x, hcharge c]
    refine finsum_congr fun q => ?_
    congr 1
    rw [sum_prefactors_triple_eq_largeTermIndex]
    refine Finset.sum_congr rfl fun e he => ?_
    have hmono : matchesBoundAux (additiveGeomPresentation hmodel X G) (t.band.val + 1) (le_of_lt hlast)
        ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
          restrictSpacePrefix (t.band.val + 1) (le_of_lt hlast)
            (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2))
        (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1) ≤
      matchesBoundAux (additiveGeomPresentation hmodel X G) (t.band.val + 1) (le_of_lt hlast)
        ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
          restrictSpacePrefix (t.band.val + 1) (le_of_lt hlast)
            (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2))
        (t.band.val + 1) :=
      monotone_nat_of_le_succ (matchesBoundAux_mono (additiveGeomPresentation hmodel X G) (t.band.val + 1)
        (le_of_lt hlast) _ hpos) (by omega)
    have h1 : matchesBoundAux (additiveGeomPresentation hmodel X G) (t.band.val + 1) (le_of_lt hlast)
        ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
          restrictSpacePrefix (t.band.val + 1) (le_of_lt hlast)
            (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2))
        (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1) ≤
      matchesBoundAux (additiveGeomPresentation hmodel X G) (t.band.val + 1) (le_of_lt hlast)
        ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
          restrictSpacePrefix (t.band.val + 1) (le_of_lt hlast)
            (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2))
        (t.band.val + 1) + 1 := by
      omega
    have htr := paramExtract_additivePrefix_innerFormalKernel_truncation hmodel X G word t.sign
      (additiveCharge hmodel G t.prefixValues) e.1 r0 (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) q
      (t.band.val + 1) (le_of_lt hlast) hcs _ _ (Nn e) h1 (hNch e he c hc') (fun _ => 0) x hroom₁
    rw [htr]
    ring
  rw [additiveTransitionFun_later_eq hmodel X G word t hband hpres terms hterms hlast x,
    additivePrefixValue_double_branch hmodel X G word t.sign hc t.band.val (le_of_lt t.band.isLt)
      t.prefixValues hl hjs x]
  have hchildSum := Finset.sum_congr rfl (fun (c : ℝ) hc' =>
    congrArg (fun z => Complex.exp (-(c : ℂ) * flagScales (additiveChartExtension G) x t.band) * z)
      (hchild c hc'))
  rw [hchildSum]
  simp only [hsplit, finsum_binBump_mul_complex]
  rw [sum_exp_mul_bins]
  exact sum_bins_split _ _ _ _ _ (sum_binBump_Icc_complex_eq_one _)

end Hilbert16.AdditiveA
