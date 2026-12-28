import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixBallFormal
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.FringeRooms
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.LaterValues
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P1Defs
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P4Truncation
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P5Family
import Hilbert16.AdditiveA.Pending.PrefixWeightedScale
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixTransitionDefs
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.Retest.PrefixSupport
/-! # The transition at the inner replacement of the finite-anchor kernels at `s` -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- A bin series with complex coefficients is the finite sum over its bin window. -/
private lemma p14_finsum_binBump_mul (u : ℝ) (f : ℤ → ℂ) :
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
private lemma p14_sum_binBump_Icc_eq_one (u : ℝ) :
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
private lemma p14_paramExtract_sub {E : FlagChartExtension D} (P : FlagPresentation E)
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

/-- The sum over the large prefactor index as a sum over the prefactor data. -/
private lemma p14_sum_largeTermIndex {M : Type*} [AddCommMonoid M]
    (X : AdditiveChargeData K model) (word : List (Fin a)) (sign : Bool) (n' : ℕ)
    (f : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) → M) :
    ∑ e ∈ largeTermIndex X word sign n', f e =
      ∑ π ∈ X.prefactors word sign n', ∑ γ : Fin π.2.2.1 → Option (Fin m),
        ∑ δ : Fin π.2.2.2 → Option (Fin m), f ⟨π, (γ, δ)⟩ := by
  unfold largeTermIndex
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Fintype.sum_prod_type]

/-- The charge of a prefix does not change when a last entry is appended beyond the outer lead node. -/
private lemma p14_additiveCharge_snoc (hmodel : IsAdditiveModel model) (G : PrimitiveFlagMap model D)
    {j : ℕ} (α : Space j) (c : ℝ) (h : (additiveOuterLeadNode hmodel G).val < j) :
    additiveCharge hmodel G (Fin.snoc α c : Space (j + 1)) = additiveCharge hmodel G α := by
  unfold additiveCharge
  have h' : (additiveOuterLeadNode hmodel G).val < j + 1 := Nat.lt_succ_of_lt h
  rw [dif_pos h', dif_pos h]
  have hval : (Fin.snoc α c : Space (j + 1)) ⟨(additiveOuterLeadNode hmodel G).val, h'⟩ =
      α ⟨(additiveOuterLeadNode hmodel G).val, h⟩ := by
    show (Fin.snoc α c : Space (j + 1)) (Fin.castSucc ⟨(additiveOuterLeadNode hmodel G).val, h⟩) =
      α ⟨(additiveOuterLeadNode hmodel G).val, h⟩
    exact Fin.snoc_castSucc (α := fun _ => ℝ) c α _
  rw [hval]

/-- The finite-anchor branch of a primary prefix value at a band `j ≤ min l r`, as a bin series. -/
private lemma p14_parent (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (sign : Bool) (r0 : Fin G.primaryCount) (hc : G.clockExpression 0 = .primary r0)
    (j : ℕ) (hj : j ≤ m) (α : Space j) (n' : ℕ) (hn : n' = additiveCharge hmodel G α)
    (hjs : j ≤ min (primaryLead (G.primary r0)).val
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0)))))
    (x : ComplexSpace (n + k)) :
    additivePrefixValue hmodel X G word sign j hj α x =
      ∑ᶠ p : ℤ, (binBump (16 * (outerLeadLog hmodel G x).re - p) : ℂ) *
        ∑ e ∈ largeTermIndex X word sign n',
          largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2 (complexOrdinaryPart x) *
            (flagShiftFrom (additiveChartExtension G) j
                (largePrefactorShift hmodel X G r0 n' e.1 e.2.1 e.2.2) x *
              paramExtract (additiveGeomPresentation hmodel X G)
                (additivePrefix_largeFringeKernel hmodel X G word sign n' e.1 r0
                  (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) p)
                (chartClock0Val G) j hj
                (α - restrictSpacePrefix j hj
                  (largePrefactorShift hmodel X G r0 n' e.1 e.2.1 e.2.2)) x) := by
  subst hn
  simp only [additivePrefixValue, hc, if_pos hjs]
  apply finsum_congr
  intro p
  congr 1
  rw [p14_sum_largeTermIndex]
  refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun γ _ =>
    Finset.sum_congr rfl fun δ _ => ?_
  unfold additivePrefix_largeFringeKernel
  ring

/-- The inner-binned formal kernel is analytic at a point of the wide room. -/
private lemma p14_analyticAt_innerFormal (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (r₀ : Fin G.primaryCount) (uExp vExp B : ℕ) (p : ℤ)
    {y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)}
    (hy : (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G) :
    AnalyticAt ℂ (additivePrefix_innerFormalKernel hmodel X G word sign n' π r₀ uExp vExp B p) y := by
  unfold additivePrefix_innerFormalKernel
  refine (analyticAt_largePrefactorUnit hmodel X G r₀ π uExp vExp hy).mul
    (Finset.analyticAt_fun_sum _ fun r _ => Finset.analyticAt_fun_sum _ fun q _ => ?_)
  exact (((analyticOnNhd_formalSeries hmodel X G word sign n' π r q y hy).mul
    ((analyticAt_invClockQ hmodel X G hy).pow r)).mul
    ((analyticAt_invClockInner hmodel X G hy).pow q))

/-- The finite-anchor kernel of a primary inner clock is analytic at a point of its room. -/
private lemma p14_analyticAt_largeFringe (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (r₀ : Fin G.primaryCount) (uExp vExp : ℕ) (p : ℤ)
    {y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)}
    (hy : y ∈ additiveFringeRoomPrim hmodel X G sign p) :
    AnalyticAt ℂ (additivePrefix_largeFringeKernel hmodel X G word sign n' π r₀ uExp vExp p) y := by
  have hw : (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G := hy.1
  have htarget := additiveGeomOrdDomain_subset_target X G hw.1
  have hroom : chartBoundedOrd G y.2.2 ∈ X.room := htarget.1.2
  have hargs : AnalyticAt ℂ
      (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) => additiveSmallArgs hmodel X G (z.1, z.2.2)) y :=
    analyticAt_comp_of (analyticAt_proj1_22_local y)
      (analyticAt_additiveSmallArgs hmodel X G hw.1 (lt_trans hw.2.1 (by norm_num))
        (lt_trans hw.2.2.1 (by norm_num)))
  have hbnd : AnalyticAt ℂ
      (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) => chartBoundedOrd G z.2.2) y :=
    analyticAt_comp_of (analyticAt_proj22_local y)
      (analyticAt_chartBoundedOrd G fun idx => Set.mem_iInter.mp htarget.1.1.2 idx)
  have hq : AnalyticAt ℂ (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) => z.2.1) y :=
    analyticAt_fst.comp analyticAt_snd
  unfold additivePrefix_largeFringeKernel
  refine (analyticAt_largePrefactorUnit hmodel X G r₀ π uExp vExp hw).mul
    (Finset.analyticAt_fun_sum _ fun jQ _ => ?_)
  have hf_at := X.fringe_analytic word sign n' π jQ (binAnchor p)
    (y.2.1, additiveSmallArgs hmodel X G (y.1, y.2.2), chartBoundedOrd G y.2.2)
    ⟨hy.2.1, hy.2.2.1, hw.2.2.2, hroom, hy.2.2.2⟩
  exact (analyticAt_comp_of (hq.prod (hargs.prod hbnd)) hf_at).mul
    ((analyticAt_invClockQ hmodel X G hw).pow jQ)

/-- The parameterized extraction of a kernel that does not read the parameter slot does not depend on the
parameter function. -/
private lemma p14_paramExtract_qFn_indep {E : FlagChartExtension D} (P : FlagPresentation E)
    (f : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) → ℂ)
    (hf : ∀ (v : Fin P.count → ℂ) (q q' : ℂ) (w : ComplexSpace n), f (v, (q, w)) = f (v, (q', w)))
    (qFn₁ qFn₂ : ComplexSpace (n + k) → ℂ) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (x : ComplexSpace (n + k)) :
    paramExtract P f qFn₁ j hj α x = paramExtract P f qFn₂ j hj α x := by
  have key : ∀ N : ℕ,
      iteratedFDeriv ℂ N f ((P.pointAt j x).1, (qFn₁ x, complexOrdinaryPart x)) =
        iteratedFDeriv ℂ N f ((P.pointAt j x).1, (qFn₂ x, complexOrdinaryPart x)) := by
    intro N
    have hshift : (((P.pointAt j x).1, (qFn₁ x, complexOrdinaryPart x)) :
        (Fin P.count → ℂ) × (ℂ × ComplexSpace n)) =
        ((P.pointAt j x).1, (qFn₂ x, complexOrdinaryPart x)) +
          ((0 : Fin P.count → ℂ), (qFn₁ x - qFn₂ x, (0 : ComplexSpace n))) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp
      · simp
      · simp
    have hfun : (fun z : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) =>
        f (z + ((0 : Fin P.count → ℂ), (qFn₁ x - qFn₂ x, (0 : ComplexSpace n))))) = f := by
      funext z
      obtain ⟨v, q, w⟩ := z
      have h := hf v (q + (qFn₁ x - qFn₂ x)) q w
      simpa using h
    rw [hshift, ← iteratedFDeriv_comp_add_right N _ ((P.pointAt j x).1, (qFn₂ x, complexOrdinaryPart x)), hfun]
  unfold paramExtract
  refine Finset.sum_congr rfl fun β _ => ?_
  unfold smallTaylorCoeffParam
  rw [key]

/-- The inner-binned formal kernel does not read the parameter slot. -/
private lemma p14_pe_innerFormal_qFn (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (r₀ : Fin G.primaryCount) (uExp vExp B : ℕ) (p : ℤ)
    (qFn₁ qFn₂ : ComplexSpace (n + k) → ℂ) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (x : ComplexSpace (n + k)) :
    paramExtract (additiveGeomPresentation hmodel X G)
        (additivePrefix_innerFormalKernel hmodel X G word sign n' π r₀ uExp vExp B p) qFn₁ j hj α x =
      paramExtract (additiveGeomPresentation hmodel X G)
        (additivePrefix_innerFormalKernel hmodel X G word sign n' π r₀ uExp vExp B p) qFn₂ j hj α x :=
  p14_paramExtract_qFn_indep (additiveGeomPresentation hmodel X G)
    (additivePrefix_innerFormalKernel hmodel X G word sign n' π r₀ uExp vExp B p)
    (fun _ _ _ _ => rfl) qFn₁ qFn₂ j hj α x

/-- The inner-binned branch of a primary prefix value after the outer lead node, as a bin series. -/
private lemma p14_additivePrefixValue_inner (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (sign : Bool) (r0 : Fin G.primaryCount) (hc : G.clockExpression 0 = .primary r0)
    (j : ℕ) (hj : j ≤ m) (α : Space j) (n' : ℕ) (hn : n' = additiveCharge hmodel G α)
    (h1 : ¬ j ≤ min (primaryLead (G.primary r0)).val
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0)))))
    (h2 : ¬ ((primaryLead (G.primary r0)).val < j ∧
      j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))))
    (h3 : ¬ j ≤ (primaryLead (G.primary r0)).val)
    (h4 : j ≤ flagFirstIndex (F.coefficient (primaryLead (G.primary r0))))
    (x : ComplexSpace (n + k)) :
    additivePrefixValue hmodel X G word sign j hj α x =
      ∑ᶠ p' : ℤ, (binBump (16 * (innerLeadLog G r0 x).re - p') : ℂ) *
        ∑ e ∈ largeTermIndex X word sign n',
          largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2 (complexOrdinaryPart x) *
            (flagShiftFrom (additiveChartExtension G) j
                (largePrefactorShift hmodel X G r0 n' e.1 e.2.1 e.2.2) x *
              paramExtract (additiveGeomPresentation hmodel X G)
                (additivePrefix_innerFormalKernel hmodel X G word sign n' e.1 r0
                  (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2)
                  (matchesBoundAux (additiveGeomPresentation hmodel X G) j hj
                    (α - restrictSpacePrefix j hj
                      (largePrefactorShift hmodel X G r0 n' e.1 e.2.1 e.2.2)) j + 1) p')
                (fun _ => 0) j hj
                (α - restrictSpacePrefix j hj
                  (largePrefactorShift hmodel X G r0 n' e.1 e.2.1 e.2.2)) x) := by
  subst hn
  simp only [additivePrefixValue, hc, if_neg h1, if_neg h2, if_neg h3, if_pos h4]
  apply finsum_congr
  intro p'
  congr 1
  rw [p14_sum_largeTermIndex]
  refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun γ _ =>
    Finset.sum_congr rfl fun δ _ => ?_
  unfold additivePrefix_innerFormalKernel
  dsimp only
  ring


/-- The child of the transition at the inner-binned formal branch: the outer order is replaced by `Nn e` and the
parameter slot is the inner clock. -/
private lemma p14_child_eq (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (t : TransitionRequest m) (hband : additiveOuterLeadNode hmodel G < t.band)
    (hj : t.band.val = (primaryLead (G.primary r0)).val)
    (hls : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) = (primaryLead (G.primary r0)).val)
    (hlast : t.band.val + 1 < m) (c : ℝ)
    (Nn : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) → ℕ)
    (hNch : ∀ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
      matchesBoundAux (additiveGeomPresentation hmodel X G) (t.band.val + 1) t.band.isLt
        ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
          restrictSpacePrefix (t.band.val + 1) t.band.isLt
            (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2))
        (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1) ≤ Nn e)
    (x : ComplexSpace (n + k))
    (hroom₁ : (((additiveGeomPresentation hmodel X G).pointAt (t.band.val + 1) x).1,
      complexOrdinaryPart x) ∈ additiveGeomWideRoom hmodel X G) :
    additivePrefixValue hmodel X G word t.sign (t.band.val + 1) (le_of_lt hlast)
        (Fin.snoc t.prefixValues c : Space (t.band.val + 1)) x =
      ∑ᶠ p' : ℤ, (binBump (16 * (innerLeadLog G r0 x).re - p') : ℂ) *
        ∑ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
          largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2
              (complexOrdinaryPart x) *
            (flagShiftFrom (additiveChartExtension G) (t.band.val + 1)
                (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2) x *
              paramExtract (additiveGeomPresentation hmodel X G)
                (additivePrefix_innerFormalKernel hmodel X G word t.sign (additiveCharge hmodel G t.prefixValues)
                  e.1 r0 (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Nn e) p')
                (chartClock0Val G) (t.band.val + 1) t.band.isLt
                ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
                  restrictSpacePrefix (t.band.val + 1) t.band.isLt
                    (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2)) x) := by
  have hsl : (primaryLead (G.primary r0)).val <
      flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) :=
    (dependent_coeff_pos_local (primaryLead_not_free_local (G.primary r0))).2
  have hs_eq : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) = t.band.val :=
    hls.trans hj.symm
  have hlead : (additiveOuterLeadNode hmodel G).val < t.band.val := hband
  have hn : additiveCharge hmodel G t.prefixValues =
      additiveCharge hmodel G (Fin.snoc t.prefixValues c : Space (t.band.val + 1)) :=
    (p14_additiveCharge_snoc hmodel G t.prefixValues c hlead).symm
  rw [p14_additivePrefixValue_inner hmodel X G word t.sign r0 hc (t.band.val + 1) (le_of_lt hlast)
    (Fin.snoc t.prefixValues c : Space (t.band.val + 1)) (additiveCharge hmodel G t.prefixValues) hn
    (by intro h; omega) (by rintro ⟨_, h⟩; omega) (by omega) (by omega) x]
  refine finsum_congr fun p' =>
    congrArg (fun s => (binBump (16 * (innerLeadLog G r0 x).re - p') : ℂ) * s) ?_
  refine Finset.sum_congr rfl fun e he => ?_
  have hs' : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < t.band.val + 1 := by
    omega
  have h₁ : matchesBoundAux (additiveGeomPresentation hmodel X G) (t.band.val + 1) (le_of_lt hlast)
      ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
        restrictSpacePrefix (t.band.val + 1) (le_of_lt hlast)
          (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2))
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) + 1) ≤
      matchesBoundAux (additiveGeomPresentation hmodel X G) (t.band.val + 1) (le_of_lt hlast)
        ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
          restrictSpacePrefix (t.band.val + 1) (le_of_lt hlast)
            (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2))
        (t.band.val + 1) + 1 := by
    rw [hs_eq]
    exact Nat.le_succ _
  have htr := paramExtract_additivePrefix_innerFormalKernel_truncation hmodel X G word t.sign
    (additiveCharge hmodel G t.prefixValues) e.1 r0 (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) p'
    (t.band.val + 1) (le_of_lt hlast) hs' _ _ (Nn e) h₁ (hNch e he) (chartClock0Val G) x hroom₁
  rw [p14_pe_innerFormal_qFn, htr]

/-- The bin algebra of the transition: the outer and inner bin series collapse to the parent value minus the
extracted children, once the parent and the formal part of each child agree on the kernels. -/
private lemma p14_alg (W W' : Finset ℤ) (bo bi : ℤ → ℂ)
    (hbo : ∑ p ∈ W, bo p = 1) (hbi : ∑ p ∈ W', bi p = 1)
    (T : Finset ℝ) (ex : ℝ → ℂ) (P Aa : ℤ → ℂ) (Cc : ℤ → ℤ → ℂ) (Qc : ℝ → ℤ → ℂ)
    (hAC : ∀ p ∈ W, bo p ≠ 0 → ∀ p' ∈ W', Aa p' + Cc p p' = P p) :
    ∑ p ∈ W, bo p * P p - ∑ c ∈ T, ex c * ∑ p' ∈ W', bi p' * Qc c p' =
      ∑ p ∈ W, bo p * ∑ p' ∈ W', bi p' * ((Aa p' - ∑ c ∈ T, ex c * Qc c p') + Cc p p') := by
  have key : ∀ p ∈ W, bo p * ∑ p' ∈ W', bi p' * ((Aa p' - ∑ c ∈ T, ex c * Qc c p') + Cc p p') =
      bo p * (P p - ∑ c ∈ T, ex c * ∑ p' ∈ W', bi p' * Qc c p') := by
    intro p hp
    by_cases h0 : bo p = 0
    · simp [h0]
    · congr 1
      have h1 : ∀ p' ∈ W', bi p' * ((Aa p' - ∑ c ∈ T, ex c * Qc c p') + Cc p p') =
          bi p' * P p - ∑ c ∈ T, ex c * (bi p' * Qc c p') := by
        intro p' hp'
        have hsum := hAC p hp h0 p' hp'
        have e1 : (Aa p' - ∑ c ∈ T, ex c * Qc c p') + Cc p p' =
            (Aa p' + Cc p p') - ∑ c ∈ T, ex c * Qc c p' := by ring
        rw [e1, hsum, mul_sub, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun c _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.sum_mul, hbi, one_mul]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ => by rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl key]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hbo, one_mul]

/-- At the band `j = l = s` of a primary inner clock with `l ≤ r` (the parent on the finite-anchor branch, the children on
the inner-binned formal branch with finite outer order), at points of the ordinary ball whose band points lie in the wide room
and whose band-`j` point lies in the fringe room of every outer bin that meets it: in the outer and inner bins, the transition
is the family transition of the inner-binned formal kernels of outer order `Nn e` (with the inner clock in the parameter slot),
plus the extraction at `j` of the difference of the fringe kernel and that formal kernel.

Proof sketch: as `additiveTransitionFun_P1P2_family` (`P1P2Family.lean`), with the children on the fourth primary branch at
`j + 1` (`¬ j + 1 ≤ min l r`; `¬ (l < j + 1 ∧ j + 1 ≤ s)` since `s = l`; `¬ j + 1 ≤ l`; `j + 1 ≤ σ(l)` by
`dependent_coeff_pos_local`), kernel `additivePrefix_innerFormalKernel … B' p'` (`PrefixWeightedScale.lean:96`, `rfl`) and
parameter `fun _ => 0`: change the parameter to `chartClock0Val G` (`paramExtract_qFn_eq_of_indep`) and the outer order `B'`
to `Nn e` (`paramExtract_additivePrefix_innerFormalKernel_truncation`, `P4Truncation.lean`; both orders are at least the bound
at `s + 1`: `B'` by `matchesBoundAux_mono`, `Nn e` by `hNch`). The parent has no inner bins: insert them by the partition of
unity and split each parent extraction as the extraction of the formal kernel plus that of the difference (both analytic at
the band point for bins that meet it, `hroomP`). Collect the bins as in `P1P2Family.lean`.
Source: `06-additive.tex:1366–1400`. -/
theorem additiveTransitionFun_P1P4_family (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (t : TransitionRequest m) (hband : additiveOuterLeadNode hmodel G < t.band)
    (hpres : ¬ labelAbsent_local (additiveTree X G word (additivePrefixData_mk hmodel X G word))
      t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hlr : (primaryLead (G.primary r0)).val ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) - F.coefficient (primaryLead (G.primary r0)))) (hls : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) = (primaryLead (G.primary r0)).val) (hj : t.band.val = (primaryLead (G.primary r0)).val)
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
      complexOrdinaryPart x) ∈ additiveGeomWideRoom hmodel X G)
    (hroomP : ∀ p : ℤ, binBump (16 * (outerLeadLog hmodel G x).re - p) ≠ 0 →
      (((additiveGeomPresentation hmodel X G).pointAt t.band.val x).1, (chartClock0Val G x, complexOrdinaryPart x)) ∈
        additiveFringeRoomPrim hmodel X G t.sign p) :
    additiveTransitionFun hmodel X G word t terms x =
      ∑ᶠ p : ℤ, (binBump (16 * (outerLeadLog hmodel G x).re - p) : ℂ) *
        ∑ᶠ p' : ℤ, (binBump (16 * (innerLeadLog G r0 x).re - p') : ℂ) *
        ((((∑ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
          largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2 (complexOrdinaryPart x) *
            (flagShiftFrom (additiveChartExtension G) t.band.val (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2) x *
              paramExtract (additiveGeomPresentation hmodel X G) (additivePrefix_innerFormalKernel hmodel X G word t.sign (additiveCharge hmodel G t.prefixValues) e.1 r0 (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Nn e) p') (chartClock0Val G) t.band.val t.band.isLt.le
                (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2)) x)) -
        (∑ c ∈ terms, Complex.exp (-(c : ℂ) * flagScales (additiveChartExtension G) x ⟨t.band.val, t.band.isLt⟩) *
          ∑ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
            largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2 (complexOrdinaryPart x) *
              (flagShiftFrom (additiveChartExtension G) (t.band.val + 1) (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2) x *
                paramExtract (additiveGeomPresentation hmodel X G) (additivePrefix_innerFormalKernel hmodel X G word t.sign (additiveCharge hmodel G t.prefixValues) e.1 r0 (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Nn e) p') (chartClock0Val G) (t.band.val + 1) t.band.isLt
                  ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
                    restrictSpacePrefix (t.band.val + 1) t.band.isLt (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2)) x)))) +
          ∑ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
            largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2 (complexOrdinaryPart x) *
              (flagShiftFrom (additiveChartExtension G) t.band.val (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2) x *
                paramExtract (additiveGeomPresentation hmodel X G) (fun y => additivePrefix_largeFringeKernel hmodel X G word t.sign (additiveCharge hmodel G t.prefixValues) e.1 r0 (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) p y - additivePrefix_innerFormalKernel hmodel X G word t.sign (additiveCharge hmodel G t.prefixValues) e.1 r0 (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Nn e) p' y) (chartClock0Val G) t.band.val t.band.isLt.le
                  (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2)) x)) := by
  have hparent : t.band.val ≤ min (primaryLead (G.primary r0)).val
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0)))) :=
    le_min (le_of_eq hj) ((le_of_eq hj).trans hlr)
  have hpar := p14_parent hmodel X G word t.sign r0 hc t.band.val (le_of_lt t.band.isLt) t.prefixValues
    (additiveCharge hmodel G t.prefixValues) rfl hparent x
  have hchild : ∑ c ∈ terms, Complex.exp (-(c : ℂ) * flagScales (additiveChartExtension G) x t.band) *
      additivePrefixValue hmodel X G word t.sign (t.band.val + 1) (le_of_lt hlast)
        (Fin.snoc t.prefixValues c : Space (t.band.val + 1)) x =
      ∑ c ∈ terms, Complex.exp (-(c : ℂ) * flagScales (additiveChartExtension G) x t.band) *
        ∑ᶠ p' : ℤ, (binBump (16 * (innerLeadLog G r0 x).re - p') : ℂ) *
          ∑ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
            largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2
                (complexOrdinaryPart x) *
              (flagShiftFrom (additiveChartExtension G) (t.band.val + 1)
                  (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2) x *
                paramExtract (additiveGeomPresentation hmodel X G)
                  (additivePrefix_innerFormalKernel hmodel X G word t.sign (additiveCharge hmodel G t.prefixValues)
                    e.1 r0 (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Nn e) p')
                  (chartClock0Val G) (t.band.val + 1) t.band.isLt
                  ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
                    restrictSpacePrefix (t.band.val + 1) t.band.isLt
                      (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2)) x) := by
    refine Finset.sum_congr rfl fun c hc' => ?_
    rw [p14_child_eq hmodel X G word hc t hband hj hls hlast c Nn (fun e he => hNch e he c hc') x hroom₁]
  have hbo := p14_sum_binBump_Icc_eq_one (16 * (outerLeadLog hmodel G x).re)
  have hbi := p14_sum_binBump_Icc_eq_one (16 * (innerLeadLog G r0 x).re)
  have hAC : ∀ p : ℤ, (binBump (16 * (outerLeadLog hmodel G x).re - p) : ℂ) ≠ 0 → ∀ p' : ℤ,
      (∑ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
          largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2
              (complexOrdinaryPart x) *
            (flagShiftFrom (additiveChartExtension G) t.band.val
                (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2) x *
              paramExtract (additiveGeomPresentation hmodel X G)
                (additivePrefix_innerFormalKernel hmodel X G word t.sign (additiveCharge hmodel G t.prefixValues)
                  e.1 r0 (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Nn e) p')
                (chartClock0Val G) t.band.val t.band.isLt.le
                (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le
                  (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2)) x)) +
        (∑ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
          largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2
              (complexOrdinaryPart x) *
            (flagShiftFrom (additiveChartExtension G) t.band.val
                (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2) x *
              paramExtract (additiveGeomPresentation hmodel X G)
                (fun y => additivePrefix_largeFringeKernel hmodel X G word t.sign
                    (additiveCharge hmodel G t.prefixValues) e.1 r0 (logChoiceUnitCount e.2.1)
                    (logChoiceUnitCount e.2.2) p y -
                  additivePrefix_innerFormalKernel hmodel X G word t.sign
                    (additiveCharge hmodel G t.prefixValues) e.1 r0 (logChoiceUnitCount e.2.1)
                    (logChoiceUnitCount e.2.2) (Nn e) p' y)
                (chartClock0Val G) t.band.val t.band.isLt.le
                (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le
                  (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2)) x)) =
      ∑ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
          largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2
              (complexOrdinaryPart x) *
            (flagShiftFrom (additiveChartExtension G) t.band.val
                (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2) x *
              paramExtract (additiveGeomPresentation hmodel X G)
                (additivePrefix_largeFringeKernel hmodel X G word t.sign
                  (additiveCharge hmodel G t.prefixValues) e.1 r0 (logChoiceUnitCount e.2.1)
                  (logChoiceUnitCount e.2.2) p)
                (chartClock0Val G) t.band.val t.band.isLt.le
                (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le
                  (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2)) x) := by
    intro p hp p'
    have hbin : binBump (16 * (outerLeadLog hmodel G x).re - p) ≠ 0 := fun h => hp (by rw [h]; simp)
    have hroomp := hroomP p hbin
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hfa := p14_analyticAt_largeFringe hmodel X G word t.sign (additiveCharge hmodel G t.prefixValues)
      e.1 r0 (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) p
      (y := (((additiveGeomPresentation hmodel X G).pointAt t.band.val x).1, (chartClock0Val G x, complexOrdinaryPart x)))
      hroomp
    have hga := p14_analyticAt_innerFormal hmodel X G word t.sign (additiveCharge hmodel G t.prefixValues)
      e.1 r0 (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Nn e) p'
      (y := (((additiveGeomPresentation hmodel X G).pointAt t.band.val x).1, (chartClock0Val G x, complexOrdinaryPart x)))
      hroom₀
    have hsub := p14_paramExtract_sub (additiveGeomPresentation hmodel X G) (chartClock0Val G)
      t.band.val t.band.isLt.le
      (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le
        (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2)) x hfa hga
    rw [hsub]
    ring
  rw [additiveTransitionFun_later_eq hmodel X G word t hband hpres terms hterms hlast x, hpar, hchild]
  simp only [p14_finsum_binBump_mul]
  exact p14_alg _ _ _ _ hbo hbi _ _ _ _ _ _ (fun p _ hp p' _ => hAC p hp p')

end Hilbert16.AdditiveA
