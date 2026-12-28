import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixBallFormal
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.FringeRooms
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.LaterValues
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P1Defs
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P5Family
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
/-! # The transition at the inner replacement of the finite-anchor kernels before `s` -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- A complex bin series over the window of the bins that meet the point. -/
private lemma p1p2_finsum_binBump_mul (u : ℝ) (f : ℤ → ℂ) :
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
private lemma p1p2_sum_binBump_Icc_eq_one (u : ℝ) :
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
private lemma p1p2_paramExtract_sub {E : FlagChartExtension D} (P : FlagPresentation E)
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

/-- The triple sum over the prefactors and both sign patterns is the sum over the large prefactor index. -/
private lemma p1p2_sum_prefactors_triple {β : Type*} [AddCommMonoid β]
    (X : AdditiveChargeData K model) (word : List (Fin a)) (sign : Bool) (n' : ℕ)
    (g : (π : ℤ × ℤ × ℕ × ℕ) → (Fin π.2.2.1 → Option (Fin m)) → (Fin π.2.2.2 → Option (Fin m)) → β) :
    ∑ π ∈ X.prefactors word sign n', ∑ γ : Fin π.2.2.1 → Option (Fin m),
        ∑ δ : Fin π.2.2.2 → Option (Fin m), g π γ δ =
      ∑ e ∈ largeTermIndex X word sign n', g e.1 e.2.1 e.2.2 := by
  unfold largeTermIndex
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Fintype.sum_prod_type]

/-- The sum over the large prefactor index, as a sum over prefactors and both sign patterns. -/
private lemma p1p2_sum_largeTermIndex {M : Type*} [AddCommMonoid M]
    (X : AdditiveChargeData K model) (word : List (Fin a)) (sign : Bool) (n' : ℕ)
    (f : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) → M) :
    ∑ e ∈ largeTermIndex X word sign n', f e =
      ∑ π ∈ X.prefactors word sign n', ∑ γ : Fin π.2.2.1 → Option (Fin m),
        ∑ δ : Fin π.2.2.2 → Option (Fin m), f ⟨π, (γ, δ)⟩ := by
  unfold largeTermIndex
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Fintype.sum_prod_type]

/-- Appending a coordinate does not change the charge when the outer lead coordinate is earlier. -/
private theorem p1p2_charge_snoc (hmodel : IsAdditiveModel model) (G : PrimitiveFlagMap model D)
    {j : ℕ} (α : Space j) (c : ℝ) (hi : (additiveOuterLeadNode hmodel G).val < j) :
    additiveCharge hmodel G (Fin.snoc α c : Space (j + 1)) = additiveCharge hmodel G α := by
  have h' : (additiveOuterLeadNode hmodel G).val < j + 1 := Nat.lt_succ_of_lt hi
  have hidx : (⟨(additiveOuterLeadNode hmodel G).val, h'⟩ : Fin (j + 1)) =
      Fin.castSucc ⟨(additiveOuterLeadNode hmodel G).val, hi⟩ := rfl
  unfold additiveCharge
  rw [dif_pos h', dif_pos hi, hidx, Fin.snoc_castSucc]

/-- The first primary branch at a band `j ≤ min l r`, as the single bin series of the sums over the large
prefactor terms with the finite-anchor kernels and the inner clock in the parameter slot. -/
private lemma p1p2_additivePrefixValue_primary_single (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (sign : Bool) (r0 : Fin G.primaryCount) (hc : G.clockExpression 0 = .primary r0)
    (j : ℕ) (hj : j ≤ m) (α : Space j) (n' : ℕ) (hn : n' = additiveCharge hmodel G α)
    (hjs : j ≤ min (primaryLead (G.primary r0)).val
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0))))) (x : ComplexSpace (n + k)) :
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
  rw [p1p2_sum_largeTermIndex]
  refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun γ _ =>
    Finset.sum_congr rfl fun δ _ => ?_
  unfold additivePrefix_largeFringeKernel
  ring

/-- The second primary branch at a band `j` with `l < j ≤ s`, as the double bin series of the sums over the
large prefactor terms with the doubly binned formal kernels, the outer bins in `outerLeadLog` and the inner bins
in `innerLeadLog`. -/
private lemma p1p2_additivePrefixValue_double_branch (hmodel : IsAdditiveModel model)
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

/-- The rectangular formal kernel is holomorphic at a point whose outer-bin projection lies in the wide room. -/
private theorem p1p2_double_kernel_analyticAt (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
    (r₀ : Fin G.primaryCount) (uExp vExp : ℕ) (p p' : ℤ)
    {y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)}
    (hy : (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G) :
    AnalyticAt ℂ (additivePrefix_doubleFormalKernel hmodel X G word sign n' π r₀ uExp vExp p p') y := by
  unfold additivePrefix_doubleFormalKernel
  refine (analyticAt_largePrefactorUnit hmodel X G r₀ π uExp vExp (y := y) hy).mul
    (Finset.analyticAt_fun_sum _ fun r _ => Finset.analyticAt_fun_sum _ fun q _ => ?_)
  exact (((analyticOnNhd_formalSeries hmodel X G word sign n' π r q y hy).mul
    ((analyticAt_invClockQ hmodel X G (y := y) hy).pow r)).mul
    ((analyticAt_invClockInner hmodel X G (y := y) hy).pow q))

/-- The finite-anchor kernel of a primary inner clock is holomorphic at a point of its room. The fringe coefficient
is holomorphic in the inner clock slot and in the small arguments on the wide room, by the fringe analyticity
of the charge data at the anchor `binAnchor p`. Source: `06-additive.tex:1077–1078,1321–1335`. -/
private theorem p1p2_fringe_kernel_analyticAt (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
    (r₀ : Fin G.primaryCount) (uExp vExp : ℕ) (p : ℤ)
    {y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)}
    (hy : y ∈ additiveFringeRoomPrim hmodel X G sign p) :
    AnalyticAt ℂ (additivePrefix_largeFringeKernel hmodel X G word sign n' π r₀ uExp vExp p) y := by
  have hw : (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G := hy.1
  have htarget := additiveGeomOrdDomain_subset_target X G hw.1
  unfold additivePrefix_largeFringeKernel
  refine (analyticAt_largePrefactorUnit hmodel X G r₀ π uExp vExp (y := y) hw).mul
    (Finset.analyticAt_fun_sum _ fun jQ _ => ?_)
  have hq : AnalyticAt ℂ (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) => z.2.1) y :=
    analyticAt_comp_of (analyticAt_snd (p := y)) (analyticAt_fst (p := y.2))
  have hargs : AnalyticAt ℂ (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) =>
      additiveSmallArgs hmodel X G (z.1, z.2.2)) y :=
    analyticAt_comp_of (analyticAt_proj1_22_local y)
      (analyticAt_additiveSmallArgs hmodel X G (y := (y.1, y.2.2)) hw.1
        (lt_trans hw.2.1 (by norm_num)) (lt_trans hw.2.2.1 (by norm_num)))
  have hbnd : AnalyticAt ℂ (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) =>
      chartBoundedOrd G z.2.2) y :=
    analyticAt_comp_of (analyticAt_proj22_local y)
      (analyticAt_chartBoundedOrd G fun idx => Set.mem_iInter.mp htarget.1.1.2 idx)
  have hf_at := X.fringe_analytic word sign n' π jQ (binAnchor p)
    (y.2.1, additiveSmallArgs hmodel X G (y.1, y.2.2), chartBoundedOrd G y.2.2)
    ⟨hy.2.1, hy.2.2.1, hw.2.2.2, htarget.1.2, hy.2.2.2⟩
  exact (analyticAt_comp_of (hq.prod (hargs.prod hbnd)) hf_at).mul
    ((analyticAt_invClockQ hmodel X G (y := y) hw).pow jQ)

/-- The parameterized extraction of a kernel that does not read the parameter slot does not depend on the
parameter function, for the single-slot form at a fixed point. -/
private lemma p1p2_smallTaylor_slot_indep {p : ℕ} (f : (Fin p → ℂ) × (ℂ × ComplexSpace n) → ℂ)
    (hf : ∀ (v : Fin p → ℂ) (q q' : ℂ) (w : ComplexSpace n), f (v, (q, w)) = f (v, (q', w)))
    (v : Fin p → ℂ) (w : ComplexSpace n) (q₁ q₂ : ℂ) (β : Fin p → ℕ) :
    smallTaylorCoeffParam f (v, (q₁, w)) β = smallTaylorCoeffParam f (v, (q₂, w)) β := by
  let a0 : (Fin p → ℂ) × (ℂ × ComplexSpace n) := (0, (q₁ - q₂, 0))
  have hcomp : (fun z : (Fin p → ℂ) × (ℂ × ComplexSpace n) => f (z + a0)) = f := by
    funext z
    obtain ⟨v', q', w'⟩ := z
    have hz : ((v', (q', w')) : (Fin p → ℂ) × (ℂ × ComplexSpace n)) + a0 =
        (v', (q' + (q₁ - q₂), w')) := by
      simp [a0]
    rw [hz]
    exact (hf v' q' (q' + (q₁ - q₂)) w').symm
  have hpt : ((v, (q₁, w)) : (Fin p → ℂ) × (ℂ × ComplexSpace n)) = (v, (q₂, w)) + a0 := by
    simp [a0]
  have key := iteratedFDeriv_comp_add_right (𝕜 := ℂ) (f := f) (multiIndexList β).length a0 (v, (q₂, w))
  rw [hcomp, ← hpt] at key
  unfold smallTaylorCoeffParam
  rw [key]

/-- The parameterized extraction of a kernel that does not read the parameter slot does not depend on the
parameter function. -/
private lemma p1p2_paramExtract_slot_indep {E : FlagChartExtension D} (P : FlagPresentation E)
    (f : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) → ℂ)
    (hf : ∀ (v : Fin P.count → ℂ) (q q' : ℂ) (w : ComplexSpace n), f (v, (q, w)) = f (v, (q', w)))
    (qFn₁ qFn₂ : ComplexSpace (n + k) → ℂ) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (x : ComplexSpace (n + k)) :
    paramExtract P f qFn₁ j hj α x = paramExtract P f qFn₂ j hj α x := by
  unfold paramExtract
  refine Finset.sum_congr rfl fun β _ => ?_
  congr 1
  exact p1p2_smallTaylor_slot_indep f hf _ _ _ _ β

/-- The double bin series of the second primary branch at a child band, with the parameter slot read at the
inner clock value `chartClock0Val`. The kernel does not read the slot, so the parameter may be changed. -/
private lemma p1p2_child_value (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) (sign : Bool)
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (i : ℕ) (β : Space i) (c : ℝ) (hj : i + 1 ≤ m)
    (hi : (additiveOuterLeadNode hmodel G).val < i)
    (hlj : (primaryLead (G.primary r0)).val < i + 1)
    (hjs : i + 1 ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)))
    (x : ComplexSpace (n + k)) :
    additivePrefixValue hmodel X G word sign (i + 1) hj (Fin.snoc β c : Space (i + 1)) x =
      ∑ᶠ p : ℤ, (binBump (16 * (outerLeadLog hmodel G x).re - p) : ℂ) *
        ∑ᶠ q : ℤ, (binBump (16 * (innerLeadLog G r0 x).re - q) : ℂ) *
          ∑ e ∈ largeTermIndex X word sign (additiveCharge hmodel G β),
            largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G β) e.1 e.2.1 e.2.2
                (complexOrdinaryPart x) *
              (flagShiftFrom (additiveChartExtension G) (i + 1)
                  (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G β) e.1 e.2.1 e.2.2) x *
                paramExtract (additiveGeomPresentation hmodel X G)
                  (additivePrefix_doubleFormalKernel hmodel X G word sign (additiveCharge hmodel G β) e.1 r0
                    (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) p q)
                  (chartClock0Val G) (i + 1) hj
                  ((Fin.snoc β c : Space (i + 1)) -
                    restrictSpacePrefix (i + 1) hj
                      (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G β) e.1 e.2.1 e.2.2)) x) := by
  have hn : additiveCharge hmodel G (Fin.snoc β c : Space (i + 1)) = additiveCharge hmodel G β :=
    p1p2_charge_snoc hmodel G β c hi
  rw [p1p2_additivePrefixValue_double_branch hmodel X G word sign hc (i + 1) hj
    (Fin.snoc β c : Space (i + 1)) hlj hjs x, hn]
  refine finsum_congr fun p => ?_
  congr 1
  refine finsum_congr fun q => ?_
  congr 1
  rw [p1p2_sum_prefactors_triple]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [p1p2_paramExtract_slot_indep (additiveGeomPresentation hmodel X G)
    (additivePrefix_doubleFormalKernel hmodel X G word sign (additiveCharge hmodel G β) e.1 r0
      (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) p q)
    (fun _ _ _ _ => rfl) (fun _ => 0) (chartClock0Val G) (i + 1) hj
    ((Fin.snoc β c : Space (i + 1)) -
      restrictSpacePrefix (i + 1) hj
        (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G β) e.1 e.2.1 e.2.2)) x]
  ring

/-- The algebra of the bin split: the parent carries `A + C` in every bin pair and the children carry `B`. -/
private lemma p1p2_bins_algebra {I J : Finset ℤ} (terms : Finset ℝ) (w : ℝ → ℂ)
    (bo bi PA : ℤ → ℂ) (A C : ℤ → ℤ → ℂ) (B : ℝ → ℤ → ℤ → ℂ)
    (hI : ∑ q ∈ J, bi q = 1)
    (hsplit : ∀ p q, bo p * PA p = bo p * (A p q + C p q)) :
    ∑ p ∈ I, bo p * PA p - ∑ c ∈ terms, w c * ∑ p ∈ I, bo p * ∑ q ∈ J, bi q * B c p q =
      ∑ p ∈ I, bo p * ∑ q ∈ J, bi q * ((A p q - ∑ c ∈ terms, w c * B c p q) + C p q) := by
  have hL : ∀ p, bo p * PA p = ∑ q ∈ J, bi q * (bo p * (A p q + C p q)) := by
    intro p
    calc bo p * PA p = (∑ q ∈ J, bi q) * (bo p * PA p) := by rw [hI, one_mul]
      _ = ∑ q ∈ J, bi q * (bo p * PA p) := Finset.sum_mul _ _ _
      _ = ∑ q ∈ J, bi q * (bo p * (A p q + C p q)) :=
          Finset.sum_congr rfl fun q _ => by rw [hsplit p q]
  have hW : ∑ c ∈ terms, w c * ∑ p ∈ I, bo p * ∑ q ∈ J, bi q * B c p q =
      ∑ p ∈ I, ∑ q ∈ J, ∑ c ∈ terms, bi q * (bo p * (w c * B c p q)) := by
    have h1 : ∀ c ∈ terms, w c * ∑ p ∈ I, bo p * ∑ q ∈ J, bi q * B c p q =
        ∑ p ∈ I, ∑ q ∈ J, bi q * (bo p * (w c * B c p q)) := by
      intro c _
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    calc ∑ c ∈ terms, w c * ∑ p ∈ I, bo p * ∑ q ∈ J, bi q * B c p q
        = ∑ c ∈ terms, ∑ p ∈ I, ∑ q ∈ J, bi q * (bo p * (w c * B c p q)) :=
          Finset.sum_congr rfl h1
      _ = ∑ p ∈ I, ∑ c ∈ terms, ∑ q ∈ J, bi q * (bo p * (w c * B c p q)) := Finset.sum_comm
      _ = ∑ p ∈ I, ∑ q ∈ J, ∑ c ∈ terms, bi q * (bo p * (w c * B c p q)) :=
          Finset.sum_congr rfl fun p _ => Finset.sum_comm
  rw [Finset.sum_congr rfl fun p _ => hL p, hW, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hq : ∑ c ∈ terms, bi q * (bo p * (w c * B c p q)) =
      bi q * (bo p * ∑ c ∈ terms, w c * B c p q) := by
    rw [Finset.mul_sum, Finset.mul_sum]
  rw [hq]
  ring

/-- At the band `j = l` of a primary inner clock with `l ≤ r` and `l < s` (the parent on the finite-anchor branch, the
children on the doubly binned formal branch), at points of the ordinary ball whose band points lie in the wide room and
whose band-`j` point lies in the fringe room of every outer bin that meets it: in the outer and inner bins, the transition
is the family transition of the doubly binned formal kernels (with the inner clock in the parameter slot), plus the
extraction at `j` of the difference of the fringe kernel and that formal kernel.

Proof sketch: `additiveTransitionFun_later_eq` (`LaterValues.lean`). The parent is the first primary branch of
`additivePrefixValue` (`PrefixShifts.lean:190`; `j ≤ min l r`) with kernel `additivePrefix_largeFringeKernel … p`
(`P1Defs.lean`, `rfl`) and parameter `chartClock0Val G` (as `additiveTransitionFun_P1_family`, `P1Family.lean`). The children
are the second primary branch at `j + 1` (`¬ j + 1 ≤ min l r` since `j = l`; `l < j + 1 ≤ s`), with the charge of the parent,
kernel `additivePrefix_doubleFormalKernel … p p'` (`PrefixWeightedScale.lean:242`, `rfl`) and parameter `fun _ => 0`; change it
to `chartClock0Val G` by `paramExtract_qFn_eq_of_indep` (`ParamIrrelevance.lean`; the kernel does not read the slot).
Insert the inner bins in the parent (`finsum_binBump_mul`, `finsum_binBump_eq_one`) and split each parent extraction as the
extraction of the formal kernel plus that of the difference: for bins `p` with `binBump … ≠ 0` both kernels are analytic at
the band-`j` point (`hroomP` and `additivePrefix_largeFringeKernel_room`, `P1Kernel.lean`; `P2Kernel` analyticity on the wide
room, as in `P2Case.lean`), so the Taylor coefficients are additive (as `smallTaylorCoeffParam_sub_local`, `P45Family.lean`); for
the other bins the factor `binBump … = 0`. Collect the bins (`finsum_binBump_mul`, finite windows; as `P2P4.lean`).
Source: `06-additive.tex:1366–1400`. -/
theorem additiveTransitionFun_P1P2_family (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (t : TransitionRequest m) (hband : additiveOuterLeadNode hmodel G < t.band)
    (hpres : ¬ labelAbsent_local (additiveTree X G word (additivePrefixData_mk hmodel X G word))
      t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hlr : (primaryLead (G.primary r0)).val ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) - F.coefficient (primaryLead (G.primary r0)))) (hls : (primaryLead (G.primary r0)).val < flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))) (hj : t.band.val = (primaryLead (G.primary r0)).val)
    (hlast : t.band.val + 1 < m) (terms : Finset ℝ)
    (hterms : ∀ c ∈ terms, c ∈ (additiveTree X G word (additivePrefixData_mk hmodel X G word)).children
      t.sign t.band t.prefixValues)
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
              paramExtract (additiveGeomPresentation hmodel X G) (additivePrefix_doubleFormalKernel hmodel X G word t.sign (additiveCharge hmodel G t.prefixValues) e.1 r0 (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) p p') (chartClock0Val G) t.band.val t.band.isLt.le
                (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2)) x)) -
        (∑ c ∈ terms, Complex.exp (-(c : ℂ) * flagScales (additiveChartExtension G) x ⟨t.band.val, t.band.isLt⟩) *
          ∑ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
            largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2 (complexOrdinaryPart x) *
              (flagShiftFrom (additiveChartExtension G) (t.band.val + 1) (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2) x *
                paramExtract (additiveGeomPresentation hmodel X G) (additivePrefix_doubleFormalKernel hmodel X G word t.sign (additiveCharge hmodel G t.prefixValues) e.1 r0 (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) p p') (chartClock0Val G) (t.band.val + 1) t.band.isLt
                  ((Fin.snoc t.prefixValues c : Space (t.band.val + 1)) -
                    restrictSpacePrefix (t.band.val + 1) t.band.isLt (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2)) x)))) +
          ∑ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
            largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2 (complexOrdinaryPart x) *
              (flagShiftFrom (additiveChartExtension G) t.band.val (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2) x *
                paramExtract (additiveGeomPresentation hmodel X G) (fun y => additivePrefix_largeFringeKernel hmodel X G word t.sign (additiveCharge hmodel G t.prefixValues) e.1 r0 (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) p y - additivePrefix_doubleFormalKernel hmodel X G word t.sign (additiveCharge hmodel G t.prefixValues) e.1 r0 (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) p p' y) (chartClock0Val G) t.band.val t.band.isLt.le
                  (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2)) x)) := by
  classical
  have hjs : t.band.val ≤ min (primaryLead (G.primary r0)).val
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0)))) := by
    rw [hj]
    exact le_min le_rfl hlr
  have hpar := p1p2_additivePrefixValue_primary_single hmodel X G word t.sign r0 hc t.band.val
    (le_of_lt t.band.isLt) t.prefixValues (additiveCharge hmodel G t.prefixValues) rfl hjs x
  have hl1 : (primaryLead (G.primary r0)).val < t.band.val + 1 := by omega
  have hs1 : t.band.val + 1 ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) := by
    omega
  have hI := p1p2_sum_binBump_Icc_eq_one (16 * (innerLeadLog G r0 x).re)
  rw [additiveTransitionFun_later_eq hmodel X G word t hband hpres terms hterms hlast x, hpar]
  simp only [p1p2_child_value hmodel X G word t.sign hc t.band.val t.prefixValues _ (le_of_lt hlast) hband hl1
    hs1 x]
  simp only [p1p2_finsum_binBump_mul]
  refine p1p2_bins_algebra terms _ _ _ _ _ _ _ hI ?_
  intro p q
  try dsimp only
  by_cases hb : (binBump (16 * (outerLeadLog hmodel G x).re - p) : ℂ) = 0
  · simp only [hb, zero_mul]
  · have hbR : binBump (16 * (outerLeadLog hmodel G x).re - p) ≠ 0 := by
      intro h
      apply hb
      rw [h, Complex.ofReal_zero]
    have hfr := hroomP p hbR
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hfA := p1p2_fringe_kernel_analyticAt hmodel X G word t.sign
      (additiveCharge hmodel G t.prefixValues) e.1 r0 (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) p hfr
    have hgB := p1p2_double_kernel_analyticAt hmodel X G word t.sign
      (additiveCharge hmodel G t.prefixValues) e.1 r0 (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) p q
      (y := (((additiveGeomPresentation hmodel X G).pointAt t.band.val x).1, (chartClock0Val G x, complexOrdinaryPart x)))
      hroom₀
    rw [p1p2_paramExtract_sub (additiveGeomPresentation hmodel X G) (chartClock0Val G) t.band.val
      (le_of_lt t.band.isLt) _ x hfA hgB]
    ring

end Hilbert16.AdditiveA
