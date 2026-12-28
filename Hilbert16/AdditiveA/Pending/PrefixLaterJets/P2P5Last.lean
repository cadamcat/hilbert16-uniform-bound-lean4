import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixBallFormal
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.LastValues
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P2P5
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
/-! # The outer retirement at the inner first index with prefix-value children up to the last band -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- A bin series with complex coefficients is the finite sum over its bin window. -/
private lemma p2p5l_finsum_binBump_mul (u : ℝ) (f : ℤ → ℂ) :
    (∑ᶠ p : ℤ, (binBump (u - p) : ℂ) * f p) =
      ∑ p ∈ Finset.Icc (⌊u⌋ - 1) (⌊u⌋ + 2), (binBump (u - p) : ℂ) * f p := by
  have h := finsum_binBump_mul u f
  simpa only [Complex.real_smul] using h

/-- A double bin series is the finite double sum over the two bin windows. -/
private lemma p2p5l_finsum_binBump_double (u v : ℝ) (Φ : ℤ → ℤ → ℂ) :
    (∑ᶠ p : ℤ, (binBump (u - p) : ℂ) * ∑ᶠ q : ℤ, (binBump (v - q) : ℂ) * Φ p q) =
      ∑ p ∈ Finset.Icc (⌊u⌋ - 1) (⌊u⌋ + 2), (binBump (u - p) : ℂ) *
        ∑ q ∈ Finset.Icc (⌊v⌋ - 1) (⌊v⌋ + 2), (binBump (v - q) : ℂ) * Φ p q := by
  simp only [p2p5l_finsum_binBump_mul]

/-- The charge of a prefix does not change when a last entry is appended beyond the outer lead node. -/
private lemma p2p5l_additiveCharge_snoc (hmodel : IsAdditiveModel model) (G : PrimitiveFlagMap model D)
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

/-- The sums over the large prefactor terms, as a sum over their index set. -/
private lemma p2p5l_sum_largeTermIndex {M : Type*} [AddCommMonoid M]
    (X : AdditiveChargeData K model) (word : List (Fin a)) (sign : Bool) (n' : ℕ)
    (f : (Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m))) → M) :
    ∑ e ∈ largeTermIndex X word sign n', f e =
      ∑ π ∈ X.prefactors word sign n', ∑ γ : Fin π.2.2.1 → Option (Fin m),
        ∑ δ : Fin π.2.2.2 → Option (Fin m), f ⟨π, (γ, δ)⟩ := by
  unfold largeTermIndex
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Fintype.sum_prod_type]

/-- The double-bin branch of a primary prefix value at a band `j` with `l < j ≤ σ(i)`. -/
private lemma p2p5l_additivePrefixValue_primary_double (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (sign : Bool) (r0 : Fin G.primaryCount) (hc : G.clockExpression 0 = .primary r0)
    (j : ℕ) (hj : j ≤ m) (α : Space j) (n' : ℕ) (hn : n' = additiveCharge hmodel G α)
    (hlj : (primaryLead (G.primary r0)).val < j)
    (hjs : j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)))
    (x : ComplexSpace (n + k)) :
    additivePrefixValue hmodel X G word sign j hj α x =
      ∑ᶠ p : ℤ, (binBump (16 * (outerLeadLog hmodel G x).re - p) : ℂ) *
        ∑ᶠ q : ℤ, (binBump (16 * (innerLeadLog G r0 x).re - q) : ℂ) *
          ∑ e ∈ largeTermIndex X word sign n',
            largePrefactorOrd hmodel X G r0 n' e.1 e.2.1 e.2.2 (complexOrdinaryPart x) *
              (flagShiftFrom (additiveChartExtension G) j
                  (largePrefactorShift hmodel X G r0 n' e.1 e.2.1 e.2.2) x *
                paramExtract (additiveGeomPresentation hmodel X G)
                  (additivePrefix_doubleFormalKernel hmodel X G word sign n' e.1 r0
                    (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) p q)
                  (fun _ => 0) j hj
                  (α - restrictSpacePrefix j hj
                    (largePrefactorShift hmodel X G r0 n' e.1 e.2.1 e.2.2)) x) := by
  subst hn
  have hfirst : ¬ j ≤ min (primaryLead (G.primary r0)).val
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r0)))) := by omega
  have hdouble : (primaryLead (G.primary r0)).val < j ∧
      j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) := ⟨hlj, hjs⟩
  simp only [additivePrefixValue, hc, if_neg hfirst, if_pos hdouble]
  apply finsum_congr
  intro p
  congr 1
  apply finsum_congr
  intro q
  congr 1
  rw [p2p5l_sum_largeTermIndex]
  refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun γ _ =>
    Finset.sum_congr rfl fun δ _ => ?_
  unfold additivePrefix_doubleFormalKernel
  ring

/-- The last branch of a primary prefix value at a band `j` above the outer, the primary and the inner first
indices (copy of the single-bin helper of the primary last branch). -/
private lemma additivePrefixValue_primaryLast_eq_p2p5l (hmodel : IsAdditiveModel model)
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

/-- The Taylor coefficients of a difference of two kernels that are analytic at a point are the differences of the
Taylor coefficients. -/
private lemma smallTaylorCoeffParam_sub_p2p5l {p : ℕ}
    (f g : (Fin p → ℂ) × (ℂ × ComplexSpace n) → ℂ)
    (y : (Fin p → ℂ) × (ℂ × ComplexSpace n)) (β : Fin p → ℕ)
    (hf : AnalyticAt ℂ f y) (hg : AnalyticAt ℂ g y) :
    smallTaylorCoeffParam (fun z => f z - g z) y β =
      smallTaylorCoeffParam f y β - smallTaylorCoeffParam g y β := by
  have key : iteratedFDeriv ℂ (multiIndexList β).length (fun z => f z - g z) y =
      iteratedFDeriv ℂ (multiIndexList β).length f y - iteratedFDeriv ℂ (multiIndexList β).length g y :=
    iteratedFDeriv_sub_apply (i := (multiIndexList β).length) hf.contDiffAt hg.contDiffAt
  unfold smallTaylorCoeffParam
  rw [key, sub_apply, sub_div]

/-- The extraction of a difference of two kernels that are analytic at the evaluation point is the difference of
the extractions. -/
private lemma paramExtract_sub_p2p5l {E : FlagChartExtension D} (P : FlagPresentation E)
    (f g : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) → ℂ) (qFn : ComplexSpace (n + k) → ℂ)
    (j : ℕ) (hj : j ≤ m) (α : Space j) (x : ComplexSpace (n + k))
    (hf : AnalyticAt ℂ f ((P.pointAt j x).1, (qFn x, complexOrdinaryPart x)))
    (hg : AnalyticAt ℂ g ((P.pointAt j x).1, (qFn x, complexOrdinaryPart x))) :
    paramExtract P (fun z => f z - g z) qFn j hj α x =
      paramExtract P f qFn j hj α x - paramExtract P g qFn j hj α x := by
  unfold paramExtract
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [smallTaylorCoeffParam_sub_p2p5l f g _ β hf hg]
  ring

/-- The double formal kernel of a primary inner clock is analytic at a point of the wide room. -/
private theorem analyticAt_doubleFormalKernel_p2p5l (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
    (r₀ : Fin G.primaryCount) (uExp vExp : ℕ) (p p' : ℤ)
    {y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)}
    (hy : (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G) :
    AnalyticAt ℂ (additivePrefix_doubleFormalKernel hmodel X G word sign n' π r₀ uExp vExp p p') y := by
  unfold additivePrefix_doubleFormalKernel
  refine (analyticAt_largePrefactorUnit hmodel X G r₀ π uExp vExp hy).mul
    (Finset.analyticAt_fun_sum _ fun r _ => Finset.analyticAt_fun_sum _ fun q _ => ?_)
  exact (((analyticOnNhd_formalSeries hmodel X G word sign n' π r q y hy).mul
    ((analyticAt_invClockQ hmodel X G hy).pow r)).mul
    ((analyticAt_invClockInner hmodel X G hy).pow q))

/-- The formal kernel of a primary inner clock is analytic at a point of the wide room. -/
private theorem analyticAt_additiveFormalInner_p2p5l (hmodel : IsAdditiveModel model)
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

/-- A double bin series linear in its summand over a finite family of coefficients. -/
private lemma p2p5l_finsum_binBump_double_sub (u v : ℝ) (s : Finset ℝ) (w : ℝ → ℂ)
    (A : ℤ → ℤ → ℂ) (B : ℝ → ℤ → ℤ → ℂ) :
    (∑ᶠ p : ℤ, (binBump (u - p) : ℂ) * ∑ᶠ q : ℤ, (binBump (v - q) : ℂ) * A p q) -
        ∑ c ∈ s, w c * ∑ᶠ p : ℤ, (binBump (u - p) : ℂ) * ∑ᶠ q : ℤ, (binBump (v - q) : ℂ) * B c p q =
      ∑ᶠ p : ℤ, (binBump (u - p) : ℂ) * ∑ᶠ q : ℤ, (binBump (v - q) : ℂ) *
        (A p q - ∑ c ∈ s, w c * B c p q) := by
  simp only [p2p5l_finsum_binBump_double]
  simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun q _ => ?_
  ring

/-- The bin weights of a finite-support bin series sum to one. -/
private lemma p2p5l_binBump_sum_one (u : ℝ) :
    ∑ p ∈ Finset.Icc (⌊u⌋ - 1) (⌊u⌋ + 2), (binBump (u - p) : ℂ) = 1 := by
  have hR : ∑ p ∈ Finset.Icc (⌊u⌋ - 1) (⌊u⌋ + 2), binBump (u - p) = 1 := by
    have h := finsum_binBump_mul u (fun _ => (1 : ℝ))
    simp only [smul_eq_mul, mul_one] at h
    rw [← h]
    exact finsum_binBump_eq_one u
  exact_mod_cast hR

/-- A constant times the bin weights of a bin series is the constant. -/
private lemma p2p5l_bin_const (u : ℝ) (Y : ℂ) :
    (∑ᶠ p : ℤ, (binBump (u - p) : ℂ) * Y) = Y := by
  have h := p2p5l_finsum_binBump_mul u (fun _ => Y)
  rw [h, ← Finset.sum_mul, p2p5l_binBump_sum_one, one_mul]

/-- The double bin series of a constant is the constant. -/
private lemma p2p5l_bin_const_double (u v : ℝ) (Y : ℂ) :
    (∑ᶠ p : ℤ, (binBump (u - p) : ℂ) * ∑ᶠ q : ℤ, (binBump (v - q) : ℂ) * Y) = Y := by
  simp only [p2p5l_bin_const]

/-- Moving a constant through the double bin series of the parent and the children. -/
private lemma p2p5l_final_algebra (u v : ℝ) (s : Finset ℝ) (w K : ℝ → ℂ) (Aa : ℂ) (C : ℤ → ℤ → ℂ) :
    (∑ᶠ p : ℤ, (binBump (u - p) : ℂ) * ∑ᶠ q : ℤ, (binBump (v - q) : ℂ) * (Aa + C p q)) -
        ∑ c ∈ s, w c * K c =
      ∑ᶠ p : ℤ, (binBump (u - p) : ℂ) * ∑ᶠ q : ℤ, (binBump (v - q) : ℂ) *
        ((Aa - ∑ c ∈ s, w c * K c) + C p q) := by
  have key := p2p5l_finsum_binBump_double_sub u v s w (fun p q => Aa + C p q) (fun c _ _ => K c)
  simp only [p2p5l_bin_const_double] at key
  rw [key]
  apply finsum_congr
  intro p
  congr 1
  apply finsum_congr
  intro q
  congr 1
  ring

/-- `additiveTransitionFun_P2P5_family` (`P2P5.lean`) for the transition function with prefix-value children
(`additivePrefixTransitionFun`, `LastValues.lean`), for every band `j + 1 ≤ m`.

Proof sketch: the proof of `additiveTransitionFun_P2P5_family` without its first step `additiveTransitionFun_later_eq`
(`unfold additivePrefixTransitionFun` instead; `le_of_lt hlast` becomes `hlast`). Source: `06-additive.tex:1389–1434`. -/
theorem additivePrefixTransitionFun_P2P5_family (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (t : TransitionRequest m) (hband : additiveOuterLeadNode hmodel G < t.band)
    (hpres : ¬ labelAbsent_local (additiveTree X G word (additivePrefixData_mk hmodel X G word))
      t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hl : (primaryLead (G.primary r0)).val < t.band.val)
    (hs : t.band.val = flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)))
    (hsl : t.band.val = flagFirstIndex (F.coefficient (primaryLead (G.primary r0))))
    (hlast : t.band.val + 1 ≤ m) (terms : Finset ℝ)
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
    additivePrefixTransitionFun hmodel X G word t hlast terms x =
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
  have hlead : (additiveOuterLeadNode hmodel G).val < t.band.val := hband
  have hl1 : (primaryLead (G.primary r0)).val < t.band.val + 1 := by
    have := hl; omega
  have hsj1 : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < t.band.val + 1 := by
    have := hband; omega
  have hslj1 : flagFirstIndex (F.coefficient (primaryLead (G.primary r0))) < t.band.val + 1 := by
    have := hl; omega
  have hpar := p2p5l_additivePrefixValue_primary_double hmodel X G word t.sign r0 hc t.band.val
    (le_of_lt t.band.isLt) t.prefixValues (additiveCharge hmodel G t.prefixValues) rfl hl hs.le x
  have hchild : ∀ c ∈ terms, additivePrefixValue hmodel X G word t.sign (t.band.val + 1) hlast
      (Fin.snoc t.prefixValues c : Space (t.band.val + 1)) x =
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
    rw [congrFun (additivePrefixValue_primaryLast_eq_p2p5l hmodel X G hc word t.sign (t.band.val + 1) hlast
      (Fin.snoc t.prefixValues c : Space (t.band.val + 1)) hl1 hsj1 hslj1) x]
    rw [p2p5l_additiveCharge_snoc hmodel G t.prefixValues c hlead, p2p5l_sum_largeTermIndex]
    refine Finset.sum_congr rfl fun π hπ => Finset.sum_congr rfl fun γ _ =>
      Finset.sum_congr rfl fun δ _ => ?_
    have hmem : (⟨π, (γ, δ)⟩ : Σ π : ℤ × ℤ × ℕ × ℕ, (Fin π.2.2.1 → Option (Fin m)) × (Fin π.2.2.2 → Option (Fin m)))
        ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues) := by
      unfold largeTermIndex
      exact Finset.mem_sigma.2 ⟨hπ, Finset.mem_univ _⟩
    rw [paramExtract_additiveFormalInner_truncation hmodel X G hc word t.sign
      (additiveCharge hmodel G t.prefixValues) π (logChoiceUnitCount γ) (logChoiceUnitCount δ)
      (t.band.val + 1) t.band.isLt hsj1 hslj1 _ _ (Nn ⟨π, (γ, δ)⟩) ?_ (hNch _ hmem c hc') (fun _ => 0) x hroom₁]
    · ring
    · rw [← hs, ← hsl]
      exact ⟨Nat.le_succ _, Nat.le_succ _⟩
  have hsplit : ∀ p q : ℤ,
      (∑ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
        largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2
            (complexOrdinaryPart x) *
          (flagShiftFrom (additiveChartExtension G) t.band.val
              (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2) x *
            paramExtract (additiveGeomPresentation hmodel X G)
              (additivePrefix_doubleFormalKernel hmodel X G word t.sign (additiveCharge hmodel G t.prefixValues) e.1 r0
                (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) p q)
              (fun _ => 0) t.band.val t.band.isLt.le
              (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le
                (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2)) x)) =
      (∑ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
        largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2
            (complexOrdinaryPart x) *
          (flagShiftFrom (additiveChartExtension G) t.band.val
              (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2) x *
            paramExtract (additiveGeomPresentation hmodel X G)
              (additiveFormalInner hmodel X G r0 word t.sign (additiveCharge hmodel G t.prefixValues) e.1
                (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Nn e))
              (fun _ => 0) t.band.val t.band.isLt.le
              (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le
                (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2)) x)) +
      (∑ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
        largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2
            (complexOrdinaryPart x) *
          (flagShiftFrom (additiveChartExtension G) t.band.val
              (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2) x *
            paramExtract (additiveGeomPresentation hmodel X G)
              (fun y => additivePrefix_doubleFormalKernel hmodel X G word t.sign (additiveCharge hmodel G t.prefixValues)
                  e.1 r0 (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) p q y -
                additiveFormalInner hmodel X G r0 word t.sign (additiveCharge hmodel G t.prefixValues) e.1
                  (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Nn e) y)
              (fun _ => 0) t.band.val t.band.isLt.le
              (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le
                (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2)) x)) := by
    intro p q
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hE := paramExtract_sub_p2p5l (additiveGeomPresentation hmodel X G)
      (additivePrefix_doubleFormalKernel hmodel X G word t.sign (additiveCharge hmodel G t.prefixValues) e.1 r0
        (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) p q)
      (additiveFormalInner hmodel X G r0 word t.sign (additiveCharge hmodel G t.prefixValues) e.1
        (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Nn e))
      (fun _ => 0) t.band.val t.band.isLt.le
      (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le
        (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2)) x
      (analyticAt_doubleFormalKernel_p2p5l hmodel X G word t.sign (additiveCharge hmodel G t.prefixValues) e.1 r0
        (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) p q hroom₀)
      (analyticAt_additiveFormalInner_p2p5l hmodel X G r0 word t.sign (additiveCharge hmodel G t.prefixValues) e.1
        (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Nn e) hroom₀)
    rw [hE]
    ring
  refine Eq.trans ?_ (p2p5l_final_algebra (16 * (outerLeadLog hmodel G x).re)
    (16 * (innerLeadLog G r0 x).re) terms
    (fun c => Complex.exp (-(c : ℂ) * flagScales (additiveChartExtension G) x ⟨t.band.val, t.band.isLt⟩))
    (fun c => ∑ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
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
                (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2)) x))
    (∑ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
      largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2
          (complexOrdinaryPart x) *
        (flagShiftFrom (additiveChartExtension G) t.band.val
            (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2) x *
          paramExtract (additiveGeomPresentation hmodel X G)
            (additiveFormalInner hmodel X G r0 word t.sign (additiveCharge hmodel G t.prefixValues) e.1
              (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Nn e))
            (fun _ => 0) t.band.val t.band.isLt.le
            (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le
              (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2)) x))
    (fun p q => ∑ e ∈ largeTermIndex X word t.sign (additiveCharge hmodel G t.prefixValues),
      largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2
          (complexOrdinaryPart x) *
        (flagShiftFrom (additiveChartExtension G) t.band.val
            (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2) x *
          paramExtract (additiveGeomPresentation hmodel X G)
            (fun y => additivePrefix_doubleFormalKernel hmodel X G word t.sign (additiveCharge hmodel G t.prefixValues)
                e.1 r0 (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) p q y -
              additiveFormalInner hmodel X G r0 word t.sign (additiveCharge hmodel G t.prefixValues) e.1
                (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (Nn e) y)
            (fun _ => 0) t.band.val t.band.isLt.le
            (t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le
              (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G t.prefixValues) e.1 e.2.1 e.2.2)) x)))
  unfold additivePrefixTransitionFun
  rw [hpar]
  congr 1
  · apply finsum_congr
    intro p
    congr 1
    apply finsum_congr
    intro q
    congr 1
    exact hsplit p q
  · exact Finset.sum_congr rfl fun c hc' => by
      rw [hchild c hc']

end Hilbert16.AdditiveA
