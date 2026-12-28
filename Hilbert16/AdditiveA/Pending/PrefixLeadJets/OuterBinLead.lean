import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.BoundedPrefactorPoint
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.ExtractNoEarly
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.GeomExponentLead
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.InvClockPoint
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.LargePrefactorPoint
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.OuterBins
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.PrefactorShiftLead
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.ShiftSplit
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.SmallArgsPoint
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
/-! # The outer anchor bins right after the outer leading node -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- If no coordinate below `j` has a nonzero exponent, the first index is at least `j`. -/
private theorem outerBinLead_le_flagFirstIndex (ν : Space m) {j : ℕ} (hj : j ≤ m)
    (h : ∀ (l : ℕ) (hl : l < m), l < j → ν ⟨l, hl⟩ = 0) : j ≤ flagFirstIndex ν := by
  classical
  unfold flagFirstIndex
  split_ifs with hex
  · obtain ⟨hlm, hne⟩ := Nat.find_spec hex
    exact le_of_not_gt fun hlt => hne (h _ hlm hlt)
  · exact hj

/-- A shift vanishing below the node `i` and equal to `c` at `i` vanishes below `i`. -/
private theorem outerBinLead_zero_below (ν : Space m) (i : Fin m) (c : ℝ)
    (hν : ∀ v : Fin m, v ≤ i → ν v = if v = i then c else 0) :
    ∀ l : Fin m, l < i → ν l = 0 :=
  fun l hl => by rw [hν l hl.le, if_neg (ne_of_lt hl)]

/-- A shift that vanishes below the node `i` and equals `c` at `i` restricts to `Fin.snoc 0 c`
on the first `i + 1` coordinates. -/
private theorem outerBinLead_restrict (i : Fin m) (hi : i.val + 1 ≤ m) (ν : Space m) (c : ℝ)
    (hν : ∀ v : Fin m, v ≤ i → ν v = if v = i then c else 0) :
    restrictSpacePrefix (i.val + 1) hi ν = (Fin.snoc (0 : Space i.val) c : Space (i.val + 1)) := by
  funext u
  have him : i.val < m := by omega
  refine Fin.lastCases ?_ (fun u' => ?_) u
  · simp only [restrictSpacePrefix, Fin.val_last, Fin.snoc_last]
    simpa using hν i le_rfl
  · simp only [restrictSpacePrefix, Fin.snoc_castSucc, Fin.val_castSucc, Pi.zero_apply]
    have hlt : u'.val < i.val := u'.isLt
    have hle : (⟨u'.val, lt_trans u'.isLt him⟩ : Fin m) ≤ i := by
      rw [Fin.le_def]
      exact le_of_lt hlt
    have hne : (⟨u'.val, lt_trans u'.isLt him⟩ : Fin m) ≠ i := by
      intro h
      have h' : u'.val = i.val := congrArg Fin.val h
      omega
    rw [hν _ hle, if_neg hne]

/-- A difference of a prefix with a zero prefix vanishes exactly when the last coordinates agree
and the first coordinates vanish. -/
private theorem outerBinLead_sub_snoc_eq_zero (i : ℕ) (α : Space i) (c c' : ℝ) :
    (Fin.snoc α c : Space (i + 1)) - (Fin.snoc (0 : Space i) c' : Space (i + 1)) = 0 ↔
      α = 0 ∧ c = c' := by
  constructor
  · intro h
    refine ⟨funext fun u => ?_, ?_⟩
    · have hu := congrFun h (Fin.castSucc u)
      simpa [Fin.snoc_castSucc] using hu
    · have hl := congrFun h (Fin.last i)
      simpa [Fin.snoc_last, sub_eq_zero] using hl
  · rintro ⟨rfl, rfl⟩
    funext u
    refine Fin.lastCases ?_ (fun u => ?_) u <;> simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- The prefix of the child band, minus the restricted shift, vanishes exactly on the condition
`α = 0 ∧ c = c'` when the shift vanishes below the outer lead node and equals `c'` at it. -/
private theorem outerBinLead_prefix_iff (i : Fin m) (hi : i.val + 1 ≤ m) (α : Space i.val)
    (c : ℝ) (ν : Space m) (c' : ℝ)
    (hν : ∀ v : Fin m, v ≤ i → ν v = if v = i then c' else 0) :
    (Fin.snoc α c : Space (i.val + 1)) - restrictSpacePrefix (i.val + 1) hi ν = 0 ↔
      α = 0 ∧ c = c' := by
  rw [outerBinLead_restrict i hi ν c' hν]
  exact outerBinLead_sub_snoc_eq_zero i.val α c c'

/-- No small argument of the geometric presentation is extracted at the band right after the
outer lead node. -/
private theorem outerBinLead_not_early (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (hj : (additiveOuterLeadNode hmodel G).val + 1 ≤ m) :
    ∀ t : Fin (additiveGeomPresentation hmodel X G).count,
      ¬ (additiveGeomPresentation hmodel X G).Early ((additiveOuterLeadNode hmodel G).val + 1) t := by
  intro t ht
  have hle : (additiveOuterLeadNode hmodel G).val + 1 ≤
      flagFirstIndex (additiveGeomExponent hmodel X G t) := by
    refine outerBinLead_le_flagFirstIndex _ hj ?_
    intro l hl hlt
    refine additiveGeomExponent_eq_zero_of_le_lead hmodel X G t ?_
    rw [Fin.le_def]
    show l ≤ (additiveOuterLeadNode hmodel G).val
    omega
  exact absurd ht (not_lt.2 hle)

/-- A shift monomial whose exponent vanishes below the node `i` and equals `c` at `i` gives
`exp (-c Z_i)` times the shift from `i + 1` on equal to the full shift. -/
private theorem outerBinLead_shift_split (E : FlagChartExtension D) (i : Fin m) (c : ℝ)
    (ν : Space m) (x : ComplexSpace (n + k)) (hν : ∀ l : Fin m, l < i → ν l = 0)
    (hνi : ν i = c) :
    Complex.exp (-(c : ℂ) * flagScales E x i) * flagShiftFrom E (i.val + 1) ν x =
      flagShiftFrom E 0 ν x := by
  rw [flagShiftFrom_zero_eq_exp_mul_succ E i ν hν x, hνi]

/-- A parameterized extraction at a band with no early argument, at a prefix other than zero,
vanishes. -/
private theorem outerBinLead_pe_zero {E : FlagChartExtension D} (P : FlagPresentation E)
    (f : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) → ℂ) (qFn : ComplexSpace (n + k) → ℂ)
    (j : ℕ) (hj : j ≤ m) (α : Space j) (x : ComplexSpace (n + k))
    (hearly : ∀ t, ¬ P.Early j t) (hα : α ≠ 0) :
    paramExtract P f qFn j hj α x = 0 := by
  rw [paramExtract_eq_of_not_early P f qFn j hj α x hearly, if_neg hα]

/-- Unfolding of the outer bin term for an ordinary inner clock. -/
private theorem outerBinLead_term_ordinary (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (sign : Bool) (j : ℕ) (hj : j ≤ m) (α : Space j) (p : ℤ)
    {v : BoundedOrdinaryInput D.ordinaryDomain} (hc : G.clockExpression 0 = .ordinary v)
    (x : ComplexSpace (n + k)) :
    additiveOuterBinTerm hmodel X G word sign j hj α p x =
      ∑ π ∈ X.prefactors word sign (additiveCharge hmodel G α),
        ∑ δ : Fin π.2.2.2 → Option (Fin m),
          flagShiftFrom (additiveChartExtension G) j
              (boundedPrefactorShift hmodel X G (additiveCharge hmodel G α) π.2.1 δ) x *
            boundedPrefactorOrd hmodel X G (additiveCharge hmodel G α) π.2.1 δ
              (complexOrdinaryPart x) *
            paramExtract (additiveGeomPresentation hmodel X G)
              (fun y => boundedFringePrefactorUnit hmodel X G π (logChoiceUnitCount δ)
                  (y.1, y.2.2) *
                ∑ jQ ∈ Finset.range (binOrderOuter X G word sign (additiveCharge hmodel G α) p),
                  X.fringe word sign (additiveCharge hmodel G α) π jQ (binAnchor p)
                    (chartClock0Ord G y.2.2) (additiveSmallArgs hmodel X G (y.1, y.2.2))
                    (chartBoundedOrd G y.2.2) * invClockQ hmodel X G (y.1, y.2.2) ^ jQ)
              (fun _ => 0) j hj
              (α - restrictSpacePrefix j hj
                (boundedPrefactorShift hmodel X G (additiveCharge hmodel G α) π.2.1 δ)) x := by
  unfold additiveOuterBinTerm
  rw [hc]

/-- Unfolding of the outer bin term for a primary inner clock. -/
private theorem outerBinLead_term_primary (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (sign : Bool) (j : ℕ) (hj : j ≤ m) (α : Space j) (p : ℤ)
    {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (x : ComplexSpace (n + k)) :
    additiveOuterBinTerm hmodel X G word sign j hj α p x =
      ∑ π ∈ X.prefactors word sign (additiveCharge hmodel G α),
        ∑ γ : Fin π.2.2.1 → Option (Fin m), ∑ δ : Fin π.2.2.2 → Option (Fin m),
          flagShiftFrom (additiveChartExtension G) j
              (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) π γ δ) x *
            largePrefactorOrd hmodel X G r0 (additiveCharge hmodel G α) π γ δ
              (complexOrdinaryPart x) *
            paramExtract (additiveGeomPresentation hmodel X G)
              (fun y => largePrefactorUnit hmodel X G r0 π (logChoiceUnitCount γ)
                  (logChoiceUnitCount δ) (y.1, y.2.2) *
                ∑ jQ ∈ Finset.range (binOrderOuter X G word sign (additiveCharge hmodel G α) p),
                  X.fringe word sign (additiveCharge hmodel G α) π jQ (binAnchor p) y.2.1
                    (additiveSmallArgs hmodel X G (y.1, y.2.2)) (chartBoundedOrd G y.2.2) *
                    invClockQ hmodel X G (y.1, y.2.2) ^ jQ)
              (chartClock0Val G) j hj
              (α - restrictSpacePrefix j hj
                (largePrefactorShift hmodel X G r0 (additiveCharge hmodel G α) π γ δ)) x := by
  unfold additiveOuterBinTerm
  rw [hc]

/-- At a geometric point with vanishing prefix difference, the bounded extraction is the
prefactor unit times the fringe sum at the geometric point. -/
private theorem outerBinLead_pe_bounded (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (δ : Fin π.2.2.2 → Option (Fin m)) (p : ℤ)
    (j : ℕ) (hj : j ≤ m) (α' : Space j) (hα : α' = 0) (x : ComplexSpace (n + k))
    (hearly : ∀ t, ¬ (additiveGeomPresentation hmodel X G).Early j t) :
    paramExtract (additiveGeomPresentation hmodel X G)
      (fun y => boundedFringePrefactorUnit hmodel X G π (logChoiceUnitCount δ) (y.1, y.2.2) *
        ∑ jQ ∈ Finset.range (binOrderOuter X G word sign n' p),
          X.fringe word sign n' π jQ (binAnchor p) (chartClock0Ord G y.2.2)
            (additiveSmallArgs hmodel X G (y.1, y.2.2)) (chartBoundedOrd G y.2.2) *
            invClockQ hmodel X G (y.1, y.2.2) ^ jQ)
      (fun _ => 0) j hj α' x =
      boundedFringePrefactorUnit hmodel X G π (logChoiceUnitCount δ)
          (additiveGeomPoint hmodel X G x) *
        ∑ jQ ∈ Finset.range (binOrderOuter X G word sign n' p),
          X.fringe word sign n' π jQ (binAnchor p) (chartClock0Ord G (complexOrdinaryPart x))
            (additiveSmallArgs hmodel X G (additiveGeomPoint hmodel X G x))
            (chartBoundedOrd G (complexOrdinaryPart x)) *
          invClockQ hmodel X G (additiveGeomPoint hmodel X G x) ^ jQ := by
  rw [paramExtract_eq_of_not_early (additiveGeomPresentation hmodel X G) _ _ j hj α' x hearly,
    if_pos hα]
  rfl

/-- At a geometric point with vanishing prefix difference, the large extraction is the
prefactor unit times the fringe sum at the geometric point. -/
private theorem outerBinLead_pe_large (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (sign : Bool) (n' : ℕ) (r0 : Fin G.primaryCount) (π : ℤ × ℤ × ℕ × ℕ)
    (γ : Fin π.2.2.1 → Option (Fin m)) (δ : Fin π.2.2.2 → Option (Fin m)) (p : ℤ)
    (j : ℕ) (hj : j ≤ m) (α' : Space j) (hα : α' = 0) (x : ComplexSpace (n + k))
    (hearly : ∀ t, ¬ (additiveGeomPresentation hmodel X G).Early j t) :
    paramExtract (additiveGeomPresentation hmodel X G)
      (fun y => largePrefactorUnit hmodel X G r0 π (logChoiceUnitCount γ)
          (logChoiceUnitCount δ) (y.1, y.2.2) *
        ∑ jQ ∈ Finset.range (binOrderOuter X G word sign n' p),
          X.fringe word sign n' π jQ (binAnchor p) y.2.1
            (additiveSmallArgs hmodel X G (y.1, y.2.2)) (chartBoundedOrd G y.2.2) *
            invClockQ hmodel X G (y.1, y.2.2) ^ jQ)
      (chartClock0Val G) j hj α' x =
      largePrefactorUnit hmodel X G r0 π (logChoiceUnitCount γ) (logChoiceUnitCount δ)
          (additiveGeomPoint hmodel X G x) *
        ∑ jQ ∈ Finset.range (binOrderOuter X G word sign n' p),
          X.fringe word sign n' π jQ (binAnchor p) (chartClock0Val G x)
            (additiveSmallArgs hmodel X G (additiveGeomPoint hmodel X G x))
            (chartBoundedOrd G (complexOrdinaryPart x)) *
          invClockQ hmodel X G (additiveGeomPoint hmodel X G x) ^ jQ := by
  rw [paramExtract_eq_of_not_early (additiveGeomPresentation hmodel X G) _ _ j hj α' x hearly,
    if_pos hα]
  rfl

/-- Off the condition `α = 0 ∧ c = n' A₀`, every summand of the ordinary-band sum vanishes, because
the prefix difference at the band right after the lead node is nonzero. -/
private theorem outerBinLead_zero_ordinary (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (sign : Bool) (hj : (additiveOuterLeadNode hmodel G).val + 1 ≤ m)
    (α : Space (additiveOuterLeadNode hmodel G).val) (c : ℝ) (n' : ℕ)
    (hcond : ¬(α = 0 ∧ c = (n' : ℝ) * additiveOuterLeadCoeff hmodel G)) (p : ℤ)
    (x : ComplexSpace (n + k)) :
    Complex.exp (-(c : ℂ) * flagScales (additiveChartExtension G) x
        (additiveOuterLeadNode hmodel G)) *
        ∑ π ∈ X.prefactors word sign n', ∑ δ : Fin π.2.2.2 → Option (Fin m),
          flagShiftFrom (additiveChartExtension G) ((additiveOuterLeadNode hmodel G).val + 1)
              (boundedPrefactorShift hmodel X G n' π.2.1 δ) x *
            boundedPrefactorOrd hmodel X G n' π.2.1 δ (complexOrdinaryPart x) *
            paramExtract (additiveGeomPresentation hmodel X G)
              (fun y => boundedFringePrefactorUnit hmodel X G π (logChoiceUnitCount δ)
                  (y.1, y.2.2) *
                ∑ jQ ∈ Finset.range (binOrderOuter X G word sign n' p),
                  X.fringe word sign n' π jQ (binAnchor p) (chartClock0Ord G y.2.2)
                    (additiveSmallArgs hmodel X G (y.1, y.2.2)) (chartBoundedOrd G y.2.2) *
                    invClockQ hmodel X G (y.1, y.2.2) ^ jQ)
              (fun _ => 0) ((additiveOuterLeadNode hmodel G).val + 1) hj
              ((Fin.snoc α c : Space ((additiveOuterLeadNode hmodel G).val + 1)) -
                restrictSpacePrefix ((additiveOuterLeadNode hmodel G).val + 1) hj
                  (boundedPrefactorShift hmodel X G n' π.2.1 δ)) x = 0 := by
  rw [mul_eq_zero]
  right
  refine Finset.sum_eq_zero (fun π _ => Finset.sum_eq_zero (fun δ _ => ?_))
  have hne : (Fin.snoc α c : Space ((additiveOuterLeadNode hmodel G).val + 1)) -
      restrictSpacePrefix ((additiveOuterLeadNode hmodel G).val + 1) hj
        (boundedPrefactorShift hmodel X G n' π.2.1 δ) ≠ 0 := fun h =>
    hcond ((outerBinLead_prefix_iff (additiveOuterLeadNode hmodel G) hj α c
      (boundedPrefactorShift hmodel X G n' π.2.1 δ) ((n' : ℝ) * additiveOuterLeadCoeff hmodel G)
      (fun v hv => (prefactorShift_le_lead hmodel X G n' hv).1 π.2.1 π.2.2.2 δ)).1 h)
  rw [outerBinLead_pe_zero _ _ _ _ _ _ _ (outerBinLead_not_early hmodel X G hj) hne, mul_zero]

/-- Off the condition `α = 0 ∧ c = n' A₀`, every summand of the primary-band sum vanishes. -/
private theorem outerBinLead_zero_primary (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (sign : Bool) {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (hj : (additiveOuterLeadNode hmodel G).val + 1 ≤ m)
    (α : Space (additiveOuterLeadNode hmodel G).val) (c : ℝ) (n' : ℕ)
    (hcond : ¬(α = 0 ∧ c = (n' : ℝ) * additiveOuterLeadCoeff hmodel G)) (p : ℤ)
    (x : ComplexSpace (n + k)) :
    Complex.exp (-(c : ℂ) * flagScales (additiveChartExtension G) x
        (additiveOuterLeadNode hmodel G)) *
        ∑ π ∈ X.prefactors word sign n', ∑ γ : Fin π.2.2.1 → Option (Fin m),
          ∑ δ : Fin π.2.2.2 → Option (Fin m),
            flagShiftFrom (additiveChartExtension G) ((additiveOuterLeadNode hmodel G).val + 1)
                (largePrefactorShift hmodel X G r0 n' π γ δ) x *
              largePrefactorOrd hmodel X G r0 n' π γ δ (complexOrdinaryPart x) *
              paramExtract (additiveGeomPresentation hmodel X G)
                (fun y => largePrefactorUnit hmodel X G r0 π (logChoiceUnitCount γ)
                    (logChoiceUnitCount δ) (y.1, y.2.2) *
                  ∑ jQ ∈ Finset.range (binOrderOuter X G word sign n' p),
                    X.fringe word sign n' π jQ (binAnchor p) y.2.1
                      (additiveSmallArgs hmodel X G (y.1, y.2.2)) (chartBoundedOrd G y.2.2) *
                      invClockQ hmodel X G (y.1, y.2.2) ^ jQ)
                (chartClock0Val G) ((additiveOuterLeadNode hmodel G).val + 1) hj
                ((Fin.snoc α c : Space ((additiveOuterLeadNode hmodel G).val + 1)) -
                  restrictSpacePrefix ((additiveOuterLeadNode hmodel G).val + 1) hj
                    (largePrefactorShift hmodel X G r0 n' π γ δ)) x = 0 := by
  rw [mul_eq_zero]
  right
  refine Finset.sum_eq_zero (fun π _ => Finset.sum_eq_zero (fun γ _ =>
    Finset.sum_eq_zero (fun δ _ => ?_)))
  have hne : (Fin.snoc α c : Space ((additiveOuterLeadNode hmodel G).val + 1)) -
      restrictSpacePrefix ((additiveOuterLeadNode hmodel G).val + 1) hj
        (largePrefactorShift hmodel X G r0 n' π γ δ) ≠ 0 := fun h =>
    hcond ((outerBinLead_prefix_iff (additiveOuterLeadNode hmodel G) hj α c
      (largePrefactorShift hmodel X G r0 n' π γ δ) ((n' : ℝ) * additiveOuterLeadCoeff hmodel G)
      (fun v hv => (prefactorShift_le_lead hmodel X G n' hv).2 r0 hc π γ δ)).1 h)
  rw [outerBinLead_pe_zero _ _ _ _ _ _ _ (outerBinLead_not_early hmodel X G hj) hne, mul_zero]

/-- On the condition `α = 0 ∧ c = n' A₀` in the ordinary case, the ordinary-band sum is the
charge-`n'` term of the finite charge expansion. -/
private theorem outerBinLead_core_ordinary (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (sign : Bool) {v : BoundedOrdinaryInput D.ordinaryDomain}
    (hc : G.clockExpression 0 = .ordinary v)
    (hj : (additiveOuterLeadNode hmodel G).val + 1 ≤ m)
    (α : Space (additiveOuterLeadNode hmodel G).val) (c : ℝ) (n' : ℕ)
    (hcn : c = (n' : ℝ) * additiveOuterLeadCoeff hmodel G) (p : ℤ) (x : ComplexSpace (n + k))
    (hQne : chartClock1Val G x ≠ 0)
    (hQlog : Complex.log (chartClock1Val G x) = outerLeadLog hmodel G x +
      Complex.log (1 + additiveThetaQ hmodel G (additiveGeomPoint hmodel X G x)))
    (hα : α = 0) :
    Complex.exp (-(c : ℂ) * flagScales (additiveChartExtension G) x
        (additiveOuterLeadNode hmodel G)) *
        ∑ π ∈ X.prefactors word sign n', ∑ δ : Fin π.2.2.2 → Option (Fin m),
          flagShiftFrom (additiveChartExtension G) ((additiveOuterLeadNode hmodel G).val + 1)
              (boundedPrefactorShift hmodel X G n' π.2.1 δ) x *
            boundedPrefactorOrd hmodel X G n' π.2.1 δ (complexOrdinaryPart x) *
            paramExtract (additiveGeomPresentation hmodel X G)
              (fun y => boundedFringePrefactorUnit hmodel X G π (logChoiceUnitCount δ)
                  (y.1, y.2.2) *
                ∑ jQ ∈ Finset.range (binOrderOuter X G word sign n' p),
                  X.fringe word sign n' π jQ (binAnchor p) (chartClock0Ord G y.2.2)
                    (additiveSmallArgs hmodel X G (y.1, y.2.2)) (chartBoundedOrd G y.2.2) *
                    invClockQ hmodel X G (y.1, y.2.2) ^ jQ)
              (fun _ => 0) ((additiveOuterLeadNode hmodel G).val + 1) hj
              ((Fin.snoc α c : Space ((additiveOuterLeadNode hmodel G).val + 1)) -
                restrictSpacePrefix ((additiveOuterLeadNode hmodel G).val + 1) hj
                  (boundedPrefactorShift hmodel X G n' π.2.1 δ)) x =
      Complex.exp (-((n' : ℕ) : ℂ) * (chartClock1Val G x - chartClock0Val G x)) *
        chargeFringeTerm X.denominator (X.prefactors word sign n') (X.fringe word sign n')
          (binOrderOuter X G word sign n' p) (binAnchor p) (chartClock0Val G x)
          (chartClock1Val G x) (chartBoundedOrd G (complexOrdinaryPart x)) := by
  have hqOrd : ∀ r0, G.clockExpression 0 = .primary r0 → chartClock0Val G x ≠ 0 ∧
      Complex.log (chartClock0Val G x) = innerLeadLog G r0 x +
        Complex.log (1 + additiveThetaInner G (additiveGeomPoint hmodel X G x)) :=
    fun r0 hr => by
      rw [hc] at hr
      cases hr
  have hsmall := additiveSmallArgs_geomPoint hmodel X G x hQne hQlog hqOrd
  have hinv := invClockQ_geomPoint hmodel X G x
  have hGs : ∀ π : ℤ × ℤ × ℕ × ℕ,
      (∑ jQ ∈ Finset.range (binOrderOuter X G word sign n' p),
        X.fringe word sign n' π jQ (binAnchor p) (chartClock0Ord G (complexOrdinaryPart x))
          (additiveSmallArgs hmodel X G (additiveGeomPoint hmodel X G x))
          (chartBoundedOrd G (complexOrdinaryPart x)) *
          invClockQ hmodel X G (additiveGeomPoint hmodel X G x) ^ jQ) =
      ∑ jQ ∈ Finset.range (binOrderOuter X G word sign n' p),
        X.fringe word sign n' π jQ (binAnchor p) (chartClock0Val G x)
          (chargeArguments X.denominator (chartClock0Val G x) (chartClock1Val G x))
          (chartBoundedOrd G (complexOrdinaryPart x)) * (chartClock1Val G x)⁻¹ ^ jQ := by
    intro π
    rw [hsmall, hinv, ← chartClock0Val_ordinary G hc x]
  rw [chargeFringeTerm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun π _ => ?_)
  have hB := boundedPrefactor_sum_geomPoint hmodel X G hc n' π x hQne hQlog
  rw [← mul_assoc, ← hB, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun δ _ => ?_)
  have hνi : boundedPrefactorShift hmodel X G n' π.2.1 δ (additiveOuterLeadNode hmodel G) = c := by
    rw [(prefactorShift_le_lead hmodel X G n' (le_refl (additiveOuterLeadNode hmodel G))).1
      π.2.1 π.2.2.2 δ, if_pos rfl]
    exact hcn.symm
  have hS := outerBinLead_shift_split (additiveChartExtension G)
    (additiveOuterLeadNode hmodel G) c (boundedPrefactorShift hmodel X G n' π.2.1 δ) x
    (outerBinLead_zero_below _ _ _
      (fun v hv => (prefactorShift_le_lead hmodel X G n' hv).1 π.2.1 π.2.2.2 δ)) hνi
  have hα' := (outerBinLead_prefix_iff (additiveOuterLeadNode hmodel G) hj α c
      (boundedPrefactorShift hmodel X G n' π.2.1 δ) ((n' : ℝ) * additiveOuterLeadCoeff hmodel G)
      (fun v hv => (prefactorShift_le_lead hmodel X G n' hv).1 π.2.1 π.2.2.2 δ)).2 ⟨hα, hcn⟩
  rw [outerBinLead_pe_bounded hmodel X G word sign n' π δ p _ hj _ hα' x
    (outerBinLead_not_early hmodel X G hj), hGs π, ← hS]
  ring

/-- On the condition `α = 0 ∧ c = n' A₀` in the primary case, the primary-band sum is the
charge-`n'` term of the finite charge expansion. -/
private theorem outerBinLead_core_primary (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (sign : Bool) {r0 : Fin G.primaryCount} (hc : G.clockExpression 0 = .primary r0)
    (hj : (additiveOuterLeadNode hmodel G).val + 1 ≤ m)
    (α : Space (additiveOuterLeadNode hmodel G).val) (c : ℝ) (n' : ℕ)
    (hcn : c = (n' : ℝ) * additiveOuterLeadCoeff hmodel G) (p : ℤ) (x : ComplexSpace (n + k))
    (hQne : chartClock1Val G x ≠ 0)
    (hQlog : Complex.log (chartClock1Val G x) = outerLeadLog hmodel G x +
      Complex.log (1 + additiveThetaQ hmodel G (additiveGeomPoint hmodel X G x)))
    (hq : ∀ r0, G.clockExpression 0 = .primary r0 → chartClock0Val G x ≠ 0 ∧
      Complex.log (chartClock0Val G x) = innerLeadLog G r0 x +
        Complex.log (1 + additiveThetaInner G (additiveGeomPoint hmodel X G x)))
    (hα : α = 0) :
    Complex.exp (-(c : ℂ) * flagScales (additiveChartExtension G) x
        (additiveOuterLeadNode hmodel G)) *
        ∑ π ∈ X.prefactors word sign n', ∑ γ : Fin π.2.2.1 → Option (Fin m),
          ∑ δ : Fin π.2.2.2 → Option (Fin m),
            flagShiftFrom (additiveChartExtension G) ((additiveOuterLeadNode hmodel G).val + 1)
                (largePrefactorShift hmodel X G r0 n' π γ δ) x *
              largePrefactorOrd hmodel X G r0 n' π γ δ (complexOrdinaryPart x) *
              paramExtract (additiveGeomPresentation hmodel X G)
                (fun y => largePrefactorUnit hmodel X G r0 π (logChoiceUnitCount γ)
                    (logChoiceUnitCount δ) (y.1, y.2.2) *
                  ∑ jQ ∈ Finset.range (binOrderOuter X G word sign n' p),
                    X.fringe word sign n' π jQ (binAnchor p) y.2.1
                      (additiveSmallArgs hmodel X G (y.1, y.2.2)) (chartBoundedOrd G y.2.2) *
                      invClockQ hmodel X G (y.1, y.2.2) ^ jQ)
                (chartClock0Val G) ((additiveOuterLeadNode hmodel G).val + 1) hj
                ((Fin.snoc α c : Space ((additiveOuterLeadNode hmodel G).val + 1)) -
                  restrictSpacePrefix ((additiveOuterLeadNode hmodel G).val + 1) hj
                    (largePrefactorShift hmodel X G r0 n' π γ δ)) x =
      Complex.exp (-((n' : ℕ) : ℂ) * (chartClock1Val G x - chartClock0Val G x)) *
        chargeFringeTerm X.denominator (X.prefactors word sign n') (X.fringe word sign n')
          (binOrderOuter X G word sign n' p) (binAnchor p) (chartClock0Val G x)
          (chartClock1Val G x) (chartBoundedOrd G (complexOrdinaryPart x)) := by
  have hqne : chartClock0Val G x ≠ 0 := (hq r0 hc).1
  have hqlog := (hq r0 hc).2
  have hsmall := additiveSmallArgs_geomPoint hmodel X G x hQne hQlog hq
  have hinv := invClockQ_geomPoint hmodel X G x
  have hGs : ∀ π : ℤ × ℤ × ℕ × ℕ,
      (∑ jQ ∈ Finset.range (binOrderOuter X G word sign n' p),
        X.fringe word sign n' π jQ (binAnchor p) (chartClock0Val G x)
          (additiveSmallArgs hmodel X G (additiveGeomPoint hmodel X G x))
          (chartBoundedOrd G (complexOrdinaryPart x)) *
          invClockQ hmodel X G (additiveGeomPoint hmodel X G x) ^ jQ) =
      ∑ jQ ∈ Finset.range (binOrderOuter X G word sign n' p),
        X.fringe word sign n' π jQ (binAnchor p) (chartClock0Val G x)
          (chargeArguments X.denominator (chartClock0Val G x) (chartClock1Val G x))
          (chartBoundedOrd G (complexOrdinaryPart x)) * (chartClock1Val G x)⁻¹ ^ jQ := by
    intro π
    rw [hsmall, hinv]
  rw [chargeFringeTerm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun π _ => ?_)
  have hB := largePrefactor_sum_geomPoint hmodel X G hc n' π x hQne hQlog hqne hqlog
  rw [← mul_assoc, ← hB, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun γ _ => ?_)
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun δ _ => ?_)
  have hνi : largePrefactorShift hmodel X G r0 n' π γ δ (additiveOuterLeadNode hmodel G) = c := by
    rw [(prefactorShift_le_lead hmodel X G n' (le_refl (additiveOuterLeadNode hmodel G))).2
      r0 hc π γ δ, if_pos rfl]
    exact hcn.symm
  have hS := outerBinLead_shift_split (additiveChartExtension G)
    (additiveOuterLeadNode hmodel G) c (largePrefactorShift hmodel X G r0 n' π γ δ) x
    (outerBinLead_zero_below _ _ _
      (fun v hv => (prefactorShift_le_lead hmodel X G n' hv).2 r0 hc π γ δ)) hνi
  have hα' := (outerBinLead_prefix_iff (additiveOuterLeadNode hmodel G) hj α c
      (largePrefactorShift hmodel X G r0 n' π γ δ) ((n' : ℝ) * additiveOuterLeadCoeff hmodel G)
      (fun v hv => (prefactorShift_le_lead hmodel X G n' hv).2 r0 hc π γ δ)).2 ⟨hα, hcn⟩
  rw [outerBinLead_pe_large hmodel X G word sign n' r0 π γ δ p _ hj _ hα' x
    (outerBinLead_not_early hmodel X G hj), hGs π, ← hS]
  ring

/-- At the band right after the outer leading node `i`, the outer anchor bin `p` of the prefix
value at the child `(α, c)`, times the extracted exponential `exp (-c Z_i)`, is the charge-`n'`
term `exp (-n'(Q - q))` of the finite charge expansion at the frozen anchor `binAnchor p` and the
bin order `binOrderOuter … n' p`, when `α = 0` and `c = n' A₀` (`n'` the charge of the child), and
`0` otherwise; under the branch identities of the clock logarithms.

Proof sketch: `subst hji`; unfold `additiveOuterBinTerm` (`OuterBins.lean`) and `cases` on
`G.clockExpression 0` (rewrite `hq` there). No argument is extracted at band `i + 1`: each
exponent vanishes at the nodes `≤ i` (`additiveGeomExponent_eq_zero_of_le_lead`,
`GeomExponentLead.lean`), so its `flagFirstIndex` is `> i` (`flagFirstIndex`, `Nat.find`), and
`paramExtract_eq_of_not_early` (`ExtractNoEarly.lean`) applies; its point is `additiveGeomPoint`
(`OuterBins.lean`, `rfl` on the pair `(y.1, y.2.2)`). By `prefactorShift_le_lead`
(`PrefactorShiftLead.lean`) `restrictSpacePrefix (i+1) _ νp = Fin.snoc 0 (n' A₀)` for every
`(π, γ, δ)`, so `Fin.snoc α c - restrictSpacePrefix … = 0 ↔ α = 0 ∧ c = n' A₀`
(`Fin.snoc_castSucc`, `Fin.snoc_last`, `funext`); off this condition every summand is `0`
(`Finset.sum_eq_zero`). On it, `exp (-c Z_i) * flagShiftFrom E (i+1) νp x = flagShiftFrom E 0 νp x`
(`flagShiftFrom_zero_eq_exp_mul_succ`, `ShiftSplit.lean`, with `νp i = n' A₀ = c`); rewrite the
small arguments and `invClockQ` at the point by `additiveSmallArgs_geomPoint` and
`invClockQ_geomPoint`, and for an ordinary inner clock `chartClock0Ord G (complexOrdinaryPart x) =
chartClock0Val G x` (`chartClock0Val_ordinary`). Pull the `γ, δ`-independent fringe polynomial out
(`Finset.sum_mul`) and use `largePrefactor_sum_geomPoint` resp. `boundedPrefactor_sum_geomPoint`;
the sum over `π` is `chargeFringeTerm` (`ChargeData.lean`, `Finset.mul_sum`).
Source: `06-additive.tex:1173–1196,1279–1312`. -/
theorem additiveOuterBinTerm_lead (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (sign : Bool) {j : Fin m} (hji : j = additiveOuterLeadNode hmodel G) (hj : j.val + 1 ≤ m)
    (α : Space j.val) (c : ℝ) (p : ℤ) (x : ComplexSpace (n + k))
    (hQne : chartClock1Val G x ≠ 0)
    (hQlog : Complex.log (chartClock1Val G x) = outerLeadLog hmodel G x +
      Complex.log (1 + additiveThetaQ hmodel G (additiveGeomPoint hmodel X G x)))
    (hq : ∀ r0, G.clockExpression 0 = .primary r0 → chartClock0Val G x ≠ 0 ∧
      Complex.log (chartClock0Val G x) = innerLeadLog G r0 x +
        Complex.log (1 + additiveThetaInner G (additiveGeomPoint hmodel X G x))) :
    Complex.exp (-(c : ℂ) * flagScales (additiveChartExtension G) x j) *
        additiveOuterBinTerm hmodel X G word sign (j.val + 1) hj (Fin.snoc α c : Space (j.val + 1)) p x =
      if α = 0 ∧ c = (additiveCharge hmodel G (Fin.snoc α c : Space (j.val + 1)) : ℝ) *
          additiveOuterLeadCoeff hmodel G then
        Complex.exp (-((additiveCharge hmodel G (Fin.snoc α c : Space (j.val + 1)) : ℕ) : ℂ) *
            (chartClock1Val G x - chartClock0Val G x)) *
          chargeFringeTerm X.denominator
            (X.prefactors word sign (additiveCharge hmodel G (Fin.snoc α c : Space (j.val + 1))))
            (X.fringe word sign (additiveCharge hmodel G (Fin.snoc α c : Space (j.val + 1))))
            (binOrderOuter X G word sign (additiveCharge hmodel G (Fin.snoc α c : Space (j.val + 1))) p)
            (binAnchor p) (chartClock0Val G x) (chartClock1Val G x)
            (chartBoundedOrd G (complexOrdinaryPart x))
      else 0 := by
  subst hji
  cases hc : G.clockExpression 0 with
  | ordinary v =>
    rw [outerBinLead_term_ordinary hmodel X G word sign _ hj _ p hc x]
    split_ifs with hcond
    · exact outerBinLead_core_ordinary hmodel X G word sign hc hj α c _ hcond.2 p x hQne hQlog
        hcond.1
    · exact outerBinLead_zero_ordinary hmodel X G word sign hj α c _ hcond p x
  | primary r0 =>
    rw [outerBinLead_term_primary hmodel X G word sign _ hj _ p hc x]
    split_ifs with hcond
    · exact outerBinLead_core_primary hmodel X G word sign hc hj α c _ hcond.2 p x hQne hQlog hq
        hcond.1
    · exact outerBinLead_zero_primary hmodel X G word sign hc hj α c _ hcond p x

end Hilbert16.AdditiveA
