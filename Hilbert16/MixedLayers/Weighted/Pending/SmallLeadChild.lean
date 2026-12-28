import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallPreChartBase
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.SmallRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.SmallRoomSubWide
import Hilbert16.MixedLayers.Weighted.Pending.SmallValueAnalytic
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.MixedLayers.Weighted.SmallSlotDefs
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.ExtractSum
import Hilbert16.OneRateLayers.Pending.LayerLeadIndex
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private lemma smallLead_otherExponent_zero {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) {s : FastSlot m} (hs : s.Valid g)
    (hsq : s ≠ .charge) {l : Fin m} (hl : l ≤ g.leadingNode 0) :
    smallSlotExponent g ν s l = 0 := by
  cases s with
  | charge => exact (hsq rfl).elim
  | shift =>
      change smallOmega S * (A.primary (g.primaryIndex 1)).coefficient l = 0
      rw [g.leading_before 1 l (lt_of_le_of_lt hl g.dominant_earlier)]
      simp
  | shiftNode i =>
      have hi : g.leadingNode 1 ≤ i := by
        by_contra h
        apply hs
        simpa [MixedUnbalancedGeometry.clockRow, otherMixedClock] using
          g.leading_before 1 i (lt_of_not_ge h)
      have hrow : (A.primary (g.primaryIndex 1)).coefficient l = 0 :=
        g.leading_before 1 l (lt_of_le_of_lt hl g.dominant_earlier)
      have htri : F.coefficient i l = 0 :=
        F.triangular i l (hl.trans (g.dominant_earlier.le.trans hi))
      change smallOmega S * (A.primary (g.primaryIndex 1)).coefficient l - F.coefficient i l = 0
      rw [g.leading_before 1 l (lt_of_le_of_lt hl g.dominant_earlier), htri]
      simp
  | shiftOrdinary =>
      change smallOmega S * (A.primary (g.primaryIndex 1)).coefficient l = 0
      rw [g.leading_before 1 l (lt_of_le_of_lt hl g.dominant_earlier)]
      simp
  | inverse =>
      have hratio : l ≤ g.ratioNode := hl.trans g.leading_lt_ratio.le
      simp [smallSlotExponent, fastSlotExponent, F.triangular g.ratioNode l hratio]
  | thetaNode c i =>
      have hi : g.leadingNode c ≤ i := by
        by_contra h
        exact hs.1 (by
          simpa [MixedUnbalancedGeometry.clockRow] using
            g.leading_before c i (lt_of_not_ge h))
      have hlead : l ≤ g.leadingNode c := by
        cases c using Fin.cases with
        | zero => exact hl
        | succ c =>
            have hc : c = 0 := Fin.ext (by omega)
            subst c
            exact hl.trans g.dominant_earlier.le
      have htri₁ : F.coefficient (g.leadingNode c) l = 0 := F.triangular _ _ hlead
      have htri₂ : F.coefficient i l = 0 := F.triangular _ _ (hlead.trans hi)
      simp [smallSlotExponent, fastSlotExponent, htri₁, htri₂]
  | thetaOrdinary c =>
      have hlead : l ≤ g.leadingNode c := by
        cases c using Fin.cases with
        | zero => exact hl
        | succ c =>
            have hc : c = 0 := Fin.ext (by omega)
            subst c
            exact hl.trans g.dominant_earlier.le
      simp [smallSlotExponent, fastSlotExponent, F.triangular _ _ hlead]
  | leadInverse c =>
      have hlead : l ≤ g.leadingNode c := by
        cases c using Fin.cases with
        | zero => exact hl
        | succ c =>
            have hc : c = 0 := Fin.ext (by omega)
            subst c
            exact hl.trans g.dominant_earlier.le
      simp [smallSlotExponent, fastSlotExponent, F.triangular _ _ hlead]

private lemma smallLead_chargeExponent {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) :
    smallSlotExponent g ν .charge (g.leadingNode 0) = fastChargeWeight ν * g.leadingCoeff 0 := by
  have hother : g.clockRow 1 (g.leadingNode 0) = 0 := by
    exact g.leading_before 1 (g.leadingNode 0) g.dominant_earlier
  have htri : F.coefficient (g.leadingNode 0) (g.leadingNode 0) = 0 :=
    F.triangular _ _ le_rfl
  change fastChargeWeight ν * g.clockRow 0 (g.leadingNode 0) -
      (smallLeadPower S ν : ℝ) * F.coefficient (g.leadingNode 0) (g.leadingNode 0) -
      ((mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ)) *
        g.clockRow 1 (g.leadingNode 0) = fastChargeWeight ν * g.leadingCoeff 0
  rw [htri, hother]
  simp [MixedUnbalancedGeometry.clockRow, MixedUnbalancedGeometry.leadingCoeff]

private lemma smallLead_exponent_before {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (s : FastSlot m) (hs : s.Valid g)
    {l : Fin m} (hl : l < g.leadingNode 0) : smallSlotExponent g ν s l = 0 := by
  cases s with
  | charge =>
      change fastChargeWeight ν * (A.primary (g.primaryIndex 0)).coefficient l -
          (smallLeadPower S ν : ℝ) * F.coefficient (g.leadingNode 0) l -
          ((mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ)) *
            (A.primary (g.primaryIndex 1)).coefficient l = 0
      rw [g.leading_before 0 l hl, g.leading_before 1 l (lt_trans hl g.dominant_earlier)]
      simp [F.triangular (g.leadingNode 0) l hl.le]
  | _ => exact smallLead_otherExponent_zero g ν hs (by simp) hl.le

private def smallLeadChargeIndex {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) : Fin (Fintype.card (FastSlotIndex g)) :=
  fastSlotEquiv g ⟨.charge, trivial⟩

private lemma smallLead_chargeDecode {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) :
    (fastSlotEquiv g).symm (smallLeadChargeIndex g) = ⟨.charge, trivial⟩ := by
  unfold smallLeadChargeIndex
  exact (fastSlotEquiv g).symm_apply_apply ⟨.charge, trivial⟩

private lemma smallLead_shiftValid {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) : FastSlot.Valid g (.shift : FastSlot m) := by
  simp [FastSlot.Valid]

private lemma smallLead_leadInverseValid {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (c : Fin 2) :
    FastSlot.Valid g (.leadInverse c : FastSlot m) := by
  simp [FastSlot.Valid]

private lemma smallLead_flagFirstIndex_ge {ν : Space m} {j : ℕ} (hj : j ≤ m)
    (hzero : ∀ l : Fin m, l.val < j → ν l = 0) : j ≤ flagFirstIndex ν := by
  by_cases hex : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0
  · rw [flagFirstIndex, dif_pos hex]
    by_contra h
    have hlt : Nat.find hex < j := by omega
    rcases Nat.find_spec hex with ⟨hl, hne⟩
    exact hne (hzero ⟨Nat.find hex, hl⟩ hlt)
  · rw [flagFirstIndex, dif_neg hex]
    exact hj

private lemma smallLead_fastSlotAt_update {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ)
    (w : ℂ) (s : FastSlot m) (hs : s.Valid g) :
    fastSlotAt g (Function.update z (smallLeadChargeIndex g) w) s hs =
      if h : s = .charge then w else fastSlotAt g z s hs := by
  unfold fastSlotAt
  by_cases h : s = .charge
  · subst s
    simp [smallLeadChargeIndex]
  · have hindex : fastSlotEquiv g ⟨s, hs⟩ ≠ smallLeadChargeIndex g := by
      intro he
      apply h
      have hsub := (fastSlotEquiv g).injective he
      exact congrArg Subtype.val hsub
    simp only [dif_neg h]
    change fastSlotEquiv g ⟨s, hs⟩ ≠ fastSlotEquiv g ⟨.charge, trivial⟩ at hindex
    change Function.update z (fastSlotEquiv g ⟨.charge, trivial⟩) w
        (fastSlotEquiv g ⟨s, hs⟩) = z (fastSlotEquiv g ⟨s, hs⟩)
    exact Function.update_of_ne hindex w z

private lemma smallLead_sum_update {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ)
    (w : ℂ) (f : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (hf : f (smallLeadChargeIndex g) = 0) :
    ∑ t, f t * (Function.update z (smallLeadChargeIndex g) w) t = ∑ t, f t * z t := by
  apply Finset.sum_congr rfl
  intro t ht
  by_cases h : t = smallLeadChargeIndex g
  · subst t
    simp [hf]
  · simp [Function.update_of_ne h]

private lemma smallLead_smallTheta_update {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ)
    (w : ℂ) (c : Fin 2) :
    smallTheta g c (Function.update z (smallLeadChargeIndex g) w) = smallTheta g c z := by
  unfold smallTheta
  apply smallLead_sum_update
  rw [smallLead_chargeDecode]
  simp [fastThetaCoeff]

private lemma smallLead_smallInverseRatio_update {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {E : FlagChartExtension D}
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (w : ℂ) (x : ComplexSpace n) :
    smallInverseRatio g E (Function.update z (smallLeadChargeIndex g) w, x) =
      smallInverseRatio g E (z, x) := by
  have hinv : fastSlotEquiv g ⟨FastSlot.inverse, trivial⟩ ≠ smallLeadChargeIndex g := by
    intro he
    have hsub := (fastSlotEquiv g).injective he
    cases hsub
  have hnumq : (fun t => (fastPoleRatio g E).numerator t x) (smallLeadChargeIndex g) = 0 := by
    change fastThetaCoeff g 0 ((fastSlotEquiv g).symm (smallLeadChargeIndex g)).1 = 0
    rw [smallLead_chargeDecode]
    simp [fastThetaCoeff]
  have hdenq : (fun t => (fastPoleRatio g E).denominator t x) (smallLeadChargeIndex g) = 0 := by
    change fastThetaCoeff g (otherMixedClock 0)
      ((fastSlotEquiv g).symm (smallLeadChargeIndex g)).1 = 0
    rw [smallLead_chargeDecode]
    simp [fastThetaCoeff]
  have hinv' : (Function.update z (smallLeadChargeIndex g) w)
      (fastPoleRatio g E).inverseSlot = z (fastPoleRatio g E).inverseSlot := by
    simp [fastPoleRatio, Function.update_of_ne hinv]
  have hnsum : ∑ t, (fastPoleRatio g E).numerator t x *
      (Function.update z (smallLeadChargeIndex g) w) t =
      ∑ t, (fastPoleRatio g E).numerator t x * z t :=
    smallLead_sum_update g z w _ hnumq
  have hdsum : ∑ t, (fastPoleRatio g E).denominator t x *
      (Function.update z (smallLeadChargeIndex g) w) t =
      ∑ t, (fastPoleRatio g E).denominator t x * z t :=
    smallLead_sum_update g z w _ hdenq
  simp only [smallInverseRatio]
  rw [hinv', hnsum, hdsum]

private lemma smallLead_clockPrefactor_update {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (w : ℂ) (l : ℕ) :
    smallClockPrefactor g ν l (Function.update z (smallLeadChargeIndex g) w) =
      smallClockPrefactor g ν l z := by
  unfold smallClockPrefactor
  rw [smallLead_smallTheta_update g z w 0,
    smallLead_smallTheta_update g z w (otherMixedClock 0)]
  rw [smallLead_fastSlotAt_update g z w (.leadInverse 0) (smallLead_leadInverseValid g 0)]
  rw [smallLead_fastSlotAt_update g z w (.leadInverse (otherMixedClock 0))
    (smallLead_leadInverseValid g (otherMixedClock 0))]
  simp

private lemma smallLead_shiftSlot_update {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ)
    (w : ℂ) :
    fastSlotAt g (Function.update z (smallLeadChargeIndex g) w) .shift (smallLead_shiftValid g) =
      fastSlotAt g z .shift (smallLead_shiftValid g) := by
  simpa using smallLead_fastSlotAt_update g z w .shift (smallLead_shiftValid g)

private def smallLead_restValue {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {E : FlagChartExtension D}
    (ε ε' ν : ℝ) (stage : Bool) (p : ℤ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (x : ComplexSpace n)
    (pt : MixedCoefficientPoint S) : ℂ :=
  ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
    smallClockPrefactor g ν l z *
      (if stage then
        mixedSmallFullPolynomial S ν l (fastGevreyDegree ε' p)
          (smallInverseRatio g E (z, x), (fastSlotAt g z .shift (smallLead_shiftValid g), pt))
      else
        smallRetainedSum S ν l (fastCutoff ε p)
          (smallInverseRatio g E (z, x), (fastSlotAt g z .shift (smallLead_shiftValid g), pt)))

private lemma smallLead_baseValueAt_eq_rest_of_mem {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {E : FlagChartExtension D}
    (ε ε' ν : ℝ) (stage : Bool) (p : ℤ)
    [Decidable (ν ∈ smallChargeSet S)]
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (x : ComplexSpace n)
    (pt : MixedCoefficientPoint S) (hν : ν ∈ smallChargeSet S) :
    smallBaseValueAt g E ε ε' ν stage p (z, x) pt =
      smallFreeTerm S ν (fastSlotAt g z .shift (smallLead_shiftValid g)) pt +
        smallChargeFactor g ν z * smallLead_restValue (E := E) g ε ε' ν stage p z x pt := by
  classical
  simp [smallBaseValueAt, hν, smallLead_restValue]

private lemma smallLead_restValue_update {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {E : FlagChartExtension D}
    (ε ε' ν : ℝ) (stage : Bool) (p : ℤ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (w₁ w₂ : ℂ)
    (x : ComplexSpace n) (pt : MixedCoefficientPoint S) :
    smallLead_restValue (E := E) g ε ε' ν stage p (Function.update z (smallLeadChargeIndex g) w₁) x pt =
      smallLead_restValue (E := E) g ε ε' ν stage p (Function.update z (smallLeadChargeIndex g) w₂) x pt := by
  have hratio : smallInverseRatio g E
      (Function.update z (smallLeadChargeIndex g) w₁, x) =
      smallInverseRatio g E (Function.update z (smallLeadChargeIndex g) w₂, x) := by
    rw [smallLead_smallInverseRatio_update g z w₁ x,
      smallLead_smallInverseRatio_update g z w₂ x]
  have hshift : fastSlotAt g (Function.update z (smallLeadChargeIndex g) w₁) .shift (smallLead_shiftValid g) =
      fastSlotAt g (Function.update z (smallLeadChargeIndex g) w₂) .shift (smallLead_shiftValid g) := by
    rw [smallLead_shiftSlot_update, smallLead_shiftSlot_update]
  have hpref (l : ℕ) : smallClockPrefactor g ν l
      (Function.update z (smallLeadChargeIndex g) w₁) =
      smallClockPrefactor g ν l (Function.update z (smallLeadChargeIndex g) w₂) := by
    rw [smallLead_clockPrefactor_update g ν z w₁ l,
      smallLead_clockPrefactor_update g ν z w₂ l]
  unfold smallLead_restValue
  apply Finset.sum_congr rfl
  intro l hl
  rw [hpref l, hratio, hshift]

private lemma smallLead_baseValue_update_charge {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {E : FlagChartExtension D}
    (ε ε' ν : ℝ) (stage : Bool) (p : ℤ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (w : ℂ) (x : ComplexSpace n)
    (pt : MixedCoefficientPoint S) (hν : ν ≠ 0) :
    smallBaseValueAt g E ε ε' ν stage p (Function.update z (smallLeadChargeIndex g) w, x) pt =
      w * smallBaseValueAt g E ε ε' ν stage p
        (Function.update z (smallLeadChargeIndex g) 1, x) pt := by
  classical
  by_cases hset : ν ∈ smallChargeSet S
  · have hfree : smallFreeTerm S ν
        (fastSlotAt g (Function.update z (smallLeadChargeIndex g) w) .shift (smallLead_shiftValid g)) pt = 0 := by
      simp [smallFreeTerm, hν]
    have hfree1 : smallFreeTerm S ν
        (fastSlotAt g (Function.update z (smallLeadChargeIndex g) 1) .shift (smallLead_shiftValid g)) pt = 0 := by
      simp [smallFreeTerm, hν]
    have hcharge : smallChargeFactor g ν (Function.update z (smallLeadChargeIndex g) w) = w := by
      simp [smallChargeFactor, hν, fastSlotAt, smallLeadChargeIndex]
    have hcharge1 : smallChargeFactor g ν
        (Function.update z (smallLeadChargeIndex g) 1) = 1 := by
      simp [smallChargeFactor, hν, fastSlotAt, smallLeadChargeIndex]
    rw [smallLead_baseValueAt_eq_rest_of_mem (E := E) g ε ε' ν stage p
      (Function.update z (smallLeadChargeIndex g) w) x pt hset,
      smallLead_baseValueAt_eq_rest_of_mem (E := E) g ε ε' ν stage p
        (Function.update z (smallLeadChargeIndex g) 1) x pt hset]
    rw [hfree, hfree1, hcharge, hcharge1,
      smallLead_restValue_update (E := E) g ε ε' ν stage p z w 1 x pt]
    simp
  · simp [smallBaseValueAt, hset]

private lemma smallLead_baseValue_update_charge_zero {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {E : FlagChartExtension D}
    (ε ε' : ℝ) (stage : Bool) (p : ℤ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (w₁ w₂ : ℂ)
    (x : ComplexSpace n) (pt : MixedCoefficientPoint S) :
    smallBaseValueAt g E ε ε' 0 stage p (Function.update z (smallLeadChargeIndex g) w₁, x) pt =
      smallBaseValueAt g E ε ε' 0 stage p (Function.update z (smallLeadChargeIndex g) w₂, x) pt := by
  classical
  have hfree : smallFreeTerm S 0
      (fastSlotAt g (Function.update z (smallLeadChargeIndex g) w₁) .shift (smallLead_shiftValid g)) pt =
      smallFreeTerm S 0
        (fastSlotAt g (Function.update z (smallLeadChargeIndex g) w₂) .shift (smallLead_shiftValid g)) pt := by
    rw [smallLead_shiftSlot_update, smallLead_shiftSlot_update]
  have hrest := smallLead_restValue_update (E := E) g ε ε' 0 stage p z w₁ w₂ x pt
  have hset : (0 : ℝ) ∈ smallChargeSet S := by simp [smallChargeSet]
  rw [smallLead_baseValueAt_eq_rest_of_mem (E := E) g ε ε' 0 stage p
      (Function.update z (smallLeadChargeIndex g) w₁) x pt hset,
    smallLead_baseValueAt_eq_rest_of_mem (E := E) g ε ε' 0 stage p
      (Function.update z (smallLeadChargeIndex g) w₂) x pt hset]
  rw [hfree, hrest]
  simp [smallChargeFactor]

private lemma smallLead_smallSlotShift_other {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (v : ℂ × ℂ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (w : ℂ)
    {t : Fin (Fintype.card (FastSlotIndex g))} (ht : t ≠ smallLeadChargeIndex g) :
    smallSlotShift g ν v (Function.update z (smallLeadChargeIndex g) w) t =
      smallSlotShift g ν v z t := by
  let s := (fastSlotEquiv g).symm t
  have hslot : s.1 ≠ .charge := by
    intro h
    apply ht
    have heq : s = ⟨.charge, trivial⟩ := Subtype.ext h
    dsimp [smallLeadChargeIndex]
    calc
      t = fastSlotEquiv g s := by simp [s]
      _ = fastSlotEquiv g ⟨.charge, trivial⟩ := congrArg (fastSlotEquiv g) heq
  have hvec : (Function.update z (smallLeadChargeIndex g) w) t = z t := by
    simp [Function.update_of_ne ht]
  cases hs : s.1 with
  | charge => exact (hslot hs).elim
  | shift => simp [smallSlotShift, s, hs, fastSlotShift, hvec]
  | shiftNode l => simp [smallSlotShift, s, hs, fastSlotShift, hvec]
  | shiftOrdinary =>
      simp only [smallSlotShift, s, hs, fastSlotShift]
      rw [hvec, smallLead_shiftSlot_update]
  | inverse => simp [smallSlotShift, s, hs, fastSlotShift, hvec]
  | thetaNode c l => simp [smallSlotShift, s, hs, fastSlotShift, hvec]
  | thetaOrdinary c =>
      simp only [smallSlotShift, s, hs, fastSlotShift]
      rw [hvec, smallLead_fastSlotAt_update g z w (.leadInverse c)
        (smallLead_leadInverseValid g c)]
      simp [FastSlot.leadInverse]
  | leadInverse c => simp [smallSlotShift, s, hs, fastSlotShift, hvec]

private lemma smallLead_smallValueShift_charge_factor {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {E : FlagChartExtension D}
    (Y : MixedChartData A E) (ε ε' ν : ℝ) (stage : Bool) (p : ℤ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (v : (ℂ × ℂ) × MixedCoefficientPoint S) (hν : ν ≠ 0) :
    smallValueShift g Y ε ε' ν stage p y v = y.1 (smallLeadChargeIndex g) *
      smallValueShift g Y ε ε' ν stage p
        (Function.update y.1 (smallLeadChargeIndex g) 1, y.2) v := by
  classical
  let z := smallSlotShift g ν v.1 y.1
  let z' := smallSlotShift g ν v.1 (Function.update y.1 (smallLeadChargeIndex g) 1)
  have hcoord : z (smallLeadChargeIndex g) = y.1 (smallLeadChargeIndex g) *
      z' (smallLeadChargeIndex g) := by
    have hdecode : (fastSlotEquiv g).symm
        (fastSlotEquiv g ⟨FastSlot.charge, trivial⟩) = ⟨FastSlot.charge, trivial⟩ :=
      (fastSlotEquiv g).symm_apply_apply _
    have hdecodeVal : ((fastSlotEquiv g).symm
        (fastSlotEquiv g ⟨FastSlot.charge, trivial⟩)).1 = FastSlot.charge :=
      congrArg Subtype.val hdecode
    change (smallSlotShift g ν v.1 y.1)
        (fastSlotEquiv g ⟨FastSlot.charge, trivial⟩) =
      y.1 (smallLeadChargeIndex g) *
        (smallSlotShift g ν v.1 (Function.update y.1 (smallLeadChargeIndex g) 1))
          (fastSlotEquiv g ⟨FastSlot.charge, trivial⟩)
    unfold smallSlotShift
    simp only [hdecodeVal]
    simp [fastSlotAt, fastSlotShift, smallLeadChargeIndex]
  have hother : ∀ t, t ≠ smallLeadChargeIndex g → z' t = z t := by
    intro t ht
    dsimp [z, z']
    exact smallLead_smallSlotShift_other g ν v.1 y.1 1 ht
  have hupdate : Function.update z (smallLeadChargeIndex g) 1 =
      Function.update z' (smallLeadChargeIndex g) 1 := by
    funext t
    by_cases ht : t = smallLeadChargeIndex g
    · subst t
      simp
    · simp [Function.update_of_ne ht, hother t ht]
  unfold smallValueShift
  change smallBaseValueAt g E ε ε' ν stage p (z, y.2)
      (fastCoefficientPoint Y y.2 + v.2) = _
  have hself : Function.update z (smallLeadChargeIndex g)
      (z (smallLeadChargeIndex g)) = z := by
    funext t
    by_cases ht : t = smallLeadChargeIndex g
    · subst t
      simp
    · simp [Function.update_of_ne ht]
  have hself' : Function.update z' (smallLeadChargeIndex g)
      (z' (smallLeadChargeIndex g)) = z' := by
    funext t
    by_cases ht : t = smallLeadChargeIndex g
    · subst t
      simp
    · simp [Function.update_of_ne ht]
  have hfac := smallLead_baseValue_update_charge (E := E) g ε ε' ν stage p z
    (z (smallLeadChargeIndex g)) y.2 (fastCoefficientPoint Y y.2 + v.2) hν
  have hfac' := smallLead_baseValue_update_charge (E := E) g ε ε' ν stage p z'
    (z' (smallLeadChargeIndex g)) y.2 (fastCoefficientPoint Y y.2 + v.2) hν
  have hfac0 : smallBaseValueAt g E ε ε' ν stage p (z, y.2)
      (fastCoefficientPoint Y y.2 + v.2) =
      z (smallLeadChargeIndex g) * smallBaseValueAt g E ε ε' ν stage p
        (Function.update z (smallLeadChargeIndex g) 1, y.2)
        (fastCoefficientPoint Y y.2 + v.2) := by
    calc
      _ = smallBaseValueAt g E ε ε' ν stage p
          (Function.update z (smallLeadChargeIndex g) (z (smallLeadChargeIndex g)), y.2)
          (fastCoefficientPoint Y y.2 + v.2) := by
            exact congrArg (fun u => smallBaseValueAt g E ε ε' ν stage p
              (u, y.2) (fastCoefficientPoint Y y.2 + v.2)) hself.symm
      _ = _ := hfac
  have hfac1 : smallBaseValueAt g E ε ε' ν stage p (z', y.2)
      (fastCoefficientPoint Y y.2 + v.2) =
      z' (smallLeadChargeIndex g) * smallBaseValueAt g E ε ε' ν stage p
        (Function.update z' (smallLeadChargeIndex g) 1, y.2)
        (fastCoefficientPoint Y y.2 + v.2) := by
    calc
      _ = smallBaseValueAt g E ε ε' ν stage p
          (Function.update z' (smallLeadChargeIndex g) (z' (smallLeadChargeIndex g)), y.2)
          (fastCoefficientPoint Y y.2 + v.2) := by
            exact congrArg (fun u => smallBaseValueAt g E ε ε' ν stage p
              (u, y.2) (fastCoefficientPoint Y y.2 + v.2)) hself'.symm
      _ = _ := hfac'
  rw [hfac0, hfac1, hupdate, hcoord]
  ring

private lemma smallLead_smallValueShift_zero_independent {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {E : FlagChartExtension D}
    (Y : MixedChartData A E) (ε ε' : ℝ) (stage : Bool) (p : ℤ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (w : ℂ) (v : (ℂ × ℂ) × MixedCoefficientPoint S) :
    smallValueShift g Y ε ε' 0 stage p y v =
      smallValueShift g Y ε ε' 0 stage p
        (Function.update y.1 (smallLeadChargeIndex g) w, y.2) v := by
  classical
  let z := smallSlotShift g 0 v.1 y.1
  let z' := smallSlotShift g 0 v.1 (Function.update y.1 (smallLeadChargeIndex g) w)
  have hother : ∀ t, t ≠ smallLeadChargeIndex g → z' t = z t := by
    intro t ht
    dsimp [z, z']
    exact smallLead_smallSlotShift_other g 0 v.1 y.1 w ht
  have hupdate : Function.update z (smallLeadChargeIndex g) 0 =
      Function.update z' (smallLeadChargeIndex g) 0 := by
    funext t
    by_cases ht : t = smallLeadChargeIndex g
    · subst t
      simp
    · simp [Function.update_of_ne ht, hother t ht]
  have hbase : smallBaseValueAt g E ε ε' 0 stage p (z, y.2)
      (fastCoefficientPoint Y y.2 + v.2) =
      smallBaseValueAt g E ε ε' 0 stage p (z', y.2)
        (fastCoefficientPoint Y y.2 + v.2) := by
    have hleft := smallLead_baseValue_update_charge_zero (E := E) g ε ε' stage p z
      (z (smallLeadChargeIndex g)) 0 y.2 (fastCoefficientPoint Y y.2 + v.2)
    have hright := smallLead_baseValue_update_charge_zero (E := E) g ε ε' stage p z'
      (z' (smallLeadChargeIndex g)) 0 y.2 (fastCoefficientPoint Y y.2 + v.2)
    have hleft' : smallBaseValueAt g E ε ε' 0 stage p (z, y.2)
        (fastCoefficientPoint Y y.2 + v.2) =
        smallBaseValueAt g E ε ε' 0 stage p
          (Function.update z (smallLeadChargeIndex g) 0, y.2)
          (fastCoefficientPoint Y y.2 + v.2) := by
      simpa using hleft
    have hright' : smallBaseValueAt g E ε ε' 0 stage p
        (Function.update z' (smallLeadChargeIndex g) 0, y.2)
        (fastCoefficientPoint Y y.2 + v.2) =
        smallBaseValueAt g E ε ε' 0 stage p (z', y.2)
          (fastCoefficientPoint Y y.2 + v.2) := by
      simpa using hright.symm
    rw [hleft', hright'.symm, hupdate]
  unfold smallValueShift
  change smallBaseValueAt g E ε ε' 0 stage p (z, y.2)
      (fastCoefficientPoint Y y.2 + v.2) = _
  exact hbase

private lemma smallLead_fderiv_const_mul {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (q : ℂ) (f : V → ℂ) (x : V) :
    fderiv ℂ (fun y => q * f y) x = q • fderiv ℂ f x := by
  by_cases hf : DifferentiableAt ℂ f x
  · exact fderiv_const_mul hf q
  · by_cases hq : q = 0
    · subst q
      have hfun : (fun y : V => (0 : ℂ) * f y) = fun _ => (0 : ℂ) := by
        funext y
        simp
      rw [hfun]
      have hconst : fderiv ℂ (fun _ : V => (0 : ℂ)) x = 0 := by
        simpa using congrFun (fderiv_const (0 : ℂ)) x
      rw [hconst]
      have hsmul : (0 : ℂ) • fderiv ℂ f x = (0 : V →L[ℂ] ℂ) :=
        zero_smul ℂ (fderiv ℂ f x : V →L[ℂ] ℂ)
      exact hsmul.symm
    · have hmul : ¬ DifferentiableAt ℂ (fun y => q * f y) x := by
        intro hmul
        apply hf
        have heq : (fun y => q⁻¹ * (q * f y)) = f := by
          funext y
          simp [mul_assoc, hq]
        have hdiff : DifferentiableAt ℂ (fun y => q⁻¹ * (q * f y)) x :=
          hmul.const_mul q⁻¹
        simpa only [heq] using hdiff
      rw [fderiv_zero_of_not_differentiableAt hf,
        fderiv_zero_of_not_differentiableAt hmul]
      have hsmul : q • (0 : V →L[ℂ] ℂ) = (0 : V →L[ℂ] ℂ) :=
        smul_zero (A := V →L[ℂ] ℂ) q
      exact hsmul.symm

private lemma smallLead_mixedOutputJet_const_mul
    (q : ℂ) (f : (ℂ × ℂ) × MixedCoefficientPoint S → ℂ) (word : List (Fin a)) :
    mixedOutputJet C (fun v => q * f v) word =
      fun x => q * mixedOutputJet C f word x := by
  induction word with
  | nil => rfl
  | cons j rest ih =>
      funext x
      change fderiv ℂ (mixedOutputJet C (fun v => q * f v) rest) x
          (mixedDirection (C.layout (Pi.single j 1))) = _
      rw [ih, smallLead_fderiv_const_mul]
      change q * fderiv ℂ (mixedOutputJet C f rest) x
          (mixedDirection (C.layout (Pi.single j 1))) =
        q * fderiv ℂ (mixedOutputJet C f rest) x
          (mixedDirection (C.layout (Pi.single j 1)))
      rfl

private lemma smallLead_smallValue_charge_factor {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {E : FlagChartExtension D}
    (Y : MixedChartData A E) (word : List (Fin a)) (ε ε' ν : ℝ)
    (stage : Bool) (p : ℤ) (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (hν : ν ≠ 0) :
    smallValue g Y word ε ε' ν stage p y = y.1 (smallLeadChargeIndex g) *
      smallValue g Y word ε ε' ν stage p
        (Function.update y.1 (smallLeadChargeIndex g) 1, y.2) := by
  have hfun : (fun v => smallValueShift g Y ε ε' ν stage p y v) =
      (fun v => y.1 (smallLeadChargeIndex g) *
        smallValueShift g Y ε ε' ν stage p
          (Function.update y.1 (smallLeadChargeIndex g) 1, y.2) v) := by
    funext v
    exact smallLead_smallValueShift_charge_factor g Y ε ε' ν stage p y v hν
  unfold smallValue
  change mixedOutputJet C (fun v => smallValueShift g Y ε ε' ν stage p y v) word 0 = _
  calc
    _ = mixedOutputJet C (fun v => y.1 (smallLeadChargeIndex g) *
        smallValueShift g Y ε ε' ν stage p
          (Function.update y.1 (smallLeadChargeIndex g) 1, y.2) v) word 0 :=
          congrArg (fun f => mixedOutputJet C f word 0) hfun
    _ = y.1 (smallLeadChargeIndex g) *
        mixedOutputJet C (smallValueShift g Y ε ε' ν stage p
          (Function.update y.1 (smallLeadChargeIndex g) 1, y.2)) word 0 :=
          congrFun (smallLead_mixedOutputJet_const_mul
            (y.1 (smallLeadChargeIndex g))
            (fun v => smallValueShift g Y ε ε' ν stage p
              (Function.update y.1 (smallLeadChargeIndex g) 1, y.2) v) word) 0

private lemma smallLead_smallValue_zero_independent {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {E : FlagChartExtension D}
    (Y : MixedChartData A E) (word : List (Fin a)) (ε ε' : ℝ)
    (stage : Bool) (p : ℤ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (w : ℂ) :
    smallValue g Y word ε ε' 0 stage p (y.1, y.2) =
      smallValue g Y word ε ε' 0 stage p (Function.update y.1 (smallLeadChargeIndex g) w, y.2) := by
  have hfun : (fun v => smallValueShift g Y ε ε' 0 stage p (y.1, y.2) v) =
      (fun v => smallValueShift g Y ε ε' 0 stage p
        (Function.update y.1 (smallLeadChargeIndex g) w, y.2) v) := by
    funext v
    exact smallLead_smallValueShift_zero_independent g Y ε ε' stage p (y.1, y.2) w v
  unfold smallValue
  change mixedOutputJet C (fun v => smallValueShift g Y ε ε' 0 stage p (y.1, y.2) v) word 0 = _
  exact congrArg (fun f => mixedOutputJet C f word 0) hfun

private lemma smallLead_list_sum_finRange {r : ℕ} (f : Fin r → ℕ) :
    ((List.finRange r).map f).sum = ∑ i, f i := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
      exact congrArg (fun n => f 0 + n) (ih (fun i => f i.succ))

private lemma smallLead_multiIndexList_count {r : ℕ} (β : Fin r → ℕ) (t : Fin r) :
    (multiIndexList β).count t = β t := by
  unfold multiIndexList
  rw [List.count_flatMap]
  simp only [Function.comp_def]
  rw [smallLead_list_sum_finRange]
  rw [Finset.sum_eq_single t (fun s _ hs => ?_)
    (fun ht => absurd (Finset.mem_univ t) ht)]
  · simp [List.count_replicate_self]
  · rw [List.count_replicate]
    simp [beq_iff_eq, hs]

private lemma smallLead_multiIndexList_single {r : ℕ} (t : Fin r) :
    multiIndexList (Pi.single t 1 : Fin r → ℕ) = [t] := by
  have hlen : (multiIndexList (Pi.single t 1 : Fin r → ℕ)).length = 1 := by
    unfold multiIndexList
    rw [List.length_flatMap]
    simp only [List.length_replicate]
    rw [smallLead_list_sum_finRange]
    rw [Finset.sum_eq_single t (fun s _ hs => ?_)
      (fun ht => absurd (Finset.mem_univ t) ht)]
    · simp
    · simp [Pi.single_apply, hs]
  have hcount : (multiIndexList (Pi.single t 1 : Fin r → ℕ)).count t = 1 := by
    rw [smallLead_multiIndexList_count]
    simp
  cases hlist : multiIndexList (Pi.single t 1 : Fin r → ℕ) with
  | nil => simp [hlist] at hlen
  | cons a tail =>
      have htail : tail = [] := by
        have htailLen : tail.length = 0 := by simpa [hlist] using hlen
        cases tail with
        | nil => rfl
        | cons b rest => simp at htailLen
      subst tail
      have hc : (a :: []).count t = 1 := by simpa [hlist] using hcount
      simp [List.count_cons, beq_iff_eq] at hc
      subst a
      rfl

private lemma smallLead_smallTaylorCoeff_zero {p n : ℕ}
    (f : (Fin p → ℂ) × ComplexSpace n → ℂ) (y : (Fin p → ℂ) × ComplexSpace n) :
    smallTaylorCoeff f y (0 : Fin p → ℕ) = f y := by
  have hlist : multiIndexList (0 : Fin p → ℕ) = [] := by
    simp [multiIndexList, List.flatMap_nil]
  unfold smallTaylorCoeff
  rw [hlist]
  simp [iteratedFDeriv_zero_apply]

private lemma smallLead_smallTaylorCoeff_single {p n : ℕ}
    (f : (Fin p → ℂ) × ComplexSpace n → ℂ) (y : (Fin p → ℂ) × ComplexSpace n)
    (t : Fin p) :
    smallTaylorCoeff f y (Pi.single t 1) =
      fderiv ℂ f y ((Pi.single t 1 : Fin p → ℂ), (0 : ComplexSpace n)) := by
  unfold smallTaylorCoeff
  rw [smallLead_multiIndexList_single]
  simp only [List.length_cons, List.length_nil]
  rw [iteratedFDeriv_one_apply]
  have hprod : ∏ x : Fin p, (((Pi.single t 1 : Fin p → ℕ) x).factorial : ℂ) = 1 := by
    apply Fintype.prod_eq_one
    intro x
    by_cases h : x = t <;> simp [Pi.single_apply, h]
  rw [hprod]
  simp

private lemma smallLead_extract_eq_of_unique {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (P : FlagPresentation E) (j : ℕ) (hj : j ≤ m)
    (α : Space j) (x : ComplexSpace (n + k)) (β₀ : Fin P.count → ℕ)
    (hmatch : P.Matches j hj α β₀)
    (hunique : ∀ β, P.Matches j hj α β → β = β₀) :
    P.extract j hj α x =
      smallTaylorCoeff P.value (P.pointAt j x) β₀ * ∏ t, P.shifted j t x ^ β₀ t := by
  classical
  rw [FlagPresentation.extract, finsum_eq_single _ β₀]
  · rw [if_pos hmatch]
  · intro β hβ
    by_cases hm : P.Matches j hj α β
    · exact (hβ (hunique β hm)).elim
    · rw [if_neg hm]

private lemma smallLead_flagShift_split {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (x : ComplexSpace (n + k)) (e : Space m)
    (lead : Fin m) (c : ℝ)
    (hbefore : ∀ l : Fin m, l < lead → e l = 0) (hlead : e lead = c) :
    flagShiftFrom E 0 e x =
      Complex.exp (-(c : ℂ) * flagScales E x lead) *
        flagShiftFrom E (lead.val + 1) e x := by
  let f : Fin m → ℂ := fun l => (e l : ℂ) * flagScales E x l
  have hunion := Finset.sum_filter_not_add_sum_filter (Finset.univ : Finset (Fin m))
    (fun l => lead.val < l.val) f
  have hlow :
      ∑ l ∈ Finset.univ.filter (fun l : Fin m => ¬ lead.val < l.val), f l =
        f lead := by
    apply Finset.sum_eq_single_of_mem lead (by simp)
    intro l hl hne
    have hle : l.val ≤ lead.val := Nat.not_lt.mp (Finset.mem_filter.mp hl).2
    have hlt : l < lead := Fin.lt_iff_val_lt_val.mpr (by omega)
    change (e l : ℂ) * flagScales E x l = 0
    rw [hbefore l hlt]
    simp
  have hhigh :
      ∑ l ∈ Finset.univ.filter (fun l : Fin m => lead.val < l.val), f l =
        ∑ l, if lead.val < l.val then f l else 0 := by
    rw [Finset.sum_filter]
  have hsum :
      ∑ l : Fin m, f l = f lead + ∑ l, if lead.val < l.val then f l else 0 := by
    rw [← hunion, hlow, hhigh]
  have htail :
      (∑ l : Fin m, if lead.val < l.val then f l else 0) =
        ∑ l : Fin m, if lead.val + 1 ≤ l.val then f l else 0 := by
    apply Finset.sum_congr rfl
    intro l hl
    by_cases h : lead.val < l.val
    · have h' : lead.val + 1 ≤ l.val := by omega
      simp [h, h']
    · have h' : ¬ lead.val + 1 ≤ l.val := by omega
      simp [h, h']
  unfold flagShiftFrom
  simp only [Nat.zero_le, if_pos]
  rw [hsum, htail]
  have hExp : -((c : ℂ) * flagScales E x lead +
      ∑ l : Fin m, if lead.val + 1 ≤ l.val then f l else 0) =
      (-(c : ℂ) * flagScales E x lead) +
        -(∑ l : Fin m, if lead.val + 1 ≤ l.val then f l else 0) := by ring
  rw [show f lead = (c : ℂ) * flagScales E x lead by simp [f, hlead], hExp,
    Complex.exp_add]

private lemma smallLead_presExponent_other_zero {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (hν : 0 ≤ ν)
    {t : Fin (Fintype.card (FastSlotIndex g))} (ht : t ≠ smallLeadChargeIndex g)
    {l : Fin m} (hl : l ≤ g.leadingNode 0) :
    (smallBasePres g (fastChartData A) ν hν).exponent t l = 0 := by
  let s := (fastSlotEquiv g).symm t
  have hslot : s.1 ≠ .charge := by
    intro h
    apply ht
    have heq : s = ⟨.charge, trivial⟩ := Subtype.ext h
    dsimp [smallLeadChargeIndex]
    calc
      t = fastSlotEquiv g s := by simp [s]
      _ = fastSlotEquiv g ⟨.charge, trivial⟩ := congrArg (fastSlotEquiv g) heq
  change smallSlotExponent g ν s.1 l = 0
  exact smallLead_otherExponent_zero g ν s.2 hslot hl

private lemma smallLead_presExponent_charge {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (hν : 0 ≤ ν) :
    (smallBasePres g (fastChartData A) ν hν).exponent (smallLeadChargeIndex g)
      (g.leadingNode 0) = fastChargeWeight ν * g.leadingCoeff 0 := by
  change smallSlotExponent g ν
    ((fastSlotEquiv g).symm (smallLeadChargeIndex g)).1 (g.leadingNode 0) = _
  rw [smallLead_chargeDecode]
  exact smallLead_chargeExponent g ν

/-- The leading child: the band-`(i+1)` extraction of the child `c` of the zero prefix, times its exponential, is the charge part of the presentation of the charge `c / A`. Source: `08-mixed.tex:65–95,1157–1183,1216–1222`. -/
theorem smallPreChart_lead_child {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (word : List (Fin a)) :
    ∀ (c : ℝ)
      (hν :
        0 ≤
          weightedCharge (g.leadingNode 0) (g.leadingCoeff 0)
            ((Fin.snoc (0 : Space (g.leadingNode 0).val) c : Space ((g.leadingNode 0).val + 1))))
      (hm : (g.leadingNode 0).val + 1 ≤ m) (p : ℤ),
      ∀
        x ∈
          ((smallBasePres g (fastChartData A)
                    (weightedCharge (g.leadingNode 0) (g.leadingCoeff 0)
                      ((Fin.snoc (0 : Space (g.leadingNode 0).val) c : Space ((g.leadingNode 0).val + 1))))
                    hν).withRoomValue
                (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot
                  (weightedCharge (g.leadingNode 0) (g.leadingCoeff 0)
                    ((Fin.snoc (0 : Space (g.leadingNode 0).val) c : Space ((g.leadingNode 0).val + 1))))
                  false p)
                (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot
                  (weightedCharge (g.leadingNode 0) (g.leadingCoeff 0)
                    ((Fin.snoc (0 : Space (g.leadingNode 0).val) c : Space ((g.leadingNode 0).val + 1))))
                  false p)
                (smallValue g (fastChartData A) word κ.cutoff κ.gevrey
                  (weightedCharge (g.leadingNode 0) (g.leadingCoeff 0)
                    ((Fin.snoc (0 : Space (g.leadingNode 0).val) c : Space ((g.leadingNode 0).val + 1))))
                  false p)
                (AnalyticOnNhd.mono
                  (smallValue_analytic_wide G g I κ word
                    (weightedCharge (g.leadingNode 0) (g.leadingCoeff 0)
                      ((Fin.snoc (0 : Space (g.leadingNode 0).val) c : Space ((g.leadingNode 0).val + 1))))
                    false p)
                  (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot
                    (weightedCharge (g.leadingNode 0) (g.leadingCoeff 0)
                      ((Fin.snoc (0 : Space (g.leadingNode 0).val) c : Space ((g.leadingNode 0).val + 1))))
                    false p))).extractDomain
            ((g.leadingNode 0).val + 1),
        Complex.exp (-Complex.ofReal c * flagScales (fastExtension D) x (g.leadingNode 0)) *
            ((smallBasePres g (fastChartData A)
                      (weightedCharge (g.leadingNode 0) (g.leadingCoeff 0)
                        ((Fin.snoc (0 : Space (g.leadingNode 0).val) c : Space ((g.leadingNode 0).val + 1))))
                      hν).withRoomValue
                  (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot
                    (weightedCharge (g.leadingNode 0) (g.leadingCoeff 0)
                      ((Fin.snoc (0 : Space (g.leadingNode 0).val) c : Space ((g.leadingNode 0).val + 1))))
                    false p)
                  (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot
                    (weightedCharge (g.leadingNode 0) (g.leadingCoeff 0)
                      ((Fin.snoc (0 : Space (g.leadingNode 0).val) c : Space ((g.leadingNode 0).val + 1))))
                    false p)
                  (smallValue g (fastChartData A) word κ.cutoff κ.gevrey
                    (weightedCharge (g.leadingNode 0) (g.leadingCoeff 0)
                      ((Fin.snoc (0 : Space (g.leadingNode 0).val) c : Space ((g.leadingNode 0).val + 1))))
                    false p)
                  (AnalyticOnNhd.mono
                    (smallValue_analytic_wide G g I κ word
                      (weightedCharge (g.leadingNode 0) (g.leadingCoeff 0)
                        ((Fin.snoc (0 : Space (g.leadingNode 0).val) c : Space ((g.leadingNode 0).val + 1))))
                      false p)
                    (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot
                      (weightedCharge (g.leadingNode 0) (g.leadingCoeff 0)
                        ((Fin.snoc (0 : Space (g.leadingNode 0).val) c : Space ((g.leadingNode 0).val + 1))))
                      false p))).extract
              ((g.leadingNode 0).val + 1) hm ((Fin.snoc (0 : Space (g.leadingNode 0).val) c : Space ((g.leadingNode 0).val + 1))) x =
          ((smallBasePres g (fastChartData A)
                    (weightedCharge (g.leadingNode 0) (g.leadingCoeff 0)
                      ((Fin.snoc (0 : Space (g.leadingNode 0).val) c : Space ((g.leadingNode 0).val + 1))))
                    hν).withRoomValue
                (smallPresRoom G g (fastChartData A) κ.cutoff κ.slot
                  (weightedCharge (g.leadingNode 0) (g.leadingCoeff 0)
                    ((Fin.snoc (0 : Space (g.leadingNode 0).val) c : Space ((g.leadingNode 0).val + 1))))
                  false p)
                (smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot
                  (weightedCharge (g.leadingNode 0) (g.leadingCoeff 0)
                    ((Fin.snoc (0 : Space (g.leadingNode 0).val) c : Space ((g.leadingNode 0).val + 1))))
                  false p)
                (smallValue g (fastChartData A) word κ.cutoff κ.gevrey
                  (weightedCharge (g.leadingNode 0) (g.leadingCoeff 0)
                    ((Fin.snoc (0 : Space (g.leadingNode 0).val) c : Space ((g.leadingNode 0).val + 1))))
                  false p)
                (AnalyticOnNhd.mono
                  (smallValue_analytic_wide G g I κ word
                    (weightedCharge (g.leadingNode 0) (g.leadingCoeff 0)
                      ((Fin.snoc (0 : Space (g.leadingNode 0).val) c : Space ((g.leadingNode 0).val + 1))))
                    false p)
                  (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot
                    (weightedCharge (g.leadingNode 0) (g.leadingCoeff 0)
                      ((Fin.snoc (0 : Space (g.leadingNode 0).val) c : Space ((g.leadingNode 0).val + 1))))
                    false p))).chargePart
            x := by
  intro c hν hm p x hx
  classical
  let j := (g.leadingNode 0).val + 1
  let α : Space j := Fin.snoc (0 : Space (g.leadingNode 0).val) c
  let lLead : Fin j := ⟨(g.leadingNode 0).val, by dsimp [j]; omega⟩
  let ν := weightedCharge (g.leadingNode 0) (g.leadingCoeff 0) α
  let P : FlagPresentation (fastExtension D) :=
    { smallBasePres g (fastChartData A) ν hν with
      count := Fintype.card (FastSlotIndex g)
      room := smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν false p
      room_open := smallPresRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν false p
      value := smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν false p
      analytic := AnalyticOnNhd.mono (smallValue_analytic_wide G g I κ word ν false p)
        (smallPresRoom_sub_wide G g (fastChartData A) κ.cutoff κ.slot ν false p) }
  let q : Fin (Fintype.card (FastSlotIndex g)) := smallLeadChargeIndex g
  change Complex.exp (-Complex.ofReal c * flagScales (fastExtension D) x (g.leadingNode 0)) *
      P.extract j hm α x = P.chargePart x
  change x ∈ P.extractDomain j at hx
  have hApos : 0 < g.leadingCoeff 0 := g.leading_pos 0
  have hAne : g.leadingCoeff 0 ≠ 0 := hApos.ne'
  have hαlast : α lLead = c := by
    have hidx : lLead = Fin.last (g.leadingNode 0).val := by
      apply Fin.ext
      rfl
    rw [hidx]
    simp [α]
  have hνeq : ν = c / g.leadingCoeff 0 := by
    unfold ν weightedCharge
    have hlt : (g.leadingNode 0).val < j := by dsimp [j]; omega
    rw [dif_pos hlt]
    have hidx : (⟨(g.leadingNode 0).val, hlt⟩ : Fin j) = lLead := by
      apply Fin.ext
      rfl
    rw [hidx, hαlast]
  have hνzero : ν = 0 ↔ c = 0 := by
    rw [hνeq]
    simp [hAne]
  have hc_nonneg : 0 ≤ c := by
    have hdiv : 0 ≤ c / g.leadingCoeff 0 := by rw [← hνeq]; exact hν
    rw [div_nonneg_iff] at hdiv
    rcases hdiv with ⟨hc, _⟩ | ⟨_, hbad⟩
    · exact hc
    · linarith
  have hchargeExp : P.exponent q (g.leadingNode 0) = if c = 0 then g.leadingCoeff 0 else c := by
    change (smallBasePres g (fastChartData A) ν hν).exponent q (g.leadingNode 0) = _
    rw [smallLead_presExponent_charge]
    by_cases hc : c = 0
    · have hν0 : ν = 0 := hνzero.mpr hc
      simp [hc, hν0, fastChargeWeight]
    · have hνne : ν ≠ 0 := fun h => hc (hνzero.mp h)
      have hmul : ν * g.leadingCoeff 0 = c := by
        rw [hνeq]
        exact div_mul_cancel₀ c hAne
      simp [hc, hνne, fastChargeWeight, hmul]
  have hqdecode : (fastSlotEquiv g).symm q = ⟨.charge, trivial⟩ := by
    change (fastSlotEquiv g).symm (smallLeadChargeIndex g) = ⟨.charge, trivial⟩
    exact smallLead_chargeDecode g
  have hbefore : ∀ t (l : Fin m), l < g.leadingNode 0 → P.exponent t l = 0 := by
    intro t l hl
    by_cases ht : t = q
    · subst t
      change (smallBasePres g (fastChartData A) ν hν).exponent q l = 0
      change smallSlotExponent g ν ((fastSlotEquiv g).symm q).1 l = 0
      rw [hqdecode]
      exact smallLead_exponent_before g ν .charge trivial hl
    · exact smallLead_presExponent_other_zero g ν hν ht hl.le
  have hotherAt : ∀ t, t ≠ q → P.exponent t (g.leadingNode 0) = 0 := by
    intro t ht
    exact smallLead_presExponent_other_zero g ν hν ht le_rfl
  have hchargepos : 0 < P.exponent q (g.leadingNode 0) := by
    by_cases hc : c = 0
    · rw [hchargeExp]
      simp [hc, hApos]
    · have hcpos : 0 < c := lt_of_le_of_ne hc_nonneg (Ne.symm hc)
      rw [hchargeExp]
      simp [hc, hcpos]
  have hex : ∃ l : ℕ, ∃ hl : l < m, P.exponent q ⟨l, hl⟩ ≠ 0 :=
    ⟨(g.leadingNode 0).val, (g.leadingNode 0).isLt, ne_of_gt hchargepos⟩
  have hfirst : flagFirstIndex (P.exponent q) ≤ (g.leadingNode 0).val := by
    rw [flagFirstIndex, dif_pos hex]
    exact Nat.find_min' hex ⟨(g.leadingNode 0).isLt, ne_of_gt hchargepos⟩
  have hqearly : P.Early j q := by
    change flagFirstIndex (P.exponent q) < j
    dsimp [j]
    exact Nat.lt_succ_of_le hfirst
  have hnotEarly : ∀ t, t ≠ q → ¬ P.Early j t := by
    intro t ht hearly
    have hzero : ∀ l : Fin m, l.val < j → P.exponent t l = 0 := by
      intro l hl
      have hleval : l.val ≤ (g.leadingNode 0).val := by dsimp [j] at hl; omega
      have hle : l ≤ g.leadingNode 0 := Fin.le_iff_val_le_val.mpr hleval
      exact smallLead_presExponent_other_zero g ν hν ht hle
    have hge : j ≤ flagFirstIndex (P.exponent t) :=
      smallLead_flagFirstIndex_ge (by dsimp [j]; exact hm) hzero
    exact (not_lt_of_ge hge) hearly
  have hprefix : ∀ l : Fin j, α l = if l = lLead then c else 0 := by
    intro l
    refine Fin.lastCases ?_ (fun i => ?_) l
    · have hlast : Fin.last (g.leadingNode 0).val = lLead := by
        apply Fin.ext
        rfl
      rw [hlast]
      simpa using hαlast
    ·
      have hne : (i.castSucc : Fin j) ≠ lLead := by
        intro heq
        have hval := congrArg Fin.val heq
        simp [lLead] at hval
        omega
      simp [α, Fin.snoc_castSucc, hne]
  let idx : Fin j → Fin m := fun l => ⟨l.val, lt_of_lt_of_le l.isLt hm⟩
  have hidxLead : idx lLead = g.leadingNode 0 := by
    apply Fin.ext
    rfl
  have hpointAtZero (t : Fin P.count) :
      (P.pointAt 0 x).1 t = P.argument t x := by
    simp [FlagPresentation.pointAt, FlagPresentation.Early]
  have hpoint : P.pointAt j x =
      (Function.update (P.pointAt 0 x).1 q 0, (P.pointAt 0 x).2) := by
    apply Prod.ext
    · funext t
      by_cases ht : t = q
      · subst t
        change (if P.Early j q then 0 else P.argument q x) =
          Function.update (P.pointAt 0 x).1 q 0 q
        rw [if_pos hqearly]
        simp
      · have hlate := hnotEarly t ht
        change (if P.Early j t then 0 else P.argument t x) =
          Function.update (P.pointAt 0 x).1 q 0 t
        rw [if_neg hlate, Function.update_of_ne ht]
        exact (hpointAtZero t).symm
    · rfl
  have hsum (β : Fin P.count → ℕ) (hsupp : ∀ t, t ≠ q → β t = 0)
      (l : Fin j) :
      (∑ t, (β t : ℝ) * P.exponent t (idx l)) =
        (β q : ℝ) * P.exponent q (idx l) := by
    rw [Fintype.sum_eq_single q (fun t hne => by simp [hsupp t hne])]
  have hsupport (β : Fin P.count → ℕ) (hmatch : P.Matches j hm α β) :
      ∀ t, t ≠ q → β t = 0 := by
    intro t ht
    exact hmatch.1 t (hnotEarly t ht)
  by_cases hc0 : c = 0
  · have hν0 : ν = 0 := hνzero.mpr hc0
    have hexpA : P.exponent q (g.leadingNode 0) = g.leadingCoeff 0 := by
      rw [hchargeExp]
      simp [hc0]
    have huniq0 : ∀ β, P.Matches j hm α β → β = 0 := by
      intro β hmatch
      have hsupp := hsupport β hmatch
      have hlast := hmatch.2 lLead
      rw [hsum β hsupp lLead, hidxLead] at hlast
      have hαzero : α lLead = 0 := by rw [hprefix]; simp [lLead, hc0]
      rw [hαzero, hexpA] at hlast
      have hβq : (β q : ℝ) = 0 := (mul_eq_zero.mp hlast).resolve_right (by exact_mod_cast hAne)
      have hβqNat : β q = 0 := by exact_mod_cast hβq
      funext t
      by_cases ht : t = q
      · subst t
        exact hβqNat
      · exact hsupp t ht
    have hsupport0 : ∀ t, t ≠ q → (0 : Fin P.count → ℕ) t = 0 := by
      intro t ht
      rfl
    have hmatch0 : P.Matches j hm α (0 : Fin P.count → ℕ) := by
      constructor
      · intro t ht
        simp
      · intro l
        rw [hsum 0 hsupport0 l]
        simp [hprefix, hc0]
    have hextract0 := smallLead_extract_eq_of_unique (A := A) P j hm α x 0 hmatch0 huniq0
    have hvalue : P.value (P.pointAt j x) = P.value (P.pointAt 0 x) := by
      rw [hpoint]
      change smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν false p
          (Function.update (P.pointAt 0 x).1 q 0, (P.pointAt 0 x).2) =
        smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν false p (P.pointAt 0 x)
      rw [hν0]
      exact (smallLead_smallValue_zero_independent g (fastChartData A) word
        κ.cutoff κ.gevrey false p (P.pointAt 0 x) 0).symm
    have hexpzero : Complex.exp (-Complex.ofReal c * flagScales (fastExtension D) x
        (g.leadingNode 0)) = 1 := by simp [hc0]
    calc
      Complex.exp (-Complex.ofReal c * flagScales (fastExtension D) x (g.leadingNode 0)) *
          P.extract j hm α x = P.value (P.pointAt j x) := by
            rw [hexpzero, hextract0]
            simp [smallLead_smallTaylorCoeff_zero]
      _ = P.value (P.pointAt 0 x) := hvalue
      _ = P.chargePart x := rfl
  · have hνne : ν ≠ 0 := fun h => hc0 (hνzero.mp h)
    have hcpos : 0 < c := lt_of_le_of_ne hc_nonneg (Ne.symm hc0)
    let β₀ : Fin P.count → ℕ := Pi.single q 1
    have huniq1 : ∀ β, P.Matches j hm α β → β = β₀ := by
      intro β hmatch
      have hsupp := hsupport β hmatch
      have hlast := hmatch.2 lLead
      rw [hsum β hsupp lLead, hidxLead] at hlast
      have hαc : α lLead = c := by rw [hprefix]; simp [lLead]
      have hexpC : P.exponent q (g.leadingNode 0) = c := by
        rw [hchargeExp]
        simp [hc0]
      rw [hαc, hexpC] at hlast
      have hlast' : (β q : ℝ) * c = 1 * c := by simpa using hlast
      have hβq : (β q : ℝ) = 1 := mul_right_cancel₀ hcpos.ne' hlast'
      have hβqNat : β q = 1 := by exact_mod_cast hβq
      funext t
      by_cases ht : t = q
      · subst t
        change β q = ((Pi.single q (1 : ℕ) : Fin P.count → ℕ) q)
        rw [hβqNat]
        simp [Pi.single_apply]
      · change β t = ((Pi.single q (1 : ℕ) : Fin P.count → ℕ) t)
        rw [hsupp t ht]
        simp [Pi.single_apply, ht]
    have hsupport1 : ∀ t, t ≠ q → β₀ t = 0 := by
      intro t ht
      simp [β₀, Pi.single_apply, ht]
    have hmatch1 : P.Matches j hm α β₀ := by
      constructor
      · intro t ht
        by_cases hq : t = q
        · subst t
          exact (ht hqearly).elim
        · simp [β₀, Pi.single_apply, hq]
      · intro l
        rw [hsum β₀ hsupport1 l]
        by_cases hl : l = lLead
        · subst l
          rw [hidxLead]
          simp [β₀, Pi.single_apply, hprefix, hchargeExp, hc0]
        · have hval : l.val < (g.leadingNode 0).val := by
            have hle : l.val ≤ (g.leadingNode 0).val := by
              have := l.isLt
              dsimp [j] at this
              omega
            have hne : l.val ≠ (g.leadingNode 0).val := by
              intro heq
              exact hl (Fin.ext (by simpa [lLead] using heq))
            omega
          have hidxlt : idx l < g.leadingNode 0 := Fin.lt_iff_val_lt_val.mpr hval
          rw [hbefore q (idx l) hidxlt]
          simp [β₀, Pi.single_apply, hprefix, hl]
    have hextract1 := smallLead_extract_eq_of_unique (A := A) P j hm α x β₀ hmatch1 huniq1
    have hy : P.pointAt j x ∈ P.room := hx.2
    have hyq : (P.pointAt j x).1 q = 0 := by
      simp [FlagPresentation.pointAt, hqearly]
    let y := P.pointAt j x
    let dir : (Fin P.count → ℂ) × ComplexSpace n := (Pi.single q 1, 0)
    let line : ℂ → (Fin P.count → ℂ) × ComplexSpace n := fun s => y + s • dir
    let H : ℂ := smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν false p
      (Function.update y.1 q 1, y.2)
    have hyq' : y.1 q = 0 := by simpa [y] using hyq
    have hlinepoint (s : ℂ) : line s = (Function.update y.1 q s, y.2) := by
      apply Prod.ext
      · funext t
        by_cases ht : t = q
        · subst t
          simp [line, dir, hyq']
        · simp [line, dir, ht, Function.update_of_ne ht]
      · simp [line, dir]
    have hlineval (s : ℂ) : P.value (line s) = s * H := by
      rw [hlinepoint s]
      change smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν false p
        (Function.update y.1 q s, y.2) = s * H
      have hfac := smallLead_smallValue_charge_factor g (fastChartData A) word
        κ.cutoff κ.gevrey ν false p (Function.update y.1 q s, y.2) hνne
      simpa [q, H, Function.update_idem] using hfac
    have hdiff : DifferentiableAt ℂ P.value y := (P.analytic y hy).differentiableAt
    let L : ℂ →L[ℂ] ((Fin P.count → ℂ) × ComplexSpace n) :=
      ContinuousLinearMap.toSpanSingleton ℂ dir
    have hlineHas : HasFDerivAt line L 0 := by
      simpa [line, L, ContinuousLinearMap.toSpanSingleton_apply] using
        (L.hasFDerivAt).const_add y
    have hvalHas : HasFDerivAt P.value (fderiv ℂ P.value y) (line 0) := by
      simpa [line] using hdiff.hasFDerivAt
    have hcomp : HasFDerivAt (fun s => P.value (line s))
        ((fderiv ℂ P.value y).comp L) 0 := by
      simpa [Function.comp_def] using
        (HasFDerivAt.comp (g := P.value) (f := line) (x := (0 : ℂ)) hvalHas hlineHas)
    have hformula : deriv (fun s => P.value (line s)) 0 = fderiv ℂ P.value y dir := by
      rw [deriv, hcomp.fderiv]
      simp [L, dir]
    have hderivH : deriv (fun s => P.value (line s)) 0 = H := by
      rw [show (fun s => P.value (line s)) = (fun s => s * H) from funext hlineval]
      simpa [smul_eq_mul] using (deriv_smul_const (x := (0 : ℂ)) differentiableAt_id H)
    have hcoeff : smallTaylorCoeff P.value y β₀ = H := by
      change smallTaylorCoeff P.value y (Pi.single q 1) = H
      rw [smallLead_smallTaylorCoeff_single]
      calc
        fderiv ℂ P.value y dir = deriv (fun s => P.value (line s)) 0 := hformula.symm
        _ = H := hderivH
    have hExtraction : P.extract j hm α x = H * P.shifted j q x := by
      rw [hextract1, hcoeff]
      simp [β₀, Pi.single_apply]
    have hqbefore : ∀ l : Fin m, l < g.leadingNode 0 → P.exponent q l = 0 := hbefore q
    have hqlead : P.exponent q (g.leadingNode 0) = c := by
      rw [hchargeExp]
      simp [hc0]
    have hsplit := smallLead_flagShift_split (A := A) (E := fastExtension D) x (P.exponent q)
      (g.leadingNode 0) c hqbefore hqlead
    have hshiftArg : Complex.exp (-Complex.ofReal c * flagScales (fastExtension D) x
        (g.leadingNode 0)) * P.shifted j q x = P.argument q x := by
      change Complex.exp (-(c : ℂ) * flagScales (fastExtension D) x (g.leadingNode 0)) *
          (flagShiftFrom (fastExtension D) j (P.exponent q) x * P.factor q (complexOrdinaryPart x)) =
        flagShiftFrom (fastExtension D) 0 (P.exponent q) x * P.factor q (complexOrdinaryPart x)
      dsimp [j]
      calc
        _ = (Complex.exp (-(c : ℂ) * flagScales (fastExtension D) x (g.leadingNode 0)) *
            flagShiftFrom (fastExtension D) j (P.exponent q) x) *
              P.factor q (complexOrdinaryPart x) := by ring
        _ = flagShiftFrom (fastExtension D) 0 (P.exponent q) x *
              P.factor q (complexOrdinaryPart x) := by rw [← hsplit]
    have hupdatePoint : Function.update y.1 q 1 =
        Function.update (P.pointAt 0 x).1 q 1 := by
      rw [show y = P.pointAt j x by rfl, hpoint]
      funext t
      by_cases ht : t = q
      · subst t
        simp
      · simp [Function.update_of_ne ht]
    have harg0 : (P.pointAt 0 x).1 q = P.argument q x := by
      simp [FlagPresentation.pointAt, FlagPresentation.Early]
    have hpt2 : (P.pointAt 0 x).2 = y.2 := rfl
    have hactual : P.value (P.pointAt 0 x) = P.argument q x * H := by
      change smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν false p
        (P.pointAt 0 x) = P.argument q x * H
      have hfac := smallLead_smallValue_charge_factor g (fastChartData A) word
        κ.cutoff κ.gevrey ν false p (P.pointAt 0 x) hνne
      simpa [q, H, harg0, hpt2, ← hupdatePoint, Function.update_idem] using hfac
    calc
      Complex.exp (-Complex.ofReal c * flagScales (fastExtension D) x (g.leadingNode 0)) *
          P.extract j hm α x =
        Complex.exp (-Complex.ofReal c * flagScales (fastExtension D) x (g.leadingNode 0)) *
          (H * P.shifted j q x) := by rw [hExtraction]
      _ = P.argument q x * H := by rw [← hshiftArg]; ring
      _ = P.value (P.pointAt 0 x) := by rw [← hactual]
      _ = P.chargePart x := rfl

end Hilbert16.MixedLayers
