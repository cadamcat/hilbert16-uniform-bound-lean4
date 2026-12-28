import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartArray
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartStateArray
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedDetuningSubstitution
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChart
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputDetuningSubstitution
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.FastValueAnalytic
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastExponentBefore
import Hilbert16.MixedLayers.Weighted.Pending.FastRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.FastRoomSubWide
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
import Hilbert16.Retest.PrefixSupport
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

set_option maxHeartbeats 1000000

private theorem mixedOutputJet_const_mul (word : List (Fin a))
    (f : (ℂ × ℂ) × MixedCoefficientPoint S → ℂ) (c : ℂ) :
    ∀ z, mixedOutputJet C (fun z => c * f z) word z = c * mixedOutputJet C f word z := by
  induction word with
  | nil => intro z; rfl
  | cons j word ih =>
      intro z
      simp only [mixedOutputJet]
      rw [show mixedOutputJet C (fun z => c * f z) word =
          fun z => c * mixedOutputJet C f word z from funext ih]
      have hfun : (fun z => c * mixedOutputJet C f word z) =
          c • mixedOutputJet C f word := by
        funext z
        simp [smul_eq_mul]
      rw [hfun, fderiv_const_smul_field]
      simp [smul_eq_mul]

private theorem mixedOutputJet_const_zero (word : List (Fin a))
    (z : (ℂ × ℂ) × MixedCoefficientPoint S) :
    mixedOutputJet C (fun _ => (0 : ℂ)) word z = 0 := by
  induction word generalizing z with
  | nil => rfl
  | cons j word ih =>
      simp only [mixedOutputJet]
      have hfun : mixedOutputJet C (fun _ => (0 : ℂ)) word = fun _ => 0 := by
        funext x
        exact ih x
      rw [hfun]
      simp

private def fastLeadChargeSlot {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) : Fin (Fintype.card (FastSlotIndex g)) :=
  fastSlotEquiv g ⟨.charge, by simp [FastSlot.Valid]⟩

private theorem fastLeadChargeSlot_kind
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1) :
    ((fastSlotEquiv g).symm (fastLeadChargeSlot g)).1 = .charge := by
  unfold fastLeadChargeSlot
  exact congrArg Subtype.val ((fastSlotEquiv g).symm_apply_apply
    (⟨.charge, by simp [FastSlot.Valid]⟩ : FastSlotIndex g))

private theorem fastPoleRatio_value_eq_of_eq_except_charge
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    {E : FlagChartExtension D}
    {z z' : Fin (Fintype.card (FastSlotIndex g)) → ℂ}
    (hz : ∀ t, t ≠ fastLeadChargeSlot g → z t = z' t)
    (w : ComplexSpace n) :
    (fastPoleRatio g E).value (z, w) = (fastPoleRatio g E).value (z', w) := by
  classical
  let t₀ := fastLeadChargeSlot g
  have hnum : ∀ w, (fastPoleRatio g E).numerator t₀ w = 0 := by
    intro w
    change fastThetaCoeff g 1 ((fastSlotEquiv g).symm t₀).1 = 0
    rw [show ((fastSlotEquiv g).symm t₀).1 = .charge by
      simpa [t₀] using fastLeadChargeSlot_kind g]
    simp [fastThetaCoeff]
  have hden : ∀ w, (fastPoleRatio g E).denominator t₀ w = 0 := by
    intro w
    change fastThetaCoeff g (otherMixedClock 1) ((fastSlotEquiv g).symm t₀).1 = 0
    rw [show ((fastSlotEquiv g).symm t₀).1 = .charge by
      simpa [t₀] using fastLeadChargeSlot_kind g]
    simp [fastThetaCoeff]
  have hinv : (fastPoleRatio g E).inverseSlot ≠ t₀ := by
    intro heq
    change fastSlotEquiv g ⟨.inverse, trivial⟩ =
      fastSlotEquiv g ⟨.charge, by simp [FastSlot.Valid]⟩ at heq
    have hmap : fastSlotEquiv g ⟨.inverse, trivial⟩ =
        fastSlotEquiv g ⟨.charge, by simp [FastSlot.Valid]⟩ := heq
    have hs := (fastSlotEquiv g).injective hmap
    have hkind : FastSlot.inverse = FastSlot.charge := congrArg Subtype.val hs
    cases hkind
  have hsum : ∀ (f : Fin (Fintype.card (FastSlotIndex g)) → ComplexSpace n → ℂ),
      f t₀ w = 0 → (∑ t, f t w * z t) = ∑ t, f t w * z' t := by
    intro f hf
    apply Finset.sum_congr rfl
    intro t ht
    by_cases ht₀ : t = t₀
    · subst t
      simp [hf]
    · rw [hz t ht₀]
  have hInvCoord : z (fastPoleRatio g E).inverseSlot =
      z' (fastPoleRatio g E).inverseSlot := hz _ hinv
  unfold RationalPoleRatio.value
  simp only [Prod.fst, Prod.snd]
  rw [hsum _ (hnum w), hsum _ (hden w), hInvCoord]

private theorem fastLDValue_eq_of_eq_except_charge
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    {z z' : Fin (Fintype.card (FastSlotIndex g)) → ℂ}
    (hz : ∀ t, t ≠ fastLeadChargeSlot g → z t = z' t) :
    fastLDValue g z = fastLDValue g z' := by
  classical
  let t₀ := fastLeadChargeSlot g
  unfold fastLDValue
  apply Finset.sum_congr rfl
  intro s hs
  by_cases hst : fastSlotEquiv g s = t₀
  · have hsEq : s = ⟨.charge, by simp [FastSlot.Valid]⟩ :=
      (fastSlotEquiv g).injective (by simpa [t₀, fastLeadChargeSlot] using hst)
    have hsKind : s.1 = .charge := congrArg Subtype.val hsEq
    simp [hsKind]
  · rw [hz (fastSlotEquiv g s) (by simpa [t₀] using hst)]

private theorem fastSlotEquiv_ne_charge_of_kind
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (s : FastSlotIndex g) (hs : s.1 ≠ .charge) :
    fastSlotEquiv g s ≠ fastLeadChargeSlot g := by
  intro heq
  have hsEq : s = ⟨.charge, by simp [FastSlot.Valid]⟩ :=
    (fastSlotEquiv g).injective (by simpa [fastLeadChargeSlot] using heq)
  exact hs (congrArg Subtype.val hsEq)

private theorem fastSlotAt_shift_eq_of_eq_except_charge
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    {z z' : Fin (Fintype.card (FastSlotIndex g)) → ℂ}
    (hz : ∀ t, t ≠ fastLeadChargeSlot g → z t = z' t) :
    fastSlotAt g z .shift trivial = fastSlotAt g z' .shift trivial := by
  apply hz
  exact fastSlotEquiv_ne_charge_of_kind g ⟨.shift, trivial⟩ (by simp)

private theorem fastSlotAt_charge_eq
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    fastSlotAt g z .charge trivial = z (fastLeadChargeSlot g) := rfl

private theorem fastBaseValueAt_charge_positive_homogeneous
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    {ν : ℝ} {M : ℕ} (hν : (M : ℝ) = ν) (hM : 0 < M) (p : ℤ)
    {z z' : Fin (Fintype.card (FastSlotIndex g)) → ℂ}
    {w : ComplexSpace n} {pt : MixedCoefficientPoint S} {q : ℂ}
    (hz : ∀ t, t ≠ fastLeadChargeSlot g → z t = z' t)
    (hcharge : z (fastLeadChargeSlot g) = q * z' (fastLeadChargeSlot g)) :
    fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν false p (z, w) pt =
      q * fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν false p (z', w) pt := by
  classical
  let hnat : ∃ j : ℕ, (j : ℝ) = ν := ⟨M, hν⟩
  have hchoose : (Classical.choose hnat : ℕ) = M := by
    have hcast : ((Classical.choose hnat : ℕ) : ℝ) = (M : ℝ) := by
      calc
        ((Classical.choose hnat : ℕ) : ℝ) = ν := Classical.choose_spec hnat
        _ = (M : ℝ) := hν.symm
    exact_mod_cast hcast
  have hratio := fastPoleRatio_value_eq_of_eq_except_charge (E := fastExtension D) g hz w
  have hLD := fastLDValue_eq_of_eq_except_charge g hz
  have hshift := fastSlotAt_shift_eq_of_eq_except_charge g hz
  have hq : fastSlotAt g z .charge trivial = q * fastSlotAt g z' .charge trivial := by
    simpa only [fastSlotAt_charge_eq] using hcharge
  simp only [fastBaseValueAt, dif_pos hnat, if_false, hchoose]
  rw [hratio, hshift, hLD, hq]
  simp [fastChargeTerm, hM.ne']
  ring

private theorem fastBaseValueAt_charge_zero_independent
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    {ν : ℝ} (hν : ν = 0) (p : ℤ)
    {z z' : Fin (Fintype.card (FastSlotIndex g)) → ℂ}
    {w : ComplexSpace n} {pt : MixedCoefficientPoint S}
    (hz : ∀ t, t ≠ fastLeadChargeSlot g → z t = z' t) :
    fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν false p (z, w) pt =
      fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν false p (z', w) pt := by
  classical
  let hnat : ∃ j : ℕ, (j : ℝ) = ν := ⟨0, by simpa using hν.symm⟩
  have hchoose : (Classical.choose hnat : ℕ) = 0 := by
    have hcast : ((Classical.choose hnat : ℕ) : ℝ) = (0 : ℝ) := by
      calc
        ((Classical.choose hnat : ℕ) : ℝ) = ν := Classical.choose_spec hnat
        _ = 0 := hν
    exact_mod_cast hcast
  have hratio := fastPoleRatio_value_eq_of_eq_except_charge (E := fastExtension D) g hz w
  have hLD := fastLDValue_eq_of_eq_except_charge g hz
  have hshift := fastSlotAt_shift_eq_of_eq_except_charge g hz
  simp only [fastBaseValueAt, dif_pos hnat, if_false, hchoose]
  rw [hratio, hshift, hLD]
  simp [fastChargeTerm]

private theorem fastLeadClockNode_le
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (c : Fin 2) : g.leadingNode 1 ≤ g.leadingNode c := by
  fin_cases c
  · exact le_of_lt (by simpa [otherMixedClock] using g.dominant_earlier)
  · exact le_rfl

private theorem fastSlotExponent_zero_through_lead
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    {ω ν : ℝ} (s : FastSlotIndex g) (l : Fin m)
    (hle : l ≤ g.leadingNode 1)
    (hcharge : s.1 ≠ .charge) : fastSlotExponent g ω ν s.1 l = 0 := by
  rcases s with ⟨s, hs⟩
  have h10 : g.leadingNode 1 < g.leadingNode 0 := by
    simpa [otherMixedClock] using g.dominant_earlier
  cases s with
  | charge => exact (hcharge rfl).elim
  | shift =>
      have hl0 : l < g.leadingNode 0 := lt_of_le_of_lt hle h10
      have hr : g.clockRow 0 l = 0 := by
        simp [MixedUnbalancedGeometry.clockRow, otherMixedClock, g.leading_before 0 l hl0]
      simp [fastSlotExponent, Pi.smul_apply, smul_eq_mul, hr, otherMixedClock]
  | shiftNode q =>
      have hrow : g.clockRow 0 q ≠ 0 := by
        change g.clockRow (otherMixedClock 1) q ≠ 0 at hs
        simpa [otherMixedClock] using hs
      have hq0 : g.leadingNode 0 ≤ q := by
        by_contra hnot
        have hlt : q < g.leadingNode 0 := lt_of_not_ge hnot
        exact hrow (by simpa [MixedUnbalancedGeometry.clockRow] using g.leading_before 0 q hlt)
      have hl0 : l < g.leadingNode 0 := lt_of_le_of_lt hle h10
      have hr : g.clockRow 0 l = 0 := by
        simp [MixedUnbalancedGeometry.clockRow, otherMixedClock, g.leading_before 0 l hl0]
      have htri : F.coefficient q l = 0 := F.triangular q l (hle.trans (h10.le.trans hq0))
      simp [fastSlotExponent, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, hr, htri, otherMixedClock]
  | shiftOrdinary =>
      have hl0 : l < g.leadingNode 0 := lt_of_le_of_lt hle h10
      have hr : g.clockRow 0 l = 0 := by
        simp [MixedUnbalancedGeometry.clockRow, otherMixedClock, g.leading_before 0 l hl0]
      simp [fastSlotExponent, Pi.smul_apply, smul_eq_mul, hr, otherMixedClock]
  | inverse =>
      have htri : F.coefficient g.ratioNode l = 0 :=
        F.triangular g.ratioNode l (hle.trans g.leading_lt_ratio.le)
      simp [fastSlotExponent, htri]

  | thetaNode c q =>
      have hrow : g.clockRow c q ≠ 0 := hs.1
      have hqc : g.leadingNode c ≤ q := by
        by_contra hnot
        have hlt : q < g.leadingNode c := lt_of_not_ge hnot
        exact hrow (by simpa [MixedUnbalancedGeometry.clockRow] using g.leading_before c q hlt)
      have hnode := fastLeadClockNode_le g c
      have htri₁ : F.coefficient (g.leadingNode c) l = 0 :=
        F.triangular (g.leadingNode c) l (hle.trans hnode)
      have htri₂ : F.coefficient q l = 0 :=
        F.triangular q l (hle.trans (hnode.trans hqc))
      simp [fastSlotExponent, Pi.sub_apply, htri₁, htri₂]
  | thetaOrdinary c =>
      have hnode := fastLeadClockNode_le g c
      have htri : F.coefficient (g.leadingNode c) l = 0 :=
        F.triangular (g.leadingNode c) l (hle.trans hnode)
      simp [fastSlotExponent, htri]
  | leadInverse c =>
      have hnode := fastLeadClockNode_le g c
      have htri : F.coefficient (g.leadingNode c) l = 0 :=
        F.triangular (g.leadingNode c) l (hle.trans hnode)
      simp [fastSlotExponent, htri]

private theorem fastSlotIndex_kind_ne_charge
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    {t : Fin (Fintype.card (FastSlotIndex g))}
    (ht : t ≠ fastLeadChargeSlot g) : ((fastSlotEquiv g).symm t).1 ≠ .charge := by
  intro hs
  have hsub : (fastSlotEquiv g).symm t = ⟨.charge, by simp [FastSlot.Valid]⟩ := by
    apply Subtype.ext
    exact hs
  apply ht
  have h := congrArg (fastSlotEquiv g) hsub
  simpa [fastLeadChargeSlot] using h

private theorem fastFlagFirstIndex_le_of_coordinate_ne_zero
    {ν : Space m} (i : Fin m) (hi : ν i ≠ 0) :
    flagFirstIndex ν ≤ i.val := by
  classical
  have hex : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0 := ⟨i.val, i.isLt, hi⟩
  rw [show flagFirstIndex ν = Nat.find hex by
    simp only [flagFirstIndex, dif_pos hex]]
  exact Nat.find_min' hex ⟨i.isLt, hi⟩

private theorem fastFlagFirstIndex_gt_of_zero_through
    {ν : Space m} (i : Fin m) (hpos : 0 < exponentOfCoordinates m ν)
    (hzero : ∀ l : Fin m, l ≤ i → ν l = 0) :
    i.val < flagFirstIndex ν := by
  classical
  have hnonzero : ∃ l : Fin m, ν l ≠ 0 := by
    by_contra h
    push_neg at h
    have hν : ν = 0 := funext h
    rw [hν, exponentOfCoordinates_zero] at hpos
    exact (lt_irrefl _ hpos)
  obtain ⟨j, hj⟩ := hnonzero
  have hex : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0 := ⟨j.val, j.isLt, hj⟩
  rw [show flagFirstIndex ν = Nat.find hex by
    simp only [flagFirstIndex, dif_pos hex]]
  by_contra h
  have hle : Nat.find hex ≤ i.val := Nat.le_of_not_gt h
  obtain ⟨hfindLt, hfindNe⟩ := Nat.find_spec hex
  have hfindLe : (⟨Nat.find hex, hfindLt⟩ : Fin m) ≤ i := (Fin.le_def).2 hle
  exact hfindNe (hzero _ hfindLe)

private theorem fastSlotShift_eq_of_eq_except_charge
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    {z z' : Fin (Fintype.card (FastSlotIndex g)) → ℂ}
    (hz : ∀ t, t ≠ fastLeadChargeSlot g → z t = z' t)
    (ω ν : ℝ) (v : ℂ × ℂ) :
    ∀ t, t ≠ fastLeadChargeSlot g →
      fastSlotShift g ω ν v z t = fastSlotShift g ω ν v z' t := by
  intro t ht
  have hkind := fastSlotIndex_kind_ne_charge g ht
  cases hs : ((fastSlotEquiv g).symm t).1 with
  | charge => exact (hkind hs).elim
  | shift => simp [fastSlotShift, hs, hz t ht]
  | shiftNode l => simp [fastSlotShift, hs, hz t ht]
  | shiftOrdinary =>
      have hshift := fastSlotAt_shift_eq_of_eq_except_charge g hz
      simp [fastSlotShift, hs, hz t ht, hshift]
  | inverse => simp [fastSlotShift, hs, hz t ht]
  | thetaNode c l => simp [fastSlotShift, hs, hz t ht]
  | thetaOrdinary c =>
      have hleadInv : fastSlotAt g z (.leadInverse c) trivial =
          fastSlotAt g z' (.leadInverse c) trivial := by
        apply hz
        exact fastSlotEquiv_ne_charge_of_kind g ⟨.leadInverse c, trivial⟩ (by simp)
      simp [fastSlotShift, hs, hz t ht, hleadInv]
  | leadInverse c => simp [fastSlotShift, hs, hz t ht]

private theorem fastSlotShift_charge_eq
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (ω ν : ℝ) (v : ℂ × ℂ) :
    fastSlotShift g ω ν v z (fastLeadChargeSlot g) =
      z (fastLeadChargeSlot g) * Complex.exp (-(fastChargeWeight ν : ℂ) * fastClockShift v 1) := by
  unfold fastSlotShift
  rw [show ((fastSlotEquiv g).symm (fastLeadChargeSlot g)).1 = .charge by
    exact fastLeadChargeSlot_kind g]

private theorem fastValueShift_charge_positive_homogeneous
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    {ν : ℝ} {M : ℕ} (hν : (M : ℝ) = ν) (hM : 0 < M) (p : ℤ)
    {z z' : Fin (Fintype.card (FastSlotIndex g)) → ℂ}
    {w : ComplexSpace n} {q : ℂ}
    (hz : ∀ t, t ≠ fastLeadChargeSlot g → z t = z' t)
    (hcharge : z (fastLeadChargeSlot g) = q * z' (fastLeadChargeSlot g))
    (v : (ℂ × ℂ) × MixedCoefficientPoint S) :
    fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν false p (z, w) v =
      q * fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν false p (z', w) v := by
  unfold fastValueShift
  have hz' := fastSlotShift_eq_of_eq_except_charge g hz (fastOmega S : ℝ) ν v.1
  have hcharge' : fastSlotShift g (fastOmega S : ℝ) ν v.1 z (fastLeadChargeSlot g) =
      q * fastSlotShift g (fastOmega S : ℝ) ν v.1 z' (fastLeadChargeSlot g) := by
    rw [fastSlotShift_charge_eq, fastSlotShift_charge_eq, hcharge]
    ring
  exact fastBaseValueAt_charge_positive_homogeneous g Φ κ hν hM p hz' hcharge'

private theorem fastValueShift_charge_zero_independent
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    {ν : ℝ} (hν : ν = 0) (p : ℤ)
    {z z' : Fin (Fintype.card (FastSlotIndex g)) → ℂ}
    {w : ComplexSpace n}
    (hz : ∀ t, t ≠ fastLeadChargeSlot g → z t = z' t)
    (v : (ℂ × ℂ) × MixedCoefficientPoint S) :
    fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν false p (z, w) v =
      fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν false p (z', w) v := by
  unfold fastValueShift
  have hz' := fastSlotShift_eq_of_eq_except_charge g hz (fastOmega S : ℝ) ν v.1
  exact fastBaseValueAt_charge_zero_independent g Φ κ hν p hz'

private theorem fastValue_charge_positive_homogeneous
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (word : List (Fin a))
    {ν : ℝ} {M : ℕ} (hν : (M : ℝ) = ν) (hM : 0 < M) (p : ℤ)
    {z z' : Fin (Fintype.card (FastSlotIndex g)) → ℂ}
    {w : ComplexSpace n} {q : ℂ}
    (hz : ∀ t, t ≠ fastLeadChargeSlot g → z t = z' t)
    (hcharge : z (fastLeadChargeSlot g) = q * z' (fastLeadChargeSlot g)) :
    fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν false p (z, w) =
      q * fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν false p (z', w) := by
  unfold fastValue
  have hfun : (fun v => fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν false p (z, w) v) =
      fun v => q * fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν false p (z', w) v := by
    funext v
    exact fastValueShift_charge_positive_homogeneous g Φ κ hν hM p hz hcharge v
  calc
    mixedOutputJet C (fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν false p (z, w)) word 0 =
        mixedOutputJet C (fun v => q * fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν false p (z', w) v)
          word 0 := congrArg (fun f => mixedOutputJet C f word (0 : (ℂ × ℂ) × MixedCoefficientPoint S)) hfun
    _ = q * mixedOutputJet C (fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν false p (z', w)) word 0 :=
      mixedOutputJet_const_mul word _ q 0

private theorem fastValue_charge_zero_independent
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (word : List (Fin a))
    {ν : ℝ} (hν : ν = 0) (p : ℤ)
    {z z' : Fin (Fintype.card (FastSlotIndex g)) → ℂ} {w : ComplexSpace n}
    (hz : ∀ t, t ≠ fastLeadChargeSlot g → z t = z' t) :
    fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν false p (z, w) =
      fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν false p (z', w) := by
  unfold fastValue
  have hfun : (fun v => fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν false p (z, w) v) =
      fun v => fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν false p (z', w) v := by
    funext v
    exact fastValueShift_charge_zero_independent g Φ κ hν p hz v
  exact congrArg (fun f => mixedOutputJet C f word (0 : (ℂ × ℂ) × MixedCoefficientPoint S)) hfun

private theorem smallTaylorCoeff_zero_apply {p n : ℕ}
    (f : (Fin p → ℂ) × ComplexSpace n → ℂ)
    (y : (Fin p → ℂ) × ComplexSpace n) :
    smallTaylorCoeff f y (0 : Fin p → ℕ) = f y := by
  have hlist : multiIndexList (0 : Fin p → ℕ) = [] := by
    simp [multiIndexList, List.flatMap_eq_nil_iff]
  unfold smallTaylorCoeff
  rw [hlist]
  simp [iteratedFDeriv_zero_apply]

private theorem multiIndexList_single_one {p : ℕ} (t : Fin p) :
    multiIndexList (Pi.single t (1 : ℕ)) = [t] := by
  classical
  induction p with
  | zero => exact Fin.elim0 t
  | succ p ih =>
      refine Fin.lastCases ?_ (fun t => ?_) t
      · have hcast : ∀ i : Fin p,
            (Pi.single (Fin.last p) (1 : ℕ) : Fin (p + 1) → ℕ) i.castSucc = 0 := by
          intro i
          simp [Pi.single_apply]
        have hlast : (Pi.single (Fin.last p) (1 : ℕ) : Fin (p + 1) → ℕ)
            (Fin.last p) = 1 := by
          simp [Pi.single_apply]
        simp [multiIndexList, hcast, hlast, List.finRange_succ_last,
          List.flatMap_append, List.flatMap_map, List.map_flatMap]
      · have hcast : ∀ i : Fin p,
            (Pi.single (Fin.castSucc t) (1 : ℕ) : Fin (p + 1) → ℕ) i.castSucc =
              (Pi.single t (1 : ℕ) : Fin p → ℕ) i := by
          intro i
          simp [Pi.single_apply]
        have hlast : (Pi.single (Fin.castSucc t) (1 : ℕ) : Fin (p + 1) → ℕ)
            (Fin.last p) = 0 := by
          simp [Pi.single_apply]
        have hsep : multiIndexList (Pi.single (Fin.castSucc t) (1 : ℕ)) =
            List.map Fin.castSucc (multiIndexList (Pi.single t (1 : ℕ))) := by
          unfold multiIndexList
          rw [List.finRange_succ_last, List.flatMap_append]
          simp only [List.flatMap_map, List.flatMap_singleton]
          rw [hlast]
          simp only [List.replicate_zero, List.append_nil]
          rw [List.map_flatMap]
          congr 1
          funext a
          simp [hcast]
        rw [hsep, ih t]
        rfl

private theorem smallTaylorCoeff_single_one {p n : ℕ}
    (f : (Fin p → ℂ) × ComplexSpace n → ℂ)
    (y : (Fin p → ℂ) × ComplexSpace n) (t : Fin p) :
    smallTaylorCoeff f y (Pi.single t 1) =
      (fderiv ℂ f y) (Pi.single t 1, (0 : ComplexSpace n)) := by
  have hlist := multiIndexList_single_one t
  have hden : (∏ u : Fin p,
      ((((Pi.single t (1 : ℕ) : Fin p → ℕ) u).factorial : ℂ))) = 1 := by
    apply Finset.prod_eq_one
    intro u hu
    by_cases hut : u = t <;> simp [Pi.single_apply, hut]
  unfold smallTaylorCoeff
  rw [hlist]
  simp only [List.length_singleton]
  have hdir : (fun r : Fin 1 =>
      ((Pi.single (([t] : List (Fin p)).get r) (1 : ℂ) : Fin p → ℂ),
        (0 : ComplexSpace n))) =
      fun _ => ((Pi.single t (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n)) := by
    funext r
    have hr : r = 0 := Subsingleton.elim _ _
    subst r
    simp
  rw [hdir]
  rw [iteratedFDeriv_one_apply]
  simp [hden]

private theorem smallTaylorCoeff_const_zero {p n : ℕ}
    (y : (Fin p → ℂ) × ComplexSpace n) (β : Fin p → ℕ) :
    smallTaylorCoeff (fun _ => (0 : ℂ)) y β = 0 := by
  unfold smallTaylorCoeff
  by_cases hzero : (multiIndexList β).length = 0
  · simp [hzero, iteratedFDeriv_zero_apply]
  · rw [iteratedFDeriv_const_of_ne hzero 0]
    simp

private theorem fderiv_single_eq_update_of_factor
    {p n : ℕ} (f : (Fin p → ℂ) × ComplexSpace n → ℂ)
    (y : (Fin p → ℂ) × ComplexSpace n) (t : Fin p)
    (hf : DifferentiableAt ℂ f y)
    (hfactor : ∀ z, f z = z.1 t * f (Function.update z.1 t 1, z.2)) :
    (fderiv ℂ f y) (Pi.single t 1, (0 : ComplexSpace n)) =
      f (Function.update y.1 t 1, y.2) := by
  let e : (Fin p → ℂ) × ComplexSpace n :=
    ((Pi.single t (1 : ℂ) : Fin p → ℂ), (0 : ComplexSpace n))
  have hslice : (fderiv ℂ f y) e = deriv (fun s : ℂ => f (y + s • e)) 0 := by
    have h1 : HasDerivAt (fun s : ℂ => s • e) e 0 := by
      have h := (hasDerivAt_id (0 : ℂ)).smul_const e
      rw [one_smul] at h
      exact h
    have hline : HasDerivAt (fun s : ℂ => y + s • e) e 0 := by
      have h := (hasDerivAt_const (0 : ℂ) y).add h1
      rw [zero_add] at h
      exact h
    have hlineDiff : DifferentiableAt ℂ (fun s : ℂ => y + s • e) 0 := hline.differentiableAt
    have hy : (fun s : ℂ => y + s • e) 0 = y := by simp
    have hf' : DifferentiableAt ℂ f ((fun s : ℂ => y + s • e) 0) := by
      rw [hy]
      exact hf
    have hcomp := fderiv_comp_deriv (f := fun s : ℂ => y + s • e) (x := 0) hf' hlineDiff
    rw [hline.deriv] at hcomp
    simp only [zero_smul, add_zero] at hcomp
    simpa only [Function.comp_def] using hcomp.symm
  have hline : (fun s : ℂ => f (y + s • e)) =
      fun s => (y.1 t + s) * f (Function.update y.1 t 1, y.2) := by
    funext s
    rw [hfactor (y + s • e)]
    have hcoord : (y.1 + s • (Pi.single t (1 : ℂ) : Fin p → ℂ)) t = y.1 t + s := by
      simp [Pi.single_apply]
    have hupdate : Function.update (y.1 + s • (Pi.single t (1 : ℂ) : Fin p → ℂ)) t 1 =
        Function.update y.1 t 1 := by
      ext u
      by_cases hu : u = t
      · subst u
        simp
      · simp [Function.update_of_ne hu, Pi.single_apply, hu]
    simp [e, hcoord, hupdate]
  have hderiv : HasDerivAt
      (fun s : ℂ => (y.1 t + s) * f (Function.update y.1 t 1, y.2))
      (f (Function.update y.1 t 1, y.2)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_add (y.1 t)).mul_const
      (f (Function.update y.1 t 1, y.2))
  rw [hslice, hline]
  exact hderiv.deriv

private theorem FlagPresentation.extract_eq_single_of_matches
    {E : FlagChartExtension D} (P : FlagPresentation E) (j : ℕ) (hj : j ≤ m)
    (α : Space j) (β₀ : Fin P.count → ℕ)
    (hmatches : ∀ β, P.Matches j hj α β ↔ β = β₀)
    (x : ComplexSpace (n + k)) :
    P.extract j hj α x =
      smallTaylorCoeff P.value (P.pointAt j x) β₀ * ∏ t, P.shifted j t x ^ β₀ t := by
  classical
  unfold FlagPresentation.extract
  rw [finsum_eq_single _ β₀]
  · have hmatch₀ : P.Matches j hj α β₀ := (hmatches β₀).2 rfl
    rw [if_pos hmatch₀]
  · intro β hβ
    have hnot : ¬ P.Matches j hj α β := by
      intro hmatch
      exact hβ ((hmatches β).mp hmatch)
    rw [if_neg hnot]

private theorem fastLead_flagShift_succ
    {E : FlagChartExtension D} {j : ℕ} (hj : j < m)
    (e : Space m) (x : ComplexSpace (n + k)) :
    flagShiftFrom E j e x =
      Complex.exp (-((e ⟨j, hj⟩ : ℝ) : ℂ) * flagScales E x ⟨j, hj⟩) *
        flagShiftFrom E (j + 1) e x := by
  classical
  set a : Fin m → ℂ := fun l => (e l : ℂ) * flagScales E x l
  have hsplit : (∑ l : Fin m, if j ≤ l.val then a l else 0) =
      a ⟨j, hj⟩ + ∑ l : Fin m, if j + 1 ≤ l.val then a l else 0 := by
    have hpoint : ∀ l : Fin m,
        (if j ≤ l.val then a l else 0) =
          (if l = (⟨j, hj⟩ : Fin m) then a l else 0) +
            (if j + 1 ≤ l.val then a l else 0) := by
      intro l
      by_cases hl : l = (⟨j, hj⟩ : Fin m)
      · subst hl
        simp
      · have hval : l.val ≠ j := fun h => hl (Fin.ext h)
        by_cases hge : j ≤ l.val
        · have hgt : j + 1 ≤ l.val := by omega
          simp [hl, hge, hgt]
        · have hlt : l.val < j := by omega
          have hnot : ¬ j + 1 ≤ l.val := by omega
          simp [hl, hge, hnot]
    rw [Finset.sum_congr rfl fun l _ => hpoint l, Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ (⟨j, hj⟩ : Fin m) a]
    simp
  unfold flagShiftFrom
  rw [hsplit, neg_add, Complex.exp_add]
  have h2 : (∑ l : Fin m, if j + 1 ≤ l.val then a l else 0) =
      ∑ l : Fin m, if 1 + j ≤ l.val then a l else 0 := by
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : j + 1 ≤ l.val
    · have hl' : 1 + j ≤ l.val := by omega
      simp [hl, hl']
    · have hl' : ¬ 1 + j ≤ l.val := by omega
      simp [hl, hl']
  rw [h2, ← neg_mul]

private theorem fastLead_flagShift_zero_eq
    {E : FlagChartExtension D} {j : ℕ} (e : Space m)
    (hzero : ∀ l : Fin m, l.val < j → e l = 0)
    (x : ComplexSpace (n + k)) :
    flagShiftFrom E 0 e x = flagShiftFrom E j e x := by
  classical
  unfold flagShiftFrom
  have hsum : (∑ l : Fin m, if 0 ≤ l.val then (e l : ℂ) * flagScales E x l else 0) =
      ∑ l : Fin m, if j ≤ l.val then (e l : ℂ) * flagScales E x l else 0 := by
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : l.val < j
    · rw [hzero l hl]
      simp [not_le_of_gt hl]
    · have hge : j ≤ l.val := Nat.le_of_not_lt hl
      have h0 : 0 ≤ l.val := Nat.zero_le _
      simp [hge, h0]
  rw [hsum]

/-- The leading child: the band-`(i+1)` extraction of the child `c` of the zero prefix, times its exponential, is the charge part of the presentation of the charge `c / A`. Source: `08-mixed.tex:65–95,1157–1183,1216–1222`. -/
theorem fastPreChart_lead_child (h : S.damped = true) {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (word : List (Fin a)) :
    ∀ (c : ℝ)
      (hν :
        0 ≤
          weightedCharge (g.leadingNode 1) (g.leadingCoeff 1)
            ((Fin.snoc (0 : Space (g.leadingNode 1).val) c : Space ((g.leadingNode 1).val + 1))))
      (hm : (g.leadingNode 1).val + 1 ≤ m) (p : ℤ),
      ∀
        x ∈
          ((fastBasePres g (fastChartData A) (fastOmega_pos S)
                    (weightedCharge (g.leadingNode 1) (g.leadingCoeff 1)
                      ((Fin.snoc (0 : Space (g.leadingNode 1).val) c : Space ((g.leadingNode 1).val + 1))))
                    hν).withRoomValue
                (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter
                  (weightedCharge (g.leadingNode 1) (g.leadingCoeff 1)
                    ((Fin.snoc (0 : Space (g.leadingNode 1).val) c : Space ((g.leadingNode 1).val + 1))))
                  false p)
                (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter
                  (weightedCharge (g.leadingNode 1) (g.leadingCoeff 1)
                    ((Fin.snoc (0 : Space (g.leadingNode 1).val) c : Space ((g.leadingNode 1).val + 1))))
                  false p)
                (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey
                  (weightedCharge (g.leadingNode 1) (g.leadingCoeff 1)
                    ((Fin.snoc (0 : Space (g.leadingNode 1).val) c : Space ((g.leadingNode 1).val + 1))))
                  false p)
                (AnalyticOnNhd.mono
                  (fastValue_analytic_wide g Φ κ word
                    (weightedCharge (g.leadingNode 1) (g.leadingCoeff 1)
                      ((Fin.snoc (0 : Space (g.leadingNode 1).val) c : Space ((g.leadingNode 1).val + 1))))
                    false p)
                  (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter
                    (weightedCharge (g.leadingNode 1) (g.leadingCoeff 1)
                      ((Fin.snoc (0 : Space (g.leadingNode 1).val) c : Space ((g.leadingNode 1).val + 1))))
                    false p))).extractDomain
            ((g.leadingNode 1).val + 1),
        Complex.exp (-Complex.ofReal c * flagScales (fastExtension D) x (g.leadingNode 1)) *
            ((fastBasePres g (fastChartData A) (fastOmega_pos S)
                      (weightedCharge (g.leadingNode 1) (g.leadingCoeff 1)
                        ((Fin.snoc (0 : Space (g.leadingNode 1).val) c : Space ((g.leadingNode 1).val + 1))))
                      hν).withRoomValue
                  (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter
                    (weightedCharge (g.leadingNode 1) (g.leadingCoeff 1)
                      ((Fin.snoc (0 : Space (g.leadingNode 1).val) c : Space ((g.leadingNode 1).val + 1))))
                    false p)
                  (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter
                    (weightedCharge (g.leadingNode 1) (g.leadingCoeff 1)
                      ((Fin.snoc (0 : Space (g.leadingNode 1).val) c : Space ((g.leadingNode 1).val + 1))))
                    false p)
                  (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey
                    (weightedCharge (g.leadingNode 1) (g.leadingCoeff 1)
                      ((Fin.snoc (0 : Space (g.leadingNode 1).val) c : Space ((g.leadingNode 1).val + 1))))
                    false p)
                  (AnalyticOnNhd.mono
                    (fastValue_analytic_wide g Φ κ word
                      (weightedCharge (g.leadingNode 1) (g.leadingCoeff 1)
                        ((Fin.snoc (0 : Space (g.leadingNode 1).val) c : Space ((g.leadingNode 1).val + 1))))
                      false p)
                    (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter
                      (weightedCharge (g.leadingNode 1) (g.leadingCoeff 1)
                        ((Fin.snoc (0 : Space (g.leadingNode 1).val) c : Space ((g.leadingNode 1).val + 1))))
                      false p))).extract
              ((g.leadingNode 1).val + 1) hm ((Fin.snoc (0 : Space (g.leadingNode 1).val) c : Space ((g.leadingNode 1).val + 1))) x =
          ((fastBasePres g (fastChartData A) (fastOmega_pos S)
                    (weightedCharge (g.leadingNode 1) (g.leadingCoeff 1)
                      ((Fin.snoc (0 : Space (g.leadingNode 1).val) c : Space ((g.leadingNode 1).val + 1))))
                    hν).withRoomValue
                (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter
                  (weightedCharge (g.leadingNode 1) (g.leadingCoeff 1)
                    ((Fin.snoc (0 : Space (g.leadingNode 1).val) c : Space ((g.leadingNode 1).val + 1))))
                  false p)
                (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter
                  (weightedCharge (g.leadingNode 1) (g.leadingCoeff 1)
                    ((Fin.snoc (0 : Space (g.leadingNode 1).val) c : Space ((g.leadingNode 1).val + 1))))
                  false p)
                (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey
                  (weightedCharge (g.leadingNode 1) (g.leadingCoeff 1)
                    ((Fin.snoc (0 : Space (g.leadingNode 1).val) c : Space ((g.leadingNode 1).val + 1))))
                  false p)
                (AnalyticOnNhd.mono
                  (fastValue_analytic_wide g Φ κ word
                    (weightedCharge (g.leadingNode 1) (g.leadingCoeff 1)
                      ((Fin.snoc (0 : Space (g.leadingNode 1).val) c : Space ((g.leadingNode 1).val + 1))))
                    false p)
                  (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter
                    (weightedCharge (g.leadingNode 1) (g.leadingCoeff 1)
                      ((Fin.snoc (0 : Space (g.leadingNode 1).val) c : Space ((g.leadingNode 1).val + 1))))
                    false p))).chargePart
            x := by
  classical
  intro c hν hm p x hx
  let ν : ℝ := weightedCharge (g.leadingNode 1) (g.leadingCoeff 1)
      (Fin.snoc (0 : Space (g.leadingNode 1).val) c)
  let P := { fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν with
    count := Fintype.card (FastSlotIndex g)
    room := fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p
    room_open := fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p
    value := fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν false p
    analytic := AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ word ν false p)
      (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p) }
  let Q := P
  change Complex.exp (-Complex.ofReal c * flagScales (fastExtension D) x (g.leadingNode 1)) *
      P.extract ((g.leadingNode 1).val + 1) hm (Fin.snoc (0 : Space (g.leadingNode 1).val) c) x =
    Q.chargePart x
  by_cases hnat : ∃ j : ℕ, (j : ℝ) = ν
  · have hνnonneg : 0 ≤ ν := hν
    have hνeq : ν = c / g.leadingCoeff 1 := by
      have hj : (g.leadingNode 1).val < (g.leadingNode 1).val + 1 := Nat.lt_succ_self _
      simp only [ν, weightedCharge, dif_pos hj]
      have hidx :
          (⟨(g.leadingNode 1).val, hj⟩ : Fin ((g.leadingNode 1).val + 1)) =
            Fin.last (g.leadingNode 1).val := by
        apply Fin.ext
        rfl
      rw [hidx, Fin.snoc_last]
    have hA : 0 < g.leadingCoeff 1 := by
      simpa [MixedUnbalancedGeometry.leadingCoeff] using g.leading_pos 1
    have hc0 : 0 ≤ c := by
      have hνdiv : 0 ≤ c / g.leadingCoeff 1 := by
        rw [← hνeq]
        exact hνnonneg
      calc
        0 ≤ (c / g.leadingCoeff 1) * g.leadingCoeff 1 := mul_nonneg hνdiv hA.le
        _ = c := div_mul_cancel₀ c hA.ne'
    let M : ℕ := Classical.choose hnat
    have hMcast : (M : ℝ) = ν := Classical.choose_spec hnat
    let i : Fin m := g.leadingNode 1
    let t₀ : Fin (Fintype.card (FastSlotIndex g)) := fastLeadChargeSlot g
    let α : Space (i.val + 1) := Fin.snoc (0 : Space i.val) c
    let y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n :=
      P.pointAt (i.val + 1) x
    let y₀ : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n := P.pointAt 0 x
    have hExpLead : P.exponent t₀ i = fastChargeWeight ν * g.leadingCoeff 1 := by
      have hkind : ((fastSlotEquiv g).symm t₀).1 = .charge := by
        exact fastLeadChargeSlot_kind g
      change fastSlotExponent g (fastOmega S : ℝ) ν ((fastSlotEquiv g).symm t₀).1 i = _
      rw [hkind]
      simp [i, fastSlotExponent, MixedUnbalancedGeometry.clockRow,
        MixedUnbalancedGeometry.leadingCoeff, Pi.smul_apply, smul_eq_mul]
    have hExpBefore : ∀ l : Fin m, l < i → P.exponent t₀ l = 0 := by
      intro l hl
      have hkind : ((fastSlotEquiv g).symm t₀).1 = .charge := by
        exact fastLeadChargeSlot_kind g
      change fastSlotExponent g (fastOmega S : ℝ) ν ((fastSlotEquiv g).symm t₀).1 l = 0
      rw [hkind]
      simp [i, fastSlotExponent, MixedUnbalancedGeometry.clockRow,
        Pi.smul_apply, smul_eq_mul, g.leading_before 1 l hl]
    have hweight : 0 < fastChargeWeight ν := by
      by_cases hν0 : ν = 0
      · simp [fastChargeWeight, hν0]
      · have hνpos : 0 < ν := lt_of_le_of_ne hνnonneg (Ne.symm hν0)
        simp [fastChargeWeight, hν0, hνpos]
    have hchargeCoordNe : P.exponent t₀ i ≠ 0 := by
      rw [hExpLead]
      exact ne_of_gt (mul_pos hweight hA)
    have hchargeEarly : P.Early (i.val + 1) t₀ := by
      change flagFirstIndex (P.exponent t₀) < i.val + 1
      exact Nat.lt_succ_of_le (fastFlagFirstIndex_le_of_coordinate_ne_zero i hchargeCoordNe)
    have hnotEarly : ∀ t, t ≠ t₀ → ¬ P.Early (i.val + 1) t := by
      intro t ht
      have hzero : ∀ l : Fin m, l ≤ i → P.exponent t l = 0 := by
        intro l hl
        change fastSlotExponent g (fastOmega S : ℝ) ν ((fastSlotEquiv g).symm t).1 l = 0
        exact fastSlotExponent_zero_through_lead g ((fastSlotEquiv g).symm t) l hl
          (fastSlotIndex_kind_ne_charge g ht)
      have hfirst := fastFlagFirstIndex_gt_of_zero_through i (P.exponent_positive t) hzero
      change ¬ flagFirstIndex (P.exponent t) < i.val + 1
      exact not_lt.mpr (by omega)
    have hyroom : y ∈ P.room := by
      change (complexOrdinaryPart x ∈ P.ordinaryDomain ∧ P.pointAt (i.val + 1) x ∈ P.room) at hx
      exact hx.2
    have hycharge : y.1 t₀ = 0 := by
      simp [y, FlagPresentation.pointAt, hchargeEarly]
    have hy₀charge : y₀.1 t₀ = P.argument t₀ x := by
      simp [y₀, FlagPresentation.pointAt, FlagPresentation.Early]
    have hyOff : ∀ t, t ≠ t₀ → y.1 t = y₀.1 t := by
      intro t ht
      have hlate := hnotEarly t ht
      have hzeroIndex : ¬ P.Early 0 t := by simp [FlagPresentation.Early]
      simp only [y, y₀, FlagPresentation.pointAt, if_neg hlate, if_neg hzeroIndex]
    have hsumLead (β : Fin P.count → ℕ)
        (hsupp : ∀ t, t ≠ t₀ → β t = 0) :
        (∑ t, (β t : ℝ) * P.exponent t i) = (β t₀ : ℝ) * P.exponent t₀ i := by
      classical
      refine Finset.sum_eq_single t₀ ?_ ?_
      · intro t _ hne
        rw [hsupp t hne]
        simp
      · intro hnot
        exact (hnot (Finset.mem_univ t₀)).elim
    by_cases hc : c = 0
    · have hνzero : ν = 0 := by rw [hνeq, hc]; simp
      have hExpLeadZero : P.exponent t₀ i = g.leadingCoeff 1 := by
        rw [hExpLead]
        simp [hνzero, fastChargeWeight]
      have hMatches : ∀ β, P.Matches (i.val + 1) hm α β ↔ β = 0 := by
        intro β
        constructor
        · intro hmatch
          have hsupp : ∀ t, t ≠ t₀ → β t = 0 := by
            intro t ht
            exact hmatch.1 t (hnotEarly t ht)
          have hβcast : (β t₀ : ℝ) * g.leadingCoeff 1 = 0 := by
            have hcoord := hmatch.2 (Fin.last i.val)
            change (∑ t, (β t : ℝ) * P.exponent t i) = α (Fin.last i.val) at hcoord
            rw [hsumLead β hsupp, hExpLeadZero] at hcoord
            simpa [α, Fin.snoc_last, hc] using hcoord
          have hβ : β t₀ = 0 := by
            have hcast : (β t₀ : ℝ) = 0 := by nlinarith
            exact Nat.cast_eq_zero.mp hcast
          apply funext
          intro t
          by_cases ht : t = t₀
          · subst t
            exact hβ
          · exact hsupp t ht
        · intro hβ
          subst β
          constructor
          · intro t ht
            simp
          · intro l
            have hαzero : α = 0 := by
              ext u
              refine Fin.lastCases ?_ (fun u => ?_) u
              · simp [α, Fin.snoc_last, hc]
              · simp [α, Fin.snoc_castSucc]
            rw [hαzero]
            simp
      have hextract : P.extract (i.val + 1) hm α x = P.value y := by
        rw [FlagPresentation.extract_eq_single_of_matches P (i.val + 1) hm α 0 hMatches x]
        simp [y, smallTaylorCoeff_zero_apply]
      have hvaleq : P.value y = P.value y₀ := by
        change fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν false p y =
            fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν false p y₀
        exact fastValue_charge_zero_independent g Φ κ word hνzero p hyOff
      rw [hextract, hvaleq]
      calc
        Complex.exp (-Complex.ofReal c * flagScales (fastExtension D) x (g.leadingNode 1)) *
            P.value y₀ = P.chargePart x := by
              rw [hc]
              simp [FlagPresentation.chargePart, y₀]
        _ = Q.chargePart x := rfl
    · have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc)
      have hνpos : 0 < ν := by rw [hνeq]; exact div_pos hcpos hA
      have hMpos : 0 < M := by
        have hMpos' : (0 : ℝ) < (M : ℝ) := by rw [hMcast]; exact hνpos
        exact_mod_cast hMpos'
      have hExpLeadC : P.exponent t₀ i = c := by
        rw [hExpLead]
        have hweightν : fastChargeWeight ν = ν := by
          simp [fastChargeWeight, ne_of_gt hνpos]
        rw [hweightν, hνeq]
        exact div_mul_cancel₀ c hA.ne'
      let β₁ : Fin P.count → ℕ := Pi.single t₀ (1 : ℕ)
      have hsumSingle (v : Fin m) :
          (∑ t : Fin P.count, (β₁ t : ℝ) * P.exponent t v) = P.exponent t₀ v := by
        classical
        rw [Finset.sum_eq_single_of_mem t₀ (Finset.mem_univ t₀)
          (fun t _ hne => by simp [β₁, hne])]
        simp [β₁]
      have hMatches : ∀ β, P.Matches (i.val + 1) hm α β ↔ β = β₁ := by
        intro β
        constructor
        · intro hmatch
          have hsupp : ∀ t, t ≠ t₀ → β t = 0 := by
            intro t ht
            exact hmatch.1 t (hnotEarly t ht)
          have hcoord : (∑ t, (β t : ℝ) * P.exponent t i) = c := by
            have hlast := hmatch.2 (Fin.last i.val)
            change (∑ t, (β t : ℝ) * P.exponent t i) = α (Fin.last i.val) at hlast
            simpa [α, Fin.snoc_last] using hlast
          have hβcast : (β t₀ : ℝ) = 1 := by
            rw [hsumLead β hsupp, hExpLeadC] at hcoord
            nlinarith [hcpos]
          have hβ : β t₀ = 1 := by exact_mod_cast hβcast
          apply funext
          intro t
          by_cases ht : t = t₀
          · subst t
            simp [β₁, hβ]
          · simp [β₁, Pi.single_apply, ht, hsupp t ht]
        · intro hβ
          subst β
          constructor
          · intro t ht
            by_cases ht₀ : t = t₀
            · subst t
              exact (ht hchargeEarly).elim
            · simp [β₁, Pi.single_apply, ht₀]
          · intro u
            refine Fin.lastCases ?_ (fun l => ?_) u
            · let w : Fin m := ⟨i.val, lt_of_lt_of_le (Nat.lt_succ_self i.val) hm⟩
              have hw : w = i := by
                apply Fin.ext
                rfl
              change (∑ t, (β₁ t : ℝ) * P.exponent t w) = α (Fin.last i.val)
              rw [hsumSingle w, hw, hExpLeadC]
              simp [α, Fin.snoc_last]
            · let w : Fin m := ⟨l.val, Nat.lt_trans l.isLt i.isLt⟩
              change (∑ t, (β₁ t : ℝ) * P.exponent t w) = α l.castSucc
              rw [hsumSingle w, hExpBefore w (Fin.mk_lt_mk.mpr l.isLt)]
              simp [α, Fin.snoc_castSucc]
      have hextract : P.extract (i.val + 1) hm α x =
          smallTaylorCoeff P.value y β₁ * ∏ t, P.shifted (i.val + 1) t x ^ β₁ t :=
        FlagPresentation.extract_eq_single_of_matches P (i.val + 1) hm α β₁ hMatches x
      have hfactor : ∀ z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n,
          P.value z = z.1 t₀ * P.value (Function.update z.1 t₀ 1, z.2) := by
        intro z
        change fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν false p z =
          z.1 t₀ * fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν false p
            (Function.update z.1 t₀ 1, z.2)
        apply fastValue_charge_positive_homogeneous g Φ κ word hMcast hMpos p
        · intro t ht
          exact (Function.update_of_ne ht 1 z.1).symm
        · rw [Function.update_self]
          ring
      have hcoeff : smallTaylorCoeff P.value y β₁ =
          P.value (Function.update y.1 t₀ 1, y.2) := by
        rw [smallTaylorCoeff_single_one]
        exact fderiv_single_eq_update_of_factor P.value y t₀
          (P.analytic y hyroom).differentiableAt hfactor
      have hupdate : Function.update y₀.1 t₀ 1 = Function.update y.1 t₀ 1 := by
        ext t
        by_cases ht : t = t₀
        · subst t
          simp [Function.update]
        · simp [Function.update, ht, hyOff t ht]
      have hOrd : y₀.2 = y.2 := rfl
      have hchargePart : P.chargePart x =
          P.argument t₀ x * P.value (Function.update y.1 t₀ 1, y.2) := by
        calc
          P.chargePart x = P.value y₀ := rfl
          _ = y₀.1 t₀ * P.value (Function.update y₀.1 t₀ 1, y₀.2) := hfactor y₀
          _ = P.argument t₀ x * P.value (Function.update y.1 t₀ 1, y.2) := by
            rw [hy₀charge, hupdate, hOrd]
      have hzeroBefore : ∀ l : Fin m, l.val < i.val → P.exponent t₀ l = 0 := by
        intro l hl
        exact hExpBefore l (Fin.mk_lt_mk.mpr hl)
      have hshift : Complex.exp (-Complex.ofReal c * flagScales (fastExtension D) x i) *
          P.shifted (i.val + 1) t₀ x = P.argument t₀ x := by
        unfold FlagPresentation.argument FlagPresentation.shifted
        have hPfactor : P.factor t₀ =
            (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).factor t₀ := by
          dsimp [P, Hilbert16.OneRateLayers.FlagPresentation.withRoomValue]
        rw [hPfactor]
        have hsplit := fastLead_flagShift_succ (E := fastExtension D) i.isLt
          (P.exponent t₀) x
        have hzeroShift := fastLead_flagShift_zero_eq (E := fastExtension D)
          (j := i.val) (P.exponent t₀) hzeroBefore x
        calc
          _ = (Complex.exp (-((P.exponent t₀ i : ℝ) : ℂ) * flagScales (fastExtension D) x i) *
              flagShiftFrom (fastExtension D) (i.val + 1) (P.exponent t₀) x) *
                (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).factor t₀
                  (complexOrdinaryPart x) := by
                    rw [← hExpLeadC]
                    simp [mul_assoc]
          _ = flagShiftFrom (fastExtension D) i.val (P.exponent t₀) x *
                (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).factor t₀
                  (complexOrdinaryPart x) := by rw [← hsplit]
          _ = flagShiftFrom (fastExtension D) 0 (P.exponent t₀) x *
                (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).factor t₀
                  (complexOrdinaryPart x) := by rw [← hzeroShift]
      rw [hextract, hcoeff]
      have hprod : (∏ t, P.shifted (i.val + 1) t x ^ β₁ t) =
          P.shifted (i.val + 1) t₀ x := by
        classical
        simp [β₁, Pi.single_apply]
      rw [hprod]
      calc
        Complex.exp (-Complex.ofReal c * flagScales (fastExtension D) x i) *
            (P.value (Function.update y.1 t₀ 1, y.2) *
              P.shifted (i.val + 1) t₀ x) =
            P.value (Function.update y.1 t₀ 1, y.2) *
              (Complex.exp (-Complex.ofReal c * flagScales (fastExtension D) x i) *
                P.shifted (i.val + 1) t₀ x) := by ring
        _ = P.value (Function.update y.1 t₀ 1, y.2) * P.argument t₀ x := by rw [hshift]
        _ = P.chargePart x := by rw [hchargePart]; ring
        _ = Q.chargePart x := rfl
  · have hzero : ∀ y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n,
        fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν false p y = 0 := by
      intro y
      unfold fastValue
      have hshift : fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν false p y =
          fun _ => 0 := by
        funext v
        simp [fastValueShift, fastBaseValueAt, hnat]
      rw [hshift]
      exact mixedOutputJet_const_zero word 0
    have hvalue : P.value = fun _ => (0 : ℂ) := by
      funext y
      change fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν false p y = 0
      exact hzero y
    have hextract : P.extract ((g.leadingNode 1).val + 1) hm
        (Fin.snoc (0 : Space (g.leadingNode 1).val) c) x = 0 := by
      simp [FlagPresentation.extract, hvalue, smallTaylorCoeff_const_zero]
    have hcharge : Q.chargePart x = 0 := by
      simp [FlagPresentation.chargePart, Q, hvalue]
    rw [hextract, hcharge]
    simp

end Hilbert16.MixedLayers
