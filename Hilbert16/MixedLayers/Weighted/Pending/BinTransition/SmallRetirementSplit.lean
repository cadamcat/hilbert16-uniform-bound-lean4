import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.GeometricGevreyDefs
import Hilbert16.MixedLayers.RetainedMeromorphicDefs
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallNormalDefs
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.BinTransition.SmallRetirementDefs
import Hilbert16.MixedLayers.Weighted.Pending.SmallValueAnalytic
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.MixedLayers.Weighted.SmallSlotDefs
/-!
# The stage-true small-damping value is the head plus a power of the inverse slot times the tail
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem retSplit_inverseRatio_eq {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (E : FlagChartExtension D)
    (z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) :
    smallInverseRatio g E z = z.1 (fastPoleRatio g E).inverseSlot * smallInverseUnitAt g E z := by
  dsimp [smallInverseRatio, smallInverseUnitAt, fastPoleRatio]
  rw [mul_div_assoc]

private theorem retSplit_fullPoly_tail (ν : ℝ) (l J N : ℕ) (h : ℂ)
    (y : ℂ × MixedCoefficientPoint S) (hN : N ≤ J) :
    mixedSmallFullPolynomial S ν l J (h, y) - mixedSmallFullPolynomial S ν l N (h, y) =
      h ^ (N + 1) * ∑ q ∈ Finset.range (J - N),
        mixedSmallDampingSeries S ν l (mixedSmallInverseIndex S ν (N + 1 + q)) y * h ^ q := by
  unfold mixedSmallFullPolynomial
  have hsplit : J + 1 = (N + 1) + (J - N) := by omega
  rw [hsplit, Finset.sum_range_add]
  rw [add_sub_cancel_left]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  rw [pow_add]
  ring

private theorem retSplit_fullPoly_split (ν : ℝ) (l N J : ℕ) (h i0 U : ℂ) (hh : h = i0 * U)
    (w : ℂ × MixedCoefficientPoint S) :
    mixedSmallFullPolynomial S ν l J (h, w) =
      mixedSmallFullPolynomial S ν l (min N J) (h, w) +
        i0 ^ (N + 1) * (U ^ (N + 1) * ∑ q ∈ Finset.range (J - N),
          mixedSmallDampingSeries S ν l (mixedSmallInverseIndex S ν (N + 1 + q)) w * h ^ q) := by
  rcases le_total N J with hNJ | hNJ
  · rw [min_eq_left hNJ]
    have ht := retSplit_fullPoly_tail ν l J N h w hNJ
    have h2 : i0 ^ (N + 1) * U ^ (N + 1) = h ^ (N + 1) := by rw [hh, mul_pow]
    linear_combination ht - (∑ q ∈ Finset.range (J - N),
      mixedSmallDampingSeries S ν l (mixedSmallInverseIndex S ν (N + 1 + q)) w * h ^ q) * h2
  · rw [min_eq_right hNJ, Nat.sub_eq_zero_of_le hNJ]
    simp

private theorem retSplit_base_split {A : PrimitiveFlagMap (.mixed S C) D} {E : FlagChartExtension D}
    (g : MixedUnbalancedGeometry A 0) (ε ε' ν : ℝ) (p : ℤ) (N : ℕ)
    (z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) (pt : MixedCoefficientPoint S) :
    smallBaseValueAt g E ε ε' ν true p z pt =
      smallTrueBaseAt g E ν (min N (fastGevreyDegree ε' p)) z pt +
        z.1 (fastPoleRatio g E).inverseSlot ^ (N + 1) *
          smallTrueTailAt g E ν N (fastGevreyDegree ε' p) z pt := by
  classical
  unfold smallBaseValueAt smallTrueBaseAt smallTrueTailAt
  by_cases hν : ν ∈ smallChargeSet S
  · simp only [hν, if_true, ↓reduceIte, eq_self_iff_true]
    have key : ∀ l : ℕ, mixedSmallFullPolynomial S ν l (fastGevreyDegree ε' p)
        (smallInverseRatio g E z, (fastSlotAt g z.1 .shift trivial, pt)) =
        mixedSmallFullPolynomial S ν l (min N (fastGevreyDegree ε' p))
          (smallInverseRatio g E z, (fastSlotAt g z.1 .shift trivial, pt)) +
        z.1 (fastPoleRatio g E).inverseSlot ^ (N + 1) *
          (smallInverseUnitAt g E z ^ (N + 1) * ∑ q ∈ Finset.range (fastGevreyDegree ε' p - N),
            mixedSmallDampingSeries S ν l (mixedSmallInverseIndex S ν (N + 1 + q))
              (fastSlotAt g z.1 .shift trivial, pt) * smallInverseRatio g E z ^ q) := by
      intro l
      exact retSplit_fullPoly_split ν l N _ _ _ _ (retSplit_inverseRatio_eq g E z) _
    have hXZ : ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
        smallClockPrefactor g ν l z.1 * mixedSmallFullPolynomial S ν l (fastGevreyDegree ε' p)
          (smallInverseRatio g E z, (fastSlotAt g z.1 .shift trivial, pt)) =
        ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
          smallClockPrefactor g ν l z.1 * mixedSmallFullPolynomial S ν l (min N (fastGevreyDegree ε' p))
            (smallInverseRatio g E z, (fastSlotAt g z.1 .shift trivial, pt)) +
        z.1 (fastPoleRatio g E).inverseSlot ^ (N + 1) *
          ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
            smallClockPrefactor g ν l z.1 * (smallInverseUnitAt g E z ^ (N + 1) *
              ∑ q ∈ Finset.range (fastGevreyDegree ε' p - N),
                mixedSmallDampingSeries S ν l (mixedSmallInverseIndex S ν (N + 1 + q))
                  (fastSlotAt g z.1 .shift trivial, pt) * smallInverseRatio g E z ^ q) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro l _
      rw [key l]
      ring
    rw [hXZ]
    ring
  · simp only [hν, if_false, ↓reduceIte]
    simp

private theorem retSplit_base_eq_trueBase {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (g : MixedUnbalancedGeometry A 0) (ε ε' ν : ℝ) (p : ℤ) (J : ℕ)
    (hJ : fastGevreyDegree ε' p = J)
    (z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) (pt : MixedCoefficientPoint S) :
    smallBaseValueAt g E ε ε' ν true p z pt = smallTrueBaseAt g E ν J z pt := by
  subst hJ
  simp [smallBaseValueAt, smallTrueBaseAt]

private theorem retSplit_slotShift_zero {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (ν : ℝ) (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    smallSlotShift g ν 0 z = z := by
  funext t
  cases h : ((fastSlotEquiv g).symm t).1 <;> simp [smallSlotShift, h, fastClockShift, fastSlotShift]

private theorem retSplit_slotShift_inverseSlot {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (E : FlagChartExtension D) (ν : ℝ)
    (v : ℂ × ℂ) (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    smallSlotShift g ν v z (fastPoleRatio g E).inverseSlot = z (fastPoleRatio g E).inverseSlot := by
  let inv : FastSlotIndex g := ⟨FastSlot.inverse, by simp [FastSlot.Valid]⟩
  have hinv : (fastPoleRatio g E).inverseSlot = fastSlotEquiv g inv := by rfl
  have hslot : ((fastSlotEquiv g).symm (fastPoleRatio g E).inverseSlot).1 = FastSlot.inverse := by
    rw [hinv, Equiv.symm_apply_apply]
  simp [smallSlotShift, fastSlotShift, hslot]

private theorem retSplit_coeffRoom_mono (G : MixedTreeCoefficients S) {c₁ c₂ : ℝ}
    (hc₂ : 0 < c₂) (hc : c₂ ≤ c₁) :
    mixedSmallCoefficientRoom G c₁ ⊆ mixedSmallCoefficientRoom G c₂ := by
  intro x hx
  simp only [mixedSmallCoefficientRoom, mixedCoefficientBox, Set.mem_setOf_eq] at hx ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have hA : (0 : ℝ) ≤ 2 * G.amplitude := by linarith [G.amplitude_positive]
  have hR : (0 : ℝ) ≤ 2 * G.inputRadius := by linarith [G.input_positive]
  have hP : (0 : ℝ) ≤ 2 * G.parameterRadius := by linarith [G.parameter_positive]
  exact ⟨lt_of_lt_of_le h1 (div_le_div_of_nonneg_left hA hc₂ hc),
    lt_of_lt_of_le h2 (div_le_div_of_nonneg_left hA hc₂ hc),
    lt_of_lt_of_le h3 (div_le_div_of_nonneg_left hR hc₂ hc),
    lt_of_lt_of_le h4 (div_le_div_of_nonneg_left hP hc₂ hc)⟩

private theorem retSplit_joint_mem {A : PrimitiveFlagMap (.mixed S C) D} {E : FlagChartExtension D}
    (G : MixedTreeCoefficients S) (g : MixedUnbalancedGeometry A 0) (Y : MixedChartData A E)
    (ε r ν : ℝ) (hr : 0 < r) (p : ℤ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (hy : y ∈ smallPresRoom G g Y ε r ν true p) :
    (y, fastCoefficientPoint Y y.2) ∈ smallJointWideRoom G g Y ε r ν true p := by
  obtain ⟨hO, hC, hS, hN, hD, -, hF⟩ := hy
  have hβ : (1 : ℝ) ≤ mixedContourBase (mixedRoomData S) := one_le_mixedContourBase _
  have hmono := retSplit_coeffRoom_mono G (c₁ := 128 * mixedContourBase (mixedRoomData S))
    (c₂ := 64 * mixedContourBase (mixedRoomData S)) (by linarith) (by linarith)
  refine ⟨hO, hmono hC, fun t => lt_trans (hS t) (by linarith), hN, hD, ?_, hF⟩
  intro h
  exact absurd h (by decide)

private theorem retSplit_trueBase_analyticAt_zero {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D}
    (G : MixedTreeCoefficients S) (g : MixedUnbalancedGeometry A 0) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (Y : MixedChartData A E) (ν : ℝ) (p : ℤ)
    (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (hordinary : y.2 ∈ Y.ordinaryDomain)
    (hJoint : (y, fastCoefficientPoint Y y.2) ∈ smallJointWideRoom G g Y κ.cutoff κ.slot ν true p)
    (ε'' : ℝ) (hε : 0 < ε'') (hle : ε'' ≤ κ.gevrey) (J : ℕ) (hJ : fastGevreyDegree ε'' p = J) :
    AnalyticAt ℂ (fun v : (ℂ × ℂ) × MixedCoefficientPoint S =>
      smallTrueBaseAt g E ν J (smallSlotShift g ν v.1 y.1, y.2)
        (fastCoefficientPoint Y y.2 + v.2)) 0 := by
  let κ' : MixedSmallConstants g G :=
    { κ with
      gevrey := ε''
      gevrey_pos := hε
      gevrey_small := le_trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by norm_num))
          (Real.exp_pos _).le) κ.gevrey_small }
  have hbase := smallBaseValueAt_analyticOnNhd_joint G g I κ' Y ν true p
  have hΨ : AnalyticAt ℂ (fun v : (ℂ × ℂ) × MixedCoefficientPoint S =>
      ((smallSlotShift g ν v.1 y.1, y.2), fastCoefficientPoint Y y.2 + v.2)) 0 := by
    have h := smallValue_shiftPoint_analyticAt g Y ν
      (q := (y, (0 : (ℂ × ℂ) × MixedCoefficientPoint S))) hordinary
    exact h.comp (f := fun v : (ℂ × ℂ) × MixedCoefficientPoint S => (y, v)) (x := 0)
      (analyticAt_const.prod analyticAt_id)
  have hmem0 : ((smallSlotShift g ν (0 : (ℂ × ℂ) × MixedCoefficientPoint S).1 y.1, y.2),
      fastCoefficientPoint Y y.2 + (0 : (ℂ × ℂ) × MixedCoefficientPoint S).2) ∈
        smallJointWideRoom G g Y κ'.cutoff κ'.slot ν true p := by
    have h0 : ((smallSlotShift g ν (0 : (ℂ × ℂ) × MixedCoefficientPoint S).1 y.1, y.2),
        fastCoefficientPoint Y y.2 + (0 : (ℂ × ℂ) × MixedCoefficientPoint S).2) =
          (y, fastCoefficientPoint Y y.2) := by
      simp only [Prod.fst_zero, Prod.snd_zero, add_zero, retSplit_slotShift_zero]
    rw [h0]
    exact hJoint
  have hcomp := AnalyticAt.comp
    (g := fun q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
      smallBaseValueAt g E κ'.cutoff κ'.gevrey ν true p q.1 q.2)
    (f := fun v : (ℂ × ℂ) × MixedCoefficientPoint S =>
      ((smallSlotShift g ν v.1 y.1, y.2), fastCoefficientPoint Y y.2 + v.2))
    (x := (0 : (ℂ × ℂ) × MixedCoefficientPoint S)) (hbase _ hmem0) hΨ
  have heq : (fun v : (ℂ × ℂ) × MixedCoefficientPoint S =>
      smallTrueBaseAt g E ν J (smallSlotShift g ν v.1 y.1, y.2)
        (fastCoefficientPoint Y y.2 + v.2)) =
      (fun q => smallBaseValueAt g E κ'.cutoff κ'.gevrey ν true p q.1 q.2) ∘
        (fun v : (ℂ × ℂ) × MixedCoefficientPoint S =>
          ((smallSlotShift g ν v.1 y.1, y.2), fastCoefficientPoint Y y.2 + v.2)) := by
    funext v
    exact (retSplit_base_eq_trueBase g κ'.cutoff κ'.gevrey ν p J hJ _ _).symm
  rw [heq]
  exact hcomp

private theorem retSplit_jet_add_smul (word : List (Fin a))
    (f g : (ℂ × ℂ) × MixedCoefficientPoint S → ℂ) (c : ℂ)
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    mixedOutputJet C (fun v => f v + c * g v) word 0 =
      mixedOutputJet C f word 0 + c * mixedOutputJet C g word 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
    (hf.eventually_analyticAt.and hg.eventually_analyticAt)
  have key : ∀ w : List (Fin a),
      (∀ v ∈ Metric.ball (0 : (ℂ × ℂ) × MixedCoefficientPoint S) ε,
        AnalyticAt ℂ (mixedOutputJet C f w) v ∧ AnalyticAt ℂ (mixedOutputJet C g w) v) ∧
      (∀ v ∈ Metric.ball (0 : (ℂ × ℂ) × MixedCoefficientPoint S) ε,
        mixedOutputJet C (fun v => f v + c * g v) w v =
          mixedOutputJet C f w v + c * mixedOutputJet C g w v) := by
    intro w
    induction w with
    | nil =>
      exact ⟨fun v hv => hball hv, fun v _ => rfl⟩
    | cons j rest ih =>
      obtain ⟨ihA, ihE⟩ := ih
      have hAn : AnalyticOnNhd ℂ (mixedOutputJet C f rest)
          (Metric.ball (0 : (ℂ × ℂ) × MixedCoefficientPoint S) ε) :=
        fun v hv => (ihA v hv).1
      have hBn : AnalyticOnNhd ℂ (mixedOutputJet C g rest)
          (Metric.ball (0 : (ℂ × ℂ) × MixedCoefficientPoint S) ε) :=
        fun v hv => (ihA v hv).2
      have hdAn := hAn.fderiv
      have hdBn := hBn.fderiv
      have hJetA : ∀ v ∈ Metric.ball (0 : (ℂ × ℂ) × MixedCoefficientPoint S) ε,
          AnalyticAt ℂ (mixedOutputJet C f (j :: rest)) v := by
        intro v hv
        exact ((ContinuousLinearMap.apply ℂ ℂ (mixedDirection (C.layout (Pi.single j 1)))).analyticAt _).comp
          (hdAn v hv)
      have hJetB : ∀ v ∈ Metric.ball (0 : (ℂ × ℂ) × MixedCoefficientPoint S) ε,
          AnalyticAt ℂ (mixedOutputJet C g (j :: rest)) v := by
        intro v hv
        exact ((ContinuousLinearMap.apply ℂ ℂ (mixedDirection (C.layout (Pi.single j 1)))).analyticAt _).comp
          (hdBn v hv)
      refine ⟨fun v hv => ⟨hJetA v hv, hJetB v hv⟩, fun v hv => ?_⟩
      have hev : mixedOutputJet C (fun v => f v + c * g v) rest =ᶠ[nhds v]
          mixedOutputJet C f rest + c • mixedOutputJet C g rest :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hv)
          (fun p hp => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; exact ihE p hp)
      have hdA : DifferentiableAt ℂ (mixedOutputJet C f rest) v := (hAn v hv).differentiableAt
      have hdB : DifferentiableAt ℂ (mixedOutputJet C g rest) v := (hBn v hv).differentiableAt
      have hdcB : DifferentiableAt ℂ (c • mixedOutputJet C g rest) v := hdB.const_smul c
      show fderiv ℂ (mixedOutputJet C (fun v => f v + c * g v) rest) v
            (mixedDirection (C.layout (Pi.single j 1))) =
          fderiv ℂ (mixedOutputJet C f rest) v (mixedDirection (C.layout (Pi.single j 1))) +
            c * fderiv ℂ (mixedOutputJet C g rest) v (mixedDirection (C.layout (Pi.single j 1)))
      rw [hev.fderiv_eq, fderiv_add hdA hdcB, fderiv_const_smul hdB c]
      simp [smul_eq_mul]
  exact (key word).2 0 (Metric.mem_ball_self hε)

/-- On the stage-true room the word jet of the small-damping value is the head jet plus `(Z_k⁻¹)^(N+1)` times the tail
jet. Source: `08-mixed.tex:1130–1135,1166–1183`.

Proof sketch. Pointwise algebra first: for every `y`, `pt` and `J := fastGevreyDegree κ.gevrey p`,
`smallBaseValueAt g E κ.cutoff κ.gevrey ν true p y pt = smallTrueBaseAt g E ν (min N J) y pt +
y.1 i0 ^ (N+1) * smallTrueTailAt g E ν N J y pt` (`i0` the inverse slot): unfold, split on `ν ∈ smallChargeSet S`; if
`J ≤ N` then `min N J = J` and `range (J - N) = ∅`; otherwise split `mixedSmallFullPolynomial` at `N` (as the private
`mixedSmallFullPolynomial_tail`, SmallFinalAgree.lean:276) and use `smallInverseRatio g E y = y.1 i0 * smallInverseUnitAt g E y`
(`fastPoleRatio`'s `inverseSlot`, `mul_div_assoc`; as `smallInverseRatio_eq_slot_mul_unit`, SmallFinalAgree.lean:297).
The shift `smallSlotShift g ν v.1` does not move the inverse slot (its `match` falls to `fastSlotShift`, whose
`.inverse` case is `z t`; as `smallSlotShift_inverseSlot`, SmallFinalAgree.lean:420), so the identity holds for the shifted
values at every `v` with the constant factor `y.1 i0 ^ (N+1)`. Then the jets: `mixedOutputJet` of a sum of functions
analytic near `0` is the sum of the jets, and a constant factor passes through (as `mixedOutputJet_add_on`,
`mixedOutputJet_const_mul`, FastBinTransitionEstimate.lean:5001,5231). Analyticity near `v = 0` at a room point: the head
and tail are finite sums of products of slots, the clock prefactors, `smallInverseRatio` (nonzero denominator on the room)
and `mixedSmallDampingSeries` (analytic on `mixedSmallDampingRoom`, `mixedSmall_dampingSeries_analytic_bound`), composed
with the analytic shift (`smallValue_shiftPoint_analyticAt`, SmallValueAnalytic.lean:1922); the room is open, so the shifted
points stay in it for small `v`. -/
theorem smallRetirement_value_split {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (G : MixedTreeCoefficients S) (I : MixedSmallInputs G) (κ : MixedSmallConstants g G) (word : List (Fin a))
    (ν : ℝ) (p : ℤ) (N : ℕ) (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (hy : y ∈ smallPresRoom G g (fastChartData A) κ.cutoff κ.slot ν true p) :
    smallValue g (fastChartData A) word κ.cutoff κ.gevrey ν true p y =
      smallRetirementHead g (fastChartData A) word κ.gevrey ν p N y +
        y.1 (fastPoleRatio g (fastExtension D)).inverseSlot ^ (N + 1) *
          smallRetirementTail g (fastChartData A) word κ.gevrey ν p N y := by
  have hordinary : y.2 ∈ (fastChartData A).ordinaryDomain := by
    obtain ⟨h, -⟩ := hy
    exact h
  have hJoint := retSplit_joint_mem G g (fastChartData A) κ.cutoff κ.slot ν κ.slot_pos p y hy
  have hpt : ∀ v : (ℂ × ℂ) × MixedCoefficientPoint S,
      smallBaseValueAt g (fastExtension D) κ.cutoff κ.gevrey ν true p
          (smallSlotShift g ν v.1 y.1, y.2) (fastCoefficientPoint (fastChartData A) y.2 + v.2) =
        smallTrueBaseAt g (fastExtension D) ν (min N (fastGevreyDegree κ.gevrey p))
            (smallSlotShift g ν v.1 y.1, y.2) (fastCoefficientPoint (fastChartData A) y.2 + v.2) +
          y.1 (fastPoleRatio g (fastExtension D)).inverseSlot ^ (N + 1) *
            smallTrueTailAt g (fastExtension D) ν N (fastGevreyDegree κ.gevrey p)
              (smallSlotShift g ν v.1 y.1, y.2) (fastCoefficientPoint (fastChartData A) y.2 + v.2) := by
    intro v
    rw [retSplit_base_split]
    dsimp only
    rw [retSplit_slotShift_inverseSlot]
  have hfun : smallValueShift g (fastChartData A) κ.cutoff κ.gevrey ν true p y =
      fun v => smallTrueBaseAt g (fastExtension D) ν (min N (fastGevreyDegree κ.gevrey p))
            (smallSlotShift g ν v.1 y.1, y.2) (fastCoefficientPoint (fastChartData A) y.2 + v.2) +
          y.1 (fastPoleRatio g (fastExtension D)).inverseSlot ^ (N + 1) *
            smallTrueTailAt g (fastExtension D) ν N (fastGevreyDegree κ.gevrey p)
              (smallSlotShift g ν v.1 y.1, y.2) (fastCoefficientPoint (fastChartData A) y.2 + v.2) :=
    funext hpt
  have hJa : AnalyticAt ℂ (fun v : (ℂ × ℂ) × MixedCoefficientPoint S =>
      smallTrueBaseAt g (fastExtension D) ν (fastGevreyDegree κ.gevrey p)
        (smallSlotShift g ν v.1 y.1, y.2) (fastCoefficientPoint (fastChartData A) y.2 + v.2)) 0 :=
    retSplit_trueBase_analyticAt_zero G g I κ (fastChartData A) ν p y hordinary hJoint
      κ.gevrey κ.gevrey_pos le_rfl _ rfl
  have hJa' : AnalyticAt ℂ (smallValueShift g (fastChartData A) κ.cutoff κ.gevrey ν true p y) 0 := by
    have heq : smallValueShift g (fastChartData A) κ.cutoff κ.gevrey ν true p y =
        fun v : (ℂ × ℂ) × MixedCoefficientPoint S =>
          smallTrueBaseAt g (fastExtension D) ν (fastGevreyDegree κ.gevrey p)
            (smallSlotShift g ν v.1 y.1, y.2) (fastCoefficientPoint (fastChartData A) y.2 + v.2) :=
      funext fun v => retSplit_base_eq_trueBase (E := fastExtension D) g κ.cutoff κ.gevrey ν p
        (fastGevreyDegree κ.gevrey p) rfl _ _
    rw [heq]
    exact hJa
  have hHa : AnalyticAt ℂ (fun v : (ℂ × ℂ) × MixedCoefficientPoint S =>
      smallTrueBaseAt g (fastExtension D) ν (min N (fastGevreyDegree κ.gevrey p))
        (smallSlotShift g ν v.1 y.1, y.2) (fastCoefficientPoint (fastChartData A) y.2 + v.2)) 0 := by
    rcases lt_or_ge N (fastGevreyDegree κ.gevrey p) with hNJ | hNJ
    · have hN1 : (N : ℝ) + 1 ≤ ((fastGevreyDegree κ.gevrey p : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hNJ
      have hJle : ((fastGevreyDegree κ.gevrey p : ℕ) : ℝ) ≤ κ.gevrey * 2 ^ p :=
        Nat.floor_le (mul_pos κ.gevrey_pos (by positivity)).le
      refine retSplit_trueBase_analyticAt_zero G g I κ (fastChartData A) ν p y hordinary hJoint
        ((N + 1 / 2 : ℝ) / 2 ^ p) (by positivity) ?_ (min N (fastGevreyDegree κ.gevrey p)) ?_
      · rw [div_le_iff₀ (by positivity)]
        linarith
      · rw [min_eq_left hNJ.le]
        unfold fastGevreyDegree
        rw [div_mul_cancel₀ _ (by positivity), Nat.floor_eq_iff (by positivity)]
        constructor <;> push_cast <;> linarith
    · exact retSplit_trueBase_analyticAt_zero G g I κ (fastChartData A) ν p y hordinary hJoint
        κ.gevrey κ.gevrey_pos le_rfl _ (by rw [min_eq_right hNJ])
  unfold smallValue smallRetirementHead smallRetirementTail
  rw [hfun]
  by_cases hc : y.1 (fastPoleRatio g (fastExtension D)).inverseSlot ^ (N + 1) = 0
  · simp only [hc, zero_mul, add_zero]
  · have hT : (fun v : (ℂ × ℂ) × MixedCoefficientPoint S =>
        smallTrueTailAt g (fastExtension D) ν N (fastGevreyDegree κ.gevrey p)
          (smallSlotShift g ν v.1 y.1, y.2) (fastCoefficientPoint (fastChartData A) y.2 + v.2)) =
        fun v => (y.1 (fastPoleRatio g (fastExtension D)).inverseSlot ^ (N + 1))⁻¹ *
          (smallValueShift g (fastChartData A) κ.cutoff κ.gevrey ν true p y v -
            smallTrueBaseAt g (fastExtension D) ν (min N (fastGevreyDegree κ.gevrey p))
              (smallSlotShift g ν v.1 y.1, y.2) (fastCoefficientPoint (fastChartData A) y.2 + v.2)) := by
      funext v
      have h1 : smallValueShift g (fastChartData A) κ.cutoff κ.gevrey ν true p y v =
          smallTrueBaseAt g (fastExtension D) ν (min N (fastGevreyDegree κ.gevrey p))
              (smallSlotShift g ν v.1 y.1, y.2) (fastCoefficientPoint (fastChartData A) y.2 + v.2) +
            y.1 (fastPoleRatio g (fastExtension D)).inverseSlot ^ (N + 1) *
              smallTrueTailAt g (fastExtension D) ν N (fastGevreyDegree κ.gevrey p)
                (smallSlotShift g ν v.1 y.1, y.2) (fastCoefficientPoint (fastChartData A) y.2 + v.2) :=
        congrFun hfun v
      rw [h1, add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    have hTa : AnalyticAt ℂ (fun v : (ℂ × ℂ) × MixedCoefficientPoint S =>
        smallTrueTailAt g (fastExtension D) ν N (fastGevreyDegree κ.gevrey p)
          (smallSlotShift g ν v.1 y.1, y.2) (fastCoefficientPoint (fastChartData A) y.2 + v.2)) 0 := by
      rw [hT]
      exact analyticAt_const.mul (hJa'.sub hHa)
    exact retSplit_jet_add_smul word _ _ _ hHa hTa

end Hilbert16.MixedLayers
