import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.FlagScalePerturb
/-!
# The inverse argument moves by a small relative amount on small balls around a test input
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem fast_flagScaleStep_iterate_stable (F : FlagSignature m k)
    (B : ComplexSpace m) (X : ComplexSpace k) :
    ∀ r : ℕ, ∀ i : Fin m, m - r ≤ i.val →
      (flagScaleStep F B X)^[r + 1] 0 i = (flagScaleStep F B X)^[r] 0 i := by
  intro r
  induction r with
  | zero =>
      intro i hi
      omega
  | succ r ih =>
      intro i hi
      let T := flagScaleStep F B X
      have hleft : (T^[r + 1 + 1] 0) i = T (T^[r + 1] 0) i := by
        exact congrFun (Function.iterate_succ_apply' T (r + 1) 0) i
      have hright : (T^[r + 1] 0) i = T (T^[r] 0) i := by
        exact congrFun (Function.iterate_succ_apply' T r 0) i
      rw [hleft, hright]
      change flagScaleStep F B X (T^[r + 1] 0) i =
        flagScaleStep F B X (T^[r] 0) i
      by_cases hfree : i ∈ Set.range F.freeNode
      · simp [flagScaleStep, hfree]
      · simp only [flagScaleStep, dite_eq_right hfree]
        apply congrArg Complex.exp
        apply congrArg (fun z : ℂ => z + B i)
        apply Finset.sum_congr rfl
        intro q _
        by_cases hqi : q ≤ i
        · have hzero := F.triangular i q hqi
          simp [hzero]
        · have hiq : i < q := lt_of_not_ge hqi
          have hq : m - r ≤ q.val := by
            have hval : i.val < q.val := by
              simpa only [Fin.lt_def] using hiq
            omega
          rw [ih q hq]

private theorem fast_flagScaleVector_fixed (F : FlagSignature m k)
    (B : ComplexSpace m) (X : ComplexSpace k) :
    flagScaleStep F B X (flagScaleVector F B X) = flagScaleVector F B X := by
  have hstable : ∀ i : Fin m,
      (flagScaleStep F B X)^[m + 1] 0 i = (flagScaleStep F B X)^[m] 0 i := by
    intro i
    exact fast_flagScaleStep_iterate_stable F B X m i (by omega)
  funext i
  simpa only [flagScaleVector, Function.iterate_succ_apply'] using hstable i

private theorem fast_flagScaleVector_dependent (F : FlagSignature m k)
    (B : ComplexSpace m) (X : ComplexSpace k) {i : Fin m}
    (hi : i ∉ Set.range F.freeNode) :
    flagScaleVector F B X i =
      Complex.exp (∑ q, (F.coefficient i q : ℂ) * flagScaleVector F B X q + B i) := by
  have h := congrFun (fast_flagScaleVector_fixed F B X) i
  change flagScaleStep F B X (flagScaleVector F B X) i = _ at h
  simp [flagScaleStep, hi] at h
  exact h.symm

private theorem fast_flagScaleVector_free (F : FlagSignature m k)
    (B : ComplexSpace m) (X : ComplexSpace k) {i : Fin m}
    (hi : i ∈ Set.range F.freeNode) :
    flagScaleVector F B X i = X (Classical.choose hi) := by
  have h := congrFun (fast_flagScaleVector_fixed F B X) i
  change flagScaleStep F B X (flagScaleVector F B X) i = _ at h
  simp [flagScaleStep, hi] at h
  exact h.symm

private theorem fast_flagScaleVector_perturb (F : FlagSignature m k) (j : Fin m)
    {B B' : ComplexSpace m} {X X' : ComplexSpace k} {W δ : ℝ}
    (hW : 1 ≤ W) (hδ : 0 ≤ δ)
    (hZ : ∀ i, j ≤ i → ‖flagScaleVector F B X i‖ ≤ W)
    (hB : ∀ i, ‖B' i - B i‖ ≤ δ)
    (hX : ∀ t, j ≤ F.freeNode t → ‖X' t - X t‖ ≤ δ)
    (hsmall : δ * (4 * (1 + ∑ i, ∑ q, |F.coefficient i q|) * W) ^ m ≤ 1) :
    ∀ i, j ≤ i →
      ‖flagScaleVector F B' X' i - flagScaleVector F B X i‖ ≤
        δ * (4 * (1 + ∑ i, ∑ q, |F.coefficient i q|) * W) ^ m := by
  classical
  let Sc : ℝ := ∑ i, ∑ q, |F.coefficient i q|
  let Q : ℝ := 4 * (1 + Sc) * W
  have hSc : 0 ≤ Sc := by positivity
  have hQ : 1 ≤ Q := by dsimp [Q]; nlinarith [hW, hSc]
  have hQSc : 1 + Sc ≤ Q := by
    dsimp [Q]
    nlinarith [hW, hSc]
  have hfactor : 2 * W * (1 + Sc) ≤ Q := by
    dsimp [Q]
    nlinarith [hW, hSc]
  have hsmall' : δ * Q ^ m ≤ 1 := by simpa [Q, Sc] using hsmall
  have hstep : ∀ (r : ℕ) (i : Fin m), m - r ≤ i.val → j ≤ i →
      ‖flagScaleVector F B' X' i - flagScaleVector F B X i‖ ≤ δ * Q ^ (m - i.val) := by
    intro r
    induction r with
    | zero =>
        intro i hi hji
        omega
    | succ r ih =>
        intro i hi hji
        by_cases htail : m - r ≤ i.val
        · exact ih i htail hji
        · have hnew : i.val = m - (r + 1) := by omega
          by_cases hfree : i ∈ Set.range F.freeNode
          · let t := Classical.choose hfree
            have ht : F.freeNode t = i := Classical.choose_spec hfree
            rw [fast_flagScaleVector_free F B' X' hfree,
              fast_flagScaleVector_free F B X hfree]
            have hjt : j ≤ F.freeNode t := by simpa [ht] using hji
            have hXt := hX t hjt
            have hq : 1 ≤ Q ^ (m - i.val) := one_le_pow₀ hQ
            calc
              ‖X' t - X t‖ ≤ δ := hXt
              _ ≤ δ * Q ^ (m - i.val) := by nlinarith [hδ, hq]
          · let Z' : Fin m → ℂ := flagScaleVector F B' X'
            let Z : Fin m → ℂ := flagScaleVector F B X
            let d : ℕ := m - (i.val + 1)
            have hd : d + 1 = m - i.val := by
              dsimp [d]
              omega
            have hrec : ∀ q : Fin m, i < q →
                ‖Z' q - Z q‖ ≤ δ * Q ^ (m - q.val) := by
              intro q hiq
              have htailq : m - r ≤ q.val := by
                have hval : i.val < q.val := by simpa only [Fin.lt_def] using hiq
                omega
              exact ih q htailq (le_trans hji (le_of_lt hiq))
            have hdep' := fast_flagScaleVector_dependent F B' X' hfree
            have hdep := fast_flagScaleVector_dependent F B X hfree
            let U' : ℂ := ∑ q, (F.coefficient i q : ℂ) * Z' q + B' i
            let U : ℂ := ∑ q, (F.coefficient i q : ℂ) * Z q + B i
            let Δ : ℂ := U' - U
            have hU' : Z' i = Complex.exp U' := by simpa [Z', U'] using hdep'
            have hU : Z i = Complex.exp U := by simpa [Z, U] using hdep
            have hΔeq : Δ =
                (∑ q, (F.coefficient i q : ℂ) * (Z' q - Z q)) + (B' i - B i) := by
              dsimp [Δ, U', U]
              have hsplit :
                  (∑ q, (F.coefficient i q : ℂ) * Z' q) + B' i -
                    ((∑ q, (F.coefficient i q : ℂ) * Z q) + B i) =
                    ((∑ q, (F.coefficient i q : ℂ) * Z' q) -
                      (∑ q, (F.coefficient i q : ℂ) * Z q)) + (B' i - B i) := by abel
              rw [hsplit, ← Finset.sum_sub_distrib]
              congr 1
              apply Finset.sum_congr rfl
              intro q _
              ring
            have hrowSum : ∑ q, |F.coefficient i q| ≤ Sc := by
              dsimp [Sc]
              exact Finset.single_le_sum
                (f := fun a : Fin m => ∑ q, |F.coefficient a q|)
                (fun a _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
                (Finset.mem_univ i)
            have hDeltaSum :
                ‖∑ q, (F.coefficient i q : ℂ) * (Z' q - Z q)‖ ≤
                  Sc * (δ * Q ^ d) := by
              calc
                ‖∑ q, (F.coefficient i q : ℂ) * (Z' q - Z q)‖ ≤
                    ∑ q, ‖(F.coefficient i q : ℂ) * (Z' q - Z q)‖ := norm_sum_le _ _
                _ ≤ ∑ q, |F.coefficient i q| * (δ * Q ^ d) := by
                    apply Finset.sum_le_sum
                    intro q _
                    by_cases hiq : i < q
                    · have hpow : m - q.val ≤ d := by
                        dsimp [d]
                        have hval : i.val < q.val := by simpa only [Fin.lt_def] using hiq
                        omega
                      have hbound := hrec q hiq
                      calc
                        ‖(F.coefficient i q : ℂ) * (Z' q - Z q)‖ =
                            |F.coefficient i q| * ‖Z' q - Z q‖ := by
                              simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                        _ ≤ |F.coefficient i q| * (δ * Q ^ (m - q.val)) :=
                              mul_le_mul_of_nonneg_left hbound (abs_nonneg _)
                        _ ≤ |F.coefficient i q| * (δ * Q ^ d) := by
                              gcongr
                    · have hqi : q ≤ i := le_of_not_gt hiq
                      have hzero := F.triangular i q hqi
                      simp [hzero]
                _ = (∑ q, |F.coefficient i q|) * (δ * Q ^ d) := by
                    rw [← Finset.sum_mul]
                _ ≤ Sc * (δ * Q ^ d) :=
                    mul_le_mul_of_nonneg_right hrowSum (by positivity)
            have hQpow : 1 ≤ Q ^ d := one_le_pow₀ hQ
            have hDeltabound : ‖Δ‖ ≤ (1 + Sc) * (δ * Q ^ d) := by
              rw [hΔeq]
              calc
                ‖(∑ q, (F.coefficient i q : ℂ) * (Z' q - Z q)) + (B' i - B i)‖ ≤
                    ‖∑ q, (F.coefficient i q : ℂ) * (Z' q - Z q)‖ + ‖B' i - B i‖ := norm_add_le _ _
                _ ≤ Sc * (δ * Q ^ d) + δ := add_le_add hDeltaSum (hB i)
                _ ≤ (1 + Sc) * (δ * Q ^ d) := by nlinarith [hδ, hSc, hQpow]
            have hdle : d + 1 ≤ m := by dsimp [d]; omega
            have hDeltaLeOne : ‖Δ‖ ≤ 1 := by
              calc
                ‖Δ‖ ≤ (1 + Sc) * (δ * Q ^ d) := hDeltabound
                _ ≤ Q * (δ * Q ^ d) :=
                    mul_le_mul_of_nonneg_right hQSc (by positivity)
                _ = δ * Q ^ (d + 1) := by rw [pow_succ]; ring
                _ ≤ δ * Q ^ m := by
                    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ hdle) hδ
                _ ≤ 1 := hsmall'
            have hdiff : Z' i - Z i = Z i * (Complex.exp Δ - 1) := by
              rw [hU', hU]
              have hUadd : U' = U + Δ := by dsimp [Δ]; ring
              rw [hUadd, Complex.exp_add]
              ring
            have hnormExp := Complex.norm_exp_sub_one_le hDeltaLeOne
            have hZi : ‖Z i‖ ≤ W := by simpa [Z] using hZ i hji
            calc
              ‖Z' i - Z i‖ = ‖Z i‖ * ‖Complex.exp Δ - 1‖ := by rw [hdiff, norm_mul]
              _ ≤ W * (2 * ‖Δ‖) :=
                mul_le_mul hZi hnormExp (norm_nonneg _) (by positivity)
              _ ≤ W * (2 * ((1 + Sc) * (δ * Q ^ d))) := by gcongr
              _ = (2 * W * (1 + Sc)) * (δ * Q ^ d) := by ring
              _ ≤ Q * (δ * Q ^ d) :=
                mul_le_mul_of_nonneg_right hfactor (by positivity)
              _ = δ * Q ^ (d + 1) := by rw [pow_succ]; ring
              _ = δ * Q ^ (m - i.val) := by rw [hd]
  intro i hji
  have h := hstep m i (by omega) hji
  have hpow : m - i.val ≤ m := by omega
  calc
    ‖flagScaleVector F B' X' i - flagScaleVector F B X i‖ ≤ δ * Q ^ (m - i.val) := h
    _ ≤ δ * Q ^ m := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ hpow) hδ

private theorem fastBackground_lipschitz {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 1} {Φ : MixedFastChartLibrary S}
    (κ : MixedFastConstants g Φ) (l : Fin m) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
        ∀ w' ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
          ‖(fastExtension D).background w l - (fastExtension D).background w' l‖ ≤
            L * ‖w - w'‖ := by
  let E := fastExtension D
  let s := Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius)
  have hs : IsCompact s := isCompact_closedBall _ _
  have hsub : s ⊆ E.domain := by
    intro w hw
    have hw4 : w ∈ Metric.ball (fun i => (b i : ℂ)) (4 * κ.radius) :=
      Metric.closedBall_subset_ball (by linarith [κ.radius_pos]) hw
    have h := κ.ball_inside hw4
    simp only [MixedChartData.ordinaryDomain, Set.mem_inter_iff] at h
    exact h.1.1.1
  have hloc : LocallyLipschitzOn s (fun w => E.background w l) := by
    intro w hw
    obtain ⟨K, t, ht, hK⟩ := (E.background_analytic l w (hsub hw)).contDiffAt.exists_lipschitzOnWith
    refine ⟨K, s ∩ t, ?_, hK.mono Set.inter_subset_right⟩
    exact inter_mem_nhdsWithin _ ht
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs hloc
  refine ⟨(K : ℝ) + 1, by positivity, ?_⟩
  intro w hw w' hw'
  have hdist := (lipschitzOnWith_iff_dist_le_mul.mp hK) w hw w' hw'
  have hnorm : ‖E.background w l - E.background w' l‖ ≤ (K : ℝ) * ‖w - w'‖ := by
    simpa only [dist_eq_norm] using hdist
  calc
    ‖E.background w l - E.background w' l‖ ≤ (K : ℝ) * ‖w - w'‖ := hnorm
    _ ≤ ((K : ℝ) + 1) * ‖w - w'‖ := by
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

private theorem fastInverseArgument_exp {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (ν : ℝ) (hν : 0 ≤ ν)
    (x : ComplexSpace (n + k)) :
    (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument
        (fastPoleRatio g (fastExtension D)).inverseSlot x =
      Complex.exp (-(∑ l, (F.coefficient g.ratioNode l : ℂ) *
        flagScales (fastExtension D) x l +
        (fastExtension D).background (complexOrdinaryPart x) g.ratioNode)) := by
  let inv : FastSlotIndex g := ⟨.inverse, by change True; trivial⟩
  have hinv : (fastPoleRatio g (fastExtension D)).inverseSlot = fastSlotEquiv g inv := by
    rfl
  have hslot :
      ((fastSlotEquiv g).symm ((fastPoleRatio g (fastExtension D)).inverseSlot)).1 =
        FastSlot.inverse := by
    rw [hinv]
    rw [Equiv.symm_apply_apply]
  have hrow :
      (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent
        (fastPoleRatio g (fastExtension D)).inverseSlot = F.coefficient g.ratioNode := by
    change fastSlotExponent g (fastOmega S : ℝ) ν
      (((fastSlotEquiv g).symm ((fastPoleRatio g (fastExtension D)).inverseSlot)).1) = _
    rw [hslot]
    rfl
  have hfactor :
      (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).factor
        (fastPoleRatio g (fastExtension D)).inverseSlot (complexOrdinaryPart x) =
          Complex.exp (-(fastExtension D).background (complexOrdinaryPart x) g.ratioNode) := by
    change fastSlotFactor g (fastChartData A) (fastOmega S : ℝ) ν
      (((fastSlotEquiv g).symm ((fastPoleRatio g (fastExtension D)).inverseSlot)).1)
      (complexOrdinaryPart x) = _
    rw [hslot]
    rfl
  change flagShiftFrom (fastExtension D) 0
      ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent
        ((fastPoleRatio g (fastExtension D)).inverseSlot)) x *
      (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).factor
        (fastPoleRatio g (fastExtension D)).inverseSlot (complexOrdinaryPart x) = _
  rw [hrow, hfactor]
  simp only [flagShiftFrom, Nat.zero_le, ↓reduceIte]
  rw [show -(∑ l, (F.coefficient g.ratioNode l : ℂ) * flagScales (fastExtension D) x l +
      (fastExtension D).background (complexOrdinaryPart x) g.ratioNode) =
        (-(∑ l, (F.coefficient g.ratioNode l : ℂ) * flagScales (fastExtension D) x l)) +
          (-(fastExtension D).background (complexOrdinaryPart x) g.ratioNode) by ring,
    ← Complex.exp_add]

set_option maxHeartbeats 1000000

/-- Along small balls around a test input the inverse argument changes by a small multiple of its own size.
Source: `08-mixed.tex:1144–1183`. -/
theorem fastInverseArgument_relative_motion {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (ν : ℝ)
    (hν : 0 ≤ ν) :
    ∃ C₀ κ₃ c₃ : ℝ, 1 ≤ C₀ ∧ 0 ≤ κ₃ ∧ 0 ≤ c₃ ∧
      ∀ (j : ℕ) (W s ε : ℝ), j ≤ g.retirementNode.val → 1 ≤ W → 0 ≤ s → 0 < ε → ε ≤ 1 →
      ∀ x₀ x : ComplexSpace (n + k),
        complexOrdinaryPart x₀ ∈ Metric.ball (fun i => (b i : ℂ)) κ.radius →
        (∀ l : Fin m, j ≤ l.val → ‖flagScales (fastExtension D) x₀ l‖ ≤ W) →
        (∀ l : Fin m, j ≤ l.val → |(flagScales (fastExtension D) x₀ l).re| ≤ s) →
        ‖x - x₀‖ < ε / (C₀ * W) ^ (m + 1) →
        ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument
            (fastPoleRatio g (fastExtension D)).inverseSlot x -
          (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument
            (fastPoleRatio g (fastExtension D)).inverseSlot x₀‖ ≤
          ε * κ₃ * Real.exp (c₃ * s) *
            ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument
              (fastPoleRatio g (fastExtension D)).inverseSlot x₀‖ := by
  choose Ls hLs using fun l : Fin m => fastBackground_lipschitz (A := A) (g := g) κ l
  let L : ℝ := ∑ l, Ls l
  have hLsnonneg : ∀ l : Fin m, 0 ≤ Ls l := fun l => (hLs l).1
  have hLnonneg : 0 ≤ L := by
    dsimp [L]
    exact Finset.sum_nonneg fun l _ => hLsnonneg l
  have hL : ∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
      ∀ l : Fin m, ∀ w' ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius),
        ‖(fastExtension D).background w l - (fastExtension D).background w' l‖ ≤
          L * ‖w - w'‖ := by
    intro w hw l w' hw'
    have hsingle : Ls l ≤ ∑ q, Ls q :=
      Finset.single_le_sum (f := Ls) (fun q _ => hLsnonneg q) (Finset.mem_univ l)
    calc
      ‖(fastExtension D).background w l - (fastExtension D).background w' l‖ ≤
          Ls l * ‖w - w'‖ := (hLs l).2 w hw w' hw'
      _ ≤ L * ‖w - w'‖ := by
        dsimp [L]
        exact mul_le_mul_of_nonneg_right hsingle (norm_nonneg _)
  let rowNorm : ℝ := ∑ l, |F.coefficient g.ratioNode l|
  let R : ℝ := 1 + rowNorm
  let Sc : ℝ := ∑ i, ∑ l, |F.coefficient i l|
  let T : ℝ := 4 * (1 + Sc)
  let C₀ : ℝ := 1 + 2 / κ.radius + (L + 1) * R * T
  have hrowNorm : 0 ≤ rowNorm := by positivity
  have hR : 1 ≤ R := by dsimp [R]; nlinarith [hrowNorm]
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) hR
  have hSc : 0 ≤ Sc := by positivity
  have hT : 1 ≤ T := by dsimp [T]; nlinarith [hSc]
  have hLplus : 0 ≤ L + 1 := by linarith [hLnonneg]
  have hRnonneg : 0 ≤ R := by linarith [hR]
  have hTnonneg : 0 ≤ T := by linarith [hT]
  have hprod : 0 ≤ (L + 1) * R * T :=
    mul_nonneg (mul_nonneg hLplus hRnonneg) hTnonneg
  have hinvnonneg : 0 ≤ 2 / κ.radius := div_nonneg (by norm_num) κ.radius_pos.le
  have hC₀ : 1 ≤ C₀ := by dsimp [C₀]; nlinarith [hprod, hinvnonneg]
  have hC₀pos : 0 < C₀ := lt_of_lt_of_le (by norm_num) hC₀
  have hC₀rad : 2 / κ.radius ≤ C₀ := by
    dsimp [C₀]
    calc
      2 / κ.radius ≤ 1 + 2 / κ.radius := by linarith
      _ ≤ 1 + 2 / κ.radius + (L + 1) * R * T := le_add_of_nonneg_right hprod
  have hC₀big : (L + 1) * R * T ≤ C₀ := by
    dsimp [C₀]
    have hradnonneg : 0 ≤ 1 + 2 / κ.radius := by linarith [hinvnonneg]
    calc
      (L + 1) * R * T ≤ (1 + 2 / κ.radius) + (L + 1) * R * T :=
        le_add_of_nonneg_left hradnonneg
      _ = 1 + 2 / κ.radius + (L + 1) * R * T := by ring
  have hfactorC₀ : (L + 1) * R ≤ C₀ := by
    have hnonneg : 0 ≤ (L + 1) * R := mul_nonneg hLplus hRnonneg
    have hmul := mul_le_mul_of_nonneg_left hT hnonneg
    exact le_trans (by simpa only [mul_one] using hmul) hC₀big
  have hCLR : L * R ≤ C₀ := by
    have hLR : L * R ≤ (L + 1) * R :=
      mul_le_mul_of_nonneg_right (by linarith [hLnonneg]) hRnonneg
    exact le_trans hLR hfactorC₀
  have hC₀T : T ≤ C₀ := by
    have hfac : 1 ≤ (L + 1) * R := by
      calc
        1 = 1 * 1 := by ring
        _ ≤ (L + 1) * R := mul_le_mul (by linarith [hLnonneg]) hR (by norm_num) hLplus
    have hmul := mul_le_mul_of_nonneg_right hfac hTnonneg
    exact le_trans (by simpa only [one_mul] using hmul) hC₀big
  refine ⟨C₀, 2, 0, hC₀, by norm_num, by norm_num, ?_⟩
  intro j W s ε hj hW hs hε hεle x₀ x hx₀ hxscales hxreal hclose
  let den : ℝ := (C₀ * W) ^ (m + 1)
  have hbase : 1 ≤ C₀ * W := by nlinarith [hC₀, hW]
  have hdenC₀ : C₀ ≤ den := by
    dsimp [den]
    rw [pow_succ]
    have hp : 1 ≤ (C₀ * W) ^ m := one_le_pow₀ hbase
    nlinarith [hp, hbase]
  have hdenpos : 0 < den := by
    dsimp [den]
    exact pow_pos (lt_of_lt_of_le (by norm_num) hbase) _
  have hrad : ε / den ≤ ε / C₀ :=
    div_le_div_of_nonneg_left hε.le hC₀pos hdenC₀
  have hdistx : ‖x - x₀‖ < ε / C₀ := lt_of_lt_of_le hclose hrad
  have hordnorm :
      ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ ≤ ‖x - x₀‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro q
    simpa [complexOrdinaryPart] using
      (norm_le_pi_norm (x - x₀) (Fin.castAdd k q))
  have hordsmall : ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ < ε / C₀ :=
    lt_of_le_of_lt hordnorm hdistx
  have hInvC₀ : 1 / C₀ ≤ κ.radius / 2 := by
    have h₁ : 1 / C₀ ≤ 1 / (2 / κ.radius) :=
      one_div_le_one_div_of_le (div_pos (by norm_num) κ.radius_pos) hC₀rad
    have h₂ : 1 / (2 / κ.radius) = κ.radius / 2 := by
      field_simp [ne_of_gt κ.radius_pos]
    rw [h₂] at h₁
    exact h₁
  have hεC₀ : ε / C₀ ≤ κ.radius / 2 := by
    exact (div_le_div_of_nonneg_right hεle hC₀pos.le).trans hInvC₀
  have hx₀ball : complexOrdinaryPart x₀ ∈
      Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius) := by
    exact Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by linarith [κ.radius_pos]) hx₀)
  have hx₀center : dist (fun i => (b i : ℂ)) (complexOrdinaryPart x₀) < κ.radius := by
    rw [dist_comm]
    exact Metric.mem_ball.mp hx₀
  have hwdist : dist (complexOrdinaryPart x₀) (complexOrdinaryPart x) < ε / C₀ := by
    rw [dist_comm, dist_eq_norm]
    exact hordsmall
  have hxball : complexOrdinaryPart x ∈
      Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius) := by
    apply Metric.mem_closedBall.mpr
    rw [dist_comm]
    have hballStrict : dist (fun i => (b i : ℂ)) (complexOrdinaryPart x) <
        2 * κ.radius := by
      calc
        dist (fun i => (b i : ℂ)) (complexOrdinaryPart x) ≤
            dist (fun i => (b i : ℂ)) (complexOrdinaryPart x₀) +
              dist (complexOrdinaryPart x₀) (complexOrdinaryPart x) := dist_triangle _ _ _
        _ < κ.radius + ε / C₀ := add_lt_add hx₀center hwdist
        _ < 2 * κ.radius := by nlinarith [hεC₀, κ.radius_pos]
    exact hballStrict.le
  let E := fastExtension D
  let w₀ := complexOrdinaryPart x₀
  let w := complexOrdinaryPart x
  let δ : ℝ := (L + 1) * ‖x - x₀‖
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hδle : δ ≤ (L + 1) * (ε / den) := by
    dsimp [δ]
    exact mul_le_mul_of_nonneg_left (le_of_lt hclose) (by linarith)
  have hbaseT : T * W ≤ C₀ * W := mul_le_mul_of_nonneg_right hC₀T (by linarith [hW])
  have hpowT : (T * W) ^ m ≤ (C₀ * W) ^ m := by gcongr
  have hfactorW : (L + 1) * R ≤ C₀ * W := by
    have hC₀W : C₀ ≤ C₀ * W := by
      calc
        C₀ = C₀ * 1 := by ring
        _ ≤ C₀ * W := mul_le_mul_of_nonneg_left hW hC₀pos.le
    exact le_trans hfactorC₀ hC₀W
  have hdenBudget : (L + 1) * R * (T * W) ^ m ≤ den := by
    dsimp [den]
    rw [pow_succ]
    calc
      (L + 1) * R * (T * W) ^ m ≤ (C₀ * W) * (T * W) ^ m := by gcongr
      _ ≤ (C₀ * W) * (C₀ * W) ^ m := by gcongr
      _ = (C₀ * W) ^ m * (C₀ * W) := by ring
  have hfrac : ((L + 1) * (T * W) ^ m) / den ≤ 1 / R := by
    rw [div_le_div_iff₀ hdenpos hRpos]
    simpa [mul_assoc, mul_left_comm, mul_comm] using hdenBudget
  have hscaleBudget : δ * (T * W) ^ m ≤ ε / R := by
    calc
      δ * (T * W) ^ m ≤ ((L + 1) * (ε / den)) * (T * W) ^ m := by gcongr
      _ = ε * (((L + 1) * (T * W) ^ m) / den) := by ring
      _ ≤ ε * (1 / R) := mul_le_mul_of_nonneg_left hfrac hε.le
      _ = ε / R := by ring
  have hsmall : δ * (T * W) ^ m ≤ 1 := by
    calc
      δ * (T * W) ^ m ≤ ε / R := hscaleBudget
      _ ≤ 1 := (div_le_one₀ hRpos).2 (by linarith [hεle, hR])
  have hZ : ∀ l : Fin m, g.retirementNode ≤ l →
      ‖flagScaleVector F (E.background w₀) (complexFreePart x₀) l‖ ≤ W := by
    intro l hl
    have hjl : j ≤ l.val := by
      have hretl : g.retirementNode.val ≤ l.val := Fin.le_def.mp hl
      omega
    simpa [flagScales, E, w₀] using hxscales l hjl
  have hB : ∀ l : Fin m, ‖E.background w l - E.background w₀ l‖ ≤ δ := by
    intro l
    have hLip := hL w hxball l w₀ hx₀ball
    calc
      ‖E.background w l - E.background w₀ l‖ ≤ L * ‖w - w₀‖ := hLip
      _ ≤ L * ‖x - x₀‖ := mul_le_mul_of_nonneg_left hordnorm hLnonneg
      _ ≤ δ := by
        dsimp [δ]
        exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg (x - x₀))
  have hX : ∀ t : Fin k, g.retirementNode ≤ F.freeNode t →
      ‖complexFreePart x t - complexFreePart x₀ t‖ ≤ δ := by
    intro t _
    have hcoord : ‖complexFreePart x t - complexFreePart x₀ t‖ ≤ ‖x - x₀‖ := by
      simpa [complexFreePart] using
        (norm_le_pi_norm (x - x₀) (Fin.natAdd n t))
    calc
      ‖complexFreePart x t - complexFreePart x₀ t‖ ≤ ‖x - x₀‖ := hcoord
      _ ≤ δ := by
        dsimp [δ]
        have hcoeff : 1 ≤ L + 1 := by linarith [hLnonneg]
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hcoeff (norm_nonneg (x - x₀))
  have hpert := fast_flagScaleVector_perturb F g.retirementNode hW hδ hZ hB hX
    (by simpa [T, Sc] using hsmall)
  have hscale : ∀ l : Fin m, g.retirementNode ≤ l →
      ‖flagScales E x l - flagScales E x₀ l‖ ≤ ε / R := by
    intro l hl
    have := hpert l hl
    simpa [flagScales, E, w, w₀, T] using le_trans this hscaleBudget
  let H : ComplexSpace (n + k) → ℂ := fun y =>
    ∑ l, (F.coefficient g.ratioNode l : ℂ) * flagScales E y l +
      E.background (complexOrdinaryPart y) g.ratioNode
  have hHdiff : H x - H x₀ =
      (∑ l, (F.coefficient g.ratioNode l : ℂ) *
        (flagScales E x l - flagScales E x₀ l)) +
        (E.background w g.ratioNode - E.background w₀ g.ratioNode) := by
    dsimp [H]
    have hsplit :
        (∑ l, (F.coefficient g.ratioNode l : ℂ) * flagScales E x l) +
          E.background (complexOrdinaryPart x) g.ratioNode -
            ((∑ l, (F.coefficient g.ratioNode l : ℂ) * flagScales E x₀ l) +
              E.background (complexOrdinaryPart x₀) g.ratioNode) =
          ((∑ l, (F.coefficient g.ratioNode l : ℂ) * flagScales E x l) -
            (∑ l, (F.coefficient g.ratioNode l : ℂ) * flagScales E x₀ l)) +
              (E.background (complexOrdinaryPart x) g.ratioNode -
                E.background (complexOrdinaryPart x₀) g.ratioNode) := by abel
    rw [hsplit, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hrow :
      ‖∑ l, (F.coefficient g.ratioNode l : ℂ) *
          (flagScales E x l - flagScales E x₀ l)‖ ≤ rowNorm * (ε / R) := by
    calc
      ‖∑ l, (F.coefficient g.ratioNode l : ℂ) *
          (flagScales E x l - flagScales E x₀ l)‖ ≤
          ∑ l, ‖(F.coefficient g.ratioNode l : ℂ) *
            (flagScales E x l - flagScales E x₀ l)‖ := norm_sum_le _ _
      _ ≤ ∑ l, |F.coefficient g.ratioNode l| * (ε / R) := by
        apply Finset.sum_le_sum
        intro l _
        by_cases hl : g.retirementNode ≤ l
        · have hsl := hscale l hl
          calc
            ‖(F.coefficient g.ratioNode l : ℂ) *
                (flagScales E x l - flagScales E x₀ l)‖ =
                |F.coefficient g.ratioNode l| *
                  ‖flagScales E x l - flagScales E x₀ l‖ := by
                    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            _ ≤ |F.coefficient g.ratioNode l| * (ε / R) :=
                mul_le_mul_of_nonneg_left hsl (abs_nonneg _)
        · have hlt : l < g.retirementNode := Fin.lt_def.mpr (lt_of_not_ge hl)
          have hzero := g.retirement_before l hlt
          simp [hzero]
      _ = rowNorm * (ε / R) := by
        dsimp [rowNorm]
        rw [← Finset.sum_mul]
  have hbg : ‖E.background w g.ratioNode - E.background w₀ g.ratioNode‖ ≤ ε / R := by
    have hLip := hL w hxball g.ratioNode w₀ hx₀ball
    have hLR : L / C₀ ≤ 1 / R := by
      rw [div_le_div_iff₀ hC₀pos hRpos]
      simpa only [one_mul] using hCLR
    calc
      ‖E.background w g.ratioNode - E.background w₀ g.ratioNode‖ ≤
          L * ‖w - w₀‖ := hLip
      _ ≤ L * (ε / C₀) := mul_le_mul_of_nonneg_left (le_of_lt hordsmall) hLnonneg
      _ = ε * (L / C₀) := by ring
      _ ≤ ε * (1 / R) := mul_le_mul_of_nonneg_left hLR hε.le
      _ = ε / R := by ring
  have hH : ‖H x - H x₀‖ ≤ ε := by
    rw [hHdiff]
    calc
      ‖(∑ l, (F.coefficient g.ratioNode l : ℂ) *
          (flagScales E x l - flagScales E x₀ l)) +
          (E.background w g.ratioNode - E.background w₀ g.ratioNode)‖ ≤
          ‖∑ l, (F.coefficient g.ratioNode l : ℂ) *
            (flagScales E x l - flagScales E x₀ l)‖ +
              ‖E.background w g.ratioNode - E.background w₀ g.ratioNode‖ := norm_add_le _ _
      _ ≤ rowNorm * (ε / R) + ε / R := add_le_add hrow hbg
      _ = ε := by
        dsimp [R]
        field_simp [ne_of_gt hRpos]
        ring
  have hargx : (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument
      (fastPoleRatio g (fastExtension D)).inverseSlot x = Complex.exp (-H x) := by
    simpa [H, E, w] using fastInverseArgument_exp g ν hν x
  have harg₀ : (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument
      (fastPoleRatio g (fastExtension D)).inverseSlot x₀ = Complex.exp (-H x₀) := by
    simpa [H, E, w₀] using fastInverseArgument_exp g ν hν x₀
  have hdelta : ‖-(H x - H x₀)‖ ≤ 1 := by
    rw [norm_neg]
    exact hH.trans hεle
  have hExp := Complex.norm_exp_sub_one_le hdelta
  calc
    ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument
          (fastPoleRatio g (fastExtension D)).inverseSlot x -
        (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument
          (fastPoleRatio g (fastExtension D)).inverseSlot x₀‖ =
      ‖Complex.exp (-H x) - Complex.exp (-H x₀)‖ := by rw [hargx, harg₀]
    _ = ‖Complex.exp (-H x₀)‖ * ‖Complex.exp (-(H x - H x₀)) - 1‖ := by
      have heq : Complex.exp (-H x) - Complex.exp (-H x₀) =
          Complex.exp (-H x₀) * (Complex.exp (-(H x - H x₀)) - 1) := by
        have hsum : -H x = -H x₀ + (-(H x - H x₀)) := by ring
        rw [hsum, Complex.exp_add]
        ring
      rw [heq, norm_mul]
    _ = ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument
          (fastPoleRatio g (fastExtension D)).inverseSlot x₀‖ *
        ‖Complex.exp (-(H x - H x₀)) - 1‖ := by rw [← harg₀]
    _ ≤ ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument
          (fastPoleRatio g (fastExtension D)).inverseSlot x₀‖ * (2 * ε) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        have hdelta' : ‖-(H x - H x₀)‖ ≤ ε := by simpa only [norm_neg] using hH
        exact hExp.trans (mul_le_mul_of_nonneg_left hdelta' (by norm_num))
    _ = ε * 2 * Real.exp (0 * s) *
        ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument
          (fastPoleRatio g (fastExtension D)).inverseSlot x₀‖ := by
        rw [zero_mul, Real.exp_zero]
        ring

end Hilbert16.MixedLayers
