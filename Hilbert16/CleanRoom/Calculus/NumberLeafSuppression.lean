import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.NumberBoundedSlopePackage
import Hilbert16.CleanRoom.Calculus.NumberExplicitRatios
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.BoundedCentralSuppression
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.BoundedFringeSuppression
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.BoundedGapWeights
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.CentralWeightedOptimization
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.CutSlopeSuppression
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FringeCutHeights
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.LargeCentralSuppression
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SourceHeightOptimization
/-! # Both slope regimes from bounded weighted cuts, with the rates displayed

The source weights and the weighted bounds on the bounded cuts from source ratios with displayed factors
(`ExplicitSourceRatios`), the phase absorption and the three suppression-of-weight steps with their rates displayed,
and the two suppression records from one bounded weighted-cut construction (`leaf_suppression_from_bounded_cuts_explicit`):
the bounded rates are `σ c / (4 comparison)` with `c` the bounded factor at fraction `1/4`, the large-slope precision is
`min 1 c / 2` with `c` the large factor at `1/4`, and its slope threshold is `1`.
Source: `03-separation.tex:807–817,909–957,1380–1407`. -/

set_option autoImplicit false

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PackageProofs.FirstLeafTargetFamilies

namespace Hilbert16.CleanRoom

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- One common numerical threshold absorbs an additive constant and a
positive coefficient into a smaller exponential phase. -/
theorem leaf_exponential_phase_absorption_displayed (C₀ P c : ℝ)
    (hC₀ : 0 ≤ C₀) (hP : 0 < P) (hc : 0 < c) :
    ∃ δ L : ℝ, δ = min 1 c / 2 ∧ 0 < δ ∧ 0 ≤ L ∧ ∀ f g : ℝ, L ≤ f → 0 ≤ g →
      C₀ - P * Real.exp (f + c * g) ≤ -Real.exp (δ * (f + g)) := by
  let δ := min 1 c / 2
  have hδ : 0 < δ := div_pos (lt_min zero_lt_one hc) (by norm_num)
  have hδone : 2 * δ ≤ 1 := by dsimp only [δ]; linarith [min_le_left (1 : ℝ) c]
  have hδc : 2 * δ ≤ c := by dsimp only [δ]; linarith [min_le_right (1 : ℝ) c]
  let L := max 0 (max (Real.log (C₀ + 1) / δ) (Real.log (2 / P) / δ))
  refine ⟨δ, L, rfl, hδ, le_max_left _ _, ?_⟩
  intro f g hf hg
  have hf0 : 0 ≤ f := (le_max_left _ _).trans hf
  have hlog₀ : Real.log (C₀ + 1) ≤ δ * (f + g) := by
    have h := (le_max_left _ _).trans ((le_max_right _ _).trans hf)
    have h' := (div_le_iff₀ hδ).mp h
    nlinarith
  have hlogP : Real.log (2 / P) ≤ δ * (f + g) := by
    have h := (le_max_right _ _).trans ((le_max_right _ _).trans hf)
    have h' := (div_le_iff₀ hδ).mp h
    nlinarith
  let e := Real.exp (δ * (f + g))
  have he₀ : C₀ + 1 ≤ e := by
    rw [← Real.exp_log (by linarith : 0 < C₀ + 1)]
    exact Real.exp_le_exp.mpr hlog₀
  have heP : 2 / P ≤ e := by
    rw [← Real.exp_log (div_pos (by norm_num) hP)]
    exact Real.exp_le_exp.mpr hlogP
  have hPe : 2 ≤ P * e := by nlinarith [(div_le_iff₀ hP).mp heP]
  have hphase : 2 * (δ * (f + g)) ≤ f + c * g := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hδone) hf0,
      mul_nonneg (sub_nonneg.mpr hδc) hg]
  have hee : e * e ≤ Real.exp (f + c * g) := by
    dsimp only [e]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hpaid : 2 * e ≤ P * Real.exp (f + c * g) := by
    calc
      _ ≤ (P * e) * e := mul_le_mul_of_nonneg_right hPe (Real.exp_pos _).le
      _ = P * (e * e) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hee hP.le
  change C₀ - P * Real.exp (f + c * g) ≤ -e
  linarith

/-- The actual large-slope weight pays the fixed growth term and then the
additive constant at thresholds independent of the member and target. -/
theorem leaf_large_weight_exponent_displayed (C₀ D K J precision c : ℝ)
    (hC₀ : 0 ≤ C₀) (hD : 0 ≤ D) (hK : 0 < K) (hJ : 0 < J)
    (hprecision : 0 < precision) (hc : 0 < c) :
    ∃ δ L U : ℝ, δ = min 1 c / 2 ∧ 0 < δ ∧ 0 ≤ L ∧ 0 ≤ U ∧
      ∀ f g x y : ℝ, L ≤ f → U ≤ g → Real.exp f / J ≤ x → y ≤ K * x →
        C₀ + D * y - (3 / 4 : ℝ) * (precision / 2 * Real.exp (c * g)) * x ≤
          -Real.exp (δ * (f + g)) := by
  let P := precision / (4 * J)
  have hP : 0 < P := div_pos hprecision (mul_pos (by norm_num) hJ)
  obtain ⟨δ, L, hδEq, hδ, hL, hphase⟩ := leaf_exponential_phase_absorption_displayed C₀ P c hC₀ hP hc
  let q := precision / 2
  have hq : 0 < q := div_pos hprecision (by norm_num)
  let r := 4 * D * K / q + 1
  have hr : 0 < r := by dsimp only [r]; positivity
  let U := max 0 (Real.log r / c)
  refine ⟨δ, L, U, hδEq, hδ, hL, le_max_left _ _, ?_⟩
  intro f g x y hf hg hx hy
  have hg0 : 0 ≤ g := (le_max_left _ _).trans hg
  have hexp : r ≤ Real.exp (c * g) := by
    rw [← Real.exp_log hr]
    apply Real.exp_le_exp.mpr
    have h := (div_le_iff₀ hc).mp ((le_max_right _ _).trans hg)
    linarith
  let H := q * Real.exp (c * g)
  have hH : 0 < H := mul_pos hq (Real.exp_pos _)
  have hpay : 4 * D * K ≤ H := by
    have h : 4 * D * K / q ≤ Real.exp (c * g) := by dsimp only [r] at hexp; linarith
    have h' := (div_le_iff₀ hq).mp h
    dsimp only [H]
    nlinarith
  have hx0 : 0 ≤ x := (div_pos (Real.exp_pos _) hJ).le.trans hx
  have hDy : D * y ≤ H / 4 * x := by
    calc
      _ ≤ D * (K * x) := mul_le_mul_of_nonneg_left hy hD
      _ = (D * K) * x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hx0
  have hphaseX : P * Real.exp (f + c * g) ≤ H / 2 * x := by
    calc
      _ = H / 2 * (Real.exp f / J) := by
        dsimp only [P, H, q]
        rw [Real.exp_add]
        field_simp
        <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hx (by positivity)
  have hlast := hphase f g hf hg0
  change C₀ + D * y - (3 / 4 : ℝ) * H * x ≤ _
  nlinarith

/-- A common large-slope weighted bound on the actual proxies produces
the original central suppression record, with no multiplicative prefactor. -/
theorem leaf_large_central_suppression_of_weight_displayed (B : CoupledProxyFamily G)
    (ratios : CoupledSourceRatios G B) (hp : 0 < p.val)
    (C₀ D M c : ℝ) (hC₀ : 0 ≤ C₀) (hD : 0 ≤ D) (hM : 0 < M) (hc : 0 < c)
    (T : RateThreshold m)
    (expressions : ∀ e ∈ T.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1)
    (bound : ∀ i a, a ∈ centralCoupledTargets B i → T.Ready (A.test i).path a.re →
      M ≤ precedingSlope (A.test i).path p hp a.re →
      ‖B.value i a‖ ≤ Real.exp (C₀ + D * (B.scale i p a).re - (3 / 4 : ℝ) *
        (G.sourcePrecision / 2 * Real.exp (c * precedingGap (A.test i).path p hp a.re)) * B.x i a)) :
    ∃ central : LargeSlopeCentralSuppression G B,
      central.precision = min 1 c / 2 ∧ central.slopeThreshold = M := by
  obtain ⟨δ, L, U, hδEq, hδ, hL, hU, hscalar⟩ := leaf_large_weight_exponent_displayed
    C₀ D (B.comparison * ratios.comparison) ratios.comparison G.sourcePrecision c
    hC₀ hD (mul_pos B.comparison_positive ratios.comparison_positive)
    ratios.comparison_positive G.sourcePrecision_positive hc
  let gap : RateExpression m := .add (.logarithm (previousLevel p hp))
    (.mul (.constant (-1)) (.logarithm p))
  let H : RateThreshold m :=
    ⟨T.comparisons ++ (ratios.far.threshold.comparisons ++ [(.logarithm p, L), (gap, U)])⟩
  have hparts (i : ι) (u : ℝ) (hr : H.Ready (A.test i).path u) :
      T.Ready (A.test i).path u ∧ ratios.far.threshold.Ready (A.test i).path u ∧
      L ≤ (A.test i).path.referenceLog p u ∧ U ≤ precedingGap (A.test i).path p hp u := by
    refine ⟨fun e he => hr e (List.mem_append_left _ he),
      fun e he => hr e (List.mem_append_right _ (List.mem_append_left _ he)), ?_, ?_⟩
    · exact hr (.logarithm p, L)
        (List.mem_append_right _ (List.mem_append_right _ (by simp)))
    · have h := hr (gap, U) (List.mem_append_right _ (List.mem_append_right _ (by simp)))
      simpa only [gap, RateExpression.eval, precedingGap, mul_one, neg_mul, one_mul,
        ← sub_eq_add_neg] using h
  have hHexpr : ∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact expressions e he
    rcases List.mem_append.mp he with he | he
    · exact ratios.far.expressions e he
    rcases List.mem_cons.mp he with he | he
    · subst e
      obtain ⟨t, ht, heq⟩ := A.logarithm_comparisons p
      exact ⟨t, ht, heq.symm⟩
    · have heq : e = (gap, U) := List.mem_singleton.mp he
      subst e
      obtain ⟨t, ht, heq⟩ := A.gap_comparisons (previousLevel p hp) p
        (by change p.val - 1 < p.val; omega)
      exact ⟨t, ht, heq.symm⟩
  let far : CoupledFarThreshold G := {
    threshold := H
    expressions := hHexpr
    packet_ready := fun i u hr => ratios.far.packet_ready i u (hparts i u hr).2.1
  }
  refine ⟨{
    slopeThreshold := M
    slopeThreshold_positive := hM
    precision := δ
    precision_positive := hδ
    far := far
    bound := ?_
  }, hδEq, rfl⟩
  intro i hp' a ha hanchor hr hslope
  have h := hparts i a.re hr
  apply (bound i a ha h.1 hslope).trans (Real.exp_le_exp.mpr ?_)
  have he := hscalar ((A.test i).path.referenceLog p a.re)
    (precedingGap (A.test i).path p hp a.re) (B.x i a) (B.scale i p a).re
    h.2.2.1 h.2.2.2 (ratios.central_comparison i a ha h.2.1).1
    (leaf_central_proxy_scale_bound B ratios i ha h.2.1)
  have hid : (A.test i).path.referenceLog p a.re +
      precedingGap (A.test i).path p hp a.re =
        (A.test i).path.referenceLog (previousLevel p hp) a.re := by
    unfold precedingGap
    ring
  simpa only [hid] using he

/-- The actual bounded-fringe weighted estimate gives a common multiple
of exponential preceding-join decay, uniformly for every slope below M. -/
theorem leaf_bounded_fringe_suppression_of_weight_displayed (B : CoupledProxyFamily G)
    (ratios : CoupledSourceRatios G B) (hp : 0 < p.val)
    (C₀ D M c : ℝ) (hD : 0 ≤ D) (hc : 0 < c) (T : RateThreshold m)
    (expressions : ∀ e ∈ T.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1)
    (bound : ∀ i sign a, a ∈ precedingFringeTargets B i sign hp →
      T.Ready (A.test i).path a.re → precedingSlope (A.test i).path p hp a.re ≤ M →
      ‖B.value i a‖ ≤ Real.exp (C₀ + D * (B.scale i p a).re - (3 / 4 : ℝ) *
        (G.sourcePrecision / 2 * (c * Real.exp (precedingGap (A.test i).path p hp a.re) /
          precedingGapSpeed (A.test i).path p hp a.re)) * B.x i a)) :
    ∃ K η : ℝ, η = G.sourcePrecision * c / (4 * ratios.comparison) ∧ 0 < K ∧ 0 < η ∧ ∃ far : CoupledFarThreshold G,
      ∀ i sign (hp' : 0 < p.val) a, a ∈ precedingFringeTargets B i sign hp' →
        (A.test i).workingAnchor ≤ a.re → far.threshold.Ready (A.test i).path a.re →
        precedingSlope (A.test i).path p hp' a.re ≤ M →
        ‖B.value i a‖ ≤ K * Real.exp (-η * (A.test i).path.joinCost (previousLevel p hp') a.re) := by
  obtain ⟨U, hU, hpay⟩ := leaf_bounded_weight_threshold B hp G.sourcePrecision c
    (4 * D * ratios.comparison) G.sourcePrecision_positive hc
      (mul_nonneg (mul_nonneg (by norm_num) hD) ratios.comparison_positive.le)
  let gap : RateExpression m := .add (.logarithm (previousLevel p hp))
    (.mul (.constant (-1)) (.logarithm p))
  let H : RateThreshold m := ⟨T.comparisons ++ (ratios.far.threshold.comparisons ++ [(gap, U)])⟩
  have hparts (i : ι) (u : ℝ) (hr : H.Ready (A.test i).path u) :
      T.Ready (A.test i).path u ∧ ratios.far.threshold.Ready (A.test i).path u ∧
      U ≤ precedingGap (A.test i).path p hp u := by
    refine ⟨fun e he => hr e (List.mem_append_left _ he),
      fun e he => hr e (List.mem_append_right _ (List.mem_append_left _ he)), ?_⟩
    have h := hr (gap, U) (List.mem_append_right _ (List.mem_append_right _ (by simp)))
    simpa only [gap, RateExpression.eval, precedingGap, neg_mul, one_mul, ← sub_eq_add_neg] using h
  let far : CoupledFarThreshold G := {
    threshold := H
    expressions := by
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact expressions e he
      rcases List.mem_append.mp he with he | he
      · exact ratios.far.expressions e he
      have heq : e = (gap, U) := List.mem_singleton.mp he
      subst e
      obtain ⟨t, ht, heq⟩ := A.gap_comparisons (previousLevel p hp) p
        (by change p.val - 1 < p.val; omega)
      exact ⟨t, ht, heq.symm⟩
    packet_ready := fun i u hr => ratios.far.packet_ready i u (hparts i u hr).2.1
  }
  let η := G.sourcePrecision * c / (4 * ratios.comparison)
  have hη : 0 < η := div_pos (mul_pos G.sourcePrecision_positive hc)
    (mul_pos (by norm_num) ratios.comparison_positive)
  refine ⟨Real.exp C₀, η, rfl, Real.exp_pos _, hη, far, ?_⟩
  intro i sign hp' a ha hanchor hr hslope
  have h := hparts i a.re hr
  have hdomain : a ∈ B.domain i := ⟨sign, ha.1⟩
  let weight := G.sourcePrecision / 2 * (c * Real.exp (precedingGap (A.test i).path p hp a.re) /
    precedingGapSpeed (A.test i).path p hp a.re)
  have hweight : 4 * D * ratios.comparison ≤ weight := hpay i a hdomain h.2.2
  have hx : 0 ≤ B.x i a := (B.positive i a hdomain).le
  have hscale : (B.scale i p a).re ≤ ratios.comparison * B.x i a := by
    have hs := (div_le_iff₀ ratios.comparison_positive).mp
      (ratios.fringe_comparison i sign hp' a ha h.2.1).2.2.1
    nlinarith
  have hgrowth : D * (B.scale i p a).re ≤ weight / 4 * B.x i a := by
    calc
      _ ≤ D * (ratios.comparison * B.x i a) := mul_le_mul_of_nonneg_left hscale hD
      _ = (D * ratios.comparison) * B.x i a := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [hweight]) hx
  have hcost := leaf_fringe_weight_pays_join_cost B ratios i sign hp' ha h.2.1
    G.sourcePrecision c G.sourcePrecision_positive hc
  apply (bound i sign a ha h.1 hslope).trans
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change C₀ + D * (B.scale i p a).re - (3 / 4 : ℝ) * weight * B.x i a ≤
    C₀ + -η * (A.test i).path.joinCost (previousLevel p hp') a.re
  change η * (A.test i).path.joinCost (previousLevel p hp') a.re ≤ weight / 2 * B.x i a at hcost
  nlinarith

/-- The bounded central part of the original suppression conclusion
follows on the same proxies, without assuming a preceding-fringe estimate. -/
theorem leaf_bounded_central_suppression_of_weight_displayed (B : CoupledProxyFamily G)
    (ratios : CoupledSourceRatios G B) (hp : 0 < p.val)
    (C₀ D low high c : ℝ) (hD : 0 ≤ D) (hc : 0 < c) (T : RateThreshold m)
    (expressions : ∀ e ∈ T.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1)
    (bound : ∀ i a, a ∈ centralCoupledTargets B i → T.Ready (A.test i).path a.re →
      low ≤ precedingSlope (A.test i).path p hp a.re →
      precedingSlope (A.test i).path p hp a.re ≤ high →
      ‖B.value i a‖ ≤ Real.exp (C₀ + D * (B.scale i p a).re - (3 / 4 : ℝ) *
        (G.sourcePrecision / 2 * (c * Real.exp (precedingGap (A.test i).path p hp a.re) /
          precedingGapSpeed (A.test i).path p hp a.re)) * B.x i a)) :
    ∃ K η : ℝ, η = G.sourcePrecision * c / (4 * ratios.comparison) ∧ 0 < K ∧ 0 < η ∧ ∃ far : CoupledFarThreshold G,
      ∀ i (hp' : 0 < p.val) a, a ∈ centralCoupledTargets B i →
        (A.test i).workingAnchor ≤ a.re → far.threshold.Ready (A.test i).path a.re →
        low ≤ precedingSlope (A.test i).path p hp' a.re →
        precedingSlope (A.test i).path p hp' a.re ≤ high →
        ‖B.value i a‖ ≤ K * Real.exp (-η * (A.test i).path.joinCost (previousLevel p hp') a.re) := by
  obtain ⟨U, hU, hpay⟩ := leaf_bounded_weight_threshold B hp G.sourcePrecision c
    (4 * D * (B.comparison * ratios.comparison)) G.sourcePrecision_positive hc
    (mul_nonneg (mul_nonneg (by norm_num) hD)
      (mul_pos B.comparison_positive ratios.comparison_positive).le)
  let gap : RateExpression m := .add (.logarithm (previousLevel p hp))
    (.mul (.constant (-1)) (.logarithm p))
  let H : RateThreshold m := ⟨T.comparisons ++ (ratios.far.threshold.comparisons ++ [(gap, U)])⟩
  have hparts (i : ι) (u : ℝ) (hr : H.Ready (A.test i).path u) :
      T.Ready (A.test i).path u ∧ ratios.far.threshold.Ready (A.test i).path u ∧
      U ≤ precedingGap (A.test i).path p hp u := by
    refine ⟨fun e he => hr e (List.mem_append_left _ he),
      fun e he => hr e (List.mem_append_right _ (List.mem_append_left _ he)), ?_⟩
    have h := hr (gap, U) (List.mem_append_right _ (List.mem_append_right _ (by simp)))
    simpa only [gap, RateExpression.eval, precedingGap, neg_mul, one_mul, ← sub_eq_add_neg] using h
  let far : CoupledFarThreshold G := {
    threshold := H
    expressions := by
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact expressions e he
      rcases List.mem_append.mp he with he | he
      · exact ratios.far.expressions e he
      have heq : e = (gap, U) := List.mem_singleton.mp he
      subst e
      obtain ⟨t, ht, heq⟩ := A.gap_comparisons (previousLevel p hp) p
        (by change p.val - 1 < p.val; omega)
      exact ⟨t, ht, heq.symm⟩
    packet_ready := fun i u hr => ratios.far.packet_ready i u (hparts i u hr).2.1
  }
  let η := G.sourcePrecision * c / (4 * ratios.comparison)
  have hη : 0 < η := div_pos (mul_pos G.sourcePrecision_positive hc)
    (mul_pos (by norm_num) ratios.comparison_positive)
  refine ⟨Real.exp C₀, η, rfl, Real.exp_pos _, hη, far, ?_⟩
  intro i hp' a ha hanchor hr hlo hhi
  have h := hparts i a.re hr
  let weight := G.sourcePrecision / 2 * (c * Real.exp (precedingGap (A.test i).path p hp a.re) /
    precedingGapSpeed (A.test i).path p hp a.re)
  have hweight : 4 * D * (B.comparison * ratios.comparison) ≤ weight := hpay i a ha.1 h.2.2
  have hx : 0 ≤ B.x i a := (B.positive i a ha.1).le
  have hgrowth : D * (B.scale i p a).re ≤ weight / 4 * B.x i a := by
    calc
      _ ≤ D * ((B.comparison * ratios.comparison) * B.x i a) :=
        mul_le_mul_of_nonneg_left (leaf_central_proxy_scale_bound B ratios i ha h.2.1) hD
      _ = (D * (B.comparison * ratios.comparison)) * B.x i a := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [hweight]) hx
  have hcost := leaf_central_weight_pays_join_cost B ratios i hp ha h.2.1
    G.sourcePrecision c G.sourcePrecision_positive hc
  apply (bound i a ha h.1 hlo hhi).trans
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change C₀ + D * (B.scale i p a).re - (3 / 4 : ℝ) * weight * B.x i a ≤
    C₀ + -η * (A.test i).path.joinCost (previousLevel p hp') a.re
  change η * (A.test i).path.joinCost (previousLevel p hp) a.re ≤ weight / 2 * B.x i a at hcost
  nlinarith

/-- Bounded preceding-fringe slopes pay the entire weighted source set. -/
theorem leaf_bounded_fringe_source_weights_explicit (B : CoupledProxyFamily G)
    (X : ExplicitSourceRatios G B) (ρ M : ℝ) (hρ : 0 < ρ) (hM : 0 < M) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u →
        X.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (hp : 0 < p.val) a, a ∈ precedingFringeTargets B i sign hp →
        far.threshold.Ready (A.test i).path a.re →
        precedingSlope (A.test i).path p hp a.re ≤ M →
        ∀ precision H left : ℝ, (A.test i).geometry.commonStart + 1 ≤ left →
          0 < precision → 0 < H →
          H ≤ precision / 2 * (X.boundedFactor ρ M * Real.exp (precedingGap (A.test i).path p hp a.re) /
            precedingGapSpeed (A.test i).path p hp a.re) →
          sSup (weightedSourceHeights B i left H precision) ≤ ρ * H * B.x i a := by
  obtain ⟨far, hfar, hratio⟩ := X.bounded_slope ρ M hρ hM
  refine ⟨far, hfar, ?_⟩
  intro i sign hp a ha hready hslope precision H left hstart hprecision hH hweight
  exact leaf_weighted_source_sup_of_ratio B i a ⟨sign, ha.1⟩ ρ
    (X.boundedFactor ρ M * Real.exp (precedingGap (A.test i).path p hp a.re) /
      precedingGapSpeed (A.test i).path p hp a.re) H precision left hρ hH hprecision hweight
    fun sourceSign q z hz hleft =>
      hratio i sign hp a ha hready hslope sourceSign q z hz (hstart.trans hleft.le)

/-- Central targets in a compact positive slope interval use the same
ratio with its gap-speed denominator unchanged. -/
theorem leaf_bounded_central_source_weights_explicit (B : CoupledProxyFamily G)
    (X : ExplicitSourceRatios G B) (ρ low high : ℝ)
    (hρ : 0 < ρ) (hlow : 0 < low) (horder : low ≤ high) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u →
        X.far.threshold.Ready (A.test i).path u) ∧
      ∀ i (hp : 0 < p.val) a, a ∈ centralCoupledTargets B i →
        far.threshold.Ready (A.test i).path a.re →
        low ≤ precedingSlope (A.test i).path p hp a.re →
        precedingSlope (A.test i).path p hp a.re ≤ high →
        ∀ precision H left : ℝ, (A.test i).geometry.commonStart + 1 ≤ left →
          0 < precision → 0 < H →
          H ≤ precision / 2 * (X.centralFactor ρ low high * Real.exp (precedingGap (A.test i).path p hp a.re) /
            precedingGapSpeed (A.test i).path p hp a.re) →
          sSup (weightedSourceHeights B i left H precision) ≤ ρ * H * B.x i a := by
  obtain ⟨far, hfar, hratio⟩ := X.bounded_central_slope ρ low high hρ hlow horder
  refine ⟨far, hfar, ?_⟩
  intro i hp a ha hready hlo hhi precision H left hstart hprecision hH hweight
  exact leaf_weighted_source_sup_of_ratio B i a ha.1 ρ
    (X.centralFactor ρ low high * Real.exp (precedingGap (A.test i).path p hp a.re) /
      precedingGapSpeed (A.test i).path p hp a.re) H precision left hρ hH hprecision hweight
    fun sourceSign q z hz hleft =>
      hratio i hp a ha hready hlo hhi sourceSign q z hz (hstart.trans hleft.le)

/-- Large slopes allow an exponential gap weight at central targets. -/
theorem leaf_large_central_source_weights_explicit (B : CoupledProxyFamily G)
    (X : ExplicitSourceRatios G B) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u →
        X.far.threshold.Ready (A.test i).path u) ∧
      ∀ i (hp : 0 < p.val) a, a ∈ centralCoupledTargets B i →
        far.threshold.Ready (A.test i).path a.re →
        1 ≤ precedingSlope (A.test i).path p hp a.re →
        ∀ precision H left : ℝ, (A.test i).geometry.commonStart + 1 ≤ left →
          0 < precision → 0 < H →
          H ≤ precision / 2 * Real.exp (X.largeFactor ρ * precedingGap (A.test i).path p hp a.re) →
          sSup (weightedSourceHeights B i left H precision) ≤ ρ * H * B.x i a := by
  obtain ⟨far, hfar, hratio⟩ := X.large_slope ρ hρ
  refine ⟨far, hfar, ?_⟩
  intro i hp a ha hready hslope precision H left hstart hprecision hH hweight
  exact leaf_weighted_source_sup_of_ratio B i a ha.1 ρ
    (Real.exp (X.largeFactor ρ * precedingGap (A.test i).path p hp a.re)) H precision left
      hρ hH hprecision hweight fun sign q z hz hleft =>
        hratio i hp a ha hready hslope sign q z hz (hstart.trans hleft.le)

/-- A common bounded-fringe weight pays the full weighted estimate on
every member, retaining its gap-speed denominator and fixed growth term. -/
theorem leaf_bounded_fringe_weighted_bound_explicit (B : CoupledProxyFamily G)
    (X : ExplicitSourceRatios G B) (hp : 0 < p.val)
    (left : ι → ℝ) (C₀ D M : ℝ) (hM : 0 < M) (T : RateThreshold m)
    (expressions : ∀ e ∈ T.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1)
    (start : ∀ i, (A.test i).geometry.commonStart + 1 ≤ left i)
    (heights : ∀ i sign a, a ∈ precedingFringeTargets B i sign hp →
      T.Ready (A.test i).path a.re → precedingSlope (A.test i).path p hp a.re ≤ M →
      left i < a.re ∧ sSup (leftProxyHeights B i (left i)) ≤ (1 / 4 : ℝ) * B.x i a)
    (bound : ∀ i H, 0 < H → ∀ a ∈ B.domain i, left i < a.re →
      ‖B.value i a‖ ≤ Real.exp (C₀ + D * (B.scale i p a).re +
        max (H * sSup (leftProxyHeights B i (left i)))
          (sSup (weightedSourceHeights B i (left i) H G.sourcePrecision)) - H * B.x i a)) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign a, a ∈ precedingFringeTargets B i sign hp →
        H.Ready (A.test i).path a.re → precedingSlope (A.test i).path p hp a.re ≤ M →
        ‖B.value i a‖ ≤ Real.exp (C₀ + D * (B.scale i p a).re - (3 / 4 : ℝ) *
          (G.sourcePrecision / 2 * (X.boundedFactor (1 / 4) M * Real.exp (precedingGap (A.test i).path p hp a.re) /
            precedingGapSpeed (A.test i).path p hp a.re)) * B.x i a) := by
  obtain ⟨far, hfar, hsource⟩ :=
    leaf_bounded_fringe_source_weights_explicit B X (1 / 4) M (by norm_num) hM
  have hc := X.boundedFactor_positive (1 / 4) M (by norm_num) hM
  set c := X.boundedFactor (1 / 4) M with hcdef
  let H : RateThreshold m := ⟨T.comparisons ++ far.threshold.comparisons⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact expressions e he
    · exact far.expressions e he
  · intro i sign a ha hr hslope
    have hT : T.Ready (A.test i).path a.re := fun e he => hr e (List.mem_append_left _ he)
    have hF : far.threshold.Ready (A.test i).path a.re := fun e he => hr e (List.mem_append_right _ he)
    have hleft := heights i sign a ha hT hslope
    have hdomain : a ∈ B.domain i := ⟨sign, ha.1⟩
    let weight := G.sourcePrecision / 2 *
      (c * Real.exp (precedingGap (A.test i).path p hp a.re) /
        precedingGapSpeed (A.test i).path p hp a.re)
    have hw : 0 < weight := mul_pos (by linarith [G.sourcePrecision_positive])
      (div_pos (mul_pos hc (Real.exp_pos _)) (leaf_preceding_gap_speed_positive B i hp hdomain))
    have hs := hsource i sign hp a ha hF hslope G.sourcePrecision weight (left i)
      (start i) G.sourcePrecision_positive hw le_rfl
    have hnorm := leaf_weighted_norm_of_heights B i a (1 / 4) weight
      G.sourcePrecision (left i) C₀ D hw hleft.2 hs (bound i weight hw a hdomain hleft.1)
    simpa only [weight, show (1 - (1 / 4 : ℝ)) = 3 / 4 by norm_num] using hnorm

/-- A single choice of constants and threshold gives the bounded central
slope weight at every member and target. The raw-growth term stays explicit. -/
theorem leaf_bounded_central_weighted_bound_explicit
    (B : CoupledProxyFamily G) (X : ExplicitSourceRatios G B)
    (left : ι → ℝ) (C₀ D : ℝ) (T : RateThreshold m)
    (expressions : ∀ e ∈ T.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1)
    (start : ∀ i, (A.test i).geometry.commonStart + 1 ≤ left i)
    (heights : ∀ i a, a ∈ centralCoupledTargets B i → T.Ready (A.test i).path a.re →
      left i < a.re ∧ sSup (leftProxyHeights B i (left i)) ≤ (1 / 4 : ℝ) * B.x i a)
    (bound : ∀ i H, 0 < H → ∀ a ∈ B.domain i, left i < a.re →
      ‖B.value i a‖ ≤ Real.exp (C₀ + D * (B.scale i p a).re +
        max (H * sSup (leftProxyHeights B i (left i)))
          (sSup (weightedSourceHeights B i (left i) H G.sourcePrecision)) - H * B.x i a)) (low high : ℝ)
    (hlow : 0 < low) (horder : low ≤ high) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i (hp : 0 < p.val) a, a ∈ centralCoupledTargets B i →
        H.Ready (A.test i).path a.re →
        low ≤ precedingSlope (A.test i).path p hp a.re →
        precedingSlope (A.test i).path p hp a.re ≤ high →
        ‖B.value i a‖ ≤ Real.exp (C₀ + D * (B.scale i p a).re - (3 / 4 : ℝ) *
          (G.sourcePrecision / 2 * (X.centralFactor (1 / 4) low high * Real.exp (precedingGap (A.test i).path p hp a.re) /
            precedingGapSpeed (A.test i).path p hp a.re)) * B.x i a) := by
  obtain ⟨far, hfar, hsource⟩ :=
    leaf_bounded_central_source_weights_explicit B X (1 / 4) low high (by norm_num) hlow horder
  have hc := X.centralFactor_positive (1 / 4) low high (by norm_num) hlow horder
  set c := X.centralFactor (1 / 4) low high with hcdef
  let H : RateThreshold m := ⟨T.comparisons ++ far.threshold.comparisons⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact expressions e he
    · exact far.expressions e he
  · intro i hp a ha hr hlo hhi
    have hT : T.Ready (A.test i).path a.re := fun e he => hr e (List.mem_append_left _ he)
    have hF : far.threshold.Ready (A.test i).path a.re := fun e he => hr e (List.mem_append_right _ he)
    have hleft := heights i a ha hT
    let weight := G.sourcePrecision / 2 *
      (c * Real.exp (precedingGap (A.test i).path p hp a.re) /
        precedingGapSpeed (A.test i).path p hp a.re)
    have hw : 0 < weight := mul_pos (by linarith [G.sourcePrecision_positive])
      (div_pos (mul_pos hc (Real.exp_pos _)) (leaf_preceding_gap_speed_positive B i hp ha.1))
    have hs := hsource i hp a ha hF hlo hhi G.sourcePrecision weight (left i)
      (start i) G.sourcePrecision_positive hw le_rfl
    have hnorm := leaf_weighted_norm_of_heights B i a (1 / 4) weight
      G.sourcePrecision (left i) C₀ D hw hleft.2 hs (bound i weight hw a ha.1 hleft.1)
    simpa only [weight, show (1 - (1 / 4 : ℝ)) = 3 / 4 by norm_num] using hnorm

/-- Large central slopes allow one exponential gap weight with common
constants and a common target threshold, on the unchanged safe cuts. -/
theorem leaf_large_central_weighted_bound_explicit
    (B : CoupledProxyFamily G) (X : ExplicitSourceRatios G B)
    (left : ι → ℝ) (C₀ D : ℝ) (T : RateThreshold m)
    (expressions : ∀ e ∈ T.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1)
    (start : ∀ i, (A.test i).geometry.commonStart + 1 ≤ left i)
    (heights : ∀ i a, a ∈ centralCoupledTargets B i → T.Ready (A.test i).path a.re →
      left i < a.re ∧ sSup (leftProxyHeights B i (left i)) ≤ (1 / 4 : ℝ) * B.x i a)
    (bound : ∀ i H, 0 < H → ∀ a ∈ B.domain i, left i < a.re →
      ‖B.value i a‖ ≤ Real.exp (C₀ + D * (B.scale i p a).re +
        max (H * sSup (leftProxyHeights B i (left i)))
          (sSup (weightedSourceHeights B i (left i) H G.sourcePrecision)) - H * B.x i a)) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i (hp : 0 < p.val) a, a ∈ centralCoupledTargets B i →
        H.Ready (A.test i).path a.re →
        1 ≤ precedingSlope (A.test i).path p hp a.re →
        ‖B.value i a‖ ≤ Real.exp (C₀ + D * (B.scale i p a).re - (3 / 4 : ℝ) *
          (G.sourcePrecision / 2 * Real.exp (X.largeFactor (1 / 4) * precedingGap (A.test i).path p hp a.re)) * B.x i a) := by
  obtain ⟨far, hfar, hsource⟩ :=
    leaf_large_central_source_weights_explicit B X (1 / 4) (by norm_num)
  have hc := X.largeFactor_positive (1 / 4) (by norm_num)
  set c := X.largeFactor (1 / 4) with hcdef
  let H : RateThreshold m := ⟨T.comparisons ++ far.threshold.comparisons⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact expressions e he
    · exact far.expressions e he
  · intro i hp a ha hr hslope
    have hT : T.Ready (A.test i).path a.re := fun e he => hr e (List.mem_append_left _ he)
    have hF : far.threshold.Ready (A.test i).path a.re := fun e he => hr e (List.mem_append_right _ he)
    have hleft := heights i a ha hT
    let weight := G.sourcePrecision / 2 * Real.exp (c * precedingGap (A.test i).path p hp a.re)
    have hw : 0 < weight := mul_pos (by linarith [G.sourcePrecision_positive]) (Real.exp_pos _)
    have hs := hsource i hp a ha hF hslope G.sourcePrecision weight (left i)
      (start i) G.sourcePrecision_positive hw le_rfl
    have hnorm := leaf_weighted_norm_of_heights B i a (1 / 4) weight
      G.sourcePrecision (left i) C₀ D hw hleft.2 hs (bound i weight hw a ha.1 hleft.1)
    simpa only [weight, show (1 - (1 / 4 : ℝ)) = 3 / 4 by norm_num] using hnorm

/-- The two suppression records from one bounded weighted-cut construction, with the rates displayed: the bounded rates
are the source precision times the bounded factors at fraction `1/4` over `4` times the comparison, and the large-slope
central suppression has precision `min 1 c / 2` for the large factor `c` at `1/4` and slope threshold `1`. -/
theorem leaf_suppression_from_bounded_cuts_explicit (B : CoupledProxyFamily G)
    (growth : CoupledProxyGrowth G B) (X : ExplicitSourceRatios G B)
    (hp : 0 < p.val) (left : ι → ℝ) (C₀ L : ℝ) (hC₀ : 0 ≤ C₀)
    (hleft : ∀ i, (A.test i).workingAnchor - R.backstep + growth.backstep ≤ left i)
    (hnonempty : ∀ i, (leftProxyHeights B i (left i)).Nonempty)
    (hbound : ∀ i H, 0 < H → ∀ a ∈ B.domain i, left i < a.re →
      ‖B.value i a‖ ≤ Real.exp (C₀ + growth.constant * (B.scale i p a).re +
        max (H * sSup (leftProxyHeights B i (left i)))
          (sSup (weightedSourceHeights B i (left i) H G.sourcePrecision)) - H * B.x i a))
    (hgap : ∀ i u, (A.test i).workingAnchor + L ≤ u → left i < u ∧
      4 * (A.test i).path.referenceLog p (left i) ≤ (A.test i).path.referenceLog p u)
    (hcentral : ∀ ρ : ℝ, 0 < ρ → ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i a, a ∈ centralCoupledTargets B i → H.Ready (A.test i).path a.re →
        left i < a.re ∧ sSup (leftProxyHeights B i (left i)) ≤ ρ * B.x i a)
    (offset : ℝ) (hanchor : ∀ i, (A.test i).workingAnchor ≤ (A.test i).path.anchor + offset)
    (clock : ∃ t ∈ A.threshold.comparisons, t.1 = RateExpression.sinceAnchor) :
    ∃ (bounded : ExplicitBoundedSuppression G B) (central : LargeSlopeCentralSuppression G B),
      (∀ M, bounded.fringeRate M = G.sourcePrecision * X.boundedFactor (1 / 4) M / (4 * X.comparison)) ∧
      (∀ low high, bounded.centralRate low high =
        G.sourcePrecision * X.centralFactor (1 / 4) low high / (4 * X.comparison)) ∧
      central.precision = min 1 (X.largeFactor (1 / 4)) / 2 ∧ central.slopeThreshold = 1 := by
  have hstart (i : ι) : (A.test i).geometry.commonStart + 1 ≤ left i := by
    linarith [(A.test i).geometry_backstep, hleft i, growth.backstep_pos hp]
  obtain ⟨T, hT, hheight⟩ := hcentral (1 / 4) (by norm_num)
  obtain ⟨TL, hexprL, hlarge⟩ :=
    leaf_large_central_weighted_bound_explicit B X left C₀ growth.constant T hT hstart hheight hbound
  obtain ⟨central, hprec, hslopeT⟩ := leaf_large_central_suppression_of_weight_displayed B X.toRatios hp
    C₀ growth.constant 1 (X.largeFactor (1 / 4)) hC₀ growth.constant_positive.le one_pos
    (X.largeFactor_positive (1 / 4) (by norm_num)) TL hexprL
    (fun i a ha hr hslope => hlarge i hp a ha hr hslope)
  refine ⟨{
    fringeRate := fun M => G.sourcePrecision * X.boundedFactor (1 / 4) M / (4 * X.comparison)
    fringeRate_positive := fun M hM => div_pos (mul_pos G.sourcePrecision_positive
      (X.boundedFactor_positive (1 / 4) M (by norm_num) hM)) (mul_pos (by norm_num) X.comparison_positive)
    fringe := ?_
    centralRate := fun low high => G.sourcePrecision * X.centralFactor (1 / 4) low high / (4 * X.comparison)
    centralRate_positive := fun low high hlo hlh => div_pos (mul_pos G.sourcePrecision_positive
      (X.centralFactor_positive (1 / 4) low high (by norm_num) hlo hlh))
        (mul_pos (by norm_num) X.comparison_positive)
    central := ?_ }, central, fun _ => rfl, fun _ _ => rfl, hprec, hslopeT⟩
  · intro M hM
    obtain ⟨TF, hexprF, hheightF⟩ := leaf_fringe_cut_clock_threshold B X.toRatios hp left
      hnonempty L hgap offset hanchor clock M (1 / 4) hM (by norm_num)
    obtain ⟨WF, hexprWF, hweightedF⟩ :=
      leaf_bounded_fringe_weighted_bound_explicit B X hp left C₀ growth.constant M hM
        TF hexprF hstart (fun i sign a ha hr hslope => hheightF i sign a ha hr hslope) hbound
    obtain ⟨K, η, hηEq, hK, _, far, hfar⟩ := leaf_bounded_fringe_suppression_of_weight_displayed B X.toRatios hp
      C₀ growth.constant M (X.boundedFactor (1 / 4) M) growth.constant_positive.le
      (X.boundedFactor_positive (1 / 4) M (by norm_num) hM) WF hexprWF hweightedF
    refine ⟨K, hK, far, fun i sign hp' z hz hanchor' hready hslope => ?_⟩
    have h := hfar i sign hp' z hz hanchor' hready hslope
    rw [hηEq] at h
    exact h
  · intro low high hlo horder
    obtain ⟨WC, hexprWC, hweightedC⟩ :=
      leaf_bounded_central_weighted_bound_explicit B X left C₀ growth.constant T hT
        hstart hheight hbound low high hlo horder
    obtain ⟨K, η, hηEq, hK, _, far, hfar⟩ := leaf_bounded_central_suppression_of_weight_displayed B
      X.toRatios hp C₀ growth.constant low high (X.centralFactor (1 / 4) low high) growth.constant_positive.le
      (X.centralFactor_positive (1 / 4) low high (by norm_num) hlo horder) WC hexprWC
        (fun i a ha hr hlow hhi => hweightedC i hp a ha hr hlow hhi)
    refine ⟨K, hK, far, fun i hp' z hz hanchor' hready hlow hhigh => ?_⟩
    have h := hfar i hp' z hz hanchor' hready hlow hhigh
    rw [hηEq] at h
    exact h

#print axioms leaf_exponential_phase_absorption_displayed
#print axioms leaf_large_weight_exponent_displayed
#print axioms leaf_large_central_suppression_of_weight_displayed
#print axioms leaf_bounded_fringe_suppression_of_weight_displayed
#print axioms leaf_bounded_central_suppression_of_weight_displayed
#print axioms leaf_bounded_fringe_source_weights_explicit
#print axioms leaf_bounded_central_source_weights_explicit
#print axioms leaf_large_central_source_weights_explicit
#print axioms leaf_bounded_fringe_weighted_bound_explicit
#print axioms leaf_bounded_central_weighted_bound_explicit
#print axioms leaf_large_central_weighted_bound_explicit
#print axioms leaf_suppression_from_bounded_cuts_explicit

end Hilbert16.CleanRoom
