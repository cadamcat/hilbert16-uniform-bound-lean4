import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterCalculus
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.ExponentialConvolution
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFreeOutput
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedKernelPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Term
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.MixedLayers.Pending.ComparableDomainMargin
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.TreeTermBound
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.ClockSectorOpen
/-!
# Pieces of the continued comparable passage
-/
-- Contains passages from `OAI/Analysis/SymmetricDomains/AnalyticNhdDifferentiableAffine.lean` (openai/math, Apache-2.0), changed.
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {S : MixedSpec}

/- Proof sketch. `isOpen_clockSector hT` for the first condition; on it `p.1 ≠ 0` (`Re p.1 > T ≥ 0`), so
`p ↦ p.2 / p.1` and `p ↦ p.2 - c₀ p.1`, `p ↦ p.1.re` are continuous there; the strict inequalities define open sets
(`IsOpen.inter`, `isOpen_lt` on the open set where `p.1 ≠ 0`, `ContinuousOn.isOpen_inter_preimage`). -/
theorem isOpen_mixedComparableDomain (c₀ : ℝ) {T : ℝ} (hT : 0 ≤ T) (κ δ : ℝ) :
    IsOpen (mixedComparableDomain c₀ T κ δ) := by
  let U : Set (ℂ × ℂ) := {p | p.1 ≠ 0}
  have hU : IsOpen U := isOpen_ne.preimage continuous_fst
  have hratio : ContinuousOn (fun p : ℂ × ℂ => p.2 / p.1) U := by
    apply ContinuousOn.div continuous_snd.continuousOn continuous_fst.continuousOn
    intro p hp
    exact hp
  have hratioNorm : ContinuousOn (fun p : ℂ × ℂ => ‖p.2 / p.1 - (c₀ : ℂ)‖) U :=
    hratio.sub continuousOn_const |>.norm
  have hratioOpen : IsOpen (U ∩ {p : ℂ × ℂ | ‖p.2 / p.1 - (c₀ : ℂ)‖ < δ}) := by
    have h : IsOpen (U ∩ (fun p : ℂ × ℂ => ‖p.2 / p.1 - (c₀ : ℂ)‖) ⁻¹' Set.Iio δ) :=
      hratioNorm.isOpen_inter_preimage hU (isOpen_Iio : IsOpen (Set.Iio δ))
    have heq : U ∩ (fun p : ℂ × ℂ => ‖p.2 / p.1 - (c₀ : ℂ)‖) ⁻¹' Set.Iio δ =
        U ∩ {p : ℂ × ℂ | ‖p.2 / p.1 - (c₀ : ℂ)‖ < δ} := by
      ext p
      simp [Set.mem_Iio]
    rw [← heq]
    exact h
  have hsector : IsOpen {p : ℂ × ℂ | p.1 ∈ clockSector T κ} :=
    (isOpen_clockSector hT).preimage continuous_fst
  have hdetune : IsOpen {p : ℂ × ℂ | |(p.2 - (c₀ : ℂ) * p.1).re| < δ * p.1.re} :=
    isOpen_lt
      (Complex.continuous_re.comp (continuous_snd.sub (continuous_const.mul continuous_fst))).abs
      (continuous_const.mul (Complex.continuous_re.comp continuous_fst))
  have heq : mixedComparableDomain c₀ T κ δ =
      {p | p.1 ∈ clockSector T κ} ∩
        (U ∩ ({p | ‖p.2 / p.1 - (c₀ : ℂ)‖ < δ} ∩
          {p | |(p.2 - (c₀ : ℂ) * p.1).re| < δ * p.1.re})) := by
    ext p
    simp only [mixedComparableDomain, Set.mem_setOf_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨hs, ⟨hr, hd⟩⟩
      have hre : 0 < p.1.re := lt_of_le_of_lt hT hs.1
      have hp0 : p.1 ≠ 0 := by
        intro hp
        rw [hp, Complex.zero_re] at hre
        exact (lt_irrefl 0 hre)
      exact ⟨hs, ⟨hp0, ⟨hr, hd⟩⟩⟩
    · rintro ⟨hs, ⟨hp0, ⟨hr, hd⟩⟩⟩
      exact ⟨hs, ⟨hr, hd⟩⟩
  rw [heq]
  have hrest : IsOpen (U ∩ ({p | ‖p.2 / p.1 - (c₀ : ℂ)‖ < δ} ∩
      {p | |(p.2 - (c₀ : ℂ) * p.1).re| < δ * p.1.re})) := by
    have hleft : IsOpen ((U ∩ {p | ‖p.2 / p.1 - (c₀ : ℂ)‖ < δ}) ∩
        {p | |(p.2 - (c₀ : ℂ) * p.1).re| < δ * p.1.re}) := hratioOpen.inter hdetune
    have heq' : (U ∩ {p | ‖p.2 / p.1 - (c₀ : ℂ)‖ < δ}) ∩
        {p | |(p.2 - (c₀ : ℂ) * p.1).re| < δ * p.1.re} =
        U ∩ ({p | ‖p.2 / p.1 - (c₀ : ℂ)‖ < δ} ∩
          {p | |(p.2 - (c₀ : ℂ) * p.1).re| < δ * p.1.re}) := by
      ext p
      simp [and_assoc]
    rw [← heq']
    exact hleft
  exact hsector.inter hrest

/- Proof sketch. Take `T₁ := max (T₀ + 9 + 4 κ₀) (max 2 ((4 + 4 c₀ + 8 δ₀) / δ₀ + 4 / δ₀ * (1 + c₀ + δ₀)))` (any large
threshold works). Let `p ∈ D(c₀, T₁, 2κ₀, δ₀/2)` and `‖p' - p‖ < 1` (max norm). Sector: `Re p'.1 > Re p.1 - 1 > T₀` and
`κ₀ log ‖p'.1‖ ≤ κ₀ (log ‖p.1‖ + 1/‖p.1‖) < Re p.1 / 2 + κ₀ / Re p.1 < Re p.1 - 1 < Re p'.1` (`Real.log_le_sub_one_of_pos`,
`‖p.1‖ ≥ Re p.1 ≥ T₁`). Detuning: `|Re (p'.2 - c₀ p'.1)| ≤ |Re (p.2 - c₀ p.1)| + 1 + c₀ < (δ₀/2) Re p.1 + 1 + c₀ ≤
δ₀ (Re p.1 - 1) < δ₀ Re p'.1` for `Re p.1 ≥ T₁`. Ratio: `‖p'.2/p'.1 - p.2/p.1‖ ≤ (‖p'.2 - p.2‖ + ‖p.2/p.1‖ ‖p'.1 - p.1‖) / ‖p'.1‖ ≤
(1 + c₀ + δ₀) / (T₁ - 1) ≤ δ₀/2`. -/
theorem mixedComparableDomain_margin (c₀ : ℝ) (hc₀ : 0 < c₀) {T₀ κ₀ δ₀ : ℝ} (hT₀ : 0 ≤ T₀) (hκ₀ : 0 < κ₀)
    (hδ₀ : 0 < δ₀) :
    ∃ T₁ : ℝ, T₀ ≤ T₁ ∧ ∀ p ∈ mixedComparableDomain c₀ T₁ (2 * κ₀) (δ₀ / 2),
      Metric.ball p 1 ⊆ mixedComparableDomain c₀ T₀ κ₀ δ₀ :=
  mixedComparableDomain_margin_split c₀ hc₀ hT₀ hκ₀ hδ₀

namespace Hilbert16.AdditivePrimitives.PolydiscCauchy

open scoped Topology
open Set Metric Complex
open scoped Topology

private abbrev RadiusCircle (R : ℝ) := {z : ℂ // z ∈ sphere (0 : ℂ) R}

private instance radiusCircleCompact (R : ℝ) : CompactSpace (RadiusCircle R) :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : ℂ) R)

private noncomputable def circleExtend {R : ℝ} (f : C(RadiusCircle R, ℂ)) (z : ℂ) : ℂ := by
  classical
  exact if h : z ∈ sphere (0 : ℂ) R then f ⟨z, h⟩ else 0

private theorem circleExtend_on {R : ℝ} (f : C(RadiusCircle R, ℂ))
    (z : RadiusCircle R) : circleExtend f z = f z := by
  simp [circleExtend]

private theorem continuousOn_circleExtend {R : ℝ} (f : C(RadiusCircle R, ℂ)) :
    ContinuousOn (circleExtend f) (sphere (0 : ℂ) R) := by
  rw [continuousOn_iff_continuous_domRestrict]
  simpa only [Set.domRestrict_def, circleExtend_on, Set.domRestrict_apply] using f.continuous

private noncomputable def circleIntegralLM (R : ℝ) (hR : 0 ≤ R) :
    C(RadiusCircle R, ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∮ z in C(0, R), circleExtend f z
  map_add' f g := by
    rw [show circleExtend (f + g) = fun z => circleExtend f z + circleExtend g z by
      funext z; simp only [circleExtend]; split_ifs <;> simp]
    exact circleIntegral.integral_add
      ((continuousOn_circleExtend f).circleIntegrable hR)
      ((continuousOn_circleExtend g).circleIntegrable hR)
  map_smul' a f := by
    rw [show circleExtend (a • f) = fun z => a • circleExtend f z by
      funext z; simp only [circleExtend]; split_ifs <;> simp]
    exact circleIntegral.integral_smul a _ _ _

private noncomputable def circleIntegralCLM (R : ℝ) (hR : 0 ≤ R) :
    C(RadiusCircle R, ℂ) →L[ℂ] ℂ :=
  (circleIntegralLM R hR).mkContinuous (2 * Real.pi * R) (by
    intro f
    exact circleIntegral.norm_integral_le_of_norm_le_const hR (fun z hz => by
      simpa only [circleExtend, dite_eq_left hz] using f.norm_coe_le_norm ⟨z, hz⟩))

private theorem circleIntegralCLM_apply {R : ℝ} (hR : 0 ≤ R)
    (f : C(RadiusCircle R, ℂ)) :
    circleIntegralCLM R hR f = ∮ z in C(0, R), circleExtend f z := rfl

private noncomputable def cauchyFunctional (R : ℝ) (hR : 0 ≤ R) :
    C(RadiusCircle R, ℂ) →L[ℂ] ℂ :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ • circleIntegralCLM R hR

private theorem cauchyFunctional_apply {R : ℝ} (hR : 0 ≤ R)
    (f : C(RadiusCircle R, ℂ)) :
    cauchyFunctional R hR f =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(0, R), circleExtend f z := rfl

private noncomputable def curryCLM (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyCompactSpace (X × Y)] : C(X × Y, ℂ) →L[ℂ] C(X, C(Y, ℂ)) where
  toFun := ContinuousMap.curry
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := ContinuousMap.continuous_curry

private noncomputable def continuousMapUnitOfForallNeZero {X : Type*} [TopologicalSpace X]
    (f : C(X, ℂ)) (hf : ∀ x, f x ≠ 0) : C(X, ℂ)ˣ where
  val := f
  inv := ⟨fun x => (f x)⁻¹, f.continuous.inv₀ hf⟩
  val_inv := by ext x; simp [hf x]
  inv_val := by ext x; simp [hf x]

private theorem continuousMap_isUnit_of_forall_ne_zero {X : Type*} [TopologicalSpace X]
    (f : C(X, ℂ)) (hf : ∀ x, f x ≠ 0) : IsUnit f :=
  ⟨continuousMapUnitOfForallNeZero f hf, rfl⟩

private theorem continuousMap_ringInverse_apply {X : Type*} [TopologicalSpace X]
    (f : C(X, ℂ)) (hf : ∀ x, f x ≠ 0) (x : X) :
    Ring.inverse f x = (f x)⁻¹ := by
  let u := (continuousMap_isUnit_of_forall_ne_zero f hf).unit
  have hu : (u : C(X, ℂ)) = f := IsUnit.unit_spec _
  rw [← hu, Ring.inverse_unit]
  have hm := congrArg (fun g : C(X, ℂ) => g x) (Units.inv_mul u)
  change (↑u⁻¹ : C(X, ℂ)) x * (u : C(X, ℂ)) x = 1 at hm
  rw [hu] at hm
  exact eq_inv_of_mul_eq_one_left hm

private def joinTorus {R : ℝ} (n : ℕ) :
    C(RadiusCircle R × (Fin n → RadiusCircle R), Fin (n+1) → RadiusCircle R) where
  toFun u := Fin.cons u.1 u.2
  continuous_toFun := by
    apply continuous_pi
    intro j
    induction j using Fin.cases with
    | zero => exact continuous_fst
    | succ i => exact (continuous_apply i).comp continuous_snd

private noncomputable def iteratedCauchyFunctional (R : ℝ) (hR : 0 ≤ R) :
    (n : ℕ) → C((Fin n → RadiusCircle R), ℂ) →L[ℂ] ℂ
  | 0 => ContinuousMap.evalCLM ℂ (Fin.elim0)
  | n+1 => (cauchyFunctional R hR).comp
      ((ContinuousLinearMap.compLeftContinuous ℂ (RadiusCircle R)
          (iteratedCauchyFunctional R hR n)).comp
        ((curryCLM (RadiusCircle R) (Fin n → RadiusCircle R)).comp
          (ContinuousMap.compCLM ℂ ℂ (joinTorus n))))

private theorem iteratedCauchyFunctional_zero (R : ℝ) (hR : 0 ≤ R)
    (f : C((Fin 0 → RadiusCircle R), ℂ)) :
    iteratedCauchyFunctional R hR 0 f = f Fin.elim0 := rfl

private theorem iteratedCauchyFunctional_succ (R : ℝ) (hR : 0 ≤ R) (n : ℕ)
    (f : C((Fin (n+1) → RadiusCircle R), ℂ)) :
    iteratedCauchyFunctional R hR n.succ f = cauchyFunctional R hR
      ((ContinuousLinearMap.compLeftContinuous ℂ (RadiusCircle R)
        (iteratedCauchyFunctional R hR n)) ((f.comp (joinTorus n)).curry)) := rfl

private lemma fin_cons_differentiable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ} {f : E → ℂ} {g : E → Fin n → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) :
    Differentiable ℂ (fun x => (Fin.cons (f x) (g x) : Fin (n+1) → ℂ)) := by
  apply differentiable_pi.mpr
  intro j
  induction j using Fin.cases with
  | zero => exact hf
  | succ j =>
      simpa only [Fin.cons_succ, Function.comp_def] using
        (differentiable_apply j : Differentiable ℂ (fun y : Fin n → ℂ => y j)).comp hg

private lemma fin_cons_mem_closedBall {n : ℕ} {R : ℝ} (hR : 0 ≤ R)
    {w : ℂ} {y : Fin n → ℂ} (hw : w ∈ closedBall (0 : ℂ) R)
    (hy : y ∈ closedBall (0 : Fin n → ℂ) R) :
    Fin.cons w y ∈ closedBall (0 : Fin (n+1) → ℂ) R := by
  simp only [mem_closedBall, dist_zero_right] at *
  rw [pi_norm_le_iff_of_nonneg hR] at *
  intro j
  induction j using Fin.cases with
  | zero => exact hw
  | succ j => exact hy j

private theorem iteratedCauchy_formula (n : ℕ) {R : ℝ} (hR : 0 < R)
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (closedBall 0 R))
    {x : Fin n → ℂ} (hx : x ∈ ball 0 R)
    (G : C((Fin n → RadiusCircle R), ℂ))
    (hG : ∀ ζ, G ζ = f (fun j => (ζ j : ℂ)) * ∏ j, ((ζ j : ℂ) - x j)⁻¹) :
    iteratedCauchyFunctional R hR.le n G = f x := by
  induction n with
  | zero =>
      rw [iteratedCauchyFunctional_zero, hG]
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      congr 1
      exact Subsingleton.elim _ _
  | succ n ih =>
      rw [iteratedCauchyFunctional_succ, cauchyFunctional_apply]
      let H := (ContinuousLinearMap.compLeftContinuous ℂ (RadiusCircle R)
        (iteratedCauchyFunctional R hR.le n)) ((G.comp (joinTorus n)).curry)
      have hx' : ∀ j, ‖x j‖ < R := (pi_norm_lt_iff hR).mp (by simpa using hx)
      have htail : Fin.tail x ∈ ball (0 : Fin n → ℂ) R := by
        simpa only [mem_ball, dist_zero_right, pi_norm_lt_iff hR, Fin.tail] using fun j : Fin n => hx' j.succ
      have hslice : ∀ w : RadiusCircle R,
          H w = ((w : ℂ) - x 0)⁻¹ * f (Fin.cons (w : ℂ) (Fin.tail x)) := by
        intro w
        change iteratedCauchyFunctional R hR.le n ((G.comp (joinTorus n)).curry w) = _
        apply ih (f := fun y => ((w : ℂ) - x 0)⁻¹ * f (Fin.cons (w : ℂ) y)) _ htail
        · intro ζ
          change G (Fin.cons w ζ) = _
          rw [hG, Fin.prod_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]
          have hcast : (fun j : Fin (n+1) => ((Fin.cons w ζ : Fin (n+1) → RadiusCircle R) j : ℂ)) =
              (Fin.cons (w : ℂ) (fun j => (ζ j : ℂ)) : Fin (n+1) → ℂ) := by
            funext j
            induction j using Fin.cases with
            | zero => rfl
            | succ _ => rfl
          rw [hcast]
          ring
        · exact (differentiableOn_const _).mul
            (hf.comp (fin_cons_differentiable (differentiable_const (w : ℂ))
              differentiable_id).differentiableOn
              (fun y hy => fin_cons_mem_closedBall hR.le (sphere_subset_closedBall w.property) hy))
      have hext : EqOn (circleExtend H)
          (fun w : ℂ => (w - x 0)⁻¹ • f (Fin.cons w (Fin.tail x))) (sphere 0 R) := by
        intro w hw
        simpa only [circleExtend, dite_eq_left hw, smul_eq_mul] using hslice ⟨w,hw⟩
      rw [circleIntegral.integral_congr hR.le hext]
      have hd : DifferentiableOn ℂ (fun w => f (Fin.cons w (Fin.tail x))) (closedBall 0 R) :=
        hf.comp (fin_cons_differentiable differentiable_id
          (differentiable_const (Fin.tail x))).differentiableOn
          (fun w hw => fin_cons_mem_closedBall hR.le hw (ball_subset_closedBall htail))
      have hc := hd.mono closure_ball_subset_closedBall |>.diffContOnCl
      have hcf := hc.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (by simpa using hx' 0)
      change _ = f (Fin.cons (x 0) (Fin.tail x)) at hcf
      rw [Fin.cons_self_tail x] at hcf
      exact hcf

private def torusVal (n : ℕ) (R : ℝ) : C((Fin n → RadiusCircle R), Fin n → ℂ) where
  toFun ζ j := ζ j
  continuous_toFun := continuous_pi (fun j => continuous_subtype_val.comp (continuous_apply j))

private lemma torusVal_mem_closedBall {n : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (ζ : Fin n → RadiusCircle R) : torusVal n R ζ ∈ closedBall 0 R := by
  rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR]
  intro j
  exact (by simpa only [mem_sphere, dist_zero_right] using (ζ j).property : ‖(ζ j : ℂ)‖ = R).le

private noncomputable def torusBoundary {n : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (f : (Fin n → ℂ) → ℂ) (hf : ContinuousOn f (closedBall 0 R)) :
    C((Fin n → RadiusCircle R), ℂ) :=
  ⟨f ∘ torusVal n R, hf.comp_continuous (torusVal n R).continuous (torusVal_mem_closedBall hR)⟩

private def torusCoordinate {n : ℕ} {R : ℝ} (j : Fin n) :
    C((Fin n → RadiusCircle R), ℂ) :=
  ⟨fun ζ => ζ j, continuous_subtype_val.comp (continuous_apply j)⟩

private noncomputable def torusResolvent {n : ℕ} {R : ℝ}
    (j : Fin n) (x : Fin n → ℂ) : C((Fin n → RadiusCircle R), ℂ) :=
  Ring.inverse (torusCoordinate (R := R) j - ContinuousMap.const _ (x j))

private lemma torus_difference_ne_zero {n : ℕ} {R : ℝ} (hR : 0 < R)
    {x : Fin n → ℂ} (hx : x ∈ ball 0 R) (j : Fin n) (ζ : Fin n → RadiusCircle R) :
    ((torusCoordinate (R := R) j - ContinuousMap.const _ (x j)) :
      C((Fin n → RadiusCircle R), ℂ)) ζ ≠ 0 := by
  change (ζ j : ℂ) - x j ≠ 0
  have hxi := (pi_norm_lt_iff hR).mp (by simpa using hx) j
  have hz : ‖(ζ j : ℂ)‖ = R := by
    simpa only [mem_sphere, dist_zero_right] using (ζ j).property
  intro he
  rw [sub_eq_zero.mp he] at hz
  exact (ne_of_lt hxi) hz

private lemma torusResolvent_apply {n : ℕ} {R : ℝ} (hR : 0 < R)
    {x : Fin n → ℂ} (hx : x ∈ ball 0 R) (j : Fin n) (ζ : Fin n → RadiusCircle R) :
    torusResolvent (R := R) j x ζ = ((ζ j : ℂ) - x j)⁻¹ :=
  continuousMap_ringInverse_apply _ (torus_difference_ne_zero hR hx j) ζ

private lemma analyticAt_torusResolvent {n : ℕ} {R : ℝ} (hR : 0 < R)
    {x : Fin n → ℂ} (hx : x ∈ ball 0 R) (j : Fin n) :
    AnalyticAt ℂ (torusResolvent (R := R) j) x := by
  have hu := continuousMap_isUnit_of_forall_ne_zero
    (torusCoordinate (R := R) j - ContinuousMap.const _ (x j))
    (torus_difference_ne_zero hR hx j)
  have ha : AnalyticAt ℂ
      (fun y : Fin n → ℂ => torusCoordinate (R := R) j - ContinuousMap.const _ (y j)) x :=
    analyticAt_const.sub (((ContinuousLinearMap.const ℂ (Fin n → RadiusCircle R)).comp
      (ContinuousLinearMap.proj j)).analyticAt x)
  have hi : AnalyticAt ℂ Ring.inverse
      (torusCoordinate (R := R) j - ContinuousMap.const _ (x j)) :=
    analyticOnNhd_inverse _ hu
  exact hi.comp (f := fun y : Fin n → ℂ =>
    torusCoordinate (R := R) j - ContinuousMap.const _ (y j)) ha

private noncomputable def cauchyTransform {n : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (B : C((Fin n → RadiusCircle R), ℂ)) (x : Fin n → ℂ) : ℂ :=
  iteratedCauchyFunctional R hR n (B * ∏ j, torusResolvent j x)

private lemma analyticAt_cauchyTransform {n : ℕ} {R : ℝ} (hR : 0 < R)
    (B : C((Fin n → RadiusCircle R), ℂ)) {x : Fin n → ℂ} (hx : x ∈ ball 0 R) :
    AnalyticAt ℂ (cauchyTransform hR.le B) x := by
  have hp : AnalyticAt ℂ (fun y : Fin n → ℂ => ∏ j, torusResolvent (R := R) j y) x := by
    simpa only [Finset.prod_fn] using Finset.univ.analyticAt_prod
      (fun j _ => analyticAt_torusResolvent hR hx j)
  exact ((iteratedCauchyFunctional R hR.le n).analyticAt _).comp (analyticAt_const.mul hp)

private lemma cauchyTransform_eq {n : ℕ} {R : ℝ} (hR : 0 < R)
    {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (closedBall 0 R))
    {x : Fin n → ℂ} (hx : x ∈ ball 0 R) :
    cauchyTransform hR.le (torusBoundary hR.le f hf.continuousOn) x = f x := by
  apply iteratedCauchy_formula n hR hf hx
  intro ζ
  simp only [ContinuousMap.mul_apply, ContinuousMap.prod_apply, torusResolvent_apply hR hx]
  rfl

end Hilbert16.AdditivePrimitives.PolydiscCauchy

private theorem mixedPassage_analyticOnNhd_uniform_limit {n : ℕ} {U : Set (Fin n → ℂ)}
    (hU : IsOpen U) {f : ℕ → (Fin n → ℂ) → ℂ} {g : (Fin n → ℂ) → ℂ}
    (hf : ∀ k, AnalyticOnNhd ℂ (f k) U) (hfg : TendstoUniformlyOn f g atTop U) :
    AnalyticOnNhd ℂ g U := by
  intro x hx
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let R : ℝ := r / 2
  have hR : 0 < R := by dsimp [R]; linarith
  have hmap : MapsTo (fun y : Fin n → ℂ => x + y) (Metric.closedBall 0 R) U := by
    intro y hy
    apply hrs
    rw [Metric.mem_ball, dist_eq_norm]
    simpa only [add_sub_cancel_left] using
      (lt_of_le_of_lt (by simpa only [Metric.mem_closedBall, dist_zero_right] using hy)
        (by dsimp [R]; linarith : R < r))
  let affine : (Fin n → ℂ) → (Fin n → ℂ) :=
    (fun _ : Fin n → ℂ => x) + (id : (Fin n → ℂ) → (Fin n → ℂ))
  have haffine (y : Fin n → ℂ) : affine y = x + y := by simp [affine]
  have hmapAffine : MapsTo affine (Metric.closedBall 0 R) U := by
    intro y hy
    rw [haffine]
    exact hmap hy
  have hgU : ContinuousOn g U :=
    hfg.continuousOn (Filter.Eventually.frequently
      (Filter.Eventually.of_forall fun k => (hf k).continuousOn))
  have htranslate_cont : ContinuousOn affine (Metric.closedBall 0 R) :=
    (continuous_const.add continuous_id).continuousOn
  have hgcont : ContinuousOn (g ∘ affine) (Metric.closedBall 0 R) :=
    hgU.comp htranslate_cont hmapAffine
  have hdiff (k : ℕ) := (hf k).differentiableOn.comp
    ((differentiable_const x).add differentiable_id).differentiableOn hmapAffine
  let Bk : ℕ → C((Fin n →
      Hilbert16.AdditivePrimitives.PolydiscCauchy.RadiusCircle R), ℂ) := fun k =>
    Hilbert16.AdditivePrimitives.PolydiscCauchy.torusBoundary hR.le
      (f k ∘ affine) (hdiff k).continuousOn
  let B : C((Fin n →
      Hilbert16.AdditivePrimitives.PolydiscCauchy.RadiusCircle R), ℂ) :=
    Hilbert16.AdditivePrimitives.PolydiscCauchy.torusBoundary hR.le
      (g ∘ affine) hgcont
  have hB : Tendsto Bk atTop (nhds B) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hfg _ (Metric.dist_mem_uniformity hε)] with k hk
    have hnorm : ‖Bk k - B‖ < ε := by
      apply ContinuousMap.norm_lt_iff (Bk k - B) hε |>.2
      intro ζ
      have hzU : affine
          (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusVal n R ζ) ∈ U :=
        hmapAffine (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusVal_mem_closedBall hR.le ζ)
      have hz := hk (affine
        (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusVal n R ζ)) hzU
      change dist (g (affine
        (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusVal n R ζ)))
        (f k (affine (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusVal n R ζ))) < ε at hz
      have hz' : ‖f k (affine
          (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusVal n R ζ)) -
          g (affine (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusVal n R ζ))‖ < ε := by
        simpa only [dist_comm, dist_eq_norm] using hz
      change ‖f k (affine (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusVal n R ζ)) -
        g (affine (Hilbert16.AdditivePrimitives.PolydiscCauchy.torusVal n R ζ))‖ < ε
      exact hz'
    rw [dist_eq_norm]
    exact hnorm
  have hrep (k : ℕ) (y : Fin n → ℂ) (hy : y ∈ Metric.ball 0 R) :
      Hilbert16.AdditivePrimitives.PolydiscCauchy.cauchyTransform hR.le (Bk k) y =
        f k (affine y) := by
    simpa only [Bk, affine, Function.comp_apply] using
      (Hilbert16.AdditivePrimitives.PolydiscCauchy.cauchyTransform_eq hR (hdiff k) hy)
  have hcauchy (y : Fin n → ℂ) :
      Tendsto (fun k =>
        Hilbert16.AdditivePrimitives.PolydiscCauchy.cauchyTransform hR.le (Bk k) y)
        atTop (nhds (Hilbert16.AdditivePrimitives.PolydiscCauchy.cauchyTransform hR.le B y)) := by
    let K := ∏ j, Hilbert16.AdditivePrimitives.PolydiscCauchy.torusResolvent
      (R := R) j y
    have hmul : Tendsto (fun k => Bk k * K) atTop (nhds (B * K)) := hB.mul_const K
    have hclm :=
      (Hilbert16.AdditivePrimitives.PolydiscCauchy.iteratedCauchyFunctional R hR.le n).continuous
        |>.tendsto (B * K)
    have h := hclm.comp hmul
    simpa only [Function.comp_def,
      Hilbert16.AdditivePrimitives.PolydiscCauchy.cauchyTransform, K] using h
  have hmap_ball : ∀ y ∈ Metric.ball 0 R, x + y ∈ U := by
    intro y hy
    exact hmap (Metric.ball_subset_closedBall hy)
  have hEq : ∀ y ∈ Metric.ball 0 R,
      g (x + y) = Hilbert16.AdditivePrimitives.PolydiscCauchy.cauchyTransform hR.le B y := by
    intro y hy
    have htoG : Tendsto (fun k => f k (x + y)) atTop (nhds (g (x + y))) :=
      hfg.tendsto_at (hmap_ball y hy)
    have htoC := hcauchy y
    have htoF : Tendsto (fun k => f k (x + y)) atTop
        (nhds (Hilbert16.AdditivePrimitives.PolydiscCauchy.cauchyTransform hR.le B y)) :=
      Filter.Tendsto.congr' (Filter.Eventually.of_forall fun k => by
        simpa [affine] using hrep k y hy) htoC
    exact tendsto_nhds_unique htoG htoF
  have hanalytic : AnalyticAt ℂ (fun y : Fin n → ℂ => g (x + y)) 0 := by
    apply (Hilbert16.AdditivePrimitives.PolydiscCauchy.analyticAt_cauchyTransform hR B
      (Metric.mem_ball_self hR)).congr
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR)] with y hy
    exact (hEq y hy).symm
  have hanalytic' : AnalyticAt ℂ (fun y : Fin n → ℂ => g (x + y)) (x - x) := by
    simpa only [sub_self] using hanalytic
  have hcomp := hanalytic'.comp (f := fun y : Fin n → ℂ => y - x)
    (analyticAt_id.sub analyticAt_const)
  simpa only [Function.comp_def, add_sub_cancel] using hcomp

private theorem analyticOnNhd_mixedPassage_tsum_of_summable_bound
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) {f : ι → E → ℂ}
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) U) {u : ι → ℝ} (hu : Summable u)
    (hb : ∀ i, ∀ x ∈ U, ‖f i x‖ ≤ u i) :
    AnalyticOnNhd ℂ (fun x => ∑' i, f i x) U := by
  classical
  let S_supp : Set ι := Function.support u
  haveI : Countable S_supp := hu.countable_support.to_subtype
  obtain ⟨e, he⟩ := Countable.exists_injective_nat S_supp
  let g (n : ℕ) (x : E) : ℂ :=
    if h : ∃ j : S_supp, e j = n then f h.choose.1 x else 0
  let v (n : ℕ) : ℝ :=
    if h : ∃ j : S_supp, e j = n then |u h.choose.1| else 0
  have hg_ana : ∀ n : ℕ, AnalyticOnNhd ℂ (g n) U := by
    intro n
    dsimp [g]
    by_cases h : ∃ j : S_supp, e j = n
    · simp only [h, ↓reduceDIte]
      exact hf h.choose.1
    · simp only [h, ↓reduceDIte]
      exact analyticOnNhd_const
  have hg_bound : ∀ n : ℕ, ∀ x ∈ U, ‖g n x‖ ≤ v n := by
    intro n x hx
    dsimp [g, v]
    by_cases h : ∃ j : S_supp, e j = n
    · simp only [h, ↓reduceDIte]
      exact (hb h.choose.1 x hx).trans (le_abs_self _)
    · simp [h]
  have hv_comp : v ∘ e = fun j : S_supp => |u j.1| := by
    funext j
    have hj : ∃ j' : S_supp, e j' = e j := ⟨j, rfl⟩
    dsimp [v]
    simp only [hj, ↓reduceDIte, he hj.choose_spec]
  have hv_out : ∀ n ∉ Set.range e, v n = 0 := by
    intro n hn
    have hnot : ¬∃ j : S_supp, e j = n := hn
    dsimp [v]
    simp only [hnot, ↓reduceDIte]
  have hv_sum : Summable v := by
    rw [← he.summable_iff hv_out, hv_comp]
    exact hu.abs.subtype S_supp
  have h_tsum_eq : ∀ x ∈ U, (∑' n : ℕ, g n x) = ∑' i : ι, f i x := by
    intro x hx
    have hg_comp : ∀ j : S_supp, g (e j) x = f j.1 x := by
      intro j
      have hj : ∃ j' : S_supp, e j' = e j := ⟨j, rfl⟩
      dsimp [g]
      simp only [hj, ↓reduceDIte, he hj.choose_spec]
    have hg_out : ∀ n ∉ Set.range e, g n x = 0 := by
      intro n hn
      have hnot : ¬∃ j : S_supp, e j = n := hn
      dsimp [g]
      simp only [hnot, ↓reduceDIte]
    have hg_supp : Function.support (fun n : ℕ => g n x) ⊆ Set.range e :=
      Function.support_subset_iff'.mpr hg_out
    have h1 : (∑' n : ℕ, g n x) = ∑' j : S_supp, f j.1 x := by
      rw [← he.tsum_eq hg_supp]
      simp_rw [hg_comp]
    have h_supp_sub : Function.support (fun i : ι => f i x) ⊆ S_supp := by
      intro i hi
      rw [Function.mem_support] at hi ⊢
      intro hui
      have hle := hb i x hx
      rw [hui, norm_le_zero_iff] at hle
      exact hi hle
    rw [h1, tsum_subtype_eq_of_support_subset h_supp_sub]
  have h_unif : TendstoUniformlyOn (fun N x => ∑ n ∈ Finset.range N, g n x)
      (fun x => ∑' n : ℕ, g n x) Filter.atTop U :=
    tendstoUniformlyOn_tsum_nat hv_sum hg_bound
  let d : ℕ := Module.finrank ℂ E
  let equiv : E ≃L[ℂ] (Fin d → ℂ) := (Module.finBasis ℂ E).equivFunL
  let U' : Set (Fin d → ℂ) := equiv.symm ⁻¹' U
  have hU' : IsOpen U' := hU.preimage equiv.symm.continuous
  let F_part (N : ℕ) (y : Fin d → ℂ) : ℂ := ∑ n ∈ Finset.range N, g n (equiv.symm y)
  have hF_part_ana : ∀ N : ℕ, AnalyticOnNhd ℂ (F_part N) U' := by
    intro N
    refine Finset.analyticOnNhd_fun_sum (Finset.range N) fun n _ => ?_
    exact (hg_ana n).comp (equiv.symm.toContinuousLinearMap.analyticOnNhd U')
      (fun y hy => hy)
  have h_unif' : TendstoUniformlyOn F_part
      (fun y : Fin d → ℂ => ∑' n : ℕ, g n (equiv.symm y)) Filter.atTop U' :=
    h_unif.comp equiv.symm
  have h_lim_ana' : AnalyticOnNhd ℂ
      (fun y : Fin d → ℂ => ∑' n : ℕ, g n (equiv.symm y)) U' :=
    mixedPassage_analyticOnNhd_uniform_limit hU' hF_part_ana h_unif'
  have h_lim_ana : AnalyticOnNhd ℂ (fun x : E => ∑' n : ℕ, g n x) U := by
    intro x hx
    have hxe : equiv x ∈ U' := by simpa [U'] using hx
    have hcomp := (h_lim_ana' (equiv x) hxe).comp (equiv.toContinuousLinearMap.analyticAt x)
    have heq : (fun z : E => ∑' n : ℕ, g n (equiv.symm (equiv z))) =
        fun z : E => ∑' n : ℕ, g n z := by
      funext z
      simp
    change AnalyticAt ℂ (fun z : E => ∑' n : ℕ, g n (equiv.symm (equiv z))) x at hcomp
    simpa [heq] using hcomp
  exact AnalyticOnNhd.congr hU h_lim_ana fun x hx => h_tsum_eq x hx

private theorem analyticOnNhd_mixedPassageTreeTerm {S : MixedSpec}
    (G : MixedTreeCoefficients S) (Q : MixedClusterCalculus)
    {c₀ T₀ κ₀ δ₀ : ℝ} (hT₀ : 0 ≤ T₀) (T : OrderedMixedTree S) :
    AnalyticOnNhd ℂ
      (fun q : (ℂ × ℂ) × MixedCoefficientPoint S => T.term q.1.1 q.1.2 q.2)
      (mixedComparableDomain c₀ T₀ κ₀ δ₀ ×ˢ
        mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
          (2 * (mixedTreeSize G).inputRadius) (2 * (mixedTreeSize G).parameterRadius)) := by
  let U : Set ((ℂ × ℂ) × MixedCoefficientPoint S) :=
    mixedComparableDomain c₀ T₀ κ₀ δ₀ ×ˢ
      mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
        (2 * (mixedTreeSize G).inputRadius) (2 * (mixedTreeSize G).parameterRadius)
  let πL : ((ℂ × ℂ) × MixedCoefficientPoint S) →L[ℂ] ℂ :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).comp
      (ContinuousLinearMap.fst ℂ (ℂ × ℂ) (MixedCoefficientPoint S))
  let πW : ((ℂ × ℂ) × MixedCoefficientPoint S) →L[ℂ] ℂ :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).comp
      (ContinuousLinearMap.fst ℂ (ℂ × ℂ) (MixedCoefficientPoint S))
  let πx : ((ℂ × ℂ) × MixedCoefficientPoint S) →L[ℂ] MixedCoefficientPoint S :=
    ContinuousLinearMap.snd ℂ (ℂ × ℂ) (MixedCoefficientPoint S)
  have hbox : IsOpen (mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
      (2 * (mixedTreeSize G).inputRadius) (2 * (mixedTreeSize G).parameterRadius)) := by
    unfold mixedCoefficientBox
    have h1 : IsOpen {x : MixedCoefficientPoint S | ‖x.1‖ < 2 * (mixedTreeSize G).amplitude} :=
      isOpen_lt continuous_fst.norm continuous_const
    have h2 : IsOpen {x : MixedCoefficientPoint S | ‖x.2.1‖ < 2 * (mixedTreeSize G).amplitude} :=
      isOpen_lt (continuous_fst.comp continuous_snd).norm continuous_const
    have h3 : IsOpen {x : MixedCoefficientPoint S |
        ‖x.2.2.1 - (S.stateCenter : ℂ)‖ < 2 * (mixedTreeSize G).inputRadius} :=
      isOpen_lt (((continuous_fst.comp (continuous_snd.comp continuous_snd)).sub continuous_const).norm)
        continuous_const
    have h4 : IsOpen {x : MixedCoefficientPoint S |
        ‖x.2.2.2 - complexify S.parameterCenter‖ < 2 * (mixedTreeSize G).parameterRadius} :=
      isOpen_lt (((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub continuous_const).norm)
        continuous_const
    exact h1.inter (h2.inter (h3.inter h4))
  have hU : IsOpen U :=
    (isOpen_mixedComparableDomain c₀ hT₀ κ₀ δ₀).prod hbox
  have hL_ne : ∀ q ∈ U, πL q ≠ 0 := by
    intro q hq
    have hclock : q.1.1 ∈ clockSector T₀ κ₀ := by
      have hdomain : q.1 ∈ mixedComparableDomain c₀ T₀ κ₀ δ₀ := hq.1
      change q.1.1 ∈ clockSector T₀ κ₀ ∧ _ ∧ _ at hdomain
      exact hdomain.1
    have hRe : 0 < q.1.1.re := lt_of_le_of_lt hT₀ hclock.1
    intro hzero
    change q.1.1 = 0 at hzero
    rw [hzero, Complex.zero_re] at hRe
    exact (lt_irrefl 0 hRe)
  have hratio : AnalyticOnNhd ℂ (fun q => πW q / πL q) U :=
    (πW.analyticOnNhd U).div (πL.analyticOnNhd U) hL_ne
  have hcost : AnalyticOnNhd ℂ
      (fun q : (ℂ × ℂ) × MixedCoefficientPoint S =>
        fun j : Fin (T.eventCount + 1) =>
          ((T.cost j).1 : ℂ) + (πW q / πL q) * ((T.cost j).2 : ℂ)) U := by
    have hsum :
        (fun q : (ℂ × ℂ) × MixedCoefficientPoint S =>
          fun j : Fin (T.eventCount + 1) =>
            ((T.cost j).1 : ℂ) + (πW q / πL q) * ((T.cost j).2 : ℂ)) =
        fun q => ∑ j : Fin (T.eventCount + 1),
          ContinuousLinearMap.single ℂ (fun _ : Fin (T.eventCount + 1) => ℂ) j
            (((T.cost j).1 : ℂ) + (πW q / πL q) * ((T.cost j).2 : ℂ)) := by
      funext q j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hsum]
    refine Finset.analyticOnNhd_fun_sum Finset.univ fun j _ => ?_
    exact (ContinuousLinearMap.single ℂ (fun _ : Fin (T.eventCount + 1) => ℂ) j).comp_analyticOnNhd
      (analyticOnNhd_const.add (hratio.mul analyticOnNhd_const))
  have hconv : AnalyticOnNhd ℂ
      (fun q : (ℂ × ℂ) × MixedCoefficientPoint S =>
        exponentialConvolution
          (List.ofFn fun j => ((T.cost j).1 : ℂ) + (πW q / πL q) * ((T.cost j).2 : ℂ))
          (πL q)) U :=
    (Q.entire T.eventCount).comp (hcost.prod (πL.analyticOnNhd U))
      (fun _ _ => Set.mem_univ _)
  have hfrac : mixedRoomFraction (mixedRoomData S) ≤ 1 :=
    (mixedRoomFraction_le _).trans (by norm_num)
  have hamp : (mixedTreeSize G).amplitude ≤ G.amplitude := by
    change mixedRoomFraction (mixedRoomData S) * G.amplitude ≤ G.amplitude
    calc
      mixedRoomFraction (mixedRoomData S) * G.amplitude ≤ 1 * G.amplitude :=
        mul_le_mul_of_nonneg_right hfrac G.amplitude_positive.le
      _ = G.amplitude := one_mul _
  have hin : (mixedTreeSize G).inputRadius ≤ G.inputRadius := by
    change mixedRoomFraction (mixedRoomData S) * G.inputRadius ≤ G.inputRadius
    calc
      mixedRoomFraction (mixedRoomData S) * G.inputRadius ≤ 1 * G.inputRadius :=
        mul_le_mul_of_nonneg_right hfrac G.input_positive.le
      _ = G.inputRadius := one_mul _
  have hparam : (mixedTreeSize G).parameterRadius ≤ G.parameterRadius := by
    change mixedRoomFraction (mixedRoomData S) * G.parameterRadius ≤ G.parameterRadius
    calc
      mixedRoomFraction (mixedRoomData S) * G.parameterRadius ≤ 1 * G.parameterRadius :=
        mul_le_mul_of_nonneg_right hfrac G.parameter_positive.le
      _ = G.parameterRadius := one_mul _
  have hx_maps : Set.MapsTo πx U
      (mixedCoefficientBox S (4 * G.amplitude) (4 * G.inputRadius) (4 * G.parameterRadius)) := by
    intro q hq
    rcases hq.2 with ⟨hx1, hx2, hx3, hx4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · change ‖q.2.1‖ < 4 * G.amplitude
      change ‖q.2.1‖ < 2 * (mixedTreeSize G).amplitude at hx1
      nlinarith [G.amplitude_positive]
    · change ‖q.2.2.1‖ < 4 * G.amplitude
      change ‖q.2.2.1‖ < 2 * (mixedTreeSize G).amplitude at hx2
      nlinarith [G.amplitude_positive]
    · change ‖q.2.2.2.1 - (S.stateCenter : ℂ)‖ < 4 * G.inputRadius
      change ‖q.2.2.2.1 - (S.stateCenter : ℂ)‖ <
        2 * (mixedTreeSize G).inputRadius at hx3
      nlinarith [G.input_positive]
    · change ‖q.2.2.2.2 - complexify S.parameterCenter‖ < 4 * G.parameterRadius
      change ‖q.2.2.2.2 - complexify S.parameterCenter‖ <
        2 * (mixedTreeSize G).parameterRadius at hx4
      nlinarith [G.parameter_positive]
  have hweight : AnalyticOnNhd ℂ (fun q : (ℂ × ℂ) × MixedCoefficientPoint S => T.weight q.2) U :=
    (G.analytic T).comp (πx.analyticOnNhd U) hx_maps
  have hterm : AnalyticOnNhd ℂ
      (fun q : (ℂ × ℂ) × MixedCoefficientPoint S =>
        T.weight q.2 * exponentialConvolution
          (List.ofFn fun j => ((T.cost j).1 : ℂ) + (q.1.2 / q.1.1) * ((T.cost j).2 : ℂ))
          q.1.1) U := by
    have hconv' : AnalyticOnNhd ℂ
        (fun q : (ℂ × ℂ) × MixedCoefficientPoint S =>
          exponentialConvolution
            (List.ofFn fun j => ((T.cost j).1 : ℂ) + (q.1.2 / q.1.1) * ((T.cost j).2 : ℂ))
            q.1.1) U := by
      simpa [πW, πL] using hconv
    exact hweight.mul hconv'
  have heq : (fun q : (ℂ × ℂ) × MixedCoefficientPoint S => T.term q.1.1 q.1.2 q.2) =
      fun q => T.weight q.2 * exponentialConvolution
        (List.ofFn fun j => ((T.cost j).1 : ℂ) + (q.1.2 / q.1.1) * ((T.cost j).2 : ℂ)) q.1.1 := by
    funext q
    rfl
  simpa [U] using (heq ▸ hterm)

/- Proof sketch. Each tree term is analytic by composing `Q.entire` with the cost vector and clock, and composing `G.analytic T` with the coefficient projection. The summable bound gives normal convergence on the open product domain, hence an analytic tsum. The free output is a coordinate or its product with an exponential. -/
theorem analyticOnNhd_mixedPassageOutput {G : MixedTreeCoefficients S} {c₀ T₀ κ₀ δ₀ : ℝ} (Q : MixedClusterCalculus)
    (hT₀ : 0 ≤ T₀) {u : OrderedMixedTree S → ℝ} (hu : Summable u)
    (hbound : ∀ T : OrderedMixedTree S, ∀ p ∈ mixedComparableDomain c₀ T₀ κ₀ δ₀,
        ∀ x ∈ mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude) (2 * (mixedTreeSize G).inputRadius)
          (2 * (mixedTreeSize G).parameterRadius),
          ‖T.term p.1 p.2 x‖ ≤ u T) :
    AnalyticOnNhd ℂ (Function.uncurry fun (p : ℂ × ℂ) (x : MixedCoefficientPoint S) =>
        mixedFreeOutput S p.2 x + ∑' T : OrderedMixedTree S, T.term p.1 p.2 x)
      (mixedComparableDomain c₀ T₀ κ₀ δ₀ ×ˢ mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude) (2 * (mixedTreeSize G).inputRadius)
          (2 * (mixedTreeSize G).parameterRadius)) := by
  let U : Set ((ℂ × ℂ) × MixedCoefficientPoint S) :=
    mixedComparableDomain c₀ T₀ κ₀ δ₀ ×ˢ
      mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
        (2 * (mixedTreeSize G).inputRadius) (2 * (mixedTreeSize G).parameterRadius)
  have hbox : IsOpen (mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude)
      (2 * (mixedTreeSize G).inputRadius) (2 * (mixedTreeSize G).parameterRadius)) := by
    unfold mixedCoefficientBox
    have h1 : IsOpen {x : MixedCoefficientPoint S | ‖x.1‖ < 2 * (mixedTreeSize G).amplitude} :=
      isOpen_lt continuous_fst.norm continuous_const
    have h2 : IsOpen {x : MixedCoefficientPoint S | ‖x.2.1‖ < 2 * (mixedTreeSize G).amplitude} :=
      isOpen_lt (continuous_fst.comp continuous_snd).norm continuous_const
    have h3 : IsOpen {x : MixedCoefficientPoint S |
        ‖x.2.2.1 - (S.stateCenter : ℂ)‖ < 2 * (mixedTreeSize G).inputRadius} :=
      isOpen_lt (((continuous_fst.comp (continuous_snd.comp continuous_snd)).sub continuous_const).norm)
        continuous_const
    have h4 : IsOpen {x : MixedCoefficientPoint S |
        ‖x.2.2.2 - complexify S.parameterCenter‖ < 2 * (mixedTreeSize G).parameterRadius} :=
      isOpen_lt (((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub continuous_const).norm)
        continuous_const
    exact h1.inter (h2.inter (h3.inter h4))
  have hU : IsOpen U :=
    (isOpen_mixedComparableDomain c₀ hT₀ κ₀ δ₀).prod hbox
  have hterm : ∀ T : OrderedMixedTree S, AnalyticOnNhd ℂ
      (fun q : (ℂ × ℂ) × MixedCoefficientPoint S => T.term q.1.1 q.1.2 q.2) U := by
    intro T
    simpa [U] using analyticOnNhd_mixedPassageTreeTerm G Q hT₀ T
  have hsum : AnalyticOnNhd ℂ
      (fun q : (ℂ × ℂ) × MixedCoefficientPoint S =>
        ∑' T : OrderedMixedTree S, T.term q.1.1 q.1.2 q.2) U := by
    apply analyticOnNhd_mixedPassage_tsum_of_summable_bound hU hterm hu
    intro T q hq
    exact hbound T q.1 hq.1 q.2 hq.2
  let πW : ((ℂ × ℂ) × MixedCoefficientPoint S) →L[ℂ] ℂ :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).comp
      (ContinuousLinearMap.fst ℂ (ℂ × ℂ) (MixedCoefficientPoint S))
  let πz : ((ℂ × ℂ) × MixedCoefficientPoint S) →L[ℂ] ℂ :=
    (ContinuousLinearMap.fst ℂ ℂ (ComplexSpace S.ordinaryDimension)).comp
      ((ContinuousLinearMap.snd ℂ (ComplexSpace S.right.count) _).comp
        ((ContinuousLinearMap.snd ℂ (ComplexSpace S.left.count) _).comp
          (ContinuousLinearMap.snd ℂ (ℂ × ℂ) (MixedCoefficientPoint S))))
  have hfree : AnalyticOnNhd ℂ
      (fun q : (ℂ × ℂ) × MixedCoefficientPoint S => mixedFreeOutput S q.1.2 q.2) U := by
    unfold mixedFreeOutput
    by_cases hd : S.damped = true
    · simp only [hd, ↓reduceIte]
      exact ((πW.analyticOnNhd U).neg.cexp).mul (πz.analyticOnNhd U)
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      exact πz.analyticOnNhd U
  have heq : Function.uncurry (fun (p : ℂ × ℂ) (x : MixedCoefficientPoint S) =>
      mixedFreeOutput S p.2 x + ∑' T : OrderedMixedTree S, T.term p.1 p.2 x) =
      fun q : (ℂ × ℂ) × MixedCoefficientPoint S =>
        mixedFreeOutput S q.1.2 q.2 +
          ∑' T : OrderedMixedTree S, T.term q.1.1 q.1.2 q.2 := by
    funext q
    rfl
  rw [heq]
  exact hfree.add hsum

/- Proof sketch. For an admitted real argument `x` of a compatible certificate (`(mixedTreeSize G).Compatible C`, whose
sizes are at most those of `G`: `mixedTreeSize`, `mixedRoomFraction ≤ 1`) `G.real_expansion` gives
`HasSum (fun T => T.term L W (mixedKernelPoint C x)) (K.transfer x - mixedFreeOutput S W (kernel point))`; the kernel point
lies in the `1×` box `⊆` doubled box (`C.admitted`), so the sum equals the tree sum of the output (`HasSum.tsum_eq`), and
the claim follows by adding the free output. -/
theorem mixedPassageOutput_real {G : MixedTreeCoefficients S} (δ : Set (ℂ × ℂ)) :
    ∀ (a : ℕ) (K : ScalarKernel a) (C : MixedCertificate K S),
      (mixedTreeSize G).Compatible C → ∀ x ∈ K.domain,
        let (L, W, _, _, _, _) := C.layout x
        ((L : ℂ), (W : ℂ)) ∈ δ →
          (K.transfer x : ℂ) = (fun (p : ℂ × ℂ) (y : MixedCoefficientPoint S) =>
            mixedFreeOutput S p.2 y + ∑' T : OrderedMixedTree S, T.term p.1 p.2 y) ((L : ℂ), (W : ℂ))
              (mixedKernelPoint C x) := by
  intro a K C hC x hx
  intro hδ
  rcases hC with ⟨hAmp, hInput, hParam⟩
  have hfrac := mixedRoomFraction_le (mixedRoomData S)
  have hAmpG : C.amplitude ≤ G.amplitude := by
    calc
      C.amplitude ≤ (mixedTreeSize G).amplitude := hAmp
      _ = mixedRoomFraction (mixedRoomData S) * G.amplitude := rfl
      _ ≤ G.amplitude := by nlinarith [G.amplitude_positive]
  have hInputG : C.inputRadius ≤ G.inputRadius := by
    calc
      C.inputRadius ≤ (mixedTreeSize G).inputRadius := hInput
      _ = mixedRoomFraction (mixedRoomData S) * G.inputRadius := rfl
      _ ≤ G.inputRadius := by nlinarith [G.input_positive]
  have hParamG : C.parameterSlack ≤ G.parameterRadius := by
    calc
      C.parameterSlack ≤ (mixedTreeSize G).parameterRadius := hParam
      _ = mixedRoomFraction (mixedRoomData S) * G.parameterRadius := rfl
      _ ≤ G.parameterRadius := by nlinarith [G.parameter_positive]
  have hexp := G.real_expansion a K C hAmpG hInputG hParamG x hx
  have hsum := hexp.tsum_eq
  let W : ℝ := (C.layout x).2.1
  let L : ℝ := (C.layout x).1
  let f : ℂ := mixedFreeOutput S (W : ℂ) (mixedKernelPoint C x)
  change (K.transfer x : ℂ) =
    mixedFreeOutput S (W : ℂ) (mixedKernelPoint C x) +
      ∑' T : OrderedMixedTree S, T.term (L : ℂ) (W : ℂ) (mixedKernelPoint C x)
  calc
    (K.transfer x : ℂ) = f + ((K.transfer x : ℂ) - f) := by dsimp [f]; ring
    _ = f + ∑' T : OrderedMixedTree S, T.term (L : ℂ) (W : ℂ) (mixedKernelPoint C x) := by
      dsimp [f, L, W]
      exact congrArg (fun z : ℂ => mixedFreeOutput S ((C.layout x).2.1 : ℂ)
        (mixedKernelPoint C x) + z) hsum.symm

/- Proof sketch. `‖free‖ ≤ ‖x.2.2.1‖ ≤ |S.stateCenter| + 2 (mixedTreeSize G).inputRadius`, using `‖e^{-W}‖ = e^{-Re W} ≤ 1`
in the damped case: `Re W = c₀ Re L + Re (W - c₀ L) ≥ (c₀ - δ₀) Re L ≥ 0` (`2 δ₀ ≤ c₀`, `Re L > T₀ ≥ 0`); the tree sum is
bounded by `∑' T, u T` (`hbound`, `tsum_of_norm_bounded`, `hu`). -/
theorem mixedPassageOutput_bounded {G : MixedTreeCoefficients S} {c₀ T₀ κ₀ δ₀ : ℝ} (hT₀ : 0 ≤ T₀) (hδc : 2 * δ₀ ≤ c₀)
    {u : OrderedMixedTree S → ℝ} (hu : Summable u)
    (hbound : ∀ T : OrderedMixedTree S, ∀ p ∈ mixedComparableDomain c₀ T₀ κ₀ δ₀,
        ∀ x ∈ mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude) (2 * (mixedTreeSize G).inputRadius)
          (2 * (mixedTreeSize G).parameterRadius),
          ‖T.term p.1 p.2 x‖ ≤ u T) :
    ∃ M : ℝ, ∀ p ∈ mixedComparableDomain c₀ T₀ κ₀ δ₀, ∀ x ∈ mixedCoefficientBox S (2 * (mixedTreeSize G).amplitude) (2 * (mixedTreeSize G).inputRadius)
          (2 * (mixedTreeSize G).parameterRadius),
      ‖mixedFreeOutput S p.2 x + ∑' T : OrderedMixedTree S, T.term p.1 p.2 x‖ ≤ M := by
  classical
  let M : ℝ := ‖(S.stateCenter : ℂ)‖ + 2 * (mixedTreeSize G).inputRadius + ∑' T : OrderedMixedTree S, u T
  refine ⟨M, ?_⟩
  intro p hp x hx
  have hz : ‖x.2.2.1‖ ≤ ‖(S.stateCenter : ℂ)‖ + 2 * (mixedTreeSize G).inputRadius := by
    have htri := norm_add_le (x.2.2.1 - (S.stateCenter : ℂ)) (S.stateCenter : ℂ)
    have heq : x.2.2.1 = (x.2.2.1 - (S.stateCenter : ℂ)) + (S.stateCenter : ℂ) := by ring
    rw [← heq] at htri
    exact htri.trans (by nlinarith [hx.2.2.1])
  have hfree : ‖mixedFreeOutput S p.2 x‖ ≤
      ‖(S.stateCenter : ℂ)‖ + 2 * (mixedTreeSize G).inputRadius := by
    by_cases hd : S.damped = true
    · simp only [mixedFreeOutput, hd, ↓reduceIte, norm_mul, Complex.norm_exp, Complex.neg_re]
      have hLre : 0 ≤ p.1.re := by
        have hdom := hp
        change p.1 ∈ clockSector T₀ κ₀ ∧
          ‖p.2 / p.1 - (c₀ : ℂ)‖ < δ₀ ∧
          |(p.2 - (c₀ : ℂ) * p.1).re| < δ₀ * p.1.re at hdom
        exact (le_trans hT₀ hdom.1.1.le)
      have hdet : |(p.2 - (c₀ : ℂ) * p.1).re| < δ₀ * p.1.re := hp.2.2
      have hδpos : 0 < δ₀ := by
        by_contra hδpos
        have hδle : δ₀ ≤ 0 := le_of_not_gt hδpos
        have hnorm := abs_nonneg (p.2 - (c₀ : ℂ) * p.1).re
        nlinarith [hLre, hdet]
      have hreDet : -(δ₀ * p.1.re) < (p.2 - (c₀ : ℂ) * p.1).re := (abs_lt.mp hdet).1
      have hWre : 0 ≤ p.2.re := by
        have hcδ : 0 ≤ c₀ - δ₀ := by linarith [hδpos]
        have := hδc
        have hmul : 0 ≤ (c₀ - δ₀) * p.1.re := mul_nonneg hcδ hLre
        have hre' : (c₀ - δ₀) * p.1.re < p.2.re := by
          have h := hreDet
          simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero] at h
          nlinarith
        linarith
      have hexp : Real.exp (-p.2.re) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      calc
        Real.exp (-p.2.re) * ‖x.2.2.1‖ ≤ 1 * ‖x.2.2.1‖ := mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
        _ ≤ ‖(S.stateCenter : ℂ)‖ + 2 * (mixedTreeSize G).inputRadius := by simpa only [one_mul] using hz
    · simpa [mixedFreeOutput, hd] using hz
  have hterms : Summable (fun T : OrderedMixedTree S => T.term p.1 p.2 x) :=
    hu.of_norm_bounded (fun T => hbound T p hp x hx)
  have hsumNorm : ‖∑' T : OrderedMixedTree S, T.term p.1 p.2 x‖ ≤
      ∑' T : OrderedMixedTree S, u T := by
    calc
      ‖∑' T : OrderedMixedTree S, T.term p.1 p.2 x‖ ≤
          ∑' T : OrderedMixedTree S, ‖T.term p.1 p.2 x‖ := norm_tsum_le_tsum_norm hterms.norm
      _ ≤ ∑' T : OrderedMixedTree S, u T :=
        hterms.norm.tsum_le_tsum (fun T => hbound T p hp x hx) hu
  calc
    ‖mixedFreeOutput S p.2 x + ∑' T : OrderedMixedTree S, T.term p.1 p.2 x‖ ≤
        ‖mixedFreeOutput S p.2 x‖ + ‖∑' T : OrderedMixedTree S, T.term p.1 p.2 x‖ := norm_add_le _ _
    _ ≤ ‖(S.stateCenter : ℂ)‖ + 2 * (mixedTreeSize G).inputRadius +
        ∑' T : OrderedMixedTree S, u T := add_le_add hfree hsumNorm
    _ = M := by rfl

end Hilbert16.MixedLayers
