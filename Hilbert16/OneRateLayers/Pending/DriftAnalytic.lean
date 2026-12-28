import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastIndex
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalEquations
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerImbalance
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerLeftCharge
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRightCharge
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.ComparisonDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.OneRateBoxOpen
import Hilbert16.OneRateLayers.ReducedSystemDefs
/-!
# Analyticity of the reduced drift
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

open scoped BigOperators Topology Filter

private def driftFinset (S : LayerSpec) (K : ℕ) : Finset (LayerFastIndex S) :=
  Fintype.piFinset (fun _ => Finset.range (K + 1))

private lemma le_of_layerLeftCharge_le {S : LayerSpec} (μ : LayerFastIndex S) {K : ℕ}
    (h : layerLeftCharge S μ ≤ K) (i : Fin S.left.count) :
    μ (Fin.castAdd S.right.count i) ≤ K := by
  have h1 : S.left.weight i * μ (Fin.castAdd S.right.count i) ≤ layerLeftCharge S μ := by
    unfold layerLeftCharge
    exact Finset.single_le_sum (f := fun j => S.left.weight j * μ (Fin.castAdd S.right.count j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hpos : 1 ≤ S.left.weight i := S.left.positive i
  have h2 : μ (Fin.castAdd S.right.count i) ≤ S.left.weight i * μ (Fin.castAdd S.right.count i) :=
    Nat.le_mul_of_pos_left _ hpos
  exact (h2.trans h1).trans h

private lemma le_of_layerRightCharge_le {S : LayerSpec} (μ : LayerFastIndex S) {K : ℕ}
    (h : layerRightCharge S μ ≤ K) (i : Fin S.right.count) :
    μ (Fin.natAdd S.left.count i) ≤ K := by
  have h1 : S.right.weight i * μ (Fin.natAdd S.left.count i) ≤ layerRightCharge S μ := by
    unfold layerRightCharge
    exact Finset.single_le_sum (f := fun j => S.right.weight j * μ (Fin.natAdd S.left.count j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hpos : 1 ≤ S.right.weight i := S.right.positive i
  have h2 : μ (Fin.natAdd S.left.count i) ≤ S.right.weight i * μ (Fin.natAdd S.left.count i) :=
    Nat.le_mul_of_pos_left _ hpos
  exact (h2.trans h1).trans h

private lemma le_K_of_charges_le {S : LayerSpec} (μ : LayerFastIndex S) {K : ℕ}
    (hL : layerLeftCharge S μ ≤ K) (hR : layerRightCharge S μ ≤ K)
    (i : Fin (layerFastDimension S)) : μ i ≤ K := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact le_of_layerLeftCharge_le μ hL j
  · exact le_of_layerRightCharge_le μ hR j

private abbrev DriftPoint (S : LayerSpec) :=
  OneRatePoint S.ordinaryDimension × LayerBoundedPoint S × ℂ × ℂ

private lemma mem_driftFinset_of_charges_le {S : LayerSpec} {K : ℕ} (μ : LayerFastIndex S)
    (hL : layerLeftCharge S μ ≤ K) (hR : layerRightCharge S μ ≤ K) :
    μ ∈ driftFinset S K := by
  rw [driftFinset, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_range]
  exact Nat.lt_succ_of_le (le_K_of_charges_le μ hL hR i)

private lemma analyticAt_fast_coord (S : LayerSpec) (i : Fin (layerFastDimension S))
    (z : DriftPoint S) :
    AnalyticAt ℂ (fun z : DriftPoint S => Fin.append z.2.1.1 z.2.1.2.1 i) z := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have heq : (fun z : DriftPoint S => Fin.append z.2.1.1 z.2.1.2.1 (Fin.castAdd S.right.count j)) =
        (fun z : DriftPoint S => (ContinuousLinearMap.proj (R := ℂ) j : ComplexSpace S.left.count →L[ℂ] ℂ) z.2.1.1) := by
      funext x
      simp [Fin.append_left]
    rw [heq]
    exact ((ContinuousLinearMap.proj (R := ℂ) j : ComplexSpace S.left.count →L[ℂ] ℂ).analyticAt _).comp
      (analyticAt_fst.comp (analyticAt_fst.comp analyticAt_snd))
  · have heq : (fun z : DriftPoint S => Fin.append z.2.1.1 z.2.1.2.1 (Fin.natAdd S.left.count j)) =
        (fun z : DriftPoint S => (ContinuousLinearMap.proj (R := ℂ) j : ComplexSpace S.right.count →L[ℂ] ℂ) z.2.1.2.1) := by
      funext x
      simp [Fin.append_right]
    rw [heq]
    exact ((ContinuousLinearMap.proj (R := ℂ) j : ComplexSpace S.right.count →L[ℂ] ℂ).analyticAt _).comp
      (analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_fst.comp analyticAt_snd)))

private lemma chargeDrift_term_zero_of_not_mem {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K : ℕ) (j : ℕ) (μ : LayerFastIndex S)
    (hμ : μ ∉ driftFinset S K) {x : OneRatePoint S.ordinaryDimension}
    (hx : x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius))
    (w : LayerBoundedPoint S) (ζ : ℂ) :
    (if chargeRetained S K μ ∧ 1 ≤ layerLeftCharge S μ then
      N.drift j μ x * fastMonomial (Fin.append w.1 w.2.1) μ * ζ ^ (layerLeftCharge S μ - 1)
    else 0) = 0 := by
  split_ifs with h
  · rcases h with ⟨hRet, _⟩
    by_cases hbal : layerImbalance S μ = 0
    · have heq : layerRightCharge S μ = layerLeftCharge S μ := by
        have : (layerRightCharge S μ : ℤ) = layerLeftCharge S μ := sub_eq_zero.mp hbal
        exact_mod_cast this
      have hL : layerLeftCharge S μ ≤ K := by
        cases hRet with
        | inl h1 => exact h1
        | inr h2 => rwa [← heq]
      have hR : layerRightCharge S μ ≤ K := by
        rwa [heq]
      exact False.elim (hμ (mem_driftFinset_of_charges_le μ hL hR))
    · have hz : N.drift j μ x = 0 := N.equations.drift_support j μ x hx (Or.inr hbal)
      rw [hz, zero_mul, zero_mul]
  · rfl

private lemma analyticAt_fastMonomial (S : LayerSpec) (μ : LayerFastIndex S)
    (z : DriftPoint S) :
    AnalyticAt ℂ (fun z : DriftPoint S => fastMonomial (Fin.append z.2.1.1 z.2.1.2.1) μ) z := by
  unfold fastMonomial
  exact Finset.analyticAt_fun_prod Finset.univ fun i _ => (analyticAt_fast_coord S i z).pow (μ i)

private def chargeDriftFin {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K J : ℕ) (z : DriftPoint S) : ℂ :=
  ∑ j ∈ Finset.range J, z.2.2.2 ^ j * ∑ μ ∈ driftFinset S K,
    if chargeRetained S K μ ∧ 1 ≤ layerLeftCharge S μ then
      N.drift j μ z.1 * fastMonomial (Fin.append z.2.1.1 z.2.1.2.1) μ * z.2.2.1 ^ (layerLeftCharge S μ - 1)
    else 0

private lemma chargeDrift_eq_chargeDriftFin {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K J : ℕ) {z : DriftPoint S}
    (hz : z.1 ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius)) :
    chargeDrift N K J z.2.1 z.1 z.2.2.1 z.2.2.2 = chargeDriftFin N K J z := by
  unfold chargeDrift chargeDriftFin
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  exact tsum_eq_sum fun μ hμ => chargeDrift_term_zero_of_not_mem N K j μ hμ hz z.2.1 z.2.2.1

private lemma analyticAt_chargeDriftFin {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K J : ℕ) {z : DriftPoint S}
    (hz : z.1 ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius)) :
    AnalyticAt ℂ (chargeDriftFin N K J) z := by
  unfold chargeDriftFin
  refine Finset.analyticAt_fun_sum (Finset.range J) fun j _ => ?_
  have hh : AnalyticAt ℂ (fun z : DriftPoint S => z.2.2.2 ^ j) z := by
    exact (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)).pow j
  refine hh.mul ?_
  refine Finset.analyticAt_fun_sum (driftFinset S K) fun μ _ => ?_
  by_cases h : chargeRetained S K μ ∧ 1 ≤ layerLeftCharge S μ
  · simp only [h]
    have hdrift : AnalyticAt ℂ (fun z : DriftPoint S => N.drift j μ z.1) z := by
      exact (N.analytic false j μ z.1 hz).comp analyticAt_fst
    have hmono : AnalyticAt ℂ (fun z : DriftPoint S => fastMonomial (Fin.append z.2.1.1 z.2.1.2.1) μ) z :=
      analyticAt_fastMonomial S μ z
    have hζ : AnalyticAt ℂ (fun z : DriftPoint S => z.2.2.1 ^ (layerLeftCharge S μ - 1)) z := by
      exact (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)).pow _
    exact (hdrift.mul hmono).mul hζ
  · simp only [h, ite_false]
    exact analyticAt_const

/- Proof sketch. On the box (open, `oneRateBox_isOpen`) `N.drift j μ x = 0` unless `layerImbalance S μ = 0` (`N.equations.drift_support`); a retained balanced index has `layerLeftCharge = layerRightCharge ≤ K`, so (positive weights) it lies in the finite set `F = {μ | ∀ i, μ i ≤ K}` filtered by the condition. Hence on the box `chargeDrift N K J w x ζ h = Σ_{j<J} h ^ j Σ_{μ ∈ F} (if … then N.drift j μ x * fastMonomial (Fin.append w.1 w.2.1) μ * ζ ^ (leftCharge - 1) else 0)` (`tsum_eq_sum` with the vanishing outside `F` at each point of the box), a finite sum of products of `N.analytic false j μ` (composed with the projection) and polynomials. `AnalyticOnNhd` is local: use `AnalyticAt.congr` with the equality on the open neighborhood `box ×ˢ univ`. -/
/-- The reduced drift is holomorphic in the slow point, the bounded arguments, the layer exponential and the inverse clock on the normalization box: only finitely many balanced charges are retained. -/
theorem analyticOnNhd_chargeDrift {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) (K J : ℕ) :
    AnalyticOnNhd ℂ (fun z : OneRatePoint S.ordinaryDimension × LayerBoundedPoint S × ℂ × ℂ =>
        chargeDrift N K J z.2.1 z.1 z.2.2.1 z.2.2.2)
      (oneRateBox S.base.stateCenter S.base.parameterCenter (4 * N.timeRadius)
        (4 * N.stateRadius) (4 * N.parameterRadius) ×ˢ Set.univ) := by
  let box := oneRateBox S.base.stateCenter S.base.parameterCenter
    (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius)
  have hU_open : IsOpen (box ×ˢ (Set.univ : Set (LayerBoundedPoint S × ℂ × ℂ))) :=
    (oneRateBox_isOpen S.base.stateCenter S.base.parameterCenter
      (4 * N.timeRadius) (4 * N.stateRadius) (4 * N.parameterRadius)).prod isOpen_univ
  intro z hz
  have hz1 : z.1 ∈ box := hz.1
  have h_analytic : AnalyticAt ℂ (chargeDriftFin N K J) z :=
    analyticAt_chargeDriftFin N K J hz1
  have h_eventually : chargeDriftFin N K J =ᶠ[𝓝 z]
      (fun z : OneRatePoint S.ordinaryDimension × LayerBoundedPoint S × ℂ × ℂ =>
        chargeDrift N K J z.2.1 z.1 z.2.2.1 z.2.2.2) := by
    refine Filter.eventually_of_mem (hU_open.mem_nhds hz) fun y hy => ?_
    exact (chargeDrift_eq_chargeDriftFin N K J hy.1).symm
  exact h_analytic.congr h_eventually

end Hilbert16.OneRateLayers
