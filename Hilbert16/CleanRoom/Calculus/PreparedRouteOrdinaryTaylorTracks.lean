import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteOrdinaryQuotientBound
import Hilbert16.CleanRoom.Calculus.PreparedRouteOrdinarySegment
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.StrictSegment
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.TrackingChange
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.LocalElimination.TestLaws
/-! # The prepared ordinary Taylor bound before restricting the variations -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula Hilbert16.LocalElimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R Q : RealPacketField Tag F n b} {B : PacketRegimeWitness R.core}

private theorem coordinateLine_mem_segment {D : ℕ} (j : Fin D) (x : Space D)
    {t h : ℝ} (ht : t ∈ uIcc (0 : ℝ) h) :
    coordinateLine j x 1 t ∈ segment ℝ x (coordinateLine j x 1 h) := by
  rw [← segment_eq_uIcc] at ht
  obtain ⟨α, β, ha, hb, sum, eq⟩ := ht
  simp only [smul_zero, zero_add, smul_eq_mul] at eq
  refine ⟨α, β, ha, hb, sum, ?_⟩
  funext l
  simp only [coordinateLine, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul]
  rw [← eq]
  linear_combination x l * sum

/-- The selected positive scalar and its nonzero top directional jet
fix one uniform ordinary Taylor bound before any center-line variation.
The matched lower chart pays the normalized coefficients and the
higher-power error for those actual variations.
Source: `05-elimination.tex:741–772`. -/
theorem prepared_ordinary_taylor_bound_tracks (law : ComplexDatumLaw Q.core)
    (cut : PacketRestriction R.core Q.core) (pos : Q.Positive) (z : Fin n)
    (p accuracy : ℕ) (high : 1 < p) (large : p < accuracy)
    {g : ℝ} (nonzero : g ≠ 0)
    (topAtAnchors : Tendsto (fun a => ambientJet (List.replicate p (Fin.castAdd k z)) Q.value
      (B.point a)) atTop (𝓝 g)) (B₀ K₀ : ℝ) (hB₀ : 0 ≤ B₀) (hK₀ : 0 < K₀) :
    let ξ := Fin.castAdd k z
    let G := Q.value
    let F₀ := ambientJet (List.replicate (p-1) ξ) G
    ∃ M : ℝ, 0 < M ∧ ∀ (x y : ℕ → Space (n+k)) (s : ℕ → ℕ) (σ : ℕ → ℝ),
      Tracks B.point b x s → (∀ᶠ a in atTop, x a ∈ R.core.realDomain) →
      (∀ᶠ a in atTop, y a ∈ frozenSlice id x a) →
      Tendsto (fun a => y a-x a) atTop (𝓝 0) →
      Tendsto σ atTop (𝓝 0) → (∀ᶠ a in atTop, 0 < σ a) →
      (∀ᶠ a in atTop, F₀ (x a)=0) →
      (∀ᶠ a in atTop, |F₀ (y a)| ≤ B₀ * σ a) →
      (∀ᶠ a in atTop, ∀ q < p-1, |ambientJet (List.replicate q ξ) G (x a)| ≤ K₀ * σ a ^ (p-q)) →
      (∀ᶠ a in atTop, ∀ i ≠ ξ, dist (y a i) (x a i) ≤ σ a ^ accuracy) →
      ∀ᶠ a in atTop, |G (y a) / σ a ^ p| ≤ M := by
  dsimp only
  let ξ := Fin.castAdd k z
  let G := Q.value
  let F₀ := ambientJet (List.replicate (p-1) ξ) G
  have read : EqOn Q.value G Q.core.realDomain := fun _ _ => rfl
  obtain ⟨KG, _, boundG⟩ := selected_positive_uniform_segment (B := B) law cut read pos [] (p+1)
  obtain ⟨KF, _, boundF⟩ := selected_positive_uniform_segment (B := B) law cut read pos (List.replicate (p-1) ξ) 1
  obtain ⟨limitTop, topCommon⟩ := selected_independent_jet_common_limit law cut read pos (List.replicate p ξ)
  have equal := tendsto_nhds_unique (topCommon B) topAtAnchors
  rw [equal] at topCommon
  let α := |g| / 2
  have hα : 0 < α := half_pos (abs_pos.mpr nonzero)
  let K := max K₀ (max KG KF)
  have hK : 0 < K := hK₀.trans_le (le_max_left _ _)
  have GK : KG ≤ K := (le_max_left KG KF).trans (le_max_right _ _)
  have FK : KF ≤ K := (le_max_right KG KF).trans (le_max_right _ _)
  let M := K * (∑ q ∈ Finset.range (p+1), (2*(B₀+K)/α)^q) + K
  have Bsum : 0 ≤ B₀+K := add_nonneg hB₀ hK.le
  have Mpos : 0 < M := by unfold M; positivity
  refine ⟨M, Mpos, ?_⟩
  intro x y s σ track inside free near decay positive zero size lower other
  let h (a : ℕ) := y a ξ - x a ξ
  let line (a : ℕ) := coordinateLine ξ (x a) 1
  let y' (a : ℕ) := line a (h a)
  have coord (a : ℕ) (i : Fin (n+k)) : y' a i = if i=ξ then y a ξ else x a i := by
    by_cases e : i=ξ
    · subst i
      simp [y', line, h, coordinateLine]
    · simp [y', line, h, coordinateLine, Pi.single_eq_of_ne e, e]
  have closeX (a : ℕ) : dist (y' a) (x a) ≤ dist (y a) (x a) := by
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro i
    rw [coord]
    split_ifs with h
    · subst i
      exact dist_le_pi_dist _ _ _
    · rw [dist_self]; exact dist_nonneg
  have closeY : ∀ᶠ a in atTop, dist (y a) (y' a) ≤ σ a ^ accuracy := by
    filter_upwards [other, positive] with a ha hpσ
    apply (dist_pi_le_iff (pow_nonneg hpσ.le _)).mpr
    intro i
    rw [coord]
    split_ifs with h
    · subst i; rw [dist_self]; positivity
    · exact ha i h
  have nearX : Tendsto (fun a => y' a-x a) atTop (𝓝 0) := by
    have bound : Tendsto (fun a => ‖y a-x a‖) atTop (𝓝 0) := by
      simpa only [norm_zero] using near.norm
    exact squeeze_zero_norm' (Eventually.of_forall fun a => by
      simpa only [dist_eq_norm] using closeX a) bound
  have nearY : Tendsto (fun a => y a-y' a) atTop (𝓝 0) := by
    have bound := decay.pow accuracy
    rw [zero_pow (by omega : accuracy ≠ 0)] at bound
    exact squeeze_zero_norm' (closeY.mono fun a h => by rwa [dist_eq_norm] at h) bound
  have freeX : ∀ᶠ a in atTop, y' a ∈ frozenSlice id x a := by
    refine Eventually.of_forall fun a j => ?_
    have ne : Fin.natAdd n j ≠ ξ := by
      intro eq
      have val := congrArg Fin.val eq
      simp only [ξ, Fin.val_castAdd, Fin.val_natAdd] at val
      have := z.isLt
      omega
    simpa only [id_eq, coord, if_neg ne]
  have insideY' : ∀ᶠ a in atTop, y' a ∈ R.core.realDomain := by
    let slots : Fin 1 → RealPacketField Tag F n b := fun _ => R
    filter_upwards [track.segment_near (Y := slots) inside freeX nearX one_pos] with a ha
    exact (ha _ (right_mem_segment ℝ _ _)).1
  have trackY' : Tracks B.point b y' s := by
    simpa only [Function.comp_id] using track.trans (Tracks.of_sub track.2.1 nearX)
  have freeY' : ∀ᶠ a in atTop, y a ∈ frozenSlice id y' a := by
    filter_upwards [free,freeX] with a hy hx j
    exact (hy j).trans (hx j).symm
  have GX := boundG x y' s track inside freeX nearX
  have GY := boundG y' y s trackY' insideY' freeY' nearY
  have FY := boundF y' y s trackY' insideY' freeY' nearY
  have top := tendsto_of_common_prepared_limit topCommon x s track inside
  have topLower := top.abs.eventually (lt_mem_nhds (half_lt_self (abs_pos.mpr nonzero)))
  have smallH : Tendsto h atTop (𝓝 0) := (continuous_apply ξ).continuousAt.tendsto.comp near
  have nearH := (smallH.abs.const_mul K).eventually
    (ge_mem_nhds (show K * |(0 : ℝ)| < α/2 by rw [abs_zero, mul_zero]; positivity))
  have smallσ := decay.eventually (ge_mem_nhds one_pos)
  filter_upwards [GX, GY, FY, topLower, nearH, smallσ, positive, zero, size, lower, closeY]
    with a gx gy fy topA nearA σsmall σpos gap w low err
  have GLip : |G (y a) - G (y' a)| ≤ K * dist (y a) (y' a) := by
    have lip := (convex_segment (y' a) (y a)).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (gy z hz).2.1.differentiableAt)
      (fun z hz => by rw [← norm_iteratedFDeriv_one]; exact ((gy z hz).2.2.2 1 (by omega)).trans GK)
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    rwa [Real.norm_eq_abs, ← dist_eq_norm] at lip
  have FLip : |F₀ (y a) - F₀ (y' a)| ≤ K * dist (y a) (y' a) := by
    have lip := (convex_segment (y' a) (y a)).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (fy z hz).2.1.differentiableAt)
      (fun z hz => by rw [← norm_iteratedFDeriv_one]; exact ((fy z hz).2.2.2 1 le_rfl).trans FK)
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    rwa [Real.norm_eq_abs, ← dist_eq_norm] at lip
  have qBound (q : ℕ) (hq : q ≤ p+1) (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) (h a)) :
      |ambientJet (List.replicate q ξ) G (line a t)| ≤ K :=
    ((gx _ (coordinateLine_mem_segment ξ (x a) ht)).2.2.1 _ (by simpa using hq)).trans GK
  exact prepared_regular_quotient_bound G ξ Q.core.realDomain Q.core.realDomain_open Q.analytic
    p accuracy high large B₀ K α hB₀ hK hα (x a) (y a) (h a) (σ a) σpos σsmall
    (fun t ht => (gx _ (coordinateLine_mem_segment ξ (x a) ht)).1) gap topA.le w nearA
    (fun q hq => (low q hq).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg σpos.le _)))
    (fun q _ hq t ht => qBound q hq t ht)
    (GLip.trans (mul_le_mul_of_nonneg_left err hK.le))
    (FLip.trans (mul_le_mul_of_nonneg_left err hK.le))

#print axioms prepared_ordinary_taylor_bound_tracks

end Hilbert16.CleanRoom.Route
