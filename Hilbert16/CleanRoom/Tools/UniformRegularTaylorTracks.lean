import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterLine
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FillHit
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StrictSegment
import Hilbert16.CleanRoom.Tools.NormalizedTopJetComparison
import Hilbert16.CleanRoom.Tools.OrdinaryRegularTaylorBound
import Hilbert16.CleanRoom.Tools.UnboundedLineBounds
import Hilbert16.CleanRoom.Tools.UniformPositiveDerivativeSegments
import Hilbert16.CleanRoom.Tools.UniformPositiveSegments
import Hilbert16.CleanRoom.TrackGrowth
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.TrackingChange
import Hilbert16.EliminationCharts.SegmentTaylor
/-! # A uniform normalized Taylor bound along ordinary variations -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {Y : Endpoint source}

private theorem along_coordinate_segment {N : ℕ} (j : Fin N) (x : Space N)
    {t h : ℝ} (ht : t ∈ uIcc (0 : ℝ) h) :
    coordinateLine j x 1 t ∈ segment ℝ x (coordinateLine j x 1 h) := by
  rw [← segment_eq_uIcc] at ht
  obtain ⟨α,β,ha,hb,sum,eq⟩ := ht
  simp only [smul_zero,zero_add,smul_eq_mul] at eq
  refine ⟨α,β,ha,hb,sum,?_⟩
  funext l
  simp only [coordinateLine,Pi.add_apply,Pi.smul_apply,smul_eq_mul,one_mul]
  rw [← eq]
  linear_combination x l * sum

set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Uniformly over ordinary tracked variations, a small derivative
coordinate and bounded lower normalized coefficients control the
normalized original value. The nondirectional displacement can
be smaller by one prescribed width power. All constants are chosen
before the variation, using the positive original scalar and its
derivative coordinate. -/
theorem Endpoint.NormalizedDirection.uniform_regular_taylor_tracks
    {parent p : ℕ} {z : Fin Y.n}
    (direction : Y.NormalizedDirection parent z p) (hp : 1 < p)
    (B₀ K₀ : ℝ) (hB₀ : 0 ≤ B₀) (hK₀ : 0 < K₀)
    (accuracy : ℕ) (large : p < accuracy) :
    let ξ := Fin.castAdd Y.k z
    let G := (Y.slots (Fin.last Y.d)).value
    let F₀ := ambientJet (List.replicate (p-1) ξ) G
    ∃ M : ℝ, 0 < M ∧ ∀ (x y : ℕ → Space (Y.n+Y.k)) (s : ℕ → ℕ) (σ : ℕ → ℝ),
      Tracks Y.anchors.point Y.b x s → (∀ᶠ a in atTop, x a ∈ Y.field.core.realDomain) →
      (∀ᶠ a in atTop, y a ∈ frozenSlice id x a) →
      Tendsto (fun a => y a-x a) atTop (𝓝 0) →
      Tendsto σ atTop (𝓝 0) → (∀ᶠ a in atTop, 0 < σ a) →
      (∀ᶠ a in atTop, F₀ (x a)=0) →
      (∀ᶠ a in atTop, |F₀ (y a)| ≤ B₀*σ a) →
      (∀ᶠ a in atTop, ∀ q < p-1,
        |ambientJet (List.replicate q ξ) G (x a)| ≤ K₀*σ a^(p-q)) →
      (∀ᶠ a in atTop, ∀ i ≠ ξ, dist (y a i) (x a i) ≤ σ a^accuracy) →
      ∀ᶠ a in atTop, |G (y a) / σ a^p| ≤ M := by
  dsimp only
  let ξ := Fin.castAdd Y.k z
  let G := (Y.slots (Fin.last Y.d)).value
  let F₀ := ambientJet (List.replicate (p-1) ξ) G
  let f : Y.Expression := .base (Fin.last Y.d)
  let word := List.replicate (p-1) ξ
  obtain ⟨K,hK,GB⟩ := Y.history.positive_uniform_segment f rfl (Y.history.positive _) (p+1)
  obtain ⟨L,hL,FB⟩ := Y.history.positive_uniform_derivative_segment f rfl (Y.history.positive _) word 1
  have F_read : ambientJet word (Y.history.value f) = F₀ := rfl
  have G_read : Y.history.value f = G := rfl
  rw [G_read] at GB
  rw [F_read] at FB
  have baseTrack : Tracks Y.anchors.point Y.b Y.anchors.point id :=
    Tracks.self tendsto_id Y.anchors.ordinary_converges
  have baseInside : ∀ᶠ a in atTop, Y.anchors.point a ∈ Y.field.core.realDomain :=
    Eventually.of_forall Y.anchors.admissible
  obtain ⟨g,hg,topLimit⟩ := direction.top_jet_tracking baseTrack baseInside
  let α := |g|/2
  have hα : 0 < α := half_pos (abs_pos.mpr hg)
  let B := B₀ + L
  let C := max K K₀
  let N := C*(∑ q ∈ Finset.range (p+1), (2*B/α)^q)
  have hC : 0 < C := hK.trans_le (le_max_left _ _)
  have hB : 0 ≤ B := add_nonneg hB₀ hL.le
  have hN : 0 ≤ N := by unfold N; positivity
  refine ⟨N+K,by linarith,?_⟩
  intro x y s σ track inside free near decay positive zero size lower other
  let t (a : ℕ) := y a ξ - x a ξ
  let line (a : ℕ) := coordinateLine ξ (x a) 1
  let y' (a : ℕ) := line a (t a)
  have read ξ' (a : ℕ) : y' a ξ' = if ξ'=ξ then y a ξ else x a ξ' := by
    by_cases e : ξ'=ξ
    · subst ξ'
      simp only [y',line,t,coordinateLine,Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,
        smul_eq_mul,one_mul,mul_one,if_pos rfl]
      simp
    · simp [y',line,t,coordinateLine,Pi.single_eq_of_ne e,e]
  have closeX (a : ℕ) : dist (y' a) (x a) ≤ dist (y a) (x a) := by
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro i
    rw [read i a]
    split_ifs with h
    · subst i
      exact dist_le_pi_dist _ _ _
    · rw [dist_self]; exact dist_nonneg
  have closeY : ∀ᶠ a in atTop, dist (y a) (y' a) ≤ σ a^accuracy := by
    filter_upwards [other,positive] with a ha hpσ
    apply (dist_pi_le_iff (pow_nonneg hpσ.le _)).mpr
    intro i
    rw [read i a]
    split_ifs with h
    · subst i; rw [dist_self]; positivity
    · exact ha i h
  have nearX : Tendsto (fun a => y' a-x a) atTop (𝓝 0) := by
    have d : Tendsto (fun a => ‖y a-x a‖) atTop (𝓝 0) := by
      change Tendsto ((fun y : Space (Y.n+Y.k) => ‖y‖) ∘ fun a => y a-x a) atTop (𝓝 0)
      simpa only [norm_zero] using (continuous_norm.continuousAt.tendsto.comp near)
    refine squeeze_zero_norm' (Eventually.of_forall fun a => ?_) d
    simpa only [dist_eq_norm] using closeX a
  have nearY : Tendsto (fun a => y a-y' a) atTop (𝓝 0) := by
    have d := decay.pow accuracy
    rw [zero_pow (by omega : accuracy≠0)] at d
    exact squeeze_zero_norm' (closeY.mono fun a h => by rwa [dist_eq_norm] at h) d
  have freeX : ∀ᶠ a in atTop, y' a ∈ frozenSlice id x a := by
    refine Eventually.of_forall fun a j => ?_
    have ne : Fin.natAdd Y.n j ≠ ξ := by
      intro eq
      have val := congrArg Fin.val eq
      simp only [ξ,Fin.val_castAdd,Fin.val_natAdd] at val
      have := z.isLt
      omega
    simpa only [id_eq,read,if_neg ne]
  have insideY' : ∀ᶠ a in atTop, y' a ∈ Y.field.core.realDomain := by
    filter_upwards [track.segment_near inside freeX nearX one_pos] with a ha
    exact (ha _ (right_mem_segment ℝ _ _)).1
  have trackY' : Tracks Y.anchors.point Y.b y' s := by
    simpa only [Function.comp_id] using track.trans (Tracks.of_sub track.2.1 nearX)
  have freeY' : ∀ᶠ a in atTop, y a ∈ frozenSlice id y' a := by
    filter_upwards [free,freeX] with a hy hx j
    exact (hy j).trans (hx j).symm
  have GBx := GB x y' s track inside freeX nearX
  have GBy := GB y' y s trackY' insideY' freeY' nearY
  have FBy := FB y' y s trackY' insideY' freeY' nearY
  have actualTop := direction.top_jet_same_limit baseTrack baseInside track inside topLimit
  have topLower := actualTop.abs.eventually (lt_mem_nhds (show α < |g| from half_lt_self (abs_pos.mpr hg)))
  have smallT : Tendsto t atTop (𝓝 0) := (continuous_apply ξ).continuousAt.tendsto.comp near
  have nearT := ((smallT.abs).const_mul C).eventually (ge_mem_nhds (show C * |(0 : ℝ)| < α/2 by rw [abs_zero,mul_zero]; positivity))
  have smallσ := decay.eventually (ge_mem_nhds one_pos)
  filter_upwards [GBx,GBy,FBy,topLower,nearT,smallσ,positive,zero,size,lower,closeY,
    track.segment_near inside freeX nearX one_pos] with a gx gy fy topA nearA σsmall σpos gap w low err room
  have GLip : |G (y a)-G (y' a)| ≤ K * dist (y a) (y' a) := by
    have lip := (convex_segment (y' a) (y a)).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (gy z hz).1.differentiableAt)
      (fun z hz => by rw [← norm_iteratedFDeriv_one]; exact (gy z hz).2.2 1 (by omega))
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    rwa [Real.norm_eq_abs,← dist_eq_norm] at lip
  have FLip : |F₀ (y a)-F₀ (y' a)| ≤ L * dist (y a) (y' a) := by
    have lip := (convex_segment (y' a) (y a)).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (fy z hz).1.differentiableAt)
      (fun z hz => by rw [← norm_iteratedFDeriv_one]; exact (fy z hz).2.2 1 le_rfl)
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    rwa [Real.norm_eq_abs,← dist_eq_norm] at lip
  have size' : |F₀ (y' a)| ≤ B*σ a := calc
    _ ≤ |F₀ (y a)| + |F₀ (y a)-F₀ (y' a)| := by
      have h := abs_sub_le (F₀ (y' a)) (F₀ (y a)) (0:ℝ)
      simpa only [sub_zero,abs_sub_comm,add_comm] using h
    _ ≤ B₀*σ a + L*σ a^accuracy := add_le_add w (FLip.trans (mul_le_mul_of_nonneg_left err hL.le))
    _ ≤ B₀*σ a + L*σ a := by
      have hpow : σ a^accuracy ≤ σ a := by
        simpa only [pow_one] using (pow_le_pow_of_le_one σpos.le σsmall (show 1 ≤ accuracy by omega))
      exact add_le_add_right (mul_le_mul_of_nonneg_left hpow hL.le) _
    _ = _ := by unfold B; ring
  let U := (line a) ⁻¹' (Y.slots (Fin.last Y.d)).core.realDomain
  let f₀ := G ∘ line a
  have lineAn : AnalyticOnNhd ℝ (line a) univ := by
    intro t _
    unfold line coordinateLine
    fun_prop
  have op : IsOpen U := (Y.slots (Fin.last Y.d)).core.realDomain_open.preimage
    (continuous_iff_continuousAt.mpr fun t => (lineAn t (mem_univ t)).continuousAt)
  have an : AnalyticOnNhd ℝ f₀ U :=
    fun t ht => ((Y.slots (Fin.last Y.d)).analytic _ ht).comp (lineAn t (mem_univ t))
  have segment : uIcc (0:ℝ) (t a) ⊆ U := by
    intro τ hτ
    have mem := along_coordinate_segment ξ (x a) hτ
    change line a τ ∈ (Y.slots (Fin.last Y.d)).core.realDomain
    rw [Y.history.ready.2.2.2]
    exact (room _ mem).1
  have der (q : ℕ) (τ : ℝ) (hτ : τ ∈ uIcc (0:ℝ) (t a)) :
      iteratedDeriv q f₀ τ = ambientJet (List.replicate q ξ) G (line a τ) :=
    VisibleCenter.line_derivative G ξ (x a) τ q ((Y.slots (Fin.last Y.d)).analytic _ (segment hτ))
  have der0 (q : ℕ) : iteratedDeriv q f₀ 0 = ambientJet (List.replicate q ξ) G (x a) := by
    rw [der q 0 left_mem_uIcc]
    simp [line,coordinateLine]
  have gap' : iteratedDeriv (p-1) f₀ 0 = 0 := (der0 _).trans gap
  have top' : α ≤ |iteratedDeriv p f₀ 0| := by rw [der0]; exact topA.le
  have bound' (q : ℕ) (hq : q ≤ p+1) (τ : ℝ) (hτ : τ ∈ uIcc (0:ℝ) (t a)) :
      |iteratedDeriv q f₀ τ| ≤ C := by
    rw [der q τ hτ]
    exact ((gx _ (along_coordinate_segment ξ (x a) hτ)).2.1 _ (by simpa using hq)).trans (le_max_left _ _)
  have tay := VisibleCenter.normalized_regular_taylor_bound op an p hp σpos hB hC hα segment gap' top'
    (by rw [der _ _ right_mem_uIcc]; simpa only [sub_zero] using size')
    (by simpa only [sub_zero] using nearA)
    (fun q hq => by
      rw [der0]
      exact (low q hq).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg σpos.le _)))
    (bound' p (by omega)) (bound' (p+1) le_rfl)
  have normalizedLine : |G (y' a)/σ a^p| ≤ N := tay
  have diff : |(G (y a)-G (y' a))/σ a^p| ≤ K := by
    rw [abs_div,abs_of_pos (pow_pos σpos p),div_le_iff₀ (pow_pos σpos p)]
    exact (GLip.trans (mul_le_mul_of_nonneg_left err hK.le)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one σpos.le σsmall (by omega)) hK.le)
  calc
    |G (y a)/σ a^p| = |G (y' a)/σ a^p + (G (y a)-G (y' a))/σ a^p| := by rw [← add_div]; ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add normalizedLine diff)

#print axioms Endpoint.NormalizedDirection.uniform_regular_taylor_tracks

end Hilbert16.CleanRoom
