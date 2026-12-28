import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointAdmission
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointControlBounds
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointField
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.EndpointOperation
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldReal
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FractionSelection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.HolomorphicField
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.OriginalTube
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentPoint
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentTransfer
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SlowLimits
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalModels.BoundedActionTime
/-! # Compact independent arguments for fixed additive action strips

A fixed action strip has a bounded local ratio even when the inner clock
has a finite limit. The original working bounds give analytic source room
at its selected independent parameter limit.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.TerminalAnnuli
open scoped Topology

private theorem fixed_strip_limit_room
    {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)
    (workingRoom : (PrimitiveCertificate.additiveB S C).WorkingRoom)
    (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (s : ℕ → ℝ) (hs : ∀ n, 0 ≤ s n) (T : ℝ) (hT : 0 ≤ T)
    (hfit : ∀ n, s n + T ≤ additiveBActionLength C (x n))
    (p : Space (segmentCount S))
    (hp : Tendsto (fun n => segmentPoint C (x n) 0 (s n) T) atTop (𝓝 p))
    (h : ℝ) (E : Space S.left.count) (H : Space S.right.count) (v : ℝ)
    (χ : Space S.slow.count) (η : Space S.ordinaryDimension) (δ M : ℝ)
    (heq : p = (layerEquiv _ _ _).symm (h, E, H, v, normalCenter S χ η δ M))
    (hδ : |δ| < 1 / 4) (hM : 0 ≤ M) (hη : ‖η - S.parameterCenter‖ < S.parameterRadius) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℝ, |z - S.stateCenter| < S.stateRadius →
      (p, t, z) ∈ endpointDomain S := by
  obtain ⟨ρ, r, hρ, hρS, hr, hrS, hb⟩ := working_action_room C workingRoom
  intro t ht z hz
  let u := endpointArgs S p t z
  let un := fun n => endpointArgs S (segmentPoint C (x n) 0 (s n) T) t z
  have hc : complexify u ∈ controlDomain S := by
    dsimp only [u]
    rw [heq, endpointArgs_layout]
    exact packed_control_mem S t z δ M _ _ χ η hδ hM ht
  have hcn (n : ℕ) : complexify (un n) ∈ controlDomain S := by
    dsimp only [un]
    rw [endpointArgs_segmentPoint]
    apply packed_control_mem S t _ _ _ _ _ _ _
    · exact (stripDelta_bound C (hx n) (hs n)).trans_lt
        (C.amplitude_small.trans_le (min_le_right _ _))
    · exact div_nonneg hT (action_point_positive C (hx n) (hs n)).le
    · exact ht
  have ha := ((complexifyLinear _).continuous.tendsto u).comp
    ((endpointArgs_analytic S (p, t, z)).continuousAt.tendsto.comp
      (hp.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_const_nhds)))
  have hslow := (analyticAt_slowProfile S (complexify u) hc).continuousAt.tendsto.comp ha
  have hleft := (analyticAt_leftProfile S (complexify u) hc).continuousAt.tendsto.comp ha
  have hright := (analyticAt_rightProfile S (complexify u) hc).continuousAt.tendsto.comp ha
  have hn (n : ℕ) :
      ‖slowProfile S (complexify (un n))‖ ≤ ρ ∧
      ‖leftProfile S (complexify (un n))‖ ≤ ρ ∧
      ‖rightProfile S (complexify (un n))‖ ≤ ρ := by
    have hu : s n + T * t ∈ Icc (0 : ℝ) (additiveBActionLength C (x n)) :=
      ⟨add_nonneg (hs n) (mul_nonneg hT ht.1),
        by linarith only [hfit n, mul_le_of_le_one_right hT ht.2]⟩
    have hb' := hb (x n) (hx n) (s n + T * t) hu
    have hprofiles := endpoint_original_profiles C (hx n) (z := z) (hs n) hT ht.1
    rw [slowProfile_real S _ (hcn n), leftProfile_real S _ (hcn n),
      rightProfile_real S _ (hcn n), norm_complexify, norm_complexify, norm_complexify]
    change ‖realSlowProfile S (un n)‖ ≤ ρ ∧
      ‖realLeftProfile S (un n)‖ ≤ ρ ∧ ‖realRightProfile S (un n)‖ ≤ ρ
    rw [hprofiles.1, hprofiles.2.1, hprofiles.2.2]
    exact ⟨hb'.1, hb'.2.1, hb'.2.2.1⟩
  change complexify u ∈ sourceDomain S 0
  refine ⟨hc, ?_⟩
  change ‖slowProfile S (complexify u)‖ < S.profileRadius ∧
    ‖leftProfile S (complexify u)‖ < S.profileRadius ∧
    ‖rightProfile S (complexify u)‖ < S.profileRadius ∧
    ‖(0 : ℂ) + state S (complexify u) - (S.stateCenter : ℂ)‖ < S.stateRadius ∧
    ‖ordinary S (complexify u) - complexify S.parameterCenter‖ < S.parameterRadius
  refine ⟨(le_of_tendsto hslow.norm (Eventually.of_forall fun n => (hn n).1)).trans_lt hρS,
    (le_of_tendsto hleft.norm (Eventually.of_forall fun n => (hn n).2.1)).trans_lt hρS,
    (le_of_tendsto hright.norm (Eventually.of_forall fun n => (hn n).2.2)).trans_lt hρS, ?_, ?_⟩
  · have hu : state S u = z := by simp [u, endpointArgs, state]
    change ‖(0 : ℂ) + ((state S u : ℝ) : ℂ) - (S.stateCenter : ℂ)‖ < _
    rw [hu, zero_add, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hz
  · have hu : ordinary S u = η := by
      simp only [u, heq, endpointArgs_layout, ordinary_pack]
    have he : ordinary S (complexify u) - complexify S.parameterCenter =
        complexify (ordinary S u - S.parameterCenter) := by
      ext i
      simp [ordinary, complexify, Complex.ofReal_sub]
    rw [he, norm_complexify, hu]
    exact hη

/-- All independent arguments of a fixed original action strip have a
common subsequential limit. The larger analytic source tube and the actual
original state bound persist at that limit, for finite or infinite inner
clocks. -/
theorem fixed_strip_subsequence
    {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S)
    (workingRoom : (PrimitiveCertificate.additiveB S C).WorkingRoom)
    (x : ℕ → Space a) (hx : ∀ n, x n ∈ K.domain)
    (s : ℕ → ℝ) (hs : ∀ n, 0 ≤ s n) (T : ℝ) (hT : 0 ≤ T)
    (hfit : ∀ n, s n + T ≤ additiveBActionLength C (x n)) :
    ∃ (σ : ℕ → ℕ) (p : Space (segmentCount S)) (r : ℝ),
      StrictMono σ ∧ 0 < r ∧ r < S.stateRadius ∧
      Tendsto (fun n => segmentPoint C (x (σ n)) 0 (s (σ n)) T) atTop (𝓝 p) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℝ, |z - S.stateCenter| < S.stateRadius →
        (p, t, z) ∈ endpointDomain S) ∧
      ∀ n, ∀ t ∈ Icc (0 : ℝ) 1,
        |additiveBActionState C (x (σ n)) (s (σ n) + T * t) - S.stateCenter| ≤ r := by
  obtain ⟨ρ, r, hρ, hρS, hr, hrS, hb⟩ := working_action_room C workingRoom
  let f := fun n =>
    let y := segmentLayout C (x n) 0 (s n) T
    (y.2.1, y.2.2.1, y.2.2.2.1, stripSlow C (x n) (s n) T,
      (C.layout (x n)).2.2.2.2.2.2.2, stripDelta C (x n) (s n),
      T / additiveBActionPoint C (x n) (s n))
  let A := Metric.closedBall (0 : Space S.left.count) ρ ×ˢ
    (Metric.closedBall (0 : Space S.right.count) ρ ×ˢ
      (Icc (S.stateCenter - r) (S.stateCenter + r) ×ˢ
        (Metric.closedBall (0 : Space S.slow.count) ρ ×ˢ
          (Metric.closedBall S.parameterCenter C.parameterSlack ×ˢ
            (Icc (-C.amplitude) C.amplitude ×ˢ Icc 0 (T / C.threshold))))))
  have hA : IsCompact A := (isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_Icc.prod
      ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_Icc.prod isCompact_Icc)))))
  have hf : ∀ n, f n ∈ A := by
    intro n
    have hstart : s n ∈ Icc (0 : ℝ) (additiveBActionLength C (x n)) :=
      ⟨hs n, by linarith only [hfit n, hT]⟩
    have hend : s n + T ∈ Icc (0 : ℝ) (additiveBActionLength C (x n)) :=
      ⟨add_nonneg (hs n) hT, hfit n⟩
    have hb₀ := hb (x n) (hx n) (s n) hstart
    have hb₁ := hb (x n) (hx n) (s n + T) hend
    have hv := abs_le.mp hb₀.2.2.2
    have hχ := stripSlow_bound C hρ.le hb₀.1 hb₁.1
    have hη : ‖(C.layout (x n)).2.2.2.2.2.2.2 - S.parameterCenter‖ ≤ C.parameterSlack :=
      ((C.admitted _).mp (hx n)).2.2.2.2.2.2.2.le
    have hδ := abs_le.mp (stripDelta_bound C (hx n) (hs n))
    have hq := (additiveB_admitted_action_ratio C (hx n)).1
    have hp := (additiveB_action_point_spec _ _ (s n) hq
      (additiveB_admitted_action_ratio C (hx n)).2.1 (hs n)).1
    have hthr : 0 < C.threshold := zero_lt_one.trans C.threshold_large
    have hμ : T / additiveBActionPoint C (x n) (s n) ∈ Icc 0 (T / C.threshold) :=
      ⟨div_nonneg hT (action_point_positive C (hx n) (hs n)).le,
        div_le_div_of_nonneg_left hT hthr (((C.admitted _).mp (hx n)).1.le.trans hp)⟩
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
    refine ⟨?_, ?_, ?_, ?_, ?_, hδ, hμ⟩
    · simp only [f, segmentLayout, Metric.mem_closedBall, dist_zero_right]
      exact hb₀.2.1
    · simp only [f, segmentLayout, Metric.mem_closedBall, dist_zero_right]
      exact hb₁.2.2.1
    · dsimp only [f, segmentLayout]
      constructor <;> linarith only [hv.1, hv.2]
    · simpa only [f, Metric.mem_closedBall, dist_zero_right] using hχ
    · simpa only [f, Metric.mem_closedBall, dist_eq_norm] using hη
  obtain ⟨b, hbA, σ, hσ, hconv⟩ := hA.tendsto_subseq hf
  let E := b.1
  let H := b.2.1
  let v := b.2.2.1
  let χ := b.2.2.2.1
  let η := b.2.2.2.2.1
  let δ := b.2.2.2.2.2.1
  let M := b.2.2.2.2.2.2
  let p := (layerEquiv S.left.count S.right.count (parameterCount S)).symm
    (T, E, H, v, normalCenter S χ η δ M)
  have hη : ‖η - S.parameterCenter‖ ≤ C.parameterSlack := by
    simpa only [η, Metric.mem_closedBall, dist_eq_norm] using hbA.2.2.2.2.1
  have hδ : |δ| ≤ C.amplitude := abs_le.mpr hbA.2.2.2.2.2.1
  have hM : 0 ≤ M := hbA.2.2.2.2.2.2.1
  have hα := normalCenter_tendsto hconv.snd_nhds.snd_nhds.snd_nhds.fst_nhds
    hconv.snd_nhds.snd_nhds.snd_nhds.snd_nhds.fst_nhds
    hconv.snd_nhds.snd_nhds.snd_nhds.snd_nhds.snd_nhds.fst_nhds
    hconv.snd_nhds.snd_nhds.snd_nhds.snd_nhds.snd_nhds.snd_nhds
  have htuple : Tendsto (fun n => (T, (f (σ n)).1, (f (σ n)).2.1,
      (f (σ n)).2.2.1, normalCenter S (f (σ n)).2.2.2.1
        (f (σ n)).2.2.2.2.1 (f (σ n)).2.2.2.2.2.1
        (T / additiveBActionPoint C (x (σ n)) (s (σ n))))) atTop
      (𝓝 (T, E, H, v, normalCenter S χ η δ M)) :=
    tendsto_const_nhds.prodMk_nhds (hconv.fst_nhds.prodMk_nhds
    (hconv.snd_nhds.fst_nhds.prodMk_nhds (hconv.snd_nhds.snd_nhds.fst_nhds.prodMk_nhds hα)))
  have hp : Tendsto (fun n => segmentPoint C (x (σ n)) 0 (s (σ n)) T) atTop (𝓝 p) := by
    have hp := ((layerEquiv S.left.count S.right.count (parameterCount S)).symm.continuous.tendsto
      (T, E, H, v, normalCenter S χ η δ M)).comp htuple
    simp only [p, f, E, H, v, χ, η, δ, M, segmentPoint, segmentLayout,
      stripSlow, stripDelta] at hp ⊢
    exact hp
  refine ⟨σ, p, r, hσ, hr, hrS, hp, ?_, ?_⟩
  · exact fixed_strip_limit_room C workingRoom (fun n => x (σ n)) (fun n => hx _)
      (fun n => s (σ n)) (fun n => hs _) T hT (fun n => hfit _) p hp
      T E H v χ η δ M rfl
      (hδ.trans_lt (C.amplitude_small.trans_le (min_le_right _ _))) hM
      (hη.trans_lt C.parameterSlack_small)
  · intro n t ht
    apply (hb (x (σ n)) (hx _) (s (σ n) + T * t) _).2.2.2
    exact ⟨add_nonneg (hs _) (mul_nonneg hT ht.1),
      by linarith only [hfit (σ n), mul_le_of_le_one_right hT ht.2]⟩

end Hilbert16.RawPackets.AdditiveBActionNormalization
