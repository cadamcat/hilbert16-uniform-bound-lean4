import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWRates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFastProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteBoxes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedInitialStripLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
/-! # Exponential decay in the original mixed working-state disk -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint
open scoped Topology

/-- The original zero-fast identity and one compact old independent box
bound the limiting initial field by M*exp(-u). The ordinary profiles may
have NONZERO limits; only their positive-intercept difference decays.
Source: 08-mixed.tex:18–39; 10-terminal.tex:846–889,973–1029. -/
theorem mixed_initial_fast_exponential_bound {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (N : MixedChargeNormalization S) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ K.domain) (limit : Space a)
    (converges : Tendsto (fun n => (PrimitiveCertificate.mixed S C).withoutClocks (sequence n))
      atTop (𝓝 limit)) (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (W : ℝ) (finite : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop (𝓝 W))
    (r : ℝ) (hr : 0 < r) (hrS : r < S.stateRadius) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Ici (0 : ℝ), ∀ z : ℝ, |z| ≤ r →
      |mixedInitialFastField C N W limit u z| ≤ M*Real.exp (-u) := by
  obtain ⟨_,rates⟩ := mixed_bounded_W_actual_rates C sequence admitted large W finite
  have htuple : Tendsto (fun n => (C.layout (sequence n)).2.2) atTop (𝓝 (C.layout limit).2.2) := by
    simpa only [Function.comp_def,PrimitiveCertificate.withoutClocks,ContinuousLinearEquiv.apply_symm_apply]
      using (C.layout.continuous.snd.snd.tendsto limit).comp converges
  have he : ‖(C.layout limit).2.2.1‖ ≤ C.amplitude :=
    le_of_tendsto htuple.fst_nhds.norm (Eventually.of_forall fun n => ((C.admitted _).mp (admitted n)).2.2.2.2.2.2.2.1.le)
  have hd : ‖(C.layout limit).2.2.2.1‖ ≤ C.amplitude :=
    le_of_tendsto htuple.snd_nhds.fst_nhds.norm
      (Eventually.of_forall fun n => ((C.admitted _).mp (admitted n)).2.2.2.2.2.2.2.2.1.le)
  have hη : ‖(C.layout limit).2.2.2.2.2-S.parameterCenter‖ ≤ C.parameterSlack :=
    le_of_tendsto (htuple.snd_nhds.snd_nhds.snd_nhds.sub_const _).norm
      (Eventually.of_forall fun n => ((C.admitted _).mp (admitted n)).2.2.2.2.2.2.2.2.2.2.le)
  have hW : 0 ≤ W := ge_of_tendsto finite (Eventually.of_forall fun n => ((C.admitted _).mp (admitted n)).2.1.le)
  let e₀ := (C.layout limit).2.2.1
  let d₀ := (C.layout limit).2.2.2.1
  let η₀ := (C.layout limit).2.2.2.2.2
  let ep := mixedBoundedWProfiles Real.exp S.left W 0 0 e₀
  let dp := mixedBoundedWProfiles Real.exp S.right W 1 0 d₀
  have hep : ‖ep‖ ≤ C.amplitude :=
    (mixedBoundedWProfiles_pure_norm S.left W 0 e₀ hW le_rfl
      (fun j => (rates.1 j).1) (fun j => (rates.1 j).2)).trans he
  have hdp : ‖dp‖ ≤ C.amplitude :=
    (mixedBoundedWProfiles_pure_norm S.right W 1 d₀ hW zero_le_one
      (fun j => (rates.2.1 j).1) (fun j => (rates.2.1 j).2)).trans hd
  let R := (r+S.stateRadius)/2
  have hrR : r < R := by dsimp [R]; linarith
  have hRS : R < S.stateRadius := by dsimp [R]; linarith
  obtain ⟨L,B,hB,hL,hb⟩ := mixedFiniteField_bounds S (N.scale : ℝ) 0 C.amplitude 0 C.parameterSlack R
    C.amplitude_small C.parameterSlack_small hRS
  let p : Space S.left.count → MixedFiniteParameters S := fun e => ((N.scale : ℝ),0,e,dp,S.stateCenter,η₀)
  have hmem (e : Space S.left.count) (he : ‖e‖ ≤ C.amplitude) (z : ℝ) (hz : |z| ≤ r) :
      (p e,0,z) ∈ mixedFiniteParameterBox S (N.scale : ℝ) 0 C.amplitude 0 C.parameterSlack ×ˢ
        Icc (0 : ℝ) 1 ×ˢ Icc (-R) R := by
    refine ⟨⟨⟨⟨Nat.cast_nonneg _,le_rfl⟩,by simp [p],?_,?_,?_,?_⟩,?_,?_⟩,by norm_num,?_⟩
    · simpa only [p,mem_closedBall,dist_zero_right] using he
    · simpa only [p,mem_closedBall,dist_zero_right] using hdp
    · simp [p,mem_closedBall]
    · simpa only [p,η₀,mem_closedBall,dist_eq_norm] using! hη
    · intro j
      change 0 ≤ (S.left.intercept j : ℝ)*(N.scale : ℝ)+(S.left.slope j : ℝ)*0
      simpa only [mul_zero,add_zero] using mul_nonneg (Rat.cast_nonneg.mpr (rates.1 j).1) (Nat.cast_nonneg N.scale)
    · intro j
      change 0 ≤ (S.right.intercept j : ℝ)*(N.scale : ℝ)+(S.right.slope j : ℝ)*0
      simpa only [mul_zero,add_zero] using mul_nonneg (Rat.cast_nonneg.mpr (rates.2.1 j).1) (Nat.cast_nonneg N.scale)
    · have h := abs_le.mp hz
      constructor <;> linarith
  have hzero (z : ℝ) (hz : |z| ≤ r) : mixedFiniteField S (p ep,0,z) = 0 := by
    have hg := mixedBoundedWPure_original_zero S rates W 0 (z+S.stateCenter) e₀ d₀ η₀ hW
      (by norm_num) (he.trans_lt C.amplitude_small) (hd.trans_lt C.amplitude_small)
      (by simpa only [add_sub_cancel_right] using hz.trans_lt hrS) (hη.trans_lt C.parameterSlack_small)
    simp only [mixedFiniteField,mixedFiniteArgument,p,neg_zero,zero_mul,ite_self,zero_add]
    rw [mixedFiniteProfiles_time_zero,mixedFiniteProfiles_pure_constant S.right (fun j => (rates.2.1 j).1)]
    simpa only [ep,sub_zero,mul_zero] using! congrArg (fun y : ℝ => (N.scale : ℝ)*y) hg
  refine ⟨(L : ℝ)*C.amplitude,mul_nonneg L.coe_nonneg C.amplitude_positive.le,?_⟩
  intro u hu z hz
  let eu := mixedFiniteProfiles S.left (N.scale : ℝ) 0 u e₀
  have heu : ‖eu‖ ≤ C.amplitude :=
    (mixedFiniteProfiles_norm_le S.left _ _ _ _ (fun j => by
      simpa only [mul_zero,add_zero] using mul_nonneg (Rat.cast_nonneg.mpr (rates.1 j).1) (Nat.cast_nonneg N.scale)) hu).trans he
  have hdist := hL.dist_le_mul _ (hmem eu heu z hz) _ (hmem ep hep z hz)
  have hdistance : dist (p eu,(0 : ℝ),z) (p ep,(0 : ℝ),z) = ‖eu-ep‖ := by
    simp only [p,Prod.dist_eq,dist_self]
    simp [dist_eq_norm]
  rw [hdistance] at hdist
  rw [hzero z hz,dist_zero_right,Real.norm_eq_abs] at hdist
  have hfield : |mixedInitialFastField C N W limit u z| ≤ (L : ℝ)*‖eu-ep‖ := by
    rw [mixedInitialFastField_as_point C N rates]
    simpa only [p,eu,e₀,dp,d₀,η₀,Prod.dist_eq,dist_self,dist_eq_norm,max_self,
      max_eq_left (norm_nonneg _),max_eq_right (norm_nonneg _)] using hdist
  have hdecay : ‖eu-ep‖ ≤ C.amplitude*Real.exp (-u) := by
    dsimp only [eu,ep]
    rw [N.initial_profile_difference rates]
    exact (layerProfiles_norm_le_exponential N.left u _ hu).trans
      (mul_le_mul_of_nonneg_right ((mixedPositiveAmplitudes_norm S.left e₀).trans he) (Real.exp_nonneg _))
  exact hfield.trans ((mul_le_mul_of_nonneg_left hdecay L.coe_nonneg).trans_eq (by ring))

end Hilbert16.RawPackets
