import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.Pending.FastJetCauchy
import Hilbert16.OneRateLayers.Pending.UniformLimitAnalytic
/-!
# Word jets of a normally convergent series
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {S : MixedSpec} {a : ℕ} {K : ScalarKernel a}

/-- Word jets of a function holomorphic on an open set are holomorphic there. -/
private theorem mixedJetAnalytic (C : MixedCertificate K S) (w : List (Fin a))
    {U : Set ((ℂ × ℂ) × MixedCoefficientPoint S)}
    {F : (ℂ × ℂ) × MixedCoefficientPoint S → ℂ} (hF : AnalyticOnNhd ℂ F U) :
    AnalyticOnNhd ℂ (mixedOutputJet C F w) U := by
  induction w with
  | nil => exact hF
  | cons j rest ih =>
      have hderiv : AnalyticOnNhd ℂ (fderiv ℂ (mixedOutputJet C F rest)) U := ih.fderiv
      have happ : AnalyticOnNhd ℂ
          (fun x => fderiv ℂ (mixedOutputJet C F rest) x (mixedDirection (C.layout (Pi.single j 1)))) U :=
        (ContinuousLinearMap.apply ℂ ℂ (mixedDirection (C.layout (Pi.single j 1)))).comp_analyticOnNhd
          hderiv
      simpa only [mixedOutputJet] using happ

/-- Word jets are additive on open sets, for functions holomorphic there. -/
private theorem mixedJetAdd (C : MixedCertificate K S) (w : List (Fin a))
    {U : Set ((ℂ × ℂ) × MixedCoefficientPoint S)} (hU : IsOpen U)
    {F G : (ℂ × ℂ) × MixedCoefficientPoint S → ℂ} (hF : AnalyticOnNhd ℂ F U)
    (hG : AnalyticOnNhd ℂ G U) :
    ∀ x ∈ U, mixedOutputJet C (fun v => F v + G v) w x =
      mixedOutputJet C F w x + mixedOutputJet C G w x := by
  induction w with
  | nil => intro x _; rfl
  | cons j rest ih =>
      intro x hx
      have hev : mixedOutputJet C (fun v => F v + G v) rest =ᶠ[nhds x]
          mixedOutputJet C F rest + mixedOutputJet C G rest :=
        Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => ih y hy
      have hdF : DifferentiableAt ℂ (mixedOutputJet C F rest) x :=
        ((mixedJetAnalytic C rest hF) x hx).differentiableAt
      have hdG : DifferentiableAt ℂ (mixedOutputJet C G rest) x :=
        ((mixedJetAnalytic C rest hG) x hx).differentiableAt
      simp only [mixedOutputJet]
      rw [hev.fderiv_eq, fderiv_add hdF hdG, add_apply]

/-- The word jet of the zero function vanishes. -/
private theorem mixedJetZero (C : MixedCertificate K S) (w : List (Fin a)) :
    ∀ x, mixedOutputJet C (fun _ => (0 : ℂ)) w x = 0 := by
  induction w with
  | nil => intro x; rfl
  | cons j rest ih =>
      intro x
      have hfun : mixedOutputJet C (fun _ => (0 : ℂ)) rest = fun _ => 0 := funext ih
      simp [mixedOutputJet, hfun]

/-- Word jets commute with finite sums of functions holomorphic on an open set. -/
private theorem mixedJetFinsetSum (C : MixedCertificate K S) (w : List (Fin a))
    {U : Set ((ℂ × ℂ) × MixedCoefficientPoint S)} (hU : IsOpen U) {ι : Type*}
    (s : Finset ι) {F : ι → (ℂ × ℂ) × MixedCoefficientPoint S → ℂ}
    (hF : ∀ i, AnalyticOnNhd ℂ (F i) U) :
    ∀ x ∈ U, mixedOutputJet C (fun v => ∑ i ∈ s, F i v) w x =
      ∑ i ∈ s, mixedOutputJet C (F i) w x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro x _
      simp only [Finset.sum_empty]
      exact mixedJetZero C w x
  | insert j s hj ih =>
      intro x hx
      have hsum_an : AnalyticOnNhd ℂ (fun v => ∑ i ∈ s, F i v) U :=
        Finset.analyticOnNhd_fun_sum s (fun i _ => hF i)
      simp only [Finset.sum_insert hj]
      rw [mixedJetAdd C w hU (hF j) hsum_an x hx, ih x hx]

/-- A normally convergent series of functions holomorphic on an open subset of a finite-dimensional complex
space is holomorphic there (uniform limits of the partial sums over finite sets). -/
private theorem mixedJetTsumAnalytic {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [Countable ι] [Nonempty ι] {U : Set E} (hU : IsOpen U)
    {f : ι → E → ℂ} {u : ι → ℝ} (hu : Summable u) (hf : ∀ i, AnalyticOnNhd ℂ (f i) U)
    (hb : ∀ i x, x ∈ U → ‖f i x‖ ≤ u i) :
    AnalyticOnNhd ℂ (fun x => ∑' i, f i x) U := by
  classical
  let e : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  letI : Encodable ι := Encodable.ofCountable ι
  let s : ℕ → Finset ι := fun N =>
    (Finset.range N).image (fun n => (Encodable.decode n).getD (Classical.choice ‹Nonempty ι›))
  have hs : Tendsto s atTop atTop := by
    apply tendsto_atTop.2
    intro t
    obtain ⟨N, hN⟩ := (t.image Encodable.encode).exists_nat_subset_range
    apply Filter.eventually_atTop.2
    refine ⟨N, ?_⟩
    intro N' hNN'
    change t ⊆ s N'
    intro i hi
    rw [Finset.mem_image]
    refine ⟨Encodable.encode i, Finset.mem_range.mpr ?_, ?_⟩
    · exact Nat.lt_of_lt_of_le
        (Finset.mem_range.mp (hN (Finset.mem_image.mpr ⟨i, hi, rfl⟩))) hNN'
    · simp [s]
  have hU' : IsOpen (e.symm ⁻¹' U) := hU.preimage e.symm.continuous
  have hf' : ∀ i, AnalyticOnNhd ℂ (fun y => f i (e.symm y)) (e.symm ⁻¹' U) := by
    intro i
    exact (hf i).compContinuousLinearMap
      (u := (e.symm : (Fin (Module.finrank ℂ E) → ℂ) →L[ℂ] E))
  have hpartial : ∀ N : ℕ,
      AnalyticOnNhd ℂ (fun y => ∑ i ∈ s N, f i (e.symm y)) (e.symm ⁻¹' U) := by
    intro N
    exact Finset.analyticOnNhd_fun_sum (s N) (fun i _ => hf' i)
  have hnet : TendstoUniformlyOn
      (fun t : Finset ι => fun y => ∑ i ∈ t, f i (e.symm y))
      (fun y => ∑' i, f i (e.symm y)) atTop (e.symm ⁻¹' U) := by
    apply tendstoUniformlyOn_tsum hu
    intro i y hy
    exact hb i (e.symm y) hy
  have hconv : TendstoUniformlyOn
      (fun N y => ∑ i ∈ s N, f i (e.symm y))
      (fun y => ∑' i, f i (e.symm y)) atTop (e.symm ⁻¹' U) := by
    simpa only [Function.comp_apply] using hnet.seq_tendstoUniformlyOn s hs
  have hG : AnalyticOnNhd ℂ (fun y => ∑' i, f i (e.symm y)) (e.symm ⁻¹' U) :=
    analyticOnNhd_of_tendstoUniformlyOn hU' hpartial hconv
  intro x hx
  have hxe : e x ∈ e.symm ⁻¹' U := by simpa using hx
  have h := (hG (e x) hxe).compContinuousLinearMap
    (u := (e : E →L[ℂ] (Fin (Module.finrank ℂ E) → ℂ))) (x := x)
  simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply] using h

/-- The word jet at zero of a series of functions holomorphic and uniformly summable on a ball is the sum of the word
jets of the terms. Source: `08-mixed.tex:1130–1135`. -/
theorem mixedOutputJet_hasSum (C : MixedCertificate K S) (w : List (Fin a)) {ι : Type*} [Countable ι]
    (f : ι → (ℂ × ℂ) × MixedCoefficientPoint S → ℂ) {ρ : ℝ} (hρ : 0 < ρ) {u : ι → ℝ} (hu : Summable u)
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) (Metric.ball 0 ρ))
    (hfu : ∀ i v, v ∈ Metric.ball (0 : (ℂ × ℂ) × MixedCoefficientPoint S) ρ → ‖f i v‖ ≤ u i) :
    HasSum (fun i => mixedOutputJet C (f i) w 0) (mixedOutputJet C (fun v => ∑' i, f i v) w 0) := by
  classical
  set B : Set ((ℂ × ℂ) × MixedCoefficientPoint S) := Metric.ball 0 ρ with hBdef
  have hU : IsOpen B := Metric.isOpen_ball
  have h0 : (0 : (ℂ × ℂ) × MixedCoefficientPoint S) ∈ B := Metric.mem_ball_self hρ
  obtain ⟨K₀, -, hK⟩ := norm_mixedOutputJet_le C w
  have hsum : ∀ v ∈ B, Summable (fun i => f i v) :=
    fun v hv => Summable.of_norm_bounded hu (fun i => hfu i v hv)
  have hA : ∀ s : Finset ι, AnalyticOnNhd ℂ (fun v => ∑ i ∈ s, f i v) B :=
    fun s => Finset.analyticOnNhd_fun_sum s (fun i _ => hf i)
  have hgana : AnalyticOnNhd ℂ (fun v => ∑' i, f i v) B := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · simp only [tsum_empty]
      exact analyticOnNhd_const
    · exact mixedJetTsumAnalytic hU hu hf (fun i v hv => hfu i v hv)
  have hT : ∀ s : Finset ι, AnalyticOnNhd ℂ (fun v => (∑' i, f i v) - ∑ i ∈ s, f i v) B :=
    fun s => hgana.sub (hA s)
  have htail : ∀ (s : Finset ι) (v : (ℂ × ℂ) × MixedCoefficientPoint S), v ∈ B →
      ‖(∑' i, f i v) - ∑ i ∈ s, f i v‖ ≤ ∑' i, u i - ∑ i ∈ s, u i := by
    intro s v hv
    have hS : ∑ i ∈ s, f i v + ∑' x : ↥((↑s : Set ι)ᶜ), f x v = ∑' i, f i v :=
      Summable.sum_add_tsum_compl (s := s) (hsum v hv)
    have hUs : ∑ i ∈ s, u i + ∑' x : ↥((↑s : Set ι)ᶜ), u x = ∑' i, u i :=
      Summable.sum_add_tsum_compl (s := s) hu
    have hu_c : Summable (fun x : ↥((↑s : Set ι)ᶜ) => u x) := hu.subtype ((↑s : Set ι)ᶜ)
    have hnorm : Summable (fun x : ↥((↑s : Set ι)ᶜ) => ‖f x v‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => hfu x v hv) hu_c
    have heq : (∑' i, f i v) - ∑ i ∈ s, f i v = ∑' x : ↥((↑s : Set ι)ᶜ), f x v := by
      rw [← hS]
      ring
    rw [heq]
    calc ‖∑' x : ↥((↑s : Set ι)ᶜ), f x v‖ ≤ ∑' x : ↥((↑s : Set ι)ᶜ), ‖f x v‖ :=
          norm_tsum_le_tsum_norm hnorm
      _ ≤ ∑' x : ↥((↑s : Set ι)ᶜ), u x :=
          Summable.tsum_le_tsum (fun x => hfu x v hv) hnorm hu_c
      _ = ∑' i, u i - ∑ i ∈ s, u i := by linarith
  have hbound : ∀ s : Finset ι,
      ‖(∑ i ∈ s, mixedOutputJet C (f i) w 0) - mixedOutputJet C (fun v => ∑' i, f i v) w 0‖ ≤
        K₀ * (∑' i, u i - ∑ i ∈ s, u i) / ρ ^ w.length := by
    intro s
    have hJ := hK (fun v => (∑' i, f i v) - ∑ i ∈ s, f i v) ρ (∑' i, u i - ∑ i ∈ s, u i) hρ
      (hT s) (htail s)
    have hsplit : mixedOutputJet C (fun v => ∑' i, f i v) w 0 =
        mixedOutputJet C (fun v => ∑ i ∈ s, f i v) w 0 +
          mixedOutputJet C (fun v => (∑' i, f i v) - ∑ i ∈ s, f i v) w 0 := by
      rw [← mixedJetAdd C w hU (hA s) (hT s) 0 h0]
      refine congrArg (fun F => mixedOutputJet C F w 0) (funext fun v => ?_)
      ring
    have hfin := mixedJetFinsetSum C w hU s hf 0 h0
    have hneg : (∑ i ∈ s, mixedOutputJet C (f i) w 0) - mixedOutputJet C (fun v => ∑' i, f i v) w 0 =
        -(mixedOutputJet C (fun v => (∑' i, f i v) - ∑ i ∈ s, f i v) w 0) := by
      rw [hsplit, ← hfin]
      ring
    rw [hneg, norm_neg]
    exact hJ
  have hlim : Tendsto (fun s : Finset ι => K₀ * (∑' i, u i - ∑ i ∈ s, u i) / ρ ^ w.length)
      atTop (nhds 0) := by
    have h1 : Tendsto (fun s : Finset ι => ∑' i, u i - ∑ i ∈ s, u i) atTop
        (nhds (∑' i, u i - ∑' i, u i)) :=
      tendsto_const_nhds.sub hu.hasSum
    rw [sub_self] at h1
    have h2 := (h1.const_mul K₀).div_const (ρ ^ w.length)
    rw [mul_zero, zero_div] at h2
    exact h2
  have hconv : Tendsto (fun s : Finset ι => ∑ i ∈ s, mixedOutputJet C (f i) w 0) atTop
      (nhds (mixedOutputJet C (fun v => ∑' i, f i v) w 0)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun s => norm_nonneg _) hbound hlim
  exact hconv

end Hilbert16.MixedLayers
