import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.Interpolant
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeAimedTests
import Hilbert16.OneRateLayers.PathSupply.Seeds
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.InitialRoomControls
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.InitialStripData
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ScalarControls
import Hilbert16.PacketCalculus.ValueOffsetProfiles
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.AimedFamilyData
import Hilbert16.TerminalAtlas.Pending.InitialChartData.AimedFamilyFacts
import Hilbert16.TerminalAtlas.Pending.InitialChartData.AimedTestGeometry
import Hilbert16.TerminalAtlas.Pending.InitialChartData.GaussianProfileBounds
/-! # Full slow scalar profiles on the actual aimed tests -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {hm : 0 < m} {E : FlagChartExtension C}
  {V : Set (Space k)} {hV : IsOpen V} {hVsub : V ⊆ C.freeDomain}

open private aimedOrdinary aimedRate aimedRate_pos aimedRate_le aimedCenter
  exists_fullStrip_expInterpolant_test scalar_gauss_value seedJet_bounds_aimed
  norm_gauss_le_two_of_small gauss_taylor_comparison norm_deriv_expInterpolant_le
  from Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeAimedTests

/-- The actual aimed ordinary tests have their full slow value-offset profile,
including real-axis controls of every order and initial-room derivative control. -/
theorem aimedFamily_slowProfile {R : PacketRequest m n k b}
    {T : PacketTargets (initialChartCore C hm E V hV hVsub) R} (D : AimedFamilyData R T) :
    Hilbert16.PacketCalculus.TestsSlowValueOffsetProfile D.family
      (fun q i => T.point (D.subsequence q) (Fin.castAdd k i))
      (fun q => (D.family.test q).workingAnchor + D.lead q) := by
  classical
  let X₀ := D.paths
  let V := D.variation
  let q₀ := D.indexStart
  let σ₀ := D.targetIndex
  let t := D.family.test
  let lead := D.lead
  have ht := D.geometry
  have hδhalf : ∀ q, aimedRate R X₀ (q + q₀) ≤ 1 / 2 := by
    intro q
    have h1 : 2 * seedRate R ≤ (V.path (q + q₀)).anchor := D.late q
    rw [V.same_anchor] at h1
    have h4 : 2 * seedRate R ≤ aimedCenter X₀ (q + q₀) := by
      unfold aimedCenter
      have h5 : (0 : ℝ) ≤ ((q + q₀ : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have hρ := (seedRate_spec R).1
    unfold aimedRate
    rw [div_le_iff₀ (by positivity)]
    linarith [le_abs_self (aimedCenter X₀ (q + q₀))]
  have hroom : ∀ (q : ℕ) (sign : Bool) (j : Fin m) (z : ℂ),
      z ∈ ((t q).geometry.room sign j).domain → |z.im| < 1 := by
    intro q sign j z hz
    have h := ((t q).room_ordinary_range hz).1
    rw [(ht q).ord_domain] at h
    exact h
  have hcen : ∀ q, (t q).workingAnchor + lead q = aimedCenter X₀ (q + q₀) := by
    intro q
    change (t q).workingAnchor + ((q + q₀ : ℕ) : ℝ) = _
    rw [(ht q).workingAnchor_eq, V.same_anchor]
    rfl
  choose φ hφval hφstart hφhw hφdom hφreal using fun q =>
    exists_fullStrip_expInterpolant_test (0 : Space 1) (1 : Space 1)
      (aimedRate_pos R X₀ (q + q₀)) (aimedCenter X₀ (q + q₀))
      R.jetOrder ((t q).workingAnchor - R.backstep)
  have hval : ∀ (q : ℕ) (z : ℂ) (j : Fin 1), (φ q).value z j =
      Complex.exp (-((aimedRate R X₀ (q + q₀) : ℂ) *
        (z - (aimedCenter X₀ (q + q₀) : ℂ))) ^ 2) := by
    intro q z j
    rw [hφval q, scalar_gauss_value]
  have hreal_fun : ∀ (q : ℕ) (j : Fin 1),
      (fun w : ℝ => (((φ q).real_reference w j : ℝ) : ℂ)) =
        fun w : ℝ => ((Real.exp (-(aimedRate R X₀ (q + q₀) *
          (w - aimedCenter X₀ (q + q₀))) ^ 2) : ℝ) : ℂ) := by
    intro q j
    funext w
    rw [hφreal q]
    simp
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q sign j z hz
    rw [hφdom q]
    exact hroom q sign j z hz
  · intro q
    exact (hφstart q).le
  · intro q
    show (φ q).value (((t q).workingAnchor + lead q : ℝ) : ℂ) 0 = 1
    rw [hval q, hcen q]
    simp
  · intro q sign j z hz
    rw [hval q]
    exact norm_gauss_le_two_of_small (aimedRate_pos R X₀ (q + q₀)).le
      (hδhalf q) (hroom q sign j z hz)
  · intro q z i
    show (t q).ordinary.value z i = _
    rw [(ht q).ord_value, hval q]
    dsimp [aimedOrdinary, expInterpolant, AimedFamilyData.subsequence, X₀, q₀, σ₀]
    push_cast
    ring
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro M
      obtain ⟨μ, Mseed, hMseed, hseed⟩ :=
        seedJet_bounds_aimed (seedRate R) 1
          (seedRate_spec R).1 M
      refine ⟨{ constant := max Mseed (((M + 1).factorial : ℝ) * 3)
                constant_positive := lt_of_lt_of_le hMseed (le_max_left _ _)
                smallJets := fun _ => μ
                real_jet_bound := ?_
                positive_jet_small := ?_
                comparison := ?_ }⟩
      · intro q j a ha u _ _
        rw [hreal_fun q j]
        have e := (hseed 0 1 (aimedCenter X₀ (q + q₀)) (aimedRate R X₀ (q + q₀))
          (aimedRate_pos R X₀ (q + q₀)) le_rfl (by norm_num) (by norm_num)
          a u ha).1
        simp only [zero_add, one_mul] at e
        exact e.trans (le_max_left _ _)
      · intro _ q j a ha0 ha u _ _ _
        rw [hreal_fun q j]
        have e := (hseed 0 1 (aimedCenter X₀ (q + q₀)) (aimedRate R X₀ (q + q₀))
          (aimedRate_pos R X₀ (q + q₀)) le_rfl (by norm_num) (by norm_num)
          a u ha).2 ha0
        simp only [zero_add, one_mul] at e
        exact e
      · intro q sign band j u v hz _
        have hv : |v| ≤ 1 := by
          have h := hroom q sign band _ hz
          have him : ((u : ℂ) + Complex.I * (v : ℂ)).im = v := by simp
          rw [him] at h
          exact h.le
        rw [hval q, hreal_fun q j]
        refine (gauss_taylor_comparison (aimedRate_pos R X₀ (q + q₀))
          (hδhalf q) M u v hv).trans ?_
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    · intro M
      obtain ⟨μ, Mseed, hMseed, hseed⟩ :=
        seedJet_bounds_aimed (seedRate R) 1
          (seedRate_spec R).1 M
      refine ⟨{ constant := max Mseed (((M + 1).factorial : ℝ) * 3)
                constant_positive := lt_of_lt_of_le hMseed (le_max_left _ _)
                smallJets := μ
                real_jet_bound := ?_
                positive_jet_small := ?_
                comparison := ?_ }⟩
      · intro q a ha u _ _
        rw [hreal_fun q 0]
        have e := (hseed 0 1 (aimedCenter X₀ (q + q₀)) (aimedRate R X₀ (q + q₀))
          (aimedRate_pos R X₀ (q + q₀)) le_rfl (by norm_num) (by norm_num)
          a u ha).1
        simp only [zero_add, one_mul] at e
        exact e.trans (le_max_left _ _)
      · intro q a ha0 ha u _ _
        rw [hreal_fun q 0]
        have e := (hseed 0 1 (aimedCenter X₀ (q + q₀)) (aimedRate R X₀ (q + q₀))
          (aimedRate_pos R X₀ (q + q₀)) le_rfl (by norm_num) (by norm_num)
          a u ha).2 ha0
        simp only [zero_add, one_mul] at e
        exact e
      · intro q u v hz _
        have hv : |v| ≤ 1 := by
          have h : |((u : ℂ) + Complex.I * (v : ℂ)).im| < 1 := by
            have hd := hz
            rw [hφdom q] at hd
            exact hd
          have him : ((u : ℂ) + Complex.I * (v : ℂ)).im = v := by simp
          rw [him] at h
          exact h.le
        rw [hval q, hreal_fun q 0]
        refine (gauss_taylor_comparison (aimedRate_pos R X₀ (q + q₀))
          (hδhalf q) M u v hv).trans ?_
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    · refine ⟨{ forward_strip := ?_, room_width := ?_ }, ?_⟩
      · intro q z _ him
        rw [hφdom q]
        rwa [hφhw q] at him
      · intro q sign j z hz
        rw [hφhw q]
        exact hroom q sign j z hz
      · let C₁ : ℝ :=
          2 * max (1 : ℝ) 0 * Real.exp (seedRate R ^ 2) *
            (1 + seedRate R)
        refine ⟨C₁ * seedRate R, ?_⟩
        intro q sign j z hz _
        have hρ := (seedRate_spec R).1
        rw [hφval q]
        exact (norm_deriv_expInterpolant_le (0 : Space 1) (1 : Space 1)
          (aimedRate_pos R X₀ (q + q₀))
          (aimedRate_le R X₀ (q + q₀))
          (fun _ => by show |(1 : ℝ) - 0| ≤ 1; norm_num)
          (aimedCenter X₀ (q + q₀)) (hroom q sign j z hz)).trans
            (mul_le_mul_of_nonneg_left
              (aimedRate_le R X₀ (q + q₀)) (by positivity))
    · intro M
      refine gaussianDerivativeTaylor φ (fun q sign j => ((t q).geometry.room sign j).domain)
        (fun _ => 1) (fun q => aimedRate R X₀ (q + q₀)) (fun q => aimedCenter X₀ (q + q₀))
        (seedRate R) 1 (fun q => (aimedRate_pos R X₀ (q + q₀)).le)
        (fun q => aimedRate_le R X₀ (q + q₀)) (fun _ _ => by simp)
        hroom hφval (fun q => ?_) M
      simpa using hφreal q
  · intro _backstep _
    let C₁ : ℝ :=
      2 * max (1 : ℝ) 0 * Real.exp (seedRate R ^ 2) *
        (1 + seedRate R)
    let slope : ℕ → ℝ := fun q => C₁ * aimedRate R X₀ (q + q₀)
    have hrate_zero : Tendsto (fun q => aimedRate R X₀ (q + q₀)) atTop (𝓝 0) :=
      D.rate_tendsto_zero
    have hslope_zero : Tendsto slope atTop (𝓝 0) := by
      simpa only [mul_zero] using hrate_zero.const_mul C₁
    refine ⟨1, slope, one_pos, hslope_zero, fun q z _ him => ?_⟩
    refine ⟨by rw [hφdom q]; exact him, ?_⟩
    change ‖deriv (φ q).value z‖ ≤ C₁ * aimedRate R X₀ (q + q₀)
    rw [hφval q]
    exact norm_deriv_expInterpolant_le (0 : Space 1) (1 : Space 1)
      (aimedRate_pos R X₀ (q + q₀)) (aimedRate_le R X₀ (q + q₀))
      (fun _ => by show |(1 : ℝ) - 0| ≤ 1; norm_num) (aimedCenter X₀ (q + q₀)) him


end Hilbert16.TerminalAtlas.InitialChartData
