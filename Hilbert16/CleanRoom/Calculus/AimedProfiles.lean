import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.ComplexPathJet
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AimedFamily
import Hilbert16.CleanRoom.Calculus.GaussianStrips
import Hilbert16.CleanRoom.Calculus.TrackedTests
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.InitialRoomControls
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.InitialStripData
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ScalarControls
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.GaussianSquares
import Hilbert16.PacketCalculus.ValueOffsetProfiles
/-! # The value-offset profile of tests through given points

The ordinary values of the tests through given real points are the ordinary point plus one scalar Gaussian times the
offset of the given point. The Gaussian has value one at the time of the point, all its real jets, Taylor errors and
complex jets are bounded on the rooms, and its slope tends to zero along the family.
Source: `02-flags.tex:338–364,429–487`; `03-separation.tex:93–112,1146–1166`; `04-calculus.tex:46–57,704–794`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages Hilbert16.PacketCalculus
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b} {V : ServedChart C}
  {near : Set (ComplexSpace n)} {W : PacketRequest m n k b} {x : ℕ → Space n} {p : ℕ → Space k} {lead : ℕ → ℝ}

/-- Real jets and Taylor errors of scalars on named rooms, from their controls on the whole domain.
Source: `04-calculus.tex:46–57,746–784`. -/
def taylorData_of_scalars {ι : Type} {N m : ℕ} {φ : ι → OrdinaryTest 1 (0 : Space 1) N} {M : ℕ}
    (H : ScalarFullRealControlData φ M) (region : ι → Bool → Fin m → Set ℂ) (forward anchor : ι → ℝ)
    (inside : ∀ i sign j, region i sign j ⊆ (φ i).domain) : OrdinaryTaylorControlData φ region forward anchor M where
  constant := H.constant
  constant_positive := H.constant_positive
  smallJets _ := H.smallJets
  real_jet_bound i j a low u hu _ := by
    rw [Subsingleton.elim j 0]
    exact H.real_jet_bound i a low u hu
  positive_jet_small _ i j a positive low u hu _ _ := by
    rw [Subsingleton.elim j 0]
    exact H.positive_jet_small i a positive low u hu
  comparison i sign band j u v hz _ := by
    rw [Subsingleton.elim j 0]
    exact H.comparison i u v (inside i sign band hz)

namespace AimedTests

/-- The time of a given point. -/
def time (X : AimedTests V near W x p lead) (q : ℕ) : ℝ := (X.family.test q).path.anchor + lead q

theorem time_recedes (X : AimedTests V near W x p lead) (nonneg : ∀ q, 0 ≤ lead q) : Tendsto X.time atTop atTop :=
  tendsto_atTop_mono (fun q => le_add_of_nonneg_right (nonneg q)) X.recede

theorem thin (X : AimedTests V near W x p lead) {q : ℕ} {sign : Bool} {j : Fin m} {z : ℂ}
    (here : z ∈ ((X.family.test q).geometry.room sign j).domain) : |z.im| < 1 := by
  have h := X.family.ordinary_room_width q sign j z here
  rwa [X.tracked.ordinary q, X.strips.test_width, X.width] at h

theorem value (X : AimedTests V near W x p lead) (q : ℕ) : (X.family.test q).ordinary.value = X.strips.value q := by
  rw [X.tracked.ordinary q, X.strips.test_value]

theorem inside (X : AimedTests V near W x p lead) (N q : ℕ) (sign : Bool) (j : Fin m) :
    ((X.family.test q).geometry.room sign j).domain ⊆ (X.profile N q).domain := fun z here => by
  rw [X.gaussian.domain]
  exact X.thin here

theorem profile_start (X : AimedTests V near W x p lead) (N q : ℕ) :
    (X.profile N q).start ≤ (X.family.test q).workingAnchor - W.backstep := by
  rw [X.gaussian.start]
  exact X.tracked.started q

theorem profile_time (X : AimedTests V near W x p lead) (N q : ℕ) : (X.profile N q).value (X.time q : ℂ) 0 = 1 :=
  X.gaussian.anchor N q

theorem profile_bound (X : AimedTests V near W x p lead) (N q : ℕ) {z : ℂ} (low : |z.im| < 1) :
    ‖deriv (X.profile N q).value z‖ ≤ (2 * Real.exp (X.scale ^ 2) * (1 + X.scale)) * X.scale := by
  have positive := X.gaussian.rate
  exact (X.gaussian.slope N q low).trans (mul_le_mul_of_nonneg_left (gaussRate_le positive _) (by positivity))

/-- The rates of the scalars tend to zero along the family. -/
theorem rate_vanishes (X : AimedTests V near W x p lead) (nonneg : ∀ q, 0 ≤ lead q) (D : ℝ) :
    Tendsto (fun q => D * gaussRate X.scale (X.time q)) atTop (𝓝 0) := by
  have h : Tendsto (fun q => gaussRate X.scale (X.time q)) atTop (𝓝 0) := by
    unfold gaussRate
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_left _ 1 (tendsto_abs_atTop_atTop.comp (X.time_recedes nonneg)))
  simpa using h.const_mul D

/-- The tests have a slow value-offset profile about the times of their points.
Source: `02-flags.tex:288–336,429–487`; `04-calculus.tex:704–790`; `03-separation.tex:1146–1166,1288–1299`. -/
theorem slowProfile (X : AimedTests V near W x p lead) (nonneg : ∀ q, 0 ≤ lead q) :
    TestsSlowValueOffsetProfile X.family x X.time := by
  have positive := X.gaussian.rate
  refine ⟨X.profile W.jetOrder, X.inside _, X.profile_start _, X.profile_time _, fun q sign j z here => ?_,
    fun q z i => by rw [X.value]; exact X.gaussian.values _ q z i, ⟨fun M => ?_, ?_, ?_, fun M => ?_⟩, fun back _ => ?_⟩
  · exact X.gaussian.bounded _ q (X.thin here)
  · obtain ⟨H⟩ := X.gaussian.controls W.jetOrder M
    exact ⟨taylorData_of_scalars H _ _ _ (X.inside _)⟩
  · exact (X.gaussian.controls _).toForward _
  · refine ⟨⟨fun q z _ low => ?_, fun q sign j z here => ?_⟩, _, fun q sign j z here _ => X.profile_bound _ q (X.thin here)⟩
    · rw [X.gaussian.width] at low
      rw [X.gaussian.domain]
      exact low
    · rw [X.gaussian.width]
      exact X.thin here
  · exact X.gaussian.taylor _ _ (fun q sign j z here => X.thin here) M
  · refine ⟨1, fun q => (2 * Real.exp (X.scale ^ 2) * (1 + X.scale)) * gaussRate X.scale (X.time q), one_pos,
      X.rate_vanishes nonneg _, fun q z _ low => ⟨?_, X.gaussian.slope _ q low⟩⟩
    rw [X.gaussian.domain]
    exact low

/-- The ordinary tests are slow on one strip. Source: `04-calculus.tex:704–790`; `03-separation.tex:1148–1166`. -/
theorem slowStrips (X : AimedTests V near W x p lead) (nonneg : ∀ q, 0 ≤ lead q) :
    ∃ slope : ℕ → ℝ, Tendsto slope atTop (𝓝 0) ∧ ∀ q (z : ℂ), |z.im| < 1 →
      z ∈ (X.family.test q).ordinary.domain ∧ ‖deriv (X.family.test q).ordinary.value z‖ ≤ slope q := by
  obtain ⟨D, bound⟩ := X.slope
  refine ⟨fun q => D * gaussRate X.scale (X.time q), X.rate_vanishes nonneg D, fun q z low => ⟨?_, ?_⟩⟩
  · rw [X.tracked.ordinary q, X.strips.test_domain, X.width]
    exact low
  · rw [X.value]
    exact bound q z low

/-- The tests approach their points on fixed windows about the times of the points when the points are one point.
Source: `03-separation.tex:1146–1166,1288–1299`. -/
theorem approaches {t : Space n} (X : AimedTests V near W (fun _ => t) p lead) (nonneg : ∀ q, 0 ≤ lead q) {r ε : ℝ}
    (radius : 0 < r) (positive : 0 < ε) : ∀ᶠ q in atTop, ∀ z : ℂ, |z.re - X.time q| ≤ r → |z.im| ≤ r →
      ‖(X.family.test q).ordinary.value z - (fun j => (t j : ℂ))‖ < ε := by
  let M := ‖(fun j => ((t j : ℂ) - (b j : ℂ)) : ComplexSpace n)‖
  have M0 : 0 ≤ M := norm_nonneg _
  have rates := X.rate_vanishes nonneg 1
  simp only [one_mul] at rates
  refine (gaussian_squares_of_scale_zero _ X.time rates r (ε / (M + 1)) radius (by positivity)).mono fun q close z hre him => ?_
  have h := close z hre him
  have formula := X.gaussian.formula 0 q z 0
  rw [X.value]
  have read : X.strips.value q z - (fun j => (t j : ℂ)) =
      ((X.profile 0 q).value z 0 - 1) • (fun j => ((t j : ℂ) - (b j : ℂ)) : ComplexSpace n) := by
    funext j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [X.gaussian.values 0 q z j]
    ring
  rw [read, norm_smul, formula]
  calc _ ≤ ε / (M + 1) * M := mul_le_mul_of_nonneg_right h.le M0
    _ < ε / (M + 1) * (M + 1) := mul_lt_mul_of_pos_left (lt_add_one M) (by positivity)
    _ = ε := div_mul_cancel₀ _ (by positivity)

/-- Tests through targets at their anchors carry the profile data of an anchor family.
Source: `02-flags.tex:338–347`; `03-separation.tex:93–112`; `04-calculus.tex:717–729,743–784`. -/
theorem anchorProfile (X : AimedTests V near W x p (fun _ => 0)) {T : PacketTargets C W} {names : List (RateExpression m)}
    (I : IndependentAnchorTests T names) (family : I.family = X.family)
    (points : ∀ q i, T.point (I.subsequence q) (Fin.castAdd k i) = x q i) : Nonempty (OrdinaryAnchorProfileData I) := by
  have positive := X.gaussian.rate
  have test (q : ℕ) : I.family.test q = X.family.test q := by rw [family]
  obtain ⟨H⟩ := X.gaussian.controls W.jetOrder (max W.jetOrder W.taylorOrder)
  have low {q : ℕ} {sign : Bool} {j : Fin m} {z : ℂ} (here : z ∈ ((I.family.test q).geometry.room sign j).domain) :
      |z.im| < 1 := X.thin (test q ▸ here)
  have inside (q : ℕ) (sign : Bool) (j : Fin m) :
      ((I.family.test q).geometry.room sign j).domain ⊆ (X.profile W.jetOrder q).domain := fun z here => by
    rw [X.gaussian.domain]
    exact low here
  refine ⟨{
    scalar := X.profile W.jetOrder
    domain := inside
    start := fun q => by rw [test q]; exact X.profile_start _ q
    anchor := fun q => by
      have h := X.profile_time W.jetOrder q
      rwa [time, add_zero, ← X.working q, ← test q] at h
    range := fun q sign j z here => X.gaussian.bounded _ q (low here)
    values := fun q z i => by
      rw [test q, X.value, points q i]
      exact X.gaussian.values _ q z i
    control := taylorData_of_scalars H _ _ _ inside
    scalar_taylor := fun M => X.gaussian.taylor _ _ (fun q sign j z here => low here) M
    scalar_deriv := ⟨_, fun q sign j z here _ => X.profile_bound _ q (low here)⟩
    scalar_complex_jets := ⟨((W.jetOrder + 1).factorial : ℝ) * 3, by positivity, fun a order q sign j z here _ => ?_⟩ }⟩
  have h := X.gaussian.jets W.jetOrder a q 0 (low here)
  rw [iteratedDeriv_eq_iterate] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le order) (by norm_num))

end AimedTests

#print axioms AimedTests.slowProfile
#print axioms AimedTests.slowStrips
#print axioms AimedTests.approaches
#print axioms AimedTests.anchorProfile

end Hilbert16.CleanRoom.JointGrowth
