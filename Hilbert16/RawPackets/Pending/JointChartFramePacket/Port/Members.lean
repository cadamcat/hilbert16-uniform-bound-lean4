import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryRoomDriftVertical
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthBound
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagPaths.CapThreshold
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.PathSupply.Interpolant
import Hilbert16.OneRateLayers.PathSupply.Pending.ExpInterpolantDeriv
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Dispersal
/-! # Members of a frame dispersal on controlled chart families

Every member of a frame dispersal covers each controlled chart family of a planned request beyond
one threshold for the family. Since every datum of a controlled family is either a common constant
or a condition on one member, the tests with given common constants form one controlled family, so
one member threshold serves every family with those constants: it can be chosen once the constants
are fixed, before the members, their starts or their shifts.
Source: `04-calculus.tex:46–70,110–127`; `03-separation.tex:91–112`; `11-counting.tex:838–871`. -/

noncomputable section

namespace Hilbert16.RawPackets.FramePathSupply

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
open Hilbert16.RawPackets
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
  {E : FlagChartExtension C}

/-- The rooms of a test lie in the chart log regions of its path, and every member covers the test
beyond a threshold that is ready on its rooms. -/
def MemberReady (X : FrameDispersal E) {W : PacketRequest m n k b} (t : PacketTest F n b W) :
    Prop :=
  (∀ sign j z, z ∈ (t.geometry.room sign j).domain → ChartLogRegion t.path j z) ∧
  ∀ c : X.Member, ∃ H : RateThreshold m, ChartRawCovered (X.member c).toPacketAtlas t H ∧
    ∀ sign j z, z ∈ (t.geometry.room sign j).domain → H.Ready t.path z.re

/-- Member readiness depends on the test only. -/
theorem MemberReady.of_heq (X : FrameDispersal E) {W W' : PacketRequest m n k b}
    (hW : W = W') {t : PacketTest F n b W} {t' : PacketTest F n b W'} (h : HEq t t')
    (ht : MemberReady X t) : MemberReady X t' := by
  subst hW
  cases h
  exact ht

/-- The conditions of a controlled family on one member with given common constants. -/
structure ProfileMember {W : PacketRequest m n k b} (sf af : ℝ) (pb bb : ℕ) (Mc Md : ℝ)
    (μ : ℝ → VanishingModulus) (T : RateThreshold m) (εg : VanishingModulus)
    (t : PacketTest F n b W) (c : Bool → Fin m → Fin m → ControlledBackground W.taylorOrder) :
    Prop where
  forward_strip : ∀ (z : ℂ), t.geometry.commonStart < z.re → t.workingAnchor - W.backstep ≤ z.re →
    |z.im| < t.ordinary.halfWidth → z ∈ t.ordinary.domain
  room_width : ∀ sign j z, z ∈ (t.geometry.room sign j).domain → |z.im| < t.ordinary.halfWidth
  start_floor : ∀ sign (j : Fin m), 0 < j.val → t.path.anchor - sf ≤ (t.geometry.room sign j).start
  anchor_floor : -af ≤ t.path.anchor
  polylog_bound : t.geometry.polylogPower ≤ pb
  buffer_bound : t.geometry.bufferPower ≤ bb
  free_rules : FollowsFreeRules t.path
  comparisons_diverge : ∀ e, e ∈ T.comparisons → Tendsto (e.1.eval t.path) atTop atTop
  ordinary_jet_bound : ∀ j a, a ≤ W.jetOrder → ∀ u : ℝ, (u : ℂ) ∈ t.ordinary.domain →
    t.workingAnchor - W.backstep ≤ u →
    ‖realJet a (fun v => (t.ordinary.real_reference v j : ℂ)) u‖ ≤ Mc
  positive_jet_small : ∀ (L : ℝ) j a, 0 < a → a ≤ W.jetOrder → ∀ u : ℝ,
    (u : ℂ) ∈ t.ordinary.domain → t.workingAnchor - W.backstep ≤ u → |u - t.path.anchor| ≤ L →
    ‖realJet a (fun v => (t.ordinary.real_reference v j : ℂ)) u‖ ≤ (μ L).value u
  background_domain : ∀ sign j l,
    {z | z ∈ (t.geometry.room sign j).domain ∧ t.workingAnchor - W.backstep ≤ z.re} ⊆
      (c sign j l).domain
  background_value : ∀ sign j l, Set.EqOn (c sign j l).value
    (fun z => (t.geometry.determination sign j).background z l) ((t.geometry.room sign j).domain)
  background_reference : ∀ sign j l u, (c sign j l).reference u = (t.path.referenceBackground u l : ℂ)
  background_bound : ∀ sign j l, (c sign j l).constant ≤ Mc
  geometry_bound : t.geometry.constant ≤ Mc
  geometry_error_bound : ∀ u, t.workingAnchor - W.backstep ≤ u → t.geometry.error.value u ≤ εg.value u
  individual_return : ∀ W' : Set (Space n), IsOpen W' → b ∈ W' →
    ∃ start : ℝ, ∀ u, start ≤ u → t.ordinary.real_reference u ∈ W'
  deriv_growth : ∀ sign j z, z ∈ (t.geometry.room sign j).domain → T.Ready t.path z.re →
    ‖deriv t.ordinary.value z‖ ≤ Md
  deriv_drift : ∀ sign j z, z ∈ (t.geometry.room sign j).domain → |z.im| ≤ 1 →
    ∀ r ∈ Set.Icc (0 : ℝ) 1,
      (z.re : ℂ) + ((r * z.im : ℝ) : ℂ) * Complex.I ∈ t.ordinary.domain ∧
        ‖deriv t.ordinary.value ((z.re : ℂ) + ((r * z.im : ℝ) : ℂ) * Complex.I)‖ ≤ Md

/-- Common derivative bound for Gaussian interpolant tests. -/
def expInterpolantDerivBound (D₀ M₀ : ℝ) : ℝ :=
  max 0 M₀ * Real.exp (D₀ ^ 2) * (D₀ + 2 * D₀ ^ 2)

/-- A Gaussian interpolant member of a controlled family satisfies `ProfileMember`. -/
theorem profileMember_of_expInterpolant {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (i : ι)
    (x : Space n) (δ a s D₀ M₀ : ℝ)
    (hδ : 0 ≤ δ) (hδD : δ ≤ D₀) (hx : ∀ j, |x j - b j| ≤ M₀)
    (hdom : (A.test i).ordinary.domain = {z : ℂ | s < z.re ∧ |z.im| < 1})
    (hval : (A.test i).ordinary.value = expInterpolant b x δ a) :
    ProfileMember A.startFloor A.anchorFloor A.polylogBound A.bufferBound A.commonBound
      (expInterpolantDerivBound D₀ M₀) A.smallJets A.threshold A.geometry_error
      (A.test i) (A.backgroundControl i) where
  forward_strip := A.ordinary_forward_strip i
  room_width := A.ordinary_room_width i
  start_floor := A.start_floor i
  anchor_floor := A.anchor_floor i
  polylog_bound := A.polylog_bound i
  buffer_bound := A.buffer_bound i
  free_rules := A.free_rules i
  comparisons_diverge := A.comparisons_diverge i
  ordinary_jet_bound := A.ordinary_jet_bound i
  positive_jet_small := fun L => A.positive_jet_small L i
  background_domain := A.background_domain i
  background_value := A.background_value i
  background_reference := A.background_reference i
  background_bound := A.background_bound i
  geometry_bound := A.geometry_bound i
  geometry_error_bound := A.geometry_error_bound i
  individual_return := fun W' hW' hb => A.individual_return W' hW' hb i
  deriv_growth sign j z hz _ := by
    have hz1 : |z.im| < 1 := by
      have h := ((A.test i).room_ordinary_range hz).1
      rw [hdom] at h; exact h.2
    rw [hval]
    exact expInterpolant_deriv_le b x δ a D₀ (max 0 M₀) hδ hδD (le_max_left _ _)
      (fun j => (hx j).trans (le_max_right _ _)) z hz1
  deriv_drift sign j z hz _ r hr := by
    have h := ((A.test i).room_ordinary_range hz).1
    rw [hdom] at h
    have hre : ((z.re : ℂ) + ((r * z.im : ℝ) : ℂ) * Complex.I).re = z.re := by simp
    have him : ((z.re : ℂ) + ((r * z.im : ℝ) : ℂ) * Complex.I).im = r * z.im := by simp
    have hle : |r * z.im| ≤ |z.im| := by
      rw [abs_mul, abs_of_nonneg hr.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hr.2
    have hw1 : |((z.re : ℂ) + ((r * z.im : ℝ) : ℂ) * Complex.I).im| < 1 := by
      rw [him]; exact lt_of_le_of_lt hle h.2
    refine ⟨?_, ?_⟩
    · rw [hdom]; exact ⟨by rw [hre]; exact h.1, hw1⟩
    · rw [hval]
      exact expInterpolant_deriv_le b x δ a D₀ (max 0 M₀) hδ hδD (le_max_left _ _)
        (fun j => (hx j).trans (le_max_right _ _)) _ hw1

/-- Common derivative bound for exponential probe tests. -/
def expOrdinaryDerivBound (D₀ M₀ L₀ : ℝ) : ℝ :=
  max 0 (D₀ * M₀ * Real.exp L₀)

/-- An exponential probe member of a controlled family satisfies `ProfileMember`. -/
theorem profileMember_of_exp_ordinary {W : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b W ι) (i : ι)
    (δ τ s : ℝ) (c : Space n) (D₀ M₀ L₀ : ℝ)
    (hδ : 0 ≤ δ) (hδD : δ ≤ D₀) (hc : ∀ j, |c j| ≤ M₀)
    (hdom : (A.test i).ordinary.domain = {z : ℂ | s < z.re ∧ |z.im| < 1})
    (hexp : ∀ z ∈ (A.test i).ordinary.domain, -δ * (z.re - τ) ≤ L₀)
    (hval : ∀ z : ℂ, (A.test i).ordinary.value z =
      fun j => (b j : ℂ) + (c j : ℂ) * Complex.exp (-(δ : ℂ) * (z - (τ : ℂ)))) :
    ProfileMember A.startFloor A.anchorFloor A.polylogBound A.bufferBound A.commonBound
      (expOrdinaryDerivBound D₀ M₀ L₀) A.smallJets A.threshold A.geometry_error
      (A.test i) (A.backgroundControl i) := by
  have hderiv_bd : ∀ z ∈ (A.test i).ordinary.domain,
      ‖deriv (A.test i).ordinary.value z‖ ≤ expOrdinaryDerivBound D₀ M₀ L₀ := by
    intro z hz
    have hderiv : deriv (A.test i).ordinary.value z =
        fun j => (c j : ℂ) * (Complex.exp (-(δ : ℂ) * (z - (τ : ℂ))) * (-(δ : ℂ))) := by
      have hfun : (A.test i).ordinary.value = fun w : ℂ =>
          fun j => (b j : ℂ) + (c j : ℂ) * Complex.exp (-(δ : ℂ) * (w - (τ : ℂ))) :=
        funext hval
      rw [hfun]
      refine HasDerivAt.deriv (hasDerivAt_pi.2 fun j => ?_)
      have h1 : HasDerivAt (fun w : ℂ => -(δ : ℂ) * (w - (τ : ℂ))) (-(δ : ℂ)) z := by
        have h := ((hasDerivAt_id' z).sub_const (τ : ℂ)).const_mul (-(δ : ℂ))
        rw [mul_one] at h
        exact h
      exact (h1.cexp.const_mul (c j : ℂ)).const_add (b j : ℂ)
    have hnorm_e : ‖Complex.exp (-(δ : ℂ) * (z - (τ : ℂ)))‖ ≤ Real.exp L₀ := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.2 ?_
      have hre : (-(δ : ℂ) * (z - (τ : ℂ))).re = -δ * (z.re - τ) := by simp
      rw [hre]
      exact hexp z hz
    rw [hderiv]
    refine (pi_norm_le_iff_of_nonneg (le_max_left _ _)).2 fun l => ?_
    have hM0 : 0 ≤ M₀ := (abs_nonneg (c l)).trans (hc l)
    have h1 : ‖Complex.exp (-(δ : ℂ) * (z - (τ : ℂ)))‖ * δ ≤ Real.exp L₀ * D₀ :=
      mul_le_mul hnorm_e hδD hδ (Real.exp_pos L₀).le
    have h2 : |c l| * (‖Complex.exp (-(δ : ℂ) * (z - (τ : ℂ)))‖ * δ) ≤
        M₀ * (Real.exp L₀ * D₀) :=
      mul_le_mul (hc l) h1 (mul_nonneg (norm_nonneg _) hδ) hM0
    have hnorm : ‖(c l : ℂ) * (Complex.exp (-(δ : ℂ) * (z - (τ : ℂ))) * (-(δ : ℂ)))‖ =
        |c l| * (‖Complex.exp (-(δ : ℂ) * (z - (τ : ℂ)))‖ * δ) := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg hδ]
    rw [hnorm]
    calc |c l| * (‖Complex.exp (-(δ : ℂ) * (z - (τ : ℂ)))‖ * δ)
        ≤ M₀ * (Real.exp L₀ * D₀) := h2
      _ = D₀ * M₀ * Real.exp L₀ := by ring
      _ ≤ expOrdinaryDerivBound D₀ M₀ L₀ := le_max_right _ _
  exact {
    forward_strip := A.ordinary_forward_strip i
    room_width := A.ordinary_room_width i
    start_floor := A.start_floor i
    anchor_floor := A.anchor_floor i
    polylog_bound := A.polylog_bound i
    buffer_bound := A.buffer_bound i
    free_rules := A.free_rules i
    comparisons_diverge := A.comparisons_diverge i
    ordinary_jet_bound := A.ordinary_jet_bound i
    positive_jet_small := fun L => A.positive_jet_small L i
    background_domain := A.background_domain i
    background_value := A.background_value i
    background_reference := A.background_reference i
    background_bound := A.background_bound i
    geometry_bound := A.geometry_bound i
    geometry_error_bound := A.geometry_error_bound i
    individual_return := fun W' hW' hb => A.individual_return W' hW' hb i
    deriv_growth := fun sign j z hz _ =>
      hderiv_bd z ((A.test i).room_ordinary_range hz).1
    deriv_drift := fun sign j z hz _ r hr => by
      have h := ((A.test i).room_ordinary_range hz).1
      rw [hdom] at h
      have hre : ((z.re : ℂ) + ((r * z.im : ℝ) : ℂ) * Complex.I).re = z.re := by simp
      have him : ((z.re : ℂ) + ((r * z.im : ℝ) : ℂ) * Complex.I).im = r * z.im := by simp
      have hle : |r * z.im| ≤ |z.im| := by
        rw [abs_mul, abs_of_nonneg hr.1]
        exact mul_le_of_le_one_left (abs_nonneg _) hr.2
      have hw : (z.re : ℂ) + ((r * z.im : ℝ) : ℂ) * Complex.I ∈ (A.test i).ordinary.domain := by
        rw [hdom]
        exact ⟨by rw [hre]; exact h.1, by rw [him]; exact lt_of_le_of_lt hle h.2⟩
      exact ⟨hw, hderiv_bd _ hw⟩ }

/-- Differentiated comparisons of one member at the cohort's common bound. -/
def ProfileOrdinaryTaylor {W : PacketRequest m n k b} (K : ℝ) (t : PacketTest F n b W) : Prop :=
  ∀ sign band j (u v : ℝ), (u : ℂ) + Complex.I * v ∈ (t.geometry.room sign band).domain →
    (∀ p : ℕ, 1 ≤ p → p ≤ max 1 W.taylorOrder →
      ‖realJet p (fun x => (t.ordinary.real_reference x j : ℂ)) u‖ ≤ K) ∧
    ∀ q p : ℕ, q ≤ max 1 W.taylorOrder → 1 ≤ p → p ≤ q →
      ‖realJet p (fun y => t.ordinary.value ((u : ℂ) + Complex.I * y) j) v -
        realJet p (realTaylor q (fun x => (t.ordinary.real_reference x j : ℂ)) u) v‖ ≤
          K * |v| ^ (q + 1 - p)

/-- The controlled family of all chart-room tests with given common constants.
The comparison holds on the tested interval of the new request.
Source: 02-flags.tex:305–322,470–493 and 04-calculus.tex:46–57. -/
def profileFamily {W : PacketRequest m n k b} (E : FlagChartExtension C) (sf af : ℝ) (pb bb : ℕ)
    (Mc : ℝ) (hMc : 0 < Mc) (Md : ℝ) (μ : ℝ → VanishingModulus) (T : RateThreshold m)
    (hlog : ∀ j : Fin m, ∃ e ∈ T.comparisons, e.1 = .logarithm j)
    (hspeed : ∀ j : Fin m, ∃ e ∈ T.comparisons, e.1 = .speed j)
    (hgap : ∀ i j : Fin m, i < j → ∃ e ∈ T.comparisons,
      e.1 = .add (.logarithm i) (.mul (.constant (-1)) (.logarithm j)))
    (hsgap : ∀ i j : Fin m, i < j → ∃ e ∈ T.comparisons,
      e.1 = .add (.speed i) (.mul (.constant (-1)) (.speed j)))
    (εg : VanishingModulus) (U : Fin m → Fin m → Fin m → ℝ → ℝ) (Kt : ℝ) (hKt : 0 ≤ Kt) :
    ControlledPacketTests F b W
      {x : PacketTest F n b W × (Bool → Fin m → Fin m → ControlledBackground W.taylorOrder) //
        ProfileMember sf af pb bb Mc Md μ T εg x.1 x.2 ∧ FamilyCapControl.At U x.1 ∧
          ChartTestRooms E x.1 ∧ ProfileOrdinaryTaylor Kt x.1} where
  test x := x.1.1
  ordinary_forward_strip x := x.2.1.forward_strip
  ordinary_room_width x := x.2.1.room_width
  startFloor := sf
  start_floor x := x.2.1.start_floor
  anchorFloor := af
  anchor_floor x := x.2.1.anchor_floor
  polylogBound := pb
  polylog_bound x := x.2.1.polylog_bound
  bufferBound := bb
  buffer_bound x := x.2.1.buffer_bound
  free_rules x := x.2.1.free_rules
  cap_control := (FamilyCapControl.iff_common _).mpr ⟨U, fun x => x.2.2.1⟩
  commonBound := Mc
  commonBound_positive := hMc
  smallJets := μ
  threshold := T
  logarithm_comparisons := hlog
  speed_comparisons := hspeed
  gap_comparisons := hgap
  speed_gap_comparisons := hsgap
  comparisons_diverge x := x.2.1.comparisons_diverge
  ordinary_jet_bound x := x.2.1.ordinary_jet_bound
  positive_jet_small L x := x.2.1.positive_jet_small L
  backgroundControl x := x.1.2
  background_domain x := x.2.1.background_domain
  background_value x := x.2.1.background_value
  background_reference x := x.2.1.background_reference
  background_bound x := x.2.1.background_bound
  geometry_bound x := x.2.1.geometry_bound
  geometry_error := εg
  geometry_error_bound x := x.2.1.geometry_error_bound
  individual_return W' hW' hb x := x.2.1.individual_return W' hW' hb
  ordinary_room_growth := OrdinaryRoomGrowth.of_deriv_bound _ T bb
    (fun x => x.2.1.buffer_bound) Md (fun x sign j z hz _ hr => x.2.1.deriv_growth sign j z hz hr)
  ordinary_room_drift := OrdinaryRoomDrift.of_vertical_deriv _ Md
    (fun x sign j z hz _ hi => x.2.1.deriv_drift sign j z hz hi)
  ordinary_derivative_taylor := ⟨Kt, hKt, fun x => x.2.2.2.2⟩

/-- One member threshold for all chart-room tests of a planned request with given common
constants: every member covers each of them beyond it.
The comparison holds on the tested interval of the new request.
Source: 02-flags.tex:305–322,470–493 and 04-calculus.tex:46–57. -/
theorem exists_profileCover (X : FrameDispersal E) (R : PacketRequest m n k b) (sf af : ℝ)
    (pb bb : ℕ) (Mc : ℝ) (hMc : 0 < Mc) (Md : ℝ) (μ : ℝ → VanishingModulus) (T : RateThreshold m)
    (hlog : ∀ j : Fin m, ∃ e ∈ T.comparisons, e.1 = .logarithm j)
    (hspeed : ∀ j : Fin m, ∃ e ∈ T.comparisons, e.1 = .speed j)
    (hgap : ∀ i j : Fin m, i < j → ∃ e ∈ T.comparisons,
      e.1 = .add (.logarithm i) (.mul (.constant (-1)) (.logarithm j)))
    (hsgap : ∀ i j : Fin m, i < j → ∃ e ∈ T.comparisons,
      e.1 = .add (.speed i) (.mul (.constant (-1)) (.speed j)))
    (εg : VanishingModulus) (U : Fin m → Fin m → Fin m → ℝ → ℝ) (Kt : ℝ) (hKt : 0 ≤ Kt) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ (t : PacketTest F n b (X.plan R).working)
        (cb : Bool → Fin m → Fin m → ControlledBackground (X.plan R).working.taylorOrder),
        ProfileMember sf af pb bb Mc Md μ T εg t cb → FamilyCapControl.At U t → ChartTestRooms E t →
        ProfileOrdinaryTaylor Kt t →
        ∀ c, ChartRawCovered (X.member c).toPacketAtlas t H := by
  obtain ⟨H, hH, hcov⟩ := X.member_cover R _
    (profileFamily E sf af pb bb Mc hMc Md μ T hlog hspeed hgap hsgap εg U Kt hKt) (fun x => x.2.2.2.1)
  exact ⟨H, hH, fun t cb hp caps hr ht c => hcov c ⟨(t, cb), hp, caps, hr, ht⟩⟩

#print axioms profileFamily

/-- Coverage beyond a threshold gives coverage beyond any threshold whose readiness implies it. -/
theorem chartRawCovered_mono {P : PacketAtlas (FlagLift F) F n b}
    {W : PacketRequest m n k b} {t : PacketTest F n b W} {H H' : RateThreshold m}
    (h : ChartRawCovered P t H) (hH : ∀ u, H'.Ready t.path u → H.Ready t.path u) :
    ChartRawCovered P t H' :=
  fun sign α z hwin hdem => h sign α z ⟨hwin.1, hH _ hwin.2⟩ hdem

/-- An ordinary test returns into every open neighbourhood of its germ at infinity for all
sufficiently large real arguments. -/
private theorem ordinary_return_into_open {n : ℕ} {b : Space n} {N : ℕ}
    (T : OrdinaryTest n b N) (W : Set (Space n)) (hW : IsOpen W) (hb : b ∈ W) :
    ∃ start : ℝ, ∀ u, start ≤ u → T.real_reference u ∈ W := by
  let realPart := fun x : ComplexSpace n => fun j => (x j).re
  have hcontinuous : Continuous realPart := continuous_pi fun j =>
    Complex.continuous_re.comp (continuous_apply j)
  have hreturn : Tendsto (fun u : ℝ => realPart (T.value u)) atTop (𝓝 b) := by
    simpa [realPart, Function.comp_def] using
      hcontinuous.continuousAt.tendsto.comp T.return_to_germ
  obtain ⟨s, hs⟩ := Filter.eventually_atTop.mp
    (hreturn.eventually (hW.mem_nhds hb))
  refine ⟨max (T.start + 1) s, ?_⟩
  intro u hu
  have hsu : s ≤ u := (le_max_right _ _).trans hu
  have hstart : T.start < u := by
    have hle : T.start + 1 ≤ u := (le_max_left _ _).trans hu
    linarith
  have hdomain : (u : ℂ) ∈ T.domain :=
    T.forward_domain (u : ℂ) (by simpa using hstart)
      (by simpa using T.halfWidth_positive)
  have hagreement := T.real_agreement u hdomain
  have hreal : realPart (T.value u) = T.real_reference u := by
    funext j
    rw [hagreement]
    simp [realPart]
  rw [← hreal]
  exact hs u hsu

/-- A test with separate bounds `Mo, Mc, Mg, Md` satisfies `ProfileMember` with common bound
`1 + |Mo| + |Mc| + |Mg|`. -/
theorem profileMember_of_args {W : PacketRequest m n k b}
    (sf af : ℝ) (pb bb : ℕ) (Mo Mc Mg Md : ℝ)
    (μ : VanishingModulus) (T : RateThreshold m) (εg : VanishingModulus)
    (t : PacketTest F n b W) (c : Bool → Fin m → Fin m → ControlledBackground W.taylorOrder)
    (hfree : FollowsFreeRules t.path)
    (hdiv : ∀ e ∈ T.comparisons, Tendsto (e.1.eval t.path) atTop atTop)
    (hM : ∀ j (a : ℕ), a ≤ W.jetOrder → ∀ u : ℝ, (u : ℂ) ∈ t.ordinary.domain →
      ‖realJet a (fun v => (t.ordinary.real_reference v j : ℂ)) u‖ ≤ Mo)
    (hμ : ∀ j (a : ℕ), 0 < a → a ≤ W.jetOrder → ∀ u : ℝ,
      (u : ℂ) ∈ t.ordinary.domain →
      ‖realJet a (fun v => (t.ordinary.real_reference v j : ℂ)) u‖ ≤ μ.value u)
    (hMc : ∀ sign j l, (c sign j l).constant ≤ Mc)
    (hcdom : ∀ sign j l, (t.geometry.room sign j).domain ⊆ (c sign j l).domain)
    (hcval : ∀ sign j l, Set.EqOn (c sign j l).value
      (fun z => (t.geometry.determination sign j).background z l)
        (t.geometry.room sign j).domain)
    (hcref : ∀ sign j l u, (c sign j l).reference u = (t.path.referenceBackground u l : ℂ))
    (hstrip : ∀ (z : ℂ), t.geometry.commonStart < z.re →
      |z.im| < t.ordinary.halfWidth → z ∈ t.ordinary.domain)
    (hwidth : ∀ sign j z, z ∈ (t.geometry.room sign j).domain →
      |z.im| < t.ordinary.halfWidth)
    (hMg : t.geometry.constant ≤ Mg)
    (hεg : ∀ u, t.geometry.error.value u ≤ εg.value u)
    (hsf : ∀ sign (j : Fin m), 0 < j.val →
      t.path.anchor - sf ≤ (t.geometry.room sign j).start)
    (haf : -af ≤ t.path.anchor)
    (hpb : t.geometry.polylogPower ≤ pb)
    (hbb : t.geometry.bufferPower ≤ bb)
    (hgrowth : ∀ sign j z, z ∈ (t.geometry.room sign j).domain → T.Ready t.path z.re →
      ‖deriv t.ordinary.value z‖ ≤ Md)
    (hdrift : ∀ sign j z, z ∈ (t.geometry.room sign j).domain → |z.im| ≤ 1 →
      ∀ r ∈ Set.Icc (0 : ℝ) 1,
        (z.re : ℂ) + ((r * z.im : ℝ) : ℂ) * Complex.I ∈ t.ordinary.domain ∧
          ‖deriv t.ordinary.value ((z.re : ℂ) + ((r * z.im : ℝ) : ℂ) * Complex.I)‖ ≤ Md) :
    ProfileMember sf af pb bb (1 + |Mo| + |Mc| + |Mg|) Md (fun _ => μ) T εg t c where
  forward_strip z hz _ := hstrip z hz
  room_width := hwidth
  start_floor := hsf
  anchor_floor := haf
  polylog_bound := hpb
  buffer_bound := hbb
  free_rules := hfree
  comparisons_diverge := hdiv
  ordinary_jet_bound j a ha u hu _ :=
    (hM j a ha u hu).trans (by
      have := le_abs_self Mo
      have := abs_nonneg Mc
      have := abs_nonneg Mg
      linarith)
  positive_jet_small _ j a h0 ha u hu _ _ := hμ j a h0 ha u hu
  background_domain sign j l _ hz := hcdom sign j l hz.1
  background_value := hcval
  background_reference := hcref
  background_bound sign j l :=
    (hMc sign j l).trans (by
      have := abs_nonneg Mo
      have := le_abs_self Mc
      have := abs_nonneg Mg
      linarith)
  geometry_bound :=
    hMg.trans (by
      have := abs_nonneg Mo
      have := abs_nonneg Mc
      have := le_abs_self Mg
      linarith)
  geometry_error_bound u _ := hεg u
  individual_return W' hW' hb := ordinary_return_into_open t.ordinary W' hW' hb
  deriv_growth := hgrowth
  deriv_drift := hdrift

end Hilbert16.RawPackets.FramePathSupply
