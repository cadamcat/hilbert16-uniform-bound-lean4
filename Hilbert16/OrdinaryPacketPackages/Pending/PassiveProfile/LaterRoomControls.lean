import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.InitialRoomControls
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.InitialStripData
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ScalarControls
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.RelativeStripDerivative
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.ScaledScalarWidth
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.ShiftedRelativeStrip
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveProfile.UniversalRoomWidth
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint Filter
open scoped Topology

/-- The order-zero real Taylor polynomial is the reference value. -/
private theorem realTaylor_order_zero (reference : ℝ → ℂ) (u v : ℝ) :
    realTaylor 0 reference u v = reference u := by
  unfold realTaylor
  rw [Finset.sum_range_one]
  have hpow : (Complex.I * (v : ℂ)) ^ 0 = 1 := pow_zero _
  have hfact : ((0).factorial : ℂ) = 1 := by simp [Nat.factorial_zero]
  have hjet : realJet 0 reference u = reference u := by
    simp [realJet, Function.iterate_zero]
  rw [hpow, hfact, hjet]
  simp

/- Obtain the scaled width floor from the old angular controls and room widths.
Apply the common-shift estimate before choosing the later family. Its actual
start floor and the universal angular height bound put every new room inside
the relative old scalar strip. Controls at orders zero and one give C0,C1;
apply the relative-strip derivative bound with start=old anchor and D=C1+2*C0.
The old common start is before that anchor, giving the new forward strip. -/
/-- A common shift gives scalar strip coverage and one derivative bound on
later angular rooms whose starts satisfy the prescribed anchor floor.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,746–784. -/
theorem passiveProfile_laterRoomControls_exists
    {m n k N : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b}
    (A : ControlledPacketTests F b R ℕ)
    (angular : UniformFamilyControls A)
    (anchors_far : Tendsto (fun a => (A.test a).workingAnchor) atTop atTop)
    (scalar : ℕ → OrdinaryTest 1 (0 : Space 1) N)
    (controls : ScalarForwardRealControls scalar (fun a => (A.test a).geometry.commonStart))
    (strip : PassiveInitialScalarStripData scalar
      (fun a sign j => ((A.test a).geometry.room sign j).domain)
      (fun a => (A.test a).geometry.commonStart))
    (backstep : ℝ) :
    ∃ minShift D : ℝ, 0 ≤ minShift ∧ 0 ≤ D ∧
      ∀ shift : ℝ, minShift ≤ shift →
      ∀ (R' : PacketRequest m n k b) (B : ControlledPacketTests F b R' ℕ),
      (∀ a, (A.test a).workingAnchor + shift - backstep ≤
        (B.test a).geometry.commonStart) →
        PassiveInitialScalarStripData scalar
          (fun a sign j => ((B.test a).geometry.room sign j).domain)
          (fun a => (B.test a).geometry.commonStart) ∧
        ∀ a sign j z, z ∈ ((B.test a).geometry.room sign j).domain →
          z ∈ (scalar a).domain ∧ ‖deriv (scalar a).value z‖ ≤ D := by
  have hwidth_pos : ∀ a, 0 < (scalar a).halfWidth := fun a => (scalar a).halfWidth_positive
  obtain ⟨c, hc, hscaled⟩ :=
    angularRoomStripWidths_exp_lower A angular anchors_far
      (fun a => (scalar a).halfWidth) hwidth_pos strip.room_width
  obtain ⟨minShift, hminShift, hnumeric⟩ :=
    relativeStrip_after_common_shift
      (fun a => (A.test a).workingAnchor) (fun a => (scalar a).halfWidth)
      anchors_far c hc hscaled backstep
  obtain ⟨data0⟩ := controls 0
  obtain ⟨data1⟩ := controls 1
  let C0 : ℝ := data0.constant
  let C1 : ℝ := data1.constant
  let D : ℝ := C1 + 2 * C0
  have hC0 : 0 ≤ C0 := data0.constant_positive.le
  have hC1 : 0 ≤ C1 := data1.constant_positive.le
  have hD : 0 ≤ D := by dsimp [D]; linarith
  have hold_before : ∀ a, (A.test a).geometry.commonStart < (A.test a).workingAnchor :=
    fun a => (A.test a).commonStart_lt_workingAnchor
  have hstrip_anchor : ∀ a (z : ℂ), (A.test a).workingAnchor < z.re →
      |z.im| < (scalar a).halfWidth → z ∈ (scalar a).domain := by
    intro a z hz him
    exact strip.forward_strip a z (lt_trans (hold_before a) hz) him
  have hcomparison : ∀ a (u v : ℝ),
      (u : ℂ) + Complex.I * v ∈ (scalar a).domain → (A.test a).workingAnchor < u →
      ‖(scalar a).value ((u : ℂ) + Complex.I * v) 0 -
        ((scalar a).real_reference u 0 : ℂ)‖ ≤ C0 * |v| := by
    intro a u v hmem hu
    have hraw := data0.comparison a u v hmem ((hold_before a).trans hu).le
    have hpow : |v| ^ (0 + 1) = |v| := by rw [Nat.zero_add, pow_one]
    have htaylor :=
      realTaylor_order_zero (fun w => ((scalar a).real_reference w 0 : ℂ)) u v
    rw [hpow, htaylor] at hraw
    exact hraw
  have hjet : ∀ a (u : ℝ), (u : ℂ) ∈ (scalar a).domain → (A.test a).workingAnchor < u →
      ‖realJet 1 (fun v => ((scalar a).real_reference v 0 : ℂ)) u‖ ≤ C1 :=
    fun a u hu hf => data1.real_jet_bound a 1 le_rfl u hu ((hold_before a).trans hf).le
  have hderiv :=
    scalar_deriv_le_of_relative_strip scalar (fun a => (A.test a).workingAnchor)
      C0 C1 hC0 hC1 hstrip_anchor hjet hcomparison
  refine ⟨minShift, D, hminShift, hD, ?_⟩
  intro shift hshift _ B hfloor
  have hforward : ∀ a (z : ℂ), (B.test a).geometry.commonStart < z.re →
      |z.im| < (scalar a).halfWidth → z ∈ (scalar a).domain := by
    intro a z hz him
    have hnum := hnumeric shift hshift a (B.test a).geometry.commonStart (hfloor a)
    have hanchor_lt : (A.test a).workingAnchor < (B.test a).geometry.commonStart :=
      lt_of_lt_of_le (lt_add_of_pos_right _ (by norm_num : (0 : ℝ) < 2)) hnum.2.1
    exact strip.forward_strip a z (lt_trans (lt_trans (hold_before a) hanchor_lt) hz) him
  have hroom_width : ∀ a sign j z, z ∈ ((B.test a).geometry.room sign j).domain →
      |z.im| < (scalar a).halfWidth := by
    intro a sign j z hz
    have hstart : ((B.test a).geometry.room sign j).start < z.re := hz.1
    rw [(B.test a).geometry.common_start sign j] at hstart
    have hpast : (A.test a).workingAnchor + shift - backstep ≤ z.re :=
      le_of_lt (lt_of_le_of_lt (hfloor a) hstart)
    have hnum := hnumeric shift hshift a z.re hpast
    have him :=
      angularRooms_im_lt_four_div_exp (B.test a).geometry sign j z hz hnum.1
    have hwidth8 : 4 / Real.exp z.re ≤ (scalar a).halfWidth / 8 :=
      le_trans hnum.2.2 (min_le_right _ _)
    have him8 : |z.im| < (scalar a).halfWidth / 8 := lt_of_lt_of_le him hwidth8
    have heighth : (scalar a).halfWidth / 8 < (scalar a).halfWidth := by
      rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 8)]
      have hpos := (scalar a).halfWidth_positive
      have hone : (1 : ℝ) < 8 := by norm_num
      have := mul_lt_mul_of_pos_left hone hpos
      simpa [mul_one] using this
    exact lt_trans him8 heighth
  refine ⟨⟨hforward, hroom_width⟩, ?_⟩
  intro a sign j z hz
  have hstart : ((B.test a).geometry.room sign j).start < z.re := hz.1
  rw [(B.test a).geometry.common_start sign j] at hstart
  have hpast : (A.test a).workingAnchor + shift - backstep ≤ z.re :=
    le_of_lt (lt_of_le_of_lt (hfloor a) hstart)
  have hnum := hnumeric shift hshift a z.re hpast
  have him_lt_min : |z.im| < min (1 / 2) ((scalar a).halfWidth / 8) := by
    have him :=
      angularRooms_im_lt_four_div_exp (B.test a).geometry sign j z hz hnum.1
    exact lt_of_lt_of_le him hnum.2.2
  have hmem : z ∈ (scalar a).domain :=
    hforward a z hstart (hroom_width a sign j z hz)
  have hbound := hderiv a z hnum.2.1 (le_of_lt him_lt_min)
  exact ⟨hmem, hbound⟩

end Hilbert16.OrdinaryPacketPackages
