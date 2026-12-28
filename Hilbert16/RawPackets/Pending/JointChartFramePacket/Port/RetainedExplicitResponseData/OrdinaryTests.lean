import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily.JetAgree
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily.OrdinaryRaise
import Hilbert16.RawPackets.Pending.JointChartFramePacket.ContinueAllShiftsGeometryData
import Hilbert16.RawPackets.Pending.JointChartFramePacket.IndexedControlledFamily
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Dispersal
/-! # Continued ordinary tests with their chosen angular geometry -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.FrameDispersal
open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
  Hilbert16.OneRateLayers.PathSupply Hilbert16.RawPackets.FramePathSupply Hilbert16.FlagContours
open scoped Topology
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}

/-- Raised ordinary tests retain their full values and the original geometry.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
structure RetainedOrdinaryTests
    (X : FrameDispersal E) {V : PacketAvailability X.core X.plan}
    {R : PacketRequest m n k b} (S : SelectedHistoryFamily V 2 R)
    (R' : PacketRequest m n k b) (D : ContinueAllShiftsGeometryData X S R') where
  ordinary : ∀ x : {shift : ℝ // D.baseShift ≤ shift} × ℕ,
    OrdinaryTest n b (X.plan R').working.jetOrder
  domain : ∀ x, (ordinary x).domain = (S.family.test x.2).ordinary.domain ∩
    {z : ℂ | (D.geometry x).commonStart - 1 < z.re}
  value : ∀ x, (ordinary x).value = (S.family.test x.2).ordinary.value
  start : ∀ x, (ordinary x).start = (D.geometry x).commonStart - 1
  halfWidth : ∀ x, (ordinary x).halfWidth = (S.family.test x.2).ordinary.halfWidth
  reference : ∀ x, (ordinary x).real_reference = (S.family.test x.2).ordinary.real_reference
  jets : ∀ x j (r : ℕ), 0 < r → r ≤ (X.plan R').working.jetOrder → ∀ u : ℝ,
    (D.geometry x).commonStart - 1 < u →
    ‖realJet r (fun v => ((S.family.test x.2).ordinary.real_reference v j : ℂ)) u‖ ≤
      D.jetModulus.value u

/-- Choose the raised ordinary test before any coverage threshold.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
theorem exists_retainedOrdinaryTests
    (X : FrameDispersal E) {V : PacketAvailability X.core X.plan}
    {R : PacketRequest m n k b} (S : SelectedHistoryFamily V 2 R)
    (R' : PacketRequest m n k b) (D : ContinueAllShiftsGeometryData X S R') : Nonempty (RetainedOrdinaryTests X S R' D) := by
  classical
  -- `D.far` forces the later floor at least three units past the old anchor backstep.
  have hslack (x : {shift : ℝ // D.baseShift ≤ shift} × ℕ) :
      (S.family.test x.2).workingAnchor - R.backstep ≤
        (S.family.test x.2).workingAnchor + x.1.val - (X.plan R').working.backstep - 3 := by
    by_contra h
    exact lt_irrefl _ ((D.far x ((S.family.test x.2).workingAnchor - R.backstep)
      (lt_of_not_ge h)).1)
  have hold (q : ℕ) : (S.family.test q).geometry.commonStart ≤
      (S.family.test q).workingAnchor - R.backstep :=
    (S.family.test q).geometry_backstep.le
  -- Positive jets of the original ordinary test, read past the moved floor minus one.
  have hjet : ∀ x j (r : ℕ), 0 < r → r ≤ (X.plan R').working.jetOrder → ∀ u : ℝ,
      (D.geometry x).commonStart - 1 < u →
      ‖realJet r (fun v => ((S.family.test x.2).ordinary.real_reference v j : ℂ)) u‖ ≤
        D.jetModulus.value u := by
    intro x j r hr hrN u hu
    have hu' : (S.family.test x.2).workingAnchor + x.1.val -
        (X.plan R').working.backstep - 3 < u := by
      rw [D.geometry_start x] at hu
      linarith
    obtain ⟨hu1, -, hu3⟩ := D.far x u hu'
    have hO0s : (S.family.test x.2).ordinary.start < u := by
      have := (S.family.test x.2).backstep_room
      linarith
    have hO1s : (D.controls x.2).ordinary.start < u := by
      have := (D.controls x.2).ordinary_start_upper
      linarith
    rw [OrdinaryTest.realJet_eq_of_value_eq (S.family.test x.2).ordinary
      (D.controls x.2).ordinary (D.controls x.2).ordinary_value u hO0s hO1s j r]
    exact (D.controls x.2).ordinary_jets j r hr (hrN.trans (Nat.le_add_right _ _)) u
      ((D.controls x.2).ordinary.forward_domain (u : ℂ) (by simpa using hO1s)
        (by simpa using (D.controls x.2).ordinary.halfWidth_positive))
  have hraise := fun x => OrdinaryTest.exists_raise (S.family.test x.2).ordinary
    (X.plan R').working.jetOrder ((D.geometry x).commonStart - 1)
    (by
      have := (S.family.test x.2).backstep_room
      rw [D.geometry_start x]
      linarith [hslack x])
    D.jetModulus (hjet x)
  choose O' hO'd hO'v hO's hO'h hO'r using hraise
  -- Same path, same ordinary value, the supplied geometry, anchor moved by the shift.
  exact ⟨⟨O', hO'd, hO'v, hO's, hO'h, hO'r, hjet⟩⟩

/-- The continued test uses the actual chosen geometry, preserving its domains.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77. -/
def retainedContinuedTest
    (X : FrameDispersal E) {V : PacketAvailability X.core X.plan}
    {R : PacketRequest m n k b} (S : SelectedHistoryFamily V 2 R)
    (R' : PacketRequest m n k b) (D : ContinueAllShiftsGeometryData X S R')
    (Q : RetainedOrdinaryTests X S R' D)
    (hval : ∀ q sign (j : Fin m) z, z ∈ ((S.family.test q).geometry.room sign j).domain →
      (S.family.test q).ordinary.value z ∈ R'.ordinary.larger)
    (hkeep : (X.plan R').working.ordinary = R'.ordinary) :
    {shift : ℝ // D.baseShift ≤ shift} × ℕ → PacketTest F n b (X.plan R').working := by
  have hslack : ∀ x : {shift : ℝ // D.baseShift ≤ shift} × ℕ,
      (S.family.test x.2).workingAnchor - R.backstep ≤
        (S.family.test x.2).workingAnchor + x.1.val - (X.plan R').working.backstep - 3 := by
    intro x
    by_contra h
    exact lt_irrefl _ ((D.far x _ (lt_of_not_ge h)).1)
  let O' := Q.ordinary
  have hO'd := Q.domain
  have hO'v := Q.value
  have hO's := Q.start
  exact fun x =>
    { path := (S.family.test x.2).path
      ordinary := O' x
      workingAnchor := (S.family.test x.2).workingAnchor + x.1.val
      working_anchor_after_tuning := by
        have := (S.family.test x.2).working_anchor_after_tuning
        linarith [x.1.property, D.baseShift_nonnegative]
      geometry := D.geometry x
      geometry_order := by rw [D.geometry_order x]
      side_weight_guard := by rw [D.geometry_weight x]; exact D.sideWeight_request
      join_epsilon_guard := fun j => by rw [D.geometry_epsilon x]; exact D.epsilon_request j
      full_ordinary_range := fun sign j z hz _ => by
        have hz0 := (D.geometry_rooms x sign j z hz).1
        have hre : (D.geometry x).commonStart < z.re := by
          have h := hz.1
          rwa [(D.geometry x).common_start sign j] at h
        refine ⟨?_, ?_⟩
        · rw [hO'd x]
          exact ⟨((S.family.test x.2).room_ordinary_range hz0).1,
            show _ < z.re by linarith⟩
        · rw [hO'v x, hkeep]
          exact hval x.2 sign j z hz0
      backstep_room := by
        rw [hO's x, D.geometry_start x]
        linarith
      path_backstep := by
        have hp := (D.geometry x).path_start
        rw [D.geometry_start x] at hp
        linarith
      geometry_backstep := by
        change (D.geometry x).commonStart = _
        exact D.geometry_start x }

end Hilbert16.RawPackets.FrameDispersal
