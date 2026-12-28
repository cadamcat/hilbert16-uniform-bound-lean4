import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily.JetAgree
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily.OrdinaryRaise
import Hilbert16.TerminalAtlas.Pending.InitialChartData.CommonGeometryConstruction
import Hilbert16.TerminalAtlas.Pending.InitialChartData.CommonGeometryData
/-! # Ordinary tests and shifted anchors on the retained paths -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
  Hilbert16.OneRateLayers.PathSupply Hilbert16.FlagContours
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {E : FlagChartExtension C}
  {Tag : Type} {core : PacketCore Tag F n b}
  {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest core R}
  {Av : PacketAvailability core plan} {R W : PacketRequest m n k b}
  {S : SelectedHistoryFamily Av 2 R}

/-- The common shifted floor lies beyond the old backstep. -/
theorem commonGeometry_slack (D : CommonContinuationGeometry E S W)
    (x : {shift : ℝ // D.baseShift ≤ shift} × ℕ) :
    (S.family.test x.2).workingAnchor - R.backstep ≤
      (S.family.test x.2).workingAnchor + x.1.val - W.backstep - 3 := by
  by_contra h
  exact lt_irrefl _ ((D.far x ((S.family.test x.2).workingAnchor - R.backstep)
    (lt_of_not_ge h)).1)

/-- The old rooms begin at the old backstep. -/
theorem commonGeometry_oldStart (S : SelectedHistoryFamily Av 2 R) (q : ℕ) :
    (S.family.test q).geometry.commonStart ≤ (S.family.test q).workingAnchor - R.backstep :=
  (S.family.test q).geometry_backstep.le

/-- The original ordinary function read at the later finite order, with its
common jet estimates, on a later strip. -/
structure CommonContinuationOrdinary (D : CommonContinuationGeometry E S W) where
  ordinary : {shift : ℝ // D.baseShift ≤ shift} × ℕ → OrdinaryTest n b W.jetOrder
  domain_eq : ∀ x, (ordinary x).domain = (S.family.test x.2).ordinary.domain ∩
    {z : ℂ | (D.geometry x).commonStart - 1 < z.re}
  value_eq : ∀ x, (ordinary x).value = (S.family.test x.2).ordinary.value
  start_eq : ∀ x, (ordinary x).start = (D.geometry x).commonStart - 1
  width_eq : ∀ x, (ordinary x).halfWidth = (S.family.test x.2).ordinary.halfWidth
  reference_eq : ∀ x, (ordinary x).real_reference = (S.family.test x.2).ordinary.real_reference
  jet_bound : ∀ x j r, r ≤ W.jetOrder → ∀ u : ℝ, (u : ℂ) ∈ (ordinary x).domain →
    ‖realJet r (fun v => ((ordinary x).real_reference v j : ℂ)) u‖ ≤ max S.family.commonBound 1
  jet_small : ∀ x j r, 0 < r → r ≤ W.jetOrder → ∀ u : ℝ, (u : ℂ) ∈ (ordinary x).domain →
    ‖realJet r (fun v => ((ordinary x).real_reference v j : ℂ)) u‖ ≤ D.jetModulus.value u

/-- Every member can be read at the later order on the common shifted strip. -/
theorem commonContinuationOrdinary_exists (D : CommonContinuationGeometry E S W) :
    Nonempty (CommonContinuationOrdinary D) := by
  classical
  have hslack := commonGeometry_slack D
  have hjet : ∀ x j (r : ℕ), 0 < r → r ≤ W.jetOrder → ∀ u : ℝ,
      (D.geometry x).commonStart - 1 < u →
      ‖realJet r (fun v => ((S.family.test x.2).ordinary.real_reference v j : ℂ)) u‖ ≤
        D.jetModulus.value u := by
    intro x j r hr hrN u hu
    have hu' : (S.family.test x.2).workingAnchor + x.1.val -
        W.backstep - 3 < u := by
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
    W.jetOrder ((D.geometry x).commonStart - 1)
    (by
      have := (S.family.test x.2).backstep_room
      rw [D.geometry_start x]
      linarith [hslack x])
    D.jetModulus (hjet x)
  choose O' hO'd hO'v hO's hO'h hO'r using hraise
  have hMo : ∀ x j (r : ℕ), r ≤ W.jetOrder → ∀ u : ℝ,
      (u : ℂ) ∈ (O' x).domain →
      ‖realJet r (fun v => ((O' x).real_reference v j : ℂ)) u‖ ≤
        max S.family.commonBound 1 := by
    intro x j r hr u hu
    rw [hO'r x]
    rw [hO'd x] at hu
    obtain ⟨hu1, hu2⟩ := hu
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · exact (S.family.ordinary_jet_bound x.2 j 0 (Nat.zero_le _) u hu1 (by
        have hu' : (D.geometry x).commonStart - 1 < u := by simpa using hu2
        rw [D.geometry_start x] at hu'
        linarith [commonGeometry_slack D x])).trans (le_max_left _ _)
    · exact (hjet x j r hr0 hr u (by simpa using hu2)).trans
        ((D.jetModulus_small u (by
          have hu' : (D.geometry x).commonStart - 1 < u := by simpa using hu2
          have hfu := D.far x u (by rw [D.geometry_start x] at hu'; linarith)
          linarith)).trans (le_max_right _ _))
  have hμ : ∀ x j (r : ℕ), 0 < r → r ≤ W.jetOrder → ∀ u : ℝ,
      (u : ℂ) ∈ (O' x).domain →
      ‖realJet r (fun v => ((O' x).real_reference v j : ℂ)) u‖ ≤
        D.jetModulus.value u := by
    intro x j r hr0 hr u hu
    rw [hO'r x]
    rw [hO'd x] at hu
    exact hjet x j r hr0 hr u (by simpa using hu.2)
  exact ⟨{
    ordinary := O'
    domain_eq := hO'd
    value_eq := hO'v
    start_eq := hO's
    width_eq := hO'h
    reference_eq := hO'r
    jet_bound := hMo
    jet_small := hμ }⟩

/-- The continued test uses exactly the old path and ordinary function,
with the common geometry and the prescribed shifted anchor. -/
abbrev commonContinuationTest (D : CommonContinuationGeometry E S W)
    (O : CommonContinuationOrdinary D)
    (hval : ∀ q sign j z, z ∈ ((S.family.test q).geometry.room sign j).domain →
      (S.family.test q).ordinary.value z ∈ W.ordinary.larger)
    (x : {shift : ℝ // D.baseShift ≤ shift} × ℕ) : PacketTest F n b W :=
    { path := (S.family.test x.2).path
      ordinary := O.ordinary x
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
        · rw [O.domain_eq x]
          exact ⟨((S.family.test x.2).room_ordinary_range hz0).1,
            show _ < z.re by linarith⟩
        · rw [O.value_eq x]
          exact hval x.2 sign j z hz0
      backstep_room := by
        rw [O.start_eq x, D.geometry_start x]
        linarith
      path_backstep := by
        have hp := (D.geometry x).path_start
        rw [D.geometry_start x] at hp
        linarith
      geometry_backstep := by
        change (D.geometry x).commonStart = _
        exact D.geometry_start x }

end Hilbert16.TerminalAtlas.InitialChartData
