import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.LiftedEvaluation
/-! # Full chart-frame background evaluations on smaller rooms -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.InversePackets.DatumEstimates.ControlledResponse
open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.PacketCalculus
open scoped Topology

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {E : FlagChartExtension C}
  {V : Set (Space k)} {R : PacketRequest m n k b} {T : PacketTest F n b R}

private theorem backgroundRaw_frame (P : ChartFramePacket A word E V)
    (l : Fin m) (sign : Bool) (α : PacketLabel m) :
    (P.core.backgroundAtlas l).raw sign α = flagFrameBackgroundRaw E P.regular l α := by
  rw [P.backgroundAtlas_frame]
  rfl

private theorem background_frame (P : ChartFramePacket A word E V)
    (sign : Bool) (j l : Fin m) :
    P.core.background sign j l = flagFrameBackgroundRaw E P.regular l ⟨j.castSucc, 0⟩ := by
  rw [P.core.background_raw_identity, P.backgroundAtlas_frame]
  rfl

private theorem frameJet {hE : FlagChartRegular E}
    {g : LiftedFunction (FlagLift F) (n + k)} {D : Set ℂ} {input : ℂ → ComplexSpace (n + k)}
    {l : Fin m} {α : PacketLabel m} (hg : g = flagFrameBackgroundRaw E hE l α)
    (ev : LiftedEvaluation g D input) {z : ℂ} (hz : z ∈ D)
    (w : List (ComplexDerivativeSlot (n + k))) :
    ev.jet w z = complexIndependentJet w ((flagFrameBackgroundRaw E hE l α).value none) (input z) := by
  cases hg
  obtain ⟨r, hr⟩ := ev.sample_representative hz
  exact hr w

/-- Evaluations of a band background have the same independent jets
at the same inputs, for every retained tag.
Source: 04-calculus.tex:93–122,141–158. -/
theorem bandBackground_jet_eq (P : ChartFramePacket A word E V)
    (sign : Bool) (j l : Fin m)
    (first second : LiftedEvaluation (P.core.background sign j l)
      (T.geometry.room sign j).domain T.input)
    {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain)
    (w : List (ComplexDerivativeSlot (n + k))) :
    first.jet w z = second.jet w z :=
  (frameJet (background_frame P sign j l) first hz w).trans
    (frameJet (background_frame P sign j l) second hz w).symm

private theorem ordinaryPart_input (T : PacketTest F n b R) (z : ℂ) :
    Hilbert16.OneRateLayers.complexOrdinaryPart (T.input z) = T.ordinary.value z := by
  funext j
  simp [Hilbert16.OneRateLayers.complexOrdinaryPart, PacketTest.input]

private theorem frameRange {hE : FlagChartRegular E}
    {g : LiftedFunction (FlagLift F) (n + k)} {D : Set ℂ} {l : Fin m} {α : PacketLabel m}
    (hg : g = flagFrameBackgroundRaw E hE l α) (ev : LiftedEvaluation g D T.input)
    {z : ℂ} (hz : z ∈ D) : T.ordinary.value z ∈ E.domain := by
  cases hg
  obtain ⟨r, _⟩ := ev.sample_representative hz
  have h : Hilbert16.OneRateLayers.complexOrdinaryPart (T.input z) ∈ E.domain := r.contains
  rwa [ordinaryPart_input] at h

private def frameRawEvaluation (P : ChartFramePacket A word E V) (T : PacketTest F n b R)
    (l : Fin m) (sign : Bool) (α : PacketLabel m) (tag : FlagLift F) :
    LiftedEvaluation ((P.core.backgroundAtlas l).raw sign α)
      (chartFramePreimage T E.domain) T.input :=
  evaluationOfLocalCoverage _ _ _ tag (by
    intro z hz
    rw [backgroundRaw_frame P l sign α]
    refine ⟨univ, tag, isOpen_univ, mem_univ _, rfl, ?_⟩
    intro w hw
    change Hilbert16.OneRateLayers.complexOrdinaryPart (T.input w) ∈ E.domain
    rw [ordinaryPart_input]
    exact hw.2.2)

/-- The chart backgrounds have global frame formulas at every retained tag.
Extending their domains keeps all lifts and all covered occurrences.
Source: 03-separation.tex:91–112; 04-calculus.tex:93–122,141–158. -/
theorem fill_frame_backgrounds_with_coverage (P : ChartFramePacket A word E V) (base : PacketEvaluation P.core T) :
    ∃ ev : PacketEvaluation P.core T, ev.lift = base.lift ∧
      ChartFrameBackgroundEvaluation E P.regular ev ∧
      ∀ z, T.CoverAt base.domain base.backgroundRawDomain z →
        T.CoverAt ev.domain ev.backgroundRawDomain z := by
  classical
  let D := chartFramePreimage T E.domain
  have hD : IsOpen D :=
    T.ordinary.holomorphic.continuousOn.isOpen_inter_preimage T.ordinary.domain_open E.domain_open
  have range (sign : Bool) (j : Fin m) {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain) :
      T.ordinary.value z ∈ E.domain :=
    frameRange (background_frame P sign j P.core.firstBand) (base.background sign j P.core.firstBand) hz
  have roomPre (sign : Bool) (j : Fin m) : (T.geometry.room sign j).domain ⊆ D :=
    fun z hz => ⟨(T.room_ordinary_range hz).1, range sign j hz⟩
  let tag := fun (sign : Bool) (α : PacketLabel m) =>
    if h : α.1.val < m then base.lift sign ⟨α.1.val, h⟩ else base.terminalLift sign
  let ev : PacketEvaluation P.core T := { base with
    backgroundRawDomain := fun _ _ _ => D
    backgroundRawDomain_open := fun _ _ _ => hD
    backgroundRaw := fun l sign α => frameRawEvaluation P T l sign α (tag sign α)
    backgroundRaw_lift := by
      intro l sign j α
      change tag sign ⟨j.castSucc, α⟩ = base.lift sign j
      simp [tag]
    backgroundRaw_terminal_lift := by
      intro l sign ν
      change tag sign (PacketLabel.leaf m ν) = base.terminalLift sign
      simp [tag, PacketLabel.leaf]
    background_zero_prefix := fun l sign j => roomPre sign j
    background_zero_value := by
      intro l sign j w z hz
      exact (frameJet (backgroundRaw_frame P l sign ⟨j.castSucc, 0⟩)
        (frameRawEvaluation P T l sign ⟨j.castSucc, 0⟩ (tag sign ⟨j.castSucc, 0⟩))
        (roomPre sign j hz) w).trans
          (frameJet (background_frame P sign j l) (base.background sign j l) hz w).symm
    requested_domains := by
      intro u hu
      cases h : u.backgroundNode with
      | none => simpa only [h] using base.requested_domains u hu
      | some l =>
        simp only [h]
        intro _ z hz
        apply roomPre u.sign u.owner
        exact T.admittedRegion_subset_domain _ _ _ _ hz }
  refine ⟨ev, rfl, ⟨roomPre, ?_⟩, ?_⟩
  · intro l sign α w z hz
    exact frameJet (backgroundRaw_frame P l sign α) (ev.backgroundRaw l sign α) hz w
  · intro z cover
    exact ⟨cover.1, fun v _ _ _ _ hz =>
      roomPre v.sign v.owner (T.ownerRegion_subset_domain _ _ _ hz)⟩

/-- The chart backgrounds have global frame formulas at every retained tag.
Extending their domains keeps all band and terminal lifts.
Source: 03-separation.tex:91–112; 04-calculus.tex:93–122,141–158. -/
theorem fill_frame_backgrounds (P : ChartFramePacket A word E V) (base : PacketEvaluation P.core T) :
    ∃ ev : PacketEvaluation P.core T, ev.lift = base.lift ∧
      ChartFrameBackgroundEvaluation E P.regular ev := by
  obtain ⟨ev, same, frame, _⟩ := fill_frame_backgrounds_with_coverage P base
  exact ⟨ev, same, frame⟩

/-- Full chart-frame evaluations identify the band backgrounds with the chart
formulas. The quantitative boundary guards then give the chart rooms.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,128–133. -/
theorem chartRooms_of_evaluation (P : ChartFramePacket A word E V) (ev : PacketEvaluation P.core T)
    (buffer : 6 ≤ T.geometry.bufferPower)
    (outer : ∀ sign j u, T.geometry.commonStart < u →
      (T.geometry.room sign j).upper u ≤ (T.geometry.room sign j).side u +
        2 * (T.geometry.room sign j).sideWidth u ∧
      (T.geometry.room sign j).sideWidth u ≤
        2 / (T.geometry.constant * T.path.rate j u *
          (1 + T.path.referenceLog j u) ^ T.geometry.bufferPower))
    (lower : ∀ sign (j : Fin m), j.val = 0 → ∀ u, T.geometry.commonStart < u →
      -(1 / T.path.rate j u) ≤ (T.geometry.room sign j).lower u) : ChartTestRooms E T := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro sign j z hz l
    have value := frameJet (background_frame P sign j l) (ev.background sign j l) hz []
    have h : (ev.background sign j l).jet [] z =
        E.background (Hilbert16.OneRateLayers.complexOrdinaryPart (T.input z)) l := by
      simpa [complexIndependentJet, flagFrameBackgroundRaw] using value
    rw [ordinaryPart_input] at h
    exact (ev.background_identity sign j l z hz).symm.trans h
  · intro sign j u hu
    rw [T.geometry.common_start] at hu
    exact outer sign j u hu
  · have hb : (6 : ℝ) ≤ (T.geometry.bufferPower : ℝ) := by exact_mod_cast buffer
    linarith [T.geometry.sidePower_upper]
  · intro sign j hj u hu
    rw [T.geometry.common_start] at hu
    exact lower sign j hj u hu

end Hilbert16.InversePackets.DatumEstimates.ControlledResponse
