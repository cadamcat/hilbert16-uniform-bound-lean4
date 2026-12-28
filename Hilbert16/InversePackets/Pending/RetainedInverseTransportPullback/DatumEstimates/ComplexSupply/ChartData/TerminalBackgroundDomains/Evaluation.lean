import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.ControlledResponse.FrameBackgrounds
/-! # Restoring terminal background domains in a chart frame -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.InversePackets.DatumEstimates.TerminalBackgroundDomains
open Set Hilbert16.Blueprint Hilbert16.OneRateLayers
variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {Φ : PrimitiveFlagMap model C} {word : List (Fin a)} {chart : FlagChartExtension C}
  {U : Set (Space k)} {R : PacketRequest m n k b}

private theorem raw_frame (N : ChartFramePacket Φ word chart U)
    (l : Fin m) (sign : Bool) (α : PacketLabel m) :
    (N.core.backgroundAtlas l).raw sign α = flagFrameBackgroundRaw chart N.regular l α := by
  rw [N.backgroundAtlas_frame]
  rfl

private theorem frame_domain {g : LiftedFunction (FlagLift F) (n + k)}
    {l : Fin m} {α : PacketLabel m} {hE : FlagChartRegular chart}
    (hg : g = flagFrameBackgroundRaw chart hE l α)
    {r : g.Representative} {x : ComplexSpace (n + k)} (hx : x ∈ g.domain r) :
    complexOrdinaryPart x ∈ chart.domain := by
  cases hg
  exact hx

private theorem frame_representation {g : LiftedFunction (FlagLift F) (n + k)}
    {l : Fin m} {α : PacketLabel m} {hE : FlagChartRegular chart}
    (hg : g = flagFrameBackgroundRaw chart hE l α) (target : FlagLift F) :
    ∃ r : g.Representative, g.tag r = target ∧
      g.domain r = {x | complexOrdinaryPart x ∈ chart.domain} ∧
      g.value r = (flagFrameBackgroundRaw chart hE l α).value none := by
  cases hg
  exact ⟨target, rfl, rfl, rfl⟩

private def extendedRaw (N : ChartFramePacket Φ word chart U)
    {T : PacketTest F n b R} (base original : PacketEvaluation N.core T)
    (l : Fin m) (sign : Bool) (α : PacketLabel m) :
    LiftedEvaluation ((N.core.backgroundAtlas l).raw sign α)
      (base.backgroundRawDomain l sign α ∪ original.backgroundRawDomain l sign α) T.input where
  lift := (base.backgroundRaw l sign α).lift
  jet := fun w z => complexIndependentJet w
    ((flagFrameBackgroundRaw chart N.regular l α).value none) (T.input z)
  locally_represented := by
    intro z hz
    obtain ⟨r, htag, hdomain, hvalue⟩ :=
      frame_representation (raw_frame N l sign α) (base.backgroundRaw l sign α).lift
    refine ⟨univ, r, isOpen_univ, mem_univ z, htag, ?_⟩
    intro x hx
    have range : complexOrdinaryPart (T.input x) ∈ chart.domain := by
      rcases hx.2 with h | h
      · obtain ⟨r, _⟩ := (base.backgroundRaw l sign α).sample_representative h
        exact frame_domain (raw_frame N l sign α) r.contains
      · obtain ⟨r, _⟩ := (original.backgroundRaw l sign α).sample_representative h
        exact frame_domain (raw_frame N l sign α) r.contains
    exact ⟨hdomain.symm ▸ range, fun _ => by rw [hvalue]⟩

/-- Terminal chart backgrounds have one ordinary formula at every tag.
Their domains can include the original evaluation domains without changing
any band background domain or determination.
Source: 03-separation.tex:106–109,132–147; 04-calculus.tex:95–100,141–158. -/
def evaluation (N : ChartFramePacket Φ word chart U)
    {T : PacketTest F n b R} (base original : PacketEvaluation N.core T) :
    PacketEvaluation N.core T := by
  classical
  let D := fun l sign (α : PacketLabel m) =>
    if α.1.val = m then base.backgroundRawDomain l sign α ∪ original.backgroundRawDomain l sign α
    else base.backgroundRawDomain l sign α
  let bg := fun l sign (α : PacketLabel m) => show
      LiftedEvaluation ((N.core.backgroundAtlas l).raw sign α) (D l sign α) T.input from {
    lift := (base.backgroundRaw l sign α).lift
    jet := fun w z => if α.1.val = m then
      complexIndependentJet w ((flagFrameBackgroundRaw chart N.regular l α).value none) (T.input z)
      else (base.backgroundRaw l sign α).jet w z
    locally_represented := by
      intro z hz
      by_cases h : α.1.val = m
      · have hz' : z ∈ base.backgroundRawDomain l sign α ∪ original.backgroundRawDomain l sign α := by
          simpa only [D, h, ↓reduceIte] using hz
        simpa only [D, h, ↓reduceIte, extendedRaw] using
          (extendedRaw N base original l sign α).locally_represented z hz'
      · have hz' : z ∈ base.backgroundRawDomain l sign α := by
          simpa only [D, h, ↓reduceIte] using hz
        simpa only [D, h, ↓reduceIte] using (base.backgroundRaw l sign α).locally_represented z hz' }
  have band (j : Fin m) : ¬ j.castSucc.val = m := by have := j.isLt; simp only [Fin.val_castSucc]; omega
  refine { base with
    backgroundRawDomain := D
    backgroundRawDomain_open := fun l sign α => by
      dsimp only [D]; split_ifs
      · exact (base.backgroundRawDomain_open l sign α).union (original.backgroundRawDomain_open l sign α)
      · exact base.backgroundRawDomain_open l sign α
    backgroundRaw := bg
    backgroundRaw_lift := fun l sign j α => by
      simpa only [bg, band j, ↓reduceIte] using base.backgroundRaw_lift l sign j α
    backgroundRaw_terminal_lift := fun l sign ν => by
      simpa only [bg, PacketLabel.leaf, Fin.val_last, ↓reduceIte, extendedRaw] using
        base.backgroundRaw_terminal_lift l sign ν
    background_zero_prefix := fun l sign j => by
      simpa only [D, band j, ↓reduceIte] using base.background_zero_prefix l sign j
    background_zero_value := fun l sign j w z hz => by
      simpa only [bg, band j, ↓reduceIte] using base.background_zero_value l sign j w z hz
    requested_domains := ?_ }
  intro u hu
  cases h : u.backgroundNode with
  | none => simpa only [h] using base.requested_domains u hu
  | some l =>
    simp only [h]
    have old := base.requested_domains u hu
    simp only [h] at old
    dsimp only [D]
    split_ifs
    · exact fun guard => (old guard).trans subset_union_left
    · exact old

/-- Every atom keeps its tag and its old domain. -/
theorem metadata (N : ChartFramePacket Φ word chart U)
    {T : PacketTest F n b R} (base original : PacketEvaluation N.core T) (a : PacketAtom N.core) :
    a.domain base ⊆ a.domain (evaluation N base original) ∧
      (a.evaluation (evaluation N base original)).lift = (a.evaluation base).lift := by
  classical
  cases a with
  | backgroundRaw l sign α =>
    change (base.backgroundRawDomain l sign α ⊆
      (if α.1.val = m then base.backgroundRawDomain l sign α ∪ original.backgroundRawDomain l sign α
      else base.backgroundRawDomain l sign α)) ∧ _
    by_cases h : α.1.val = m
    · exact ⟨by simp only [h, ↓reduceIte]; exact subset_union_left, rfl⟩
    · exact ⟨by simp only [h, ↓reduceIte]; exact subset_rfl, rfl⟩
  | raw _ _ => exact ⟨subset_rfl, rfl⟩
  | background _ _ _ => exact ⟨subset_rfl, rfl⟩
  | logarithm _ _ _ => exact ⟨subset_rfl, rfl⟩
  | cutoff _ => exact ⟨subset_rfl, rfl⟩

/-- Every original terminal background sample is covered, with the selected
tag. The entire domains are restored before samples are chosen. -/
theorem coverage (N : ChartFramePacket Φ word chart U)
    {T : PacketTest F n b R} (base original : PacketEvaluation N.core T)
    (l : Fin m) (sign : Bool) (ν : Space m) :
    original.backgroundRawDomain l sign (PacketLabel.leaf m ν) ⊆
      (evaluation N base original).backgroundRawDomain l sign (PacketLabel.leaf m ν) := by
  simp only [evaluation, PacketLabel.leaf, Fin.val_last, ↓reduceIte]
  exact subset_union_right

/-- All nonterminal background evaluations and their entire jet functions
remain fixed. In particular, every sourced background object is unchanged. -/
theorem band_jet (N : ChartFramePacket Φ word chart U)
    {T : PacketTest F n b R} (base original : PacketEvaluation N.core T)
    (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val) :
    ((evaluation N base original).backgroundRaw l sign ⟨j.castSucc, α⟩).jet =
      (base.backgroundRaw l sign ⟨j.castSucc, α⟩).jet := by
  have h : ¬ j.castSucc.val = m := by have := j.isLt; simp only [Fin.val_castSucc]; omega
  simp only [evaluation, h, ↓reduceIte]

theorem band_domain (N : ChartFramePacket Φ word chart U)
    {T : PacketTest F n b R} (base original : PacketEvaluation N.core T)
    (l : Fin m) (sign : Bool) (j : Fin m) (α : Space j.val) :
    (evaluation N base original).backgroundRawDomain l sign ⟨j.castSucc, α⟩ =
      base.backgroundRawDomain l sign ⟨j.castSucc, α⟩ := by
  have h : ¬ j.castSucc.val = m := by have := j.isLt; simp only [Fin.val_castSucc]; omega
  simp only [evaluation, h, ↓reduceIte]

theorem requested_jet (N : ChartFramePacket Φ word chart U)
    {T : PacketTest F n b R} (base original : PacketEvaluation N.core T)
    {sign : Bool} {j : Fin m} {a : PacketAtom N.core} (ha : RequestedSourceObject R sign j a) :
    (a.evaluation (evaluation N base original)).jet = (a.evaluation base).jet := by
  rcases ha with ⟨_, rfl, _⟩ | ⟨_, rfl⟩ | ⟨l, α, rfl, _⟩
  · rfl
  · rfl
  · exact band_jet N base original l sign j α

theorem frames (N : ChartFramePacket Φ word chart U)
    {T : PacketTest F n b R} (base original : PacketEvaluation N.core T)
    (h : ChartFrameBackgroundEvaluation chart N.regular base) :
    ChartFrameBackgroundEvaluation chart N.regular (evaluation N base original) := by
  classical
  refine ⟨h.1, ?_⟩
  intro l sign α w z hz
  by_cases ht : α.1.val = m
  · simp only [evaluation, ht, ↓reduceIte, extendedRaw]
  · simpa only [evaluation, ht, ↓reduceIte] using h.2 l sign α w z hz

end Hilbert16.InversePackets.DatumEstimates.TerminalBackgroundDomains
