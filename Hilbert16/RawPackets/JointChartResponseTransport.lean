import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.JointFrameCore
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Transfers
set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {β : Type} [Fintype β] {core : PacketCore Tag F n b}
  {member : β → PacketCore Tag F n b}
  {W : PacketRequest m n k b} {O : OrdinaryRoom n b} {w : ℝ} {ι : Type}
  {A : ControlledPacketTests F b (reroom W O w) ι}
  {seed : ∀ i, PacketFlagEvaluation (jointFrameCore core member) (A.test i)}

/-- Carry a supplied response to the joint core and the smaller ordinary room.
Its family, evaluations, bounds and forward ray come from that response.
Source: `03-separation.tex:91–112`; `04-calculus.tex:46–77,90–158`. -/
def jointResponseOfSupplied (hl : O.larger ⊆ W.ordinary.larger)
    (response : FlagPacketResponse (reroomFamilyDown A hl)
      (fun i => flagEvalOfJoint (reroomFlagEvalDown hl (seed i)))) :
    FlagPacketResponse A seed := by
  have hdom : ∀ i sign j z, z ∈ ((response.family.test i).geometry.room sign j).domain →
      z ∈ (response.family.test i).ordinary.domain ∧
        (response.family.test i).ordinary.value z ∈ O.larger := by
    intro i sign j z hz
    have hzA := (A.test i).room_ordinary_range (response.domain_subset i sign j hz)
    refine ⟨((response.family.test i).room_ordinary_range hz).1, ?_⟩
    have hval : (response.family.test i).ordinary.value = (A.test i).ordinary.value :=
      (response.same_inputs i).2.2.2.2.2.symm
    rw [hval]
    exact hzA.2
  have hsw : ∀ i, max W.minimumSideWeight w ≤
      (response.family.test i).geometry.sideWeight := by
    intro i
    rw [response.side_weight i]
    exact (A.test i).side_weight_guard
  exact {
    family := reroomFamilyUp response.family hdom hsw
    evaluation := fun i => evalToJoint (reroomEvalUp (hdom i) (hsw i) (response.evaluation i))
    bounds := diffBoundsToJoint (reroomDiffBoundsUp hdom hsw response.bounds)
    same_inputs := response.same_inputs
    domain_subset := response.domain_subset
    side_weight := response.side_weight
    side_power := response.side_power
    epsilon := response.epsilon
    contours := response.contours
    side_defining := response.side_defining
    cutoff_overlap := response.cutoff_overlap
    seed_coverage := response.seed_coverage
    threshold := response.threshold
    threshold_expressions := response.threshold_expressions
    retained_threshold_expressions := response.retained_threshold_expressions
    family_threshold_expressions := response.family_threshold_expressions
    family_ready := response.family_ready
    family_logarithm := response.family_logarithm
    full_forward_ray := response.full_forward_ray
    lifts := response.lifts }

/-- The carried response keeps the angles and good contours its supplied response keeps: the geometry is carried
unchanged. Source: `03-separation.tex:1211–1218`; `04-calculus.tex:528–537`. -/
theorem jointResponseOfSupplied_keepsJoins (hl : O.larger ⊆ W.ordinary.larger)
    (response : FlagPacketResponse (reroomFamilyDown A hl)
      (fun i => flagEvalOfJoint (reroomFlagEvalDown hl (seed i))))
    (h : response.KeepsJoins) : (jointResponseOfSupplied hl response).KeepsJoins :=
  ⟨fun i j => h.1 i j, fun i sign j u hf hA => h.2 i sign j u hf hA⟩

variable {Cr : RealFlagCoordinates F n b} {E : FlagChartExtension Cr}

/-- Transport the planned bounds and common chart witnesses of the supplied
response, including every member evaluation at its original lifts. The common
threshold is retained and the family is not restricted again.
Source: `03-separation.tex:91–112`; `04-calculus.tex:46–77,90–158`. -/
theorem jointChartResponseOfSupplied_spec
    {core : PacketCore (FlagLift F) F n b}
    {member : β → PacketCore (FlagLift F) F n b}
    {R : PacketRequest m n k b} (P : PlannedPacketRequest core R)
    {O : OrdinaryRoom n b} {w : ℝ}
    (hs : O.smaller ⊆ P.working.ordinary.smaller)
    (hl : O.larger ⊆ P.working.ordinary.larger)
    {ι : Type} {A : ControlledPacketTests F b (reroom P.working O w) ι}
    {seed : ∀ i, PacketFlagEvaluation (jointFrameCore core member) (A.test i)}
    (response : FlagPacketResponse (reroomFamilyDown A hl)
      (fun i => flagEvalOfJoint (reroomFlagEvalDown hl (seed i))))
    (htransition : ∀ t ht, (response.bounds.transition t ht).truncation = P.truncation t ht)
    (hbackground : ∀ l sign j t ht hmt,
      (response.bounds.background_transition l sign j t ht hmt).truncation =
        P.backgroundTruncation l sign j t ht hmt)
    (g : PacketRequest m n k b → ℝ)
    (hgrowth : ∀ L : PacketRequest m n k b, L.GrowthExtension R →
      PacketLabelGrowth response.family response.evaluation L (g L))
    (hE : FlagChartRegular E)
    (hrooms : ∀ i, ChartTestRooms E (response.family.test i))
    (hcontext : ∀ i, ChartFrameBackgroundEvaluation E hE (response.evaluation i))
    (H : RateThreshold m)
    (hcoverage : ∀ c i, ChartRawCovered (member c).toPacketAtlas (response.family.test i) H)
    (hready : ∀ i sign j z, z ∈ ((response.family.test i).geometry.room sign j).domain →
      H.Ready (response.family.test i).path z.re)
    (hmembers : ∀ c, ∃ evaluation : ∀ i, PacketEvaluation (member c) (response.family.test i),
      (∀ i, ChartFrameBackgroundEvaluation E hE (evaluation i)) ∧
        ∀ i sign j, (evaluation i).lift sign j = (response.evaluation i).lift sign j) :
    let result := jointResponseOfSupplied hl response
    (∀ t ht, (result.bounds.transition t ht).truncation =
      (roomPlan core member R P O hs hl w).truncation t ht) ∧
    (∀ l sign j t ht hmt, (result.bounds.background_transition l sign j t ht hmt).truncation =
      (roomPlan core member R P O hs hl w).backgroundTruncation l sign j t ht hmt) ∧
    (∀ L : PacketRequest m n k b, L.GrowthExtension R →
      PacketLabelGrowth result.family result.evaluation L (g L)) ∧
    (∀ i, ChartTestRooms E (result.family.test i)) ∧
    (∀ i, ChartFrameBackgroundEvaluation E hE (result.evaluation i)) ∧
    (∀ c i, ChartRawCovered (member c).toPacketAtlas (result.family.test i) H) ∧
    (∀ i sign j z, z ∈ ((result.family.test i).geometry.room sign j).domain →
      H.Ready (result.family.test i).path z.re) ∧
    (∀ i, HEq (evalOfJoint (reroomEvalDown hl (result.evaluation i))) (response.evaluation i)) ∧
    ∀ c, ∃ evaluation : ∀ i, PacketEvaluation (member c) (result.family.test i),
      (∀ i, ChartFrameBackgroundEvaluation E hE (evaluation i)) ∧
        ∀ i sign j, (evaluation i).lift sign j = (result.evaluation i).lift sign j := by
  dsimp only
  refine ⟨htransition, hbackground, ?_, hrooms, hcontext, hcoverage, hready, ?_, ?_⟩
  · intro L hL
    exact labelGrowthToJoint (reroomLabelGrowthUp _ _ (hgrowth L hL))
  · intro i
    rfl
  · intro c
    obtain ⟨evaluation, hbg, hlift⟩ := hmembers c
    exact ⟨fun i => { evaluation i with }, hbg, hlift⟩

end Hilbert16.RawPackets
