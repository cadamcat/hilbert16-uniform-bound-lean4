import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PromotionThreshold
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedLiftParent
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedPhysicalCenter
import Hilbert16.CleanRoom.Tools.ClosedSectionParent
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ClosedTables
import Hilbert16.CleanRoom.Tools.MemberSectionParents
import Hilbert16.CleanRoom.Tools.OutputNear
import Hilbert16.CleanRoom.Tools.PhysicalAxisSelectedExit
import Hilbert16.CleanRoom.Tools.ProjectedPhysicalCenter
import Hilbert16.CleanRoom.Tools.RealizationSelectTail
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.StageStart
import Hilbert16.CleanRoom.Tools.StartRoomWith
import Hilbert16.CleanRoom.Tools.UnboundedClosedMember
import Hilbert16.CleanRoom.Tools.UnboundedResponse
import Hilbert16.CleanRoom.Tools.VisibleChart
/-! # The closed members of the visible center at unbounded ratio

The block of the members is the visible response of the center, with its start
normalized to a section followed by selections. Such a start ends with a
restriction followed only by selections, so a strict closed realization of it
pairs the parents before the center sections whenever its chart does too, as
for a block which retests the stages of the center. A member selected along the
hits of the normalized response is selected along the hits of the response.
Source: `05-elimination.tex:233–262,383–401,818–834`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A section followed by selections ends with a restriction followed only by
selections. -/
theorem Instruction.SelectTail.of_section {U K : Endpoint source} (sec : SectionOf U K)
    (sels : List Instruction) (only : ∀ i ∈ sels, i = .select) :
    Instruction.SelectTail (K.instructions ++ sels) :=
  ⟨U.instructions, sels, K.n, by rw [sec.2.2.2.2], only⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- A block on a strict closed start without quiet stores whose start ends with a
restriction followed only by selections, followed by a strict closed realization
whose chart does too, pairs the parents before the center sections. -/
theorem Retention.compose_sectionParents_of_tail (solved : SolvedRoomCofinal source)
    {Z I V J : Endpoint source} {B : Segment Z I V}
    (closed : B.retention.Closed B.clock) (quiet : B.retention.NoQuietStores)
    (tailI : Instruction.SelectTail I.instructions)
    (p : Retention I J) {c : ℕ → ℕ} (through : p.ClosedThrough c true)
    (tailJ : Instruction.SelectTail I.instructions → Instruction.SelectTail J.instructions) :
    (B.retention.compose p).SectionParents (B.clock ∘ c) := by
  intro W J₀ sect pick tail steps only
  have pclosed : p.Closed c := through.closed
  have count : I.d = J.d := through.2.2 rfl
  have comp : (B.retention.compose p).Closed (B.clock ∘ c) :=
    Retention.Closed.compose_closed solved closed pclosed
  have compQuiet : (B.retention.compose p).NoQuietStores :=
    Retention.NoQuietStores.compose quiet (p.noQuietStores_of_count count) pclosed
  obtain ⟨U,K,before,q,t,sec,qclosed,ins,_,names,pos,clock,_,rest,restSteps,restFront⟩ :=
    comp.parent_before_section compQuiet sect pick tail steps only
  have restSel : ∀ i ∈ rest, i = .select :=
    (tailJ tailI).rest_selects (pre := U.instructions) (l := K.n) (by rw [restSteps, sec.2.2.2.2]) restFront
  exact ⟨U,K,before,q,t,sec,qclosed.sameStage,qclosed,names,ins,pos,clock,rest,restSteps,restSel⟩

namespace InductionCases

/-- A member selected along a selection of the hits is selected along the hits. -/
theorem ClosedUnboundedMember.of_selection {X Z : Endpoint source} {i : Fin (X.d+1)} {r : ℕ}
    {j : Fin (Z.d+1)} {l : ℕ} {clock : ℕ → ℕ} {w : ℕ → ℝ} {hits hits' σ : ℕ → ℕ}
    (hσ : StrictMono σ) (eq : hits = hits' ∘ σ) (h : ClosedUnboundedMember X i r Z j l clock w hits) :
    ClosedUnboundedMember X i r Z j l clock w hits' := by
  obtain ⟨H, axis, ⟨v, hv, sel⟩, rest⟩ := h
  exact ⟨H, axis, ⟨σ ∘ v, hσ.comp hv, by rw [sel, eq]; rfl⟩, rest⟩

/-- At unbounded ratio the leading size of the response is small against the
power of the transverse value. Source: `05-elimination.tex:818–834`. -/
theorem unboundedRatio_leading_small {Z I E : Endpoint source} {C : Segment Z I E} {hits : C.Hits}
    {j : Fin (Z.d+1)} {l : ℕ} {w : ℕ → ℝ}
    {nz : ¬ (E.slots (C.outputSlot j hits.slots)).core.tree.array.IsZero} (hl : 0 < l)
    (h : UnboundedRatio C hits j l w nz) :
    Tendsto (fun a => E.leadingSize (C.outputSlot j hits.slots) nz a / |w (C.index a)| ^ (2*l))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have Kpos : (0 : ℝ) < 1/ε + 1 := by positivity
  obtain ⟨N, hN⟩ := (h (1/ε + 1) Kpos).exists_forall_of_atTop
  refine ⟨N, fun a ha => ?_⟩
  have key := hN a ha
  have Lpos : 0 < E.leadingSize (C.outputSlot j hits.slots) nz a := Real.exp_pos _
  have n2 : 2*l ≠ 0 := by omega
  have root : (E.leadingSize (C.outputSlot j hits.slots) nz a ^ (1 / (2 * (l : ℝ)))) ^ (2*l) =
      E.leadingSize (C.outputSlot j hits.slots) nz a := by
    rw [show (1 / (2 * (l : ℝ))) = ((2*l : ℕ) : ℝ)⁻¹ by push_cast; ring]
    exact Real.rpow_inv_natCast_pow Lpos.le n2
  have rpos : 0 < E.leadingSize (C.outputSlot j hits.slots) nz a ^ (1 / (2 * (l : ℝ))) :=
    Real.rpow_pos_of_pos Lpos _
  have wpos : 0 < |w (C.index a)| := lt_trans (mul_pos Kpos rpos) key
  have powLt := pow_lt_pow_left₀ key (mul_pos Kpos rpos).le n2
  rw [mul_pow, root] at powLt
  have K1 : 1 ≤ 1/ε + 1 := by have := one_div_pos.mpr hε; linarith
  have Kle : 1/ε + 1 ≤ (1/ε + 1) ^ (2*l) := le_self_pow₀ K1 n2
  have big : 1 < ε * (1/ε + 1) ^ (2*l) := by
    have e1 : ε * (1/ε + 1) = 1 + ε := by field_simp
    nlinarith
  rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos Lpos (pow_pos wpos _)), div_lt_iff₀ (pow_pos wpos _)]
  calc E.leadingSize (C.outputSlot j hits.slots) nz a
      < E.leadingSize (C.outputSlot j hits.slots) nz a * (ε * (1/ε + 1) ^ (2*l)) :=
        lt_mul_of_one_lt_right Lpos big
    _ = ε * ((1/ε + 1) ^ (2*l) * E.leadingSize (C.outputSlot j hits.slots) nz a) := by ring
    _ < ε * |w (C.index a)| ^ (2*l) := mul_lt_mul_of_pos_left powLt hε

end InductionCases

#print axioms Instruction.SelectTail.of_section
#print axioms Retention.compose_sectionParents_of_tail
#print axioms InductionCases.ClosedUnboundedMember.of_selection
#print axioms InductionCases.unboundedRatio_leading_small

end Hilbert16.CleanRoom
