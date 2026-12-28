import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixBuild
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.WidthPowerTransfer
/-! # The common prefix profile at a smaller controlling width -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {C : Segment X I E} {D : PrefixData I} {ρ η : ℕ → ℝ} {order N : ℕ}

/-- The shape and ordering of the fixed profile are independent of
its estimates at the controlling width. -/
def PrefixData.weakenWidth (D : PrefixData I) (N : ℕ) : PrefixData I :=
  {D with
    powers := fun j => (D.powers j).weakenWidth N
    trial := fun j => N * D.trial j
    graphDerivative := fun j l => N * D.graphDerivative j l
    regularInverse := fun j => N * D.regularInverse j}

theorem Segment.Completed.weakenWidth {j : ℕ}
    (h : C.Completed j ρ order D)
    (floor : ∀ᶠ a in atTop, 0 < C.hitScale η a ∧ 0 < C.hitScale ρ a ∧
      (C.hitScale η a)^N ≤ C.hitScale ρ a) :
    C.Completed j η order (D.weakenWidth N) := by
  obtain ⟨B,tail,ret,clock,changes,hit,e,r,L,assemble,records,exogenous,bounds⟩ := h
  exact ⟨B,tail,ret,clock,changes,hit,e,r,L,assemble,records,exogenous,bounds.weakenWidth floor⟩

theorem Segment.GeneratorsAt.weakenWidth {Z : Endpoint source}
    (h : C.GeneratorsAt Z ρ D)
    (floor : ∀ᶠ a in atTop, 0 < C.hitScale η a ∧
      (C.hitScale η a)^N ≤ C.hitScale ρ a) :
    C.GeneratorsAt Z η (D.weakenWidth N) := by
  obtain ⟨tail,same,test⟩ := h
  refine ⟨tail,same,fun γ hγ => ?_⟩
  obtain ⟨M,near⟩ := test γ hγ
  refine ⟨N*M,?_⟩
  filter_upwards [near,floor] with a ha hf
  have cmp : (C.hitScale η a)^(N*M) ≤ (C.hitScale ρ a)^M := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_pos hf.1 N).le hf.2 M
  exact ⟨cmp.trans ha.1,cmp.trans ha.2⟩

theorem Segment.generatorRoom.weakenWidth
    (h : C.generatorRoom ρ order D)
    (floor : ∀ᶠ a in atTop, 0 < C.hitScale η a ∧ C.hitScale η a ≤ 1 ∧
      0 < C.hitScale ρ a ∧ C.hitScale ρ a ≤ 1 ∧
      (C.hitScale η a)^N ≤ C.hitScale ρ a) :
    C.generatorRoom η order (D.weakenWidth N) := by
  intro γ hγ
  obtain ⟨c,K,hc,hK,M,near⟩ := h γ hγ
  let B : ℝ := max 1 (N : ℝ)
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨c,K*B^M,hc,mul_pos hK (pow_pos hB _),M,?_⟩
  filter_upwards [near,floor] with a ha hf
  obtain ⟨pη,sη,pρ,sρ,le⟩ := hf
  have cmp : (C.hitScale η a)^(N*(D.powers 0).availableSource) ≤
      (C.hitScale ρ a)^(D.powers 0).availableSource := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_pos pη N).le le _
  have log := Real.log_le_log (pow_pos pη N) le
  rw [Real.log_pow] at log
  have logabs : |Real.log (C.hitScale ρ a)| ≤ (N : ℝ) * |Real.log (C.hitScale η a)| := by
    rw [abs_of_nonpos (Real.log_nonpos pρ.le sρ),
      abs_of_nonpos (Real.log_nonpos pη.le sη),mul_neg]
    exact neg_le_neg log
  have cost : 1 + |Real.log (C.hitScale ρ a)| ≤
      B * (1 + |Real.log (C.hitScale η a)|) := calc
    _ ≤ 1 + (N : ℝ) * |Real.log (C.hitScale η a)| := add_le_add_right logabs _
    _ ≤ B + B * |Real.log (C.hitScale η a)| := add_le_add
      (le_max_left _ _) (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
    _ = _ := by ring
  dsimp only at ha ⊢
  intro x hx
  have belongs : x ∈ C.boxAt I (C.atStart (E.anchors.point a))
      (c * (C.hitScale ρ a)^(D.powers 0).availableSource) :=
    ⟨hx.1.trans_le (mul_le_mul_of_nonneg_left cmp hc.le),hx.2⟩
  obtain ⟨domain,osc,jets⟩ := ha x belongs
  refine ⟨domain,osc,fun j hj horder => (jets j hj horder).trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) cost M) hK.le

/-- All chronological prefix tests use the same changed powers.
The interior and trial estimates follow from the completed
layouts on the same history and the generator room. -/
theorem PrefixInvariant.weakenWidth
    (h : PrefixInvariant C D ρ order)
    (floor : ∀ᶠ a in atTop, 0 < C.hitScale η a ∧ C.hitScale η a ≤ 1 ∧
      0 < C.hitScale ρ a ∧ C.hitScale ρ a ≤ 1 ∧
      (C.hitScale η a)^N ≤ C.hitScale ρ a) :
    PrefixInvariant C (D.weakenWidth N) η order := by
  obtain ⟨agree,full,initial,done,inside⟩ := h
  have last := (done C.changes.length le_rfl).2
  have final : C.GeneratorsAt E ρ D := by
    -- The last completed stage is the endpoint of the history.
    simpa only [Segment.stage_last] using last
  refine PrefixInvariant.of_completed (floor.mono fun _ h => ⟨h.1,h.2.1⟩)
    agree full (initial.weakenWidth floor)
    (final.weakenWidth (floor.mono fun _ h => ⟨h.1,h.2.2.2.2⟩)) ?_
  intro j hj
  exact (done j hj).1.weakenWidth (floor.mono fun _ h => ⟨h.1,h.2.2.1,h.2.2.2.2⟩)

/-- Conditioning transfers at the actual hits, preserving all
ordered structural and layout data. -/
theorem Layout.Controlled.weakenWidth {L : Layout C e r}
    (h : L.Controlled D ρ order none)
    (floor : ∀ᶠ a in atTop, 0 < η a ∧ η a ≤ 1 ∧ 0 < ρ a ∧ ρ a ≤ 1 ∧ η a^N ≤ ρ a) :
    L.Controlled (D.weakenWidth N) η order none := by
  have onHit := (Endpoint.indexAt_strictMono C.earlier).tendsto_atTop.eventually floor
  obtain ⟨hit,prefixes,records,extra,bounds⟩ := h
  exact ⟨hit,prefixes.weakenWidth onHit,records,extra,
    bounds.weakenWidth (onHit.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2⟩)⟩

#print axioms Segment.Completed.weakenWidth
#print axioms Segment.GeneratorsAt.weakenWidth
#print axioms Segment.generatorRoom.weakenWidth
#print axioms PrefixInvariant.weakenWidth
#print axioms Layout.Controlled.weakenWidth

end Hilbert16.CleanRoom
