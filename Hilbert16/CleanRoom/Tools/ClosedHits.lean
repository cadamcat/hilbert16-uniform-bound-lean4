import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.PrefixInput
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CompletedPullbackRegimes
import Hilbert16.CleanRoom.Tools.ComposedStartClosed
import Hilbert16.CleanRoom.Tools.VisibleChart
/-! # The hits of a calculation on a closed start

A completed calculation whose start is closed hits the original chart with the
original root maps: the start compares its charts near every late point of every
regime, and the images of the final anchors form a regime of the start chart
along a subsequence of every subsequence.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:35–48,383–400,618–649`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A closed start matches its charts along the regimes and keeps the root clock. -/
theorem Retention.Closed.matches_index {X I : Endpoint source} {p : Retention X I} {s : ℕ → ℕ}
    (h : p.Closed s) : p.MatchesAlongFree ∧ ∀ᶠ a in atTop, I.index a = X.index (s a) := by
  cases h with
  | unchanged _ => exact ⟨Retention.identity_matchesAlongFree _, Eventually.of_forall fun _ => rfl⟩
  | stage here _ => exact ⟨here.2.2.1, here.1.2.2.1⟩

set_option backward.isDefEq.respectTransparency false in
/-- A completed calculation on a closed start hits the original chart with the
original root maps. Source: `04-calculus.tex:1107–1137`,
`05-elimination.tex:35–48,383–400,618–649`. -/
theorem Segment.hitsOf_of_closed {X I E : Endpoint source} (C : Segment X I E) (hits : C.Hits)
    (cl : C.retention.Closed C.clock) : E.HitsOf X C.input C.index := by
  obtain ⟨compared, clockIdx⟩ := cl.matches_index
  refine ⟨hits.strict, hits.exact_hit, ?_⟩
  have idx : ∀ᶠ a in atTop, E.index a = X.index (C.index a) := by
    filter_upwards [(Endpoint.indexAt_strictMono C.earlier).tendsto_atTop.eventually clockIdx] with a ha
    rw [C.earlier.index_eq]
    exact ha
  have le : I.path.length ≤ E.path.length := by
    have eq := congrArg List.length C.earlier.instructions_eq
    simp [Endpoint.instructions, List.length_take] at eq
    omega
  have input : ∀ᶠ a in atTop, E.input (E.anchors.point a) = X.input (X.anchors.point (C.index a)) := by
    apply eventually_of_subseq
    intro φ hφ
    obtain ⟨t, _, regs⟩ := E.common_pullback_regimes (reindex E.anchors φ hφ)
    have transport {D : Endpoint source} (eq : D = I) (hD : D.Earlier E)
        (R : RegimeAt D.field.core (D.inputAt E hD ∘ (reindex E.anchors φ hφ).point ∘ t)) :
        RegimeAt I.field.core (I.inputAt E C.earlier ∘ (reindex E.anchors φ hφ).point ∘ t) := by
      subst D
      exact R
    obtain ⟨V, hV⟩ := transport C.earlier.atStep_length (E.atStep_earlier _) (regs _ le)
    refine ⟨t, ?_⟩
    filter_upwards [compared V] with c hc
    have point : V.point c = C.atStart (E.anchors.point (φ (t c))) := congrFun hV c
    have hit : C.retention.project (V.point c) = X.anchors.point (C.index (φ (t c))) := by
      rw [point]
      exact hits.exact_hit _
    have adm : C.retention.FreeAdmitted (V.point c) := by
      unfold Retention.FreeAdmitted
      rw [hit]
      exact ((X.field.core.real_domain_product _).mp (X.anchors.admissible _)).2
    have near := (hc adm).self_of_nhds
    rw [C.earlier.input_eq, Function.comp_apply]
    change I.input (C.atStart (E.anchors.point (φ (t c)))) = _
    rw [← point, near.2.2.1, hit]
  filter_upwards [input, idx] with a h₁ h₂
  exact ⟨h₁, h₂⟩

#print axioms Retention.Closed.matches_index
#print axioms Segment.hitsOf_of_closed

end Hilbert16.CleanRoom
