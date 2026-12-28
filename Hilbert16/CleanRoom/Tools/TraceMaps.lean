import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionRegimeMaps
/-! # The input maps of a replayed continuation

The input maps of the replayed and of the original continuation commute
with the comparisons on every admitted free regime of the replaying
chart, operation by operation and hence along the whole continuation.
Source: `04-calculus.tex:1121–1137`, `05-elimination.tex:254–262`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- An adjacent comparison followed by a later one. -/
theorem AdjacentMaps.compose {E D E₁ D₁ E' D' : Endpoint source} {p : Retention E D}
    {q : Retention E₁ D₁} {r : Retention E' D'} (maps : p.AdjacentMaps q)
    (o₁ : E.Earlier E₁) (n₁ : D.Earlier D₁) (o₂ : E₁.Earlier E') (n₂ : D₁.Earlier D')
    (later : r.AlongFree (fun x => q.project (D₁.inputAt D' n₂ x) = E₁.inputAt E' o₂ (r.project x)))
    (old : E.Earlier E') (new : D.Earlier D') :
    r.AlongFree (fun x => p.project (D.inputAt D' new x) = E.inputAt E' old (r.project x)) := by
  intro B
  have first := (maps o₁ n₁).on_earlier n₂ B
  filter_upwards [later B,r.project_admitted_free B,first] with a cmp admitted earlier free
  have inside := o₂.inside _ (admitted free)
  have retained : q.FreeAdmitted (D₁.inputAt D' n₂ (B.point a)) := by
    unfold FreeAdmitted
    rw [(cmp free).self_of_nhds]
    exact ((E₁.field.core.real_domain_product _).mp inside).2
  have cont := (n₂.analytic_input (B.point a) (B.admissible a)).continuousAt
  have eD : D.inputAt D' new = D.inputAt D₁ n₁ ∘ D₁.inputAt D' n₂ := Endpoint.inputAt_trans n₁ n₂
  have eE : E.inputAt E' old = E.inputAt E₁ o₁ ∘ E₁.inputAt E' o₂ := Endpoint.inputAt_trans o₁ o₂
  filter_upwards [cmp free,cont.tendsto.eventually (earlier retained)] with x last step
  rw [eD,eE,Function.comp_apply,Function.comp_apply,step,last]

/-- The input maps commute along a whole replayed continuation. -/
theorem Trace.maps {E D E' D' : Endpoint source} {p : Retention E D} {r : Retention E' D'}
    {is js : List Instruction} (h : p.Trace r is js) (old : E.Earlier E') (new : D.Earlier D') :
    r.AlongFree (fun x => p.project (D.inputAt D' new x) = E.inputAt E' old (r.project x)) := by
  induction h with
  | nil p =>
    intro B
    refine Eventually.of_forall fun _ _ => Eventually.of_forall fun x => ?_
    rw [Endpoint.inputAt_refl,Endpoint.inputAt_refl]
    rfl
  | cons actual _ record rest ih =>
    obtain ⟨o₂,n₂⟩ := rest.earlier
    exact AdjacentMaps.compose record.2.2.2.2.2.2 actual.earlier record.2.1.earlier o₂ n₂
      (ih o₂ n₂) old new
  | selected actual _ _ _ _ maps rest ih =>
    obtain ⟨o₂,n₂⟩ := rest.earlier
    exact AdjacentMaps.compose maps (Or.inl rfl) actual.earlier o₂ n₂ (ih o₂ n₂) old new

#print axioms Trace.maps

end Hilbert16.CleanRoom.Retention
