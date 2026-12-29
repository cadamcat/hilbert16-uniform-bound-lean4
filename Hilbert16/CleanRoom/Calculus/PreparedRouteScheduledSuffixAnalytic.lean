import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
/-! # The real analytic suffix maps of the prepared history -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {Tag₀ Tag : Type} {m₀ k₀ n₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n} {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

private theorem prepared_position_analytic_append {N : ℕ} {E : ScheduledPreparedEndpoint source}
    (before : ∀ p ∈ E.path, AnalyticOnNhd ℝ p.input E.field.core.realDomain)
    {step : Instruction} {f : Space N → Space (E.n + E.k)} {s : ℕ → ℕ} {strict : StrictMono s}
    {room : Set (Space N)} (admitted : MapsTo f room E.field.core.realDomain)
    (analytic : AnalyticOnNhd ℝ f room) :
    ∀ p ∈ ScheduledPreparedPosition.append E E.path step f s strict, AnalyticOnNhd ℝ p.input room := by
  intro p contains x hx
  unfold ScheduledPreparedPosition.append at contains
  rcases List.mem_append.mp contains with earlier | current
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp earlier
    exact (before q hq (f x) (admitted hx)).comp (analytic x hx)
  · obtain rfl := List.mem_singleton.mp current
    exact analytic x hx

/-- Each suffix reads its own analytic map on the actual prepared real
room. Source: `04-calculus.tex:1121–1135`; `05-elimination.tex:48–58,254–269,319–332,710–728`. -/
theorem ScheduledPreparedChain.position_analytic {free : Fin k₀ ↪o Fin k}
    (H : ScheduledPreparedChain source free Y B) :
    ∀ p ∈ H.path, AnalyticOnNhd ℝ p.input (Y 0).core.realDomain := by
  induction H with
  | start | startRetested =>
    intro p hp
    simp [ScheduledPreparedChain.path] at hp
  | absorb H _ _ read _ ih =>
    exact prepared_position_analytic_append (E := H.endpoint) ih
      (fun _ hx => read.storedMap.admissible _ hx) read.storedMap.analytic
  | move H _ step ih =>
    exact prepared_position_analytic_append (E := H.endpoint) ih
      (fun _ hx => (step.scalarMap 0).admissible _ hx) (step.scalarMap 0).analytic
  | narrow H _ _ prepared cut ih =>
    exact prepared_position_analytic_append (E := H.endpoint) ih
      (fun _ hx => (cut.scheduledScalarMap prepared).admissible _ hx) (cut.scheduledScalarMap prepared).analytic
  | implicit H _ _ _ step ih =>
    exact prepared_position_analytic_append (E := H.endpoint) ih
      (fun _ hx => (step.scalarMap 0).admissible _ hx) (step.scalarMap 0).analytic
  | adjust H _ _ _ _ ih =>
    exact prepared_position_analytic_append (E := H.endpoint) ih
      (fun _ hx => hx) (fun _ _ => analyticAt_id)
  | subsequence H _ _ ih =>
    exact prepared_position_analytic_append (E := H.endpoint) ih
      (fun _ hx => hx) (fun _ _ => analyticAt_id)

theorem ScheduledPreparedEndpoint.position_analytic (E : ScheduledPreparedEndpoint source)
    {p : ScheduledPreparedPosition source (E.n + E.k)} (hp : p ∈ E.path) :
    AnalyticOnNhd ℝ p.input E.field.core.realDomain :=
  E.chain.position_analytic p hp

end Hilbert16.CleanRoom
