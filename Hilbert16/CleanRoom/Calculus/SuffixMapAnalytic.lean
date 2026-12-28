import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.MapProperties
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Transport
/-! # Analyticity of the actual maps to earlier chart positions -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag₀ Tag : Type} {m₀ k₀ m k n₀ n d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n} {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

private theorem position_analytic_append {N : ℕ} {E : Endpoint source}
    (before : ∀ p ∈ E.path, AnalyticOnNhd ℝ p.input E.field.core.realDomain)
    (step : Instruction) (f : Space N → Space (E.n + E.k)) (s : ℕ → ℕ)
    (room : Set (Space N)) (admitted : MapsTo f room E.field.core.realDomain)
    (analytic : AnalyticOnNhd ℝ f room) :
    ∀ p ∈ Position.append E E.path step f s, AnalyticOnNhd ℝ p.input room := by
  intro p contains x hx
  unfold Position.append at contains
  rcases List.mem_append.mp contains with earlier | current
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp earlier
    exact (before q hq (f x) (admitted hx)).comp (analytic x hx)
  · have eq := List.mem_singleton.mp current
    subst p
    exact analytic x hx

/-- Each suffix map in the constructed chronology is analytic on
the actual real room of the endpoint. The regular operations use the
same calculated maps and the same admitted rooms as their history.
Source: `04-calculus.tex:1121–1135`, `05-elimination.tex:48–58,254–269,319–332,710–728`. -/
theorem StageChain.position_analytic {free : Fin k₀ ↪o Fin k}
    (H : StageChain source free Y B) :
    ∀ p ∈ H.path, AnalyticOnNhd ℝ p.input (Y 0).core.realDomain := by
  induction H with
  | start O same =>
    intro p hp
    simp [StageChain.path] at hp
  | @absorb _ _ _ _ Y B H ready f _ ok pos can ih =>
    exact position_analytic_append (E := H.endpoint) ih (.absorb f) id
      (fun a => a + (Stage.store_tail Y B f ok ready can).choose) _
      (Stage.store_restriction Y B f ok ready can).real_subset
      (fun _ _ => analyticAt_id)
  | @move _ _ _ _ _ _ Y B H M ok _ ih =>
    exact position_analytic_append (E := H.endpoint) ih M.instruction (M.input k) id _
      (fun _ hx => (M.actual Y ok 0 hx).1) (fun x _ => M.analytic x)
  | @implicit _ _ _ _ b u Y B H indices ready reg ok seq _ _ ih =>
    let J := (Stage.solveWithRaws Y B indices ready reg).get ok
    exact position_analytic_append (E := H.endpoint) ih (.solve b u indices) J.input seq _
      (fun _ hx => (J.actual 0 hx).1) (fun _ hx => J.analytic hx)
  | adjust H _ _ _ _ ih =>
    exact position_analytic_append (E := H.endpoint) ih .adjust id id _
      (fun _ hx => hx) (fun _ _ => analyticAt_id)
  | narrow H U W h _ ih =>
    exact position_analytic_append (E := H.endpoint) ih (.narrow U W) id id _
      (fun _ hx => (h.choose 0).2.2.2 hx) (fun _ _ => analyticAt_id)
  | subsequence H seq _ ih =>
    exact position_analytic_append (E := H.endpoint) ih .select id seq _
      (fun _ hx => hx) (fun _ _ => analyticAt_id)

/-- An actual earlier position has its analytic suffix map on the
endpoint's room. Source: `04-calculus.tex:1121–1135`,
`05-elimination.tex:256–262`. -/
theorem Endpoint.position_analytic (E : Endpoint source) {p : Position source (E.n + E.k)}
    (hp : p ∈ E.path) : AnalyticOnNhd ℝ p.input E.field.core.realDomain :=
  E.history.chain.position_analytic p hp

#print axioms StageChain.position_analytic
#print axioms Endpoint.position_analytic

end Hilbert16.CleanRoom
