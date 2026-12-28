import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.CallSites
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Transport
/-! # Ordinary rooms of all analytic calls in the calculation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag₀ Tag : Type} {m₀ k₀ n₀ m k n d N : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n} {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

namespace Position

def ValidStores (ps : List (Position source N)) : Prop :=
  ∀ p ∈ ps, ∀ f : PacketFormula (p.before.d+1) p.before.n p.before.m p.before.k,
    p.instruction = .absorb f →
      Stage.wellFormed p.before.slots p.before.anchors f ∧ (p.before.history.packet f).isSome

theorem ValidStores.append {E : Endpoint source}
    (h : ValidStores E.path) (i : Instruction)
    (g : Space N → Space (E.n + E.k)) (s : ℕ → ℕ)
    (last : ∀ f : PacketFormula (E.d+1) E.n E.m E.k, i = .absorb f →
      Stage.wellFormed E.slots E.anchors f ∧ (E.history.packet f).isSome) :
    ValidStores (Position.append E E.path i g s) := by
  intro p hp
  rcases List.mem_append.mp hp with old | fresh
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp old
    exact h q hq
  · obtain rfl := List.mem_singleton.mp fresh
    exact last

end Position

/-- Each formula really was computed before the next change of
ordinary coordinates or room. Its argument sites are read with
the independent inputs of that earlier stage.
Source: `05-elimination.tex:48–58,254–269,319–328,474–493`. -/
theorem StageChain.valid_stores {free : Fin k₀ ↪o Fin k} (H : StageChain source free Y B) :
    Position.ValidStores H.path := by
  induction H with
  | start _ _ => intro p hp; simp [path] at hp
  | @absorb _ _ _ _ Y B H r f adm ok _ can ih =>
    refine Position.ValidStores.append (E := H.endpoint) ih (.absorb f) id
      (fun a => a + (Stage.store_tail Y B f ok r can).choose) ?_
    intro g eq
    have same : f = g := by cases eq; rfl
    subst g
    exact ⟨adm,ok⟩
  | move H M _ _ ih =>
    refine Position.ValidStores.append (E := H.endpoint) ih M.instruction (M.input k) id ?_
    intro f eq
    cases M <;> cases eq
  | @implicit _ _ _ _ b u Y B H idx r reg ok s _ _ ih =>
    exact Position.ValidStores.append (E := H.endpoint) ih (.solve b u idx)
      ((Stage.solveWithRaws Y B idx r reg).get ok).input s (by intro f eq; cases eq)
  | adjust H _ _ _ _ ih =>
    exact Position.ValidStores.append (E := H.endpoint) ih .adjust id id (by intro f eq; cases eq)
  | narrow H U W _ _ ih =>
    exact Position.ValidStores.append (E := H.endpoint) ih (.narrow U W) id id (by intro f eq; cases eq)
  | subsequence H s _ ih =>
    exact Position.ValidStores.append (E := H.endpoint) ih .select id s (by intro f eq; cases eq)

/-- The profile claims at every analytic site of a reached chart. -/
def Endpoint.AdmittedSites (E : Endpoint source) : Prop :=
  ∀ (p : Position source (E.n + E.k)), p ∈ E.path →
    ∀ site ∈ p.sites, site.profile.isSome ∧ site.ordinaryRoom

theorem Endpoint.admitted_sites_of_calculus (calculus : Packages.FormulaPacketClosure source)
    (E : Endpoint source) (p : Position source (E.n + E.k))
    (hp : p ∈ E.path) (site : AnalyticSite source) (hs : site ∈ p.sites) :
    site.profile.isSome ∧ site.ordinaryRoom := by
  unfold Position.sites at hs
  split at hs
  · rename_i h
    obtain ⟨op,uses,rfl⟩ := List.mem_map.mp hs
    obtain ⟨adm, _⟩ := E.history.chain.valid_stores p hp h.choose h.choose_spec
    exact p.before.admits_calls_of_calculus calculus _ adm op uses
  · contradiction

/-- The original profile claims at all sites of a segment on its selected room. -/
def Segment.AdmittedSites {X I E : Endpoint source} (V : Segment X I E) : Prop :=
  ∀ (a : ℕ) (site : AnalyticSite source), site ∈ V.sites a → site.profile.isSome ∧ site.ordinaryRoom

/-- Ordinary membership and positive slack hold at every
structural interval of the actual chronological list.
Source: `05-elimination.tex:403–423,462–493,660–668`. -/
theorem Segment.admitted_sites_of_calculus {X I E : Endpoint source} (V : Segment X I E)
    (calculus : Packages.FormulaPacketClosure source)
    (a : ℕ) (site : AnalyticSite source) (hs : site ∈ V.sites a) :
    site.profile.isSome ∧ site.ordinaryRoom := by
  obtain ⟨p,hp,used⟩ := List.mem_flatMap.mp hs
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hp
  exact E.admitted_sites_of_calculus calculus p (List.mem_of_mem_drop (List.mem_of_mem_take hj)) site used

#print axioms StageChain.valid_stores
#print axioms Segment.admitted_sites_of_calculus

end Hilbert16.CleanRoom
