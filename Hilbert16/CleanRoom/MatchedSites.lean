import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AllSites
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.ArithmeticAtoms
import Hilbert16.CleanRoom.AssignedUses
import Hilbert16.CleanRoom.CallDepth
import Hilbert16.CleanRoom.CallMatch
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Consumers
import Hilbert16.CleanRoom.DivisorSite
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExposedCalls
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.MatchSyntax
import Hilbert16.CleanRoom.MatchedSublist
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.UnexpandedUses
import Hilbert16.Retest.PrefixSupport
/-! # The ordered analytic sites of one stored expression

Restore the derivative counts and the positions of all old
calls. The same operations were retained under independent
differentiation, so each uses the empty differentiation word.
Source: `05-elimination.tex:264–281,310–332,452–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem matchedSublist.map_pairs {α : Type*} {β : Type*} {γ : Type*} {δ : Type*} {r : α → β → Prop} {s : γ → δ → Prop}
    {xs : List α} {ys : List β} (pairs : matchedSublist r xs ys) (f : α → γ) (g : β → δ)
    (link : ∀ a ∈ xs, ∀ b, r a b → s (f a) (g b)) :
    matchedSublist s (xs.map f) (ys.map g) := by
  obtain ⟨zs, sub, links⟩ := pairs
  refine ⟨zs.map g, sub.map g, ?_⟩
  clear sub
  induction links with
  | nil => exact .nil
  | cons h _ ih =>
    exact .cons (link _ List.mem_cons_self _ h) (ih (fun a ha => link a (List.mem_cons_of_mem _ ha)))

variable {T : Type} {m n k e r order accuracy pw : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {slot : ℕ → ℕ}
  {q : Position source (D.n + D.k)} {w : Position source (E.n + E.k)}

theorem Endpoint.calls_wellFormed (U : Endpoint source) (f : U.Expression)
    (adm : Stage.wellFormed U.slots U.anchors f) :
    ∀ op ∈ f.calls, Stage.wellFormed U.slots U.anchors (.analytic op.arity op.eval op.room op.args) := by
  induction f with
  | base | ordinary | const | monomial => simp [PacketFormula.calls]
  | add f g hf hg | mul f g hf hg =>
    intro op hop
    rw [PacketFormula.calls] at hop
    exact (List.mem_append.mp hop).elim (hf adm.1 op) (hg adm.2 op)
  | deriv i f hf | freeDeriv i f hf =>
    rw [PacketFormula.calls]
    exact hf adm
  | analytic s G O fs ih =>
    intro op hop
    rw [PacketFormula.calls] at hop
    rcases List.mem_append.mp hop with old | last
    · obtain ⟨l, hl, mem⟩ := List.mem_flatten.mp old
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
      exact ih i (adm.2.2.2.1 i) op mem
    · obtain rfl := List.mem_singleton.mp last
      exact adm

theorem Position.store_sites {N : ℕ} (u : Position source N) (f : u.before.Expression)
    (store : u.instruction = .absorb f) :
    u.sites = f.calls.map (fun op => ⟨u.before, op⟩) ∧
    u.sitesAt = (f.callsAt 0).map (fun op => (op.1, ⟨u.before, op.2⟩)) := by
  have wrote : ∃ g : u.before.Expression, u.instruction = .absorb g := ⟨_, store⟩
  have eq := wrote.choose_spec.symm.trans store
  have same : wrote.choose = f := by cases eq; rfl
  simp only [sites, sitesAt, dite_eq_left wrote, same, and_self]

namespace LiftRequest

def sitePair (R : LiftRequest X I L) (V : Segment X I E) (pw order accuracy : ℕ)
    (old : (Position source (D.n + D.k) × AnalyticSite source) × ℕ)
    (new : Position source (E.n + E.k) × AnalyticSite source) : Prop :=
  C.retainsUses V old.1.1 new.1 ∧ R.compareSite V R.ambientReferenceTransverse
    pw order accuracy old.2 old.1.2 new.2

theorem matchedFormula.sites {p : CommonInputs q.before w.before R.mode.fresh}
    {f : q.before.Expression} {g : w.before.Expression} {S : Set (Space q.before.m)}
    (pair : R.matchedFormula V slot pw order accuracy p f g S)
    (path : q ∈ D.path) (store : q.instruction = .absorb f) (step : w.instruction = .absorb g)
    (keep : q.unnamed → C.retainsUses V q w) :
    matchedSublist (R.sitePair V pw order accuracy)
      (q.sitesAt.map fun s => ((q,s.2),s.1)) (w.sites.map fun t => (w,t)) := by
  have adm := (D.history.chain.valid_stores q path f store).1
  have calls := pair.2.1
  rw [← f.callsAt_calls 0] at calls
  have lifted : matchedSublist (fun a b => R.callMatch V q.before w.before pw order accuracy a.2 b)
      (f.callsAt 0) g.calls := calls.unmap_left (fun _ _ h => h)
  rw [(q.store_sites f store).2, (w.store_sites g step).1, List.map_map, List.map_map]
  apply lifted.map_pairs
  intro op mem new h
  have seen : op.2 ∈ f.calls := by rw [← f.callsAt_calls 0]; exact List.mem_map_of_mem mem
  have nonempty : f.calls ≠ [] := List.ne_nil_of_mem seen
  exact ⟨keep (D.unnamed_of_site q path f store (.inl nonempty)),
    [], Nat.zero_le _, h op.2 rfl (q.before.calls_wellFormed f adm _ seen)⟩

#print axioms matchedFormula.sites

end LiftRequest
#print axioms matchedSublist.map_pairs
#print axioms Endpoint.calls_wellFormed
#print axioms Position.store_sites

end Hilbert16.CleanRoom
