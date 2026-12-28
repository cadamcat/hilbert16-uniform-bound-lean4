import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Consumers
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
/-! # The number of independent differentiations above each analytic occurrence -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k d N : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}

/-- Count only independent differentiations enclosing this very
occurrence. After the product rule a factor can receive any number
of those derivatives. The chain rule can replace an analytic
operation by one of its partials on exactly its old arguments.
Source: `05-elimination.tex:264–281,310–317,452–461`. -/
def PacketFormula.callsAt (depth : ℕ) :
    PacketFormula d n m k → List (ℕ × AnalyticCall d n m k)
  | .base _ | .ordinary _ | .const _ | .monomial _ => []
  | .add f g | .mul f g => f.callsAt depth ++ g.callsAt depth
  | .deriv _ f | .freeDeriv _ f => f.callsAt (depth+1)
  | .analytic s G U fs =>
      (List.ofFn fun i => (fs i).callsAt depth).flatten ++ [(depth,⟨s,G,U,fs⟩)]

theorem PacketFormula.callsAt_calls (f : PacketFormula d n m k) (depth : ℕ) :
    (f.callsAt depth).map Prod.snd = f.calls := by
  induction f generalizing depth with
  | base | ordinary | const | monomial => rfl
  | add f g hf hg | mul f g hf hg =>
    simp only [callsAt,calls,List.map_append,hf,hg]
  | deriv i f hf | freeDeriv i f hf => exact hf _
  | analytic s G U fs ih =>
    simp only [callsAt,calls,List.map_append,List.map_flatten,List.map_ofFn,
      Function.comp_def,ih,List.map_cons,List.map_nil]

open Classical in
def Position.sitesAt (p : Position source N) : List (ℕ × AnalyticSite source) :=
  if h : ∃ f : PacketFormula (p.before.d+1) p.before.n p.before.m p.before.k,
      p.instruction = .absorb f then
    (h.choose.callsAt 0).map fun op => (op.1,⟨p.before,op.2⟩)
  else []

theorem Position.sitesAt_sites (p : Position source N) :
    p.sitesAt.map Prod.snd = p.sites := by
  unfold sitesAt sites
  split
  · rename_i h
    rw [← h.choose.callsAt_calls 0]
    simp only [List.map_map,Function.comp_def]
  · rfl

def Segment.orderedCalls (C : Segment X I E) (i : ℕ) :
    List ((Position source (E.n + E.k) × AnalyticSite source) × ℕ) :=
  (C.interval i).flatMap fun p => p.sitesAt.map fun s => ((p,s.2),s.1)

/-- Forgetting the derivative counts recovers the chronological
list with exactly its original multiplicities and positions. -/
theorem Segment.orderedCalls_forget (C : Segment X I E) (i : ℕ) :
    (C.orderedCalls i).map Prod.fst = C.occurrences i := by
  simp only [orderedCalls,occurrences,List.map_flatMap]
  apply congrArg ((C.interval i).flatMap)
  funext p
  rw [← p.sitesAt_sites]
  simp only [List.map_map,Function.comp_def]

/-- Partial derivatives of a regular operation, in the order
specified by the actual differentiation word. -/
def AnalyticCall.partialWord {s : ℕ} (G : ComplexSpace s → ℂ) :
    List (Fin s) → ComplexSpace s → ℂ
  | [] => G
  | i :: rest => fun z => fderiv ℂ (partialWord G rest) z (Pi.single i 1)

def AnalyticSite.differentiated (s : AnalyticSite source) (word : List (Fin s.call.arity)) :
    AnalyticSite source :=
  ⟨s.before,⟨s.call.arity,AnalyticCall.partialWord s.call.eval word,s.call.room,s.call.args⟩⟩

theorem AnalyticSite.differentiated_profile (s : AnalyticSite source)
    (word : List (Fin s.call.arity)) :
    (s.differentiated word).profile = s.profile := rfl

theorem AnalyticSite.differentiated_room (s : AnalyticSite source)
    (word : List (Fin s.call.arity)) :
    (s.differentiated word).ordinaryRoom ↔ s.ordinaryRoom := Iff.rfl

#print axioms PacketFormula.callsAt_calls
#print axioms Segment.orderedCalls_forget
#print axioms AnalyticSite.differentiated_profile
#print axioms AnalyticSite.differentiated_room

end Hilbert16.CleanRoom
