import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.Ancestry
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Consumers
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.PersistentNames
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.PureSites
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredChart
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.WrittenSlot
import Hilbert16.Retest.PrefixSupport
/-! # The chain of uses of an analytic or divided store

Reading a slot that was not a pure monomial prevents the new store
from being a pure monomial. Every use in the chain leading to an
implicit equation therefore survives the expansion of the named
monomials.
Source: `05-elimination.tex:264–281,283–293,310–332,452–461`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k N : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E : Endpoint source}
  {q p : Position source (E.n + E.k)}

def Position.unnamed (p : Position source N) : Prop :=
  ∀ j, p.instruction.writesSlot = some j →
    Factors.named p.before.m (p.before.instructions ++ [p.instruction]) j = none

theorem Position.unnamed_of_store {p : Position source N}
    (f : PacketFormula (p.before.d + 1) p.before.n p.before.m p.before.k)
    (store : p.instruction = .absorb f)
    (absent : f.pureExponent (Factors.named p.before.m p.before.instructions) = none) :
    p.unnamed := by
  intro j hj
  rw [store] at hj ⊢
  obtain rfl : p.before.d + 1 = j := Option.some.inj hj
  rw [Factors.named_append, List.foldl_cons, List.foldl_nil, Factors.remember_absorb,
    Function.update_self, absent]

theorem Endpoint.unnamed_of_site (E : Endpoint source) (p : Position source (E.n + E.k))
    (hp : p ∈ E.path)
    (f : PacketFormula (p.before.d + 1) p.before.n p.before.m p.before.k)
    (store : p.instruction = .absorb f)
    (site : f.calls ≠ [] ∨ ∃ γ ∈ (f.exposed p.before.instructions).exponents,
      exponentOfCoordinates p.before.m γ < 0) : p.unnamed := by
  have wrote : p.instruction.writesSlot = some (p.before.d + 1) := by rw [store]; rfl
  obtain ⟨_, _, g, eq, _, ok, pos⟩ := E.write_at_position p hp _ wrote
  obtain rfl : f = g := by rw [store] at eq; cases eq; rfl
  exact Position.unnamed_of_store f store (p.before.compared_store_not_pure f ok pos site)

theorem Endpoint.feeds.unnamed_at (feed : E.feeds p q) (absent : p.unnamed)
    {j : ℕ} (hj : p.instruction.writesSlot = some j) :
    Factors.named q.before.m q.before.instructions j = none := by
  obtain ⟨hp, hq, lt, _⟩ := feed
  have same := (Endpoint.before_earlier hq).current.choose.symm.trans
    (Endpoint.before_earlier hp).current.choose
  rw [show p.before.instructions.length = p.before.path.length from List.length_map _,
    show q.before.instructions.length = q.before.path.length from List.length_map _] at lt
  have le : q.before.path.length ≤ E.path.length := by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hq
    rw [E.ordered i q hi]
    exact (List.getElem?_eq_some_iff.mp hi).choose.le
  have before := E.atStep_mono lt le
  rw [(Endpoint.before_earlier hq).atStep_length] at before
  obtain ⟨count, written, _⟩ := E.write_at_position p hp j hj
  rw [same, before.named_at _ _ (count.trans written.symm).le, E.after_instruction p hp]
  exact absent _ hj

theorem Endpoint.feeds.unnamed (feed : E.feeds p q) (absent : p.unnamed) : q.unnamed := by
  obtain ⟨j, hj, read⟩ := feed.2.2.2
  have known := feed.unnamed_at absent hj
  intro i hi
  obtain ⟨_, _, f, store, _⟩ := E.write_at_position q feed.2.1 i hi
  refine Position.unnamed_of_store f store ?_ i hi
  rw [store] at read
  cases eq : f.pureExponent (Factors.named q.before.m q.before.instructions) with
  | none => rfl
  | some γ =>
    have seen := (f.pure_sites _ γ eq).2.1 j read
    rw [known] at seen
    cases seen

theorem Endpoint.usedBy.unnamed (used : E.usedBy p q) (absent : p.unnamed) : q.unnamed := by
  induction used with
  | single feed => exact feed.unnamed absent
  | tail _ feed ih => exact feed.unnamed ih

#print axioms Endpoint.unnamed_of_site
#print axioms Endpoint.feeds.unnamed_at
#print axioms Endpoint.usedBy.unnamed

end Hilbert16.CleanRoom
