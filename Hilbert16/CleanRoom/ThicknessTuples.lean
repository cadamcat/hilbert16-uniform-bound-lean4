import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AllSites
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.ArithmeticAtoms
import Hilbert16.CleanRoom.ArithmeticStores
import Hilbert16.CleanRoom.BoundarySites
import Hilbert16.CleanRoom.CallDepth
import Hilbert16.CleanRoom.ChangeInterior
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.MatchedSites
import Hilbert16.CleanRoom.OpeningWidthSites
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveSizes
import Hilbert16.CleanRoom.PositionSlice
import Hilbert16.CleanRoom.PrefixInterval
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.WidthTuples
/-! # The initial analytic tuple list in a thickness substitution

The first instruction evaluates the prescribed width on
the independent inputs. The passive variable, permutation,
polynomial equation and solve have no analytic sites.
Source: `05-elimination.tex:233–245,254–269,345–352,408–423`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k j l d : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E U : Endpoint source}
  {V : Segment X I E} {c : Change I.m I.k}

theorem Width.instruction_eq {d' l' m' k' : ℕ} {w : Width d l m k} {v : Width d' l' m' k'}
    (hd : d = d') (hl : l = l') (hm : m = m') (hk : k = k') (eq : HEq w v) :
    Instruction.absorb w.formula = .absorb v.formula := by
  subst d' l' m' k'
  rw [eq_of_heq eq]

theorem Position.width_profiles {N : ℕ} (p : Position source N) (v : StageWidth U)
    (before : p.before = U) (read : p.instruction = .absorb v.formula) :
    p.sites.filterMap AnalyticSite.profile = U.argumentList v.unit := by
  subst U
  rw [(p.store_sites v.formula read).1, List.filterMap_map, Endpoint.argumentList]
  simp only [Width.formula, PacketFormula.calls, List.append_nil]
  rfl

def Segment.SignaturesAtChange (hc : V.changes[j]? = some c) (active : c.shape.isSome)
    (earlier : ∀ i < j, V.structuralIndex i = V.structuralIndex j →
      ∀ d, V.changes[i]? = some d → ∀ u ∈ d.instructions, u.arithmetic)
    (xs : List AnalyticProfile)
    (profiles : ((V.inside j).flatMap Position.sites).filterMap AnalyticSite.profile = xs) : Prop :=
  AnalyticSite.signatures (V.sites (V.structuralIndex j)) xs

theorem Segment.signatures_at_change_of_sites (sites : V.AdmittedSites) (hc : V.changes[j]? = some c) (active : c.shape.isSome)
    (earlier : ∀ i < j, V.structuralIndex i = V.structuralIndex j →
      ∀ d, V.changes[i]? = some d → ∀ u ∈ d.instructions, u.arithmetic)
    (xs : List AnalyticProfile)
    (profiles : ((V.inside j).flatMap Position.sites).filterMap AnalyticSite.profile = xs) :
    AnalyticSite.signatures (V.sites (V.structuralIndex j)) xs := by
  have keep := sites_at_change hc active earlier
  rw [← profiles]
  constructor
  · intro profile hp
    obtain ⟨t, seen, same⟩ := List.mem_filterMap.mp hp
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ((keep _).mpr seen)
    exact ⟨i, same⟩
  · intro t ht
    obtain ⟨profile, same⟩ := Option.isSome_iff_exists.mp (sites _ t ht).1
    exact .inr ⟨profile, List.mem_filterMap.mpr ⟨t, (keep t).mp ht, same⟩, same⟩

theorem Segment.width_profiles (hc : V.changes[j]? = some c)
    {a : Space l} {u : Space 1} {t : ThicknessFloor d l I.m I.k}
    (steps : c.instructions = Replacement.thickness a u t)
    (w : StageWidth (V.stage j)) (same : Instruction.absorb w.formula = .absorb t.width.formula) :
    ((V.inside j).flatMap Position.sites).filterMap AnalyticSite.profile =
      (V.stage j).argumentList w.unit := by
  have size := V.boundary_succ hc
  rw [steps] at size
  change V.boundary (j + 1) = V.boundary j + 5 at size
  have entry := V.instruction_inside hc le_rfl (by omega : V.boundary j < V.boundary (j + 1))
  rw [Nat.sub_self, steps] at entry
  obtain ⟨q, first, read, before, _⟩ := Endpoint.positions_one (i := .absorb t.width.formula) entry
  have split : V.inside j = [q] ++ E.positions (V.boundary j + 1) 4 := by
    rw [V.inside_positions hc, steps]
    exact (E.positions_split _ 1 4).trans (by rw [first])
  have ins := V.inside_instructions hc
  rw [split, List.map_append, List.map_singleton, read, List.cons_append, List.nil_append, steps,
    Replacement.thickness, Replacement.withFresh] at ins
  have rest := (List.cons.inj ins).2
  have empty : (E.positions (V.boundary j + 1) 4).flatMap Position.sites = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr ?_
    intro z hz
    obtain ⟨p, mem, seen⟩ := List.mem_flatMap.mp hz
    have inRest := List.mem_map_of_mem (f := Position.instruction) mem
    rw [rest] at inRest
    have quiet : p.instruction.arithmetic := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inRest
      rcases inRest with eq | eq | eq | eq <;> rw [eq] <;> try trivial
      exact Replacement.width_calls _ _ _ _ _
    rw [p.arithmetic_sites quiet] at seen
    cases seen
  rw [split, List.flatMap_append, empty, List.append_nil, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]
  exact q.width_profiles w before (read.trans same.symm)

#print axioms Width.instruction_eq
#print axioms Position.width_profiles
#print axioms Segment.signatures_at_change_of_sites
#print axioms Segment.width_profiles

end Hilbert16.CleanRoom
