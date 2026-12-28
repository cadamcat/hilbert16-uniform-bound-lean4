import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.FrontGerms
import Hilbert16.CleanRoom.Root
/-! # The argument list of a replayed structural stage

A fixed list of argument tuples suffices even when an operand
is used more than once. Keep the argument tuples of the additional
regular operations along with the projected old ones.
Source: `05-elimination.tex:283–314,408–423,452–493,660–668`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.AnalyticSite

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {old new : List (AnalyticSite source)} {fixed extra : List AnalyticProfile} {u : ℝ}

def carried (u : ℝ) (s t : AnalyticSite source) : Prop :=
  t.profile = s.profile.map (AnalyticProfile.front u) ∧ (s.identityCall → t.identityCall)

theorem signatures.replay (prev : signatures old fixed)
    (retained : ∀ s ∈ old, ∃ j : Fin new.length, carried u s (new.get j))
    (present : ∀ a ∈ extra, ∃ j : Fin new.length, (new.get j).profile = some a)
    (accounted : ∀ t ∈ new, (∃ i : Fin old.length, carried u (old.get i) t) ∨ t.identityCall ∨
      ∃ a ∈ extra, t.profile = some a) :
    signatures new (fixed.map (AnalyticProfile.front u) ++ extra) := by
  constructor
  · intro a ha
    rcases List.mem_append.mp ha with mapped | more
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp mapped
      obtain ⟨j, hj⟩ := prev.1 g hg
      obtain ⟨k, eq, _⟩ := retained _ (List.get_mem _ j)
      exact ⟨k, by rw [eq, hj, Option.map_some]⟩
    · exact present a more
  · intro t ht
    rcases accounted t ht with ⟨j, eq, keep⟩ | ident | ⟨a, ha, eq⟩
    · rcases prev.2 _ (List.get_mem _ j) with id | ⟨a, ha, got⟩
      · exact .inl (keep id)
      exact .inr ⟨_, List.mem_append_left _ (List.mem_map_of_mem ha),
        by rw [eq, got, Option.map_some]⟩
    · exact .inl ident
    · exact .inr ⟨a, List.mem_append_right _ ha, eq⟩

#print axioms signatures.replay

end Hilbert16.CleanRoom.AnalyticSite
