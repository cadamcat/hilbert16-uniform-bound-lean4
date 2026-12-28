import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.CarriedCalls
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExposedCalls
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrontGerms
import Hilbert16.CleanRoom.FrontSignatures
import Hilbert16.CleanRoom.MatchedSites
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredFactors
/-! # The finite lists of analytic sites under replay

Each old occurrence has a new occurrence with the pulled back
ordinary germs. Every new occurrence is either one of these or
has a specified additional tuple. The additional tuples also
have witnesses in the calculated list.
Source: `05-elimination.tex:264–281,295–317,408–423,474–493,660–668`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.AnalyticSite

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {U E : Endpoint source}
  {x : ℝ} {a b' : List AnalyticProfile} {xs ys zs ws : List (AnalyticSite source)}

/-- The witness is a position in the list of actual calls.
Its chart and the operation are both read at that position.
Source: `05-elimination.tex:264–281,408–423,474–493`. -/
def atSite (xs : List (AnalyticSite source)) (P : AnalyticSite source → Prop) : Prop :=
  ∃ i : Fin xs.length, P (xs.get i)

theorem atSite.of_mem {P : AnalyticSite source → Prop} {s : AnalyticSite source}
    (mem : s ∈ xs) (h : P s) : atSite xs P := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp mem
  exact ⟨i, h⟩

theorem atSite.extend {P : AnalyticSite source → Prop} (h : atSite xs P)
    (sub : xs ⊆ ys) : atSite ys P := by
  obtain ⟨i, hi⟩ := h
  exact atSite.of_mem (sub (List.get_mem _ i)) hi

def corresponds (x : ℝ) (extra : List AnalyticProfile)
    (xs ys : List (AnalyticSite source)) : Prop :=
  (∀ s ∈ xs, atSite ys (carried x s)) ∧
  (∀ g ∈ extra, atSite ys (fun t => t.profile = some g)) ∧
  ∀ t ∈ ys, atSite xs (fun s => carried x s t) ∨ ∃ g ∈ extra, t.profile = some g

theorem corresponds.nil : corresponds (source := source) x [] [] [] := by
  simp [corresponds]

theorem corresponds.append (one : corresponds x a xs ys) (two : corresponds x b' zs ws) :
    corresponds x (a ++ b') (xs ++ zs) (ys ++ ws) := by
  have left (l r : List (AnalyticSite source)) : l ⊆ l ++ r :=
    fun _ h => List.mem_append_left _ h
  have right (l r : List (AnalyticSite source)) : r ⊆ l ++ r :=
    fun _ h => List.mem_append_right _ h
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    rcases List.mem_append.mp hs with h | h
    · exact (one.1 _ h).extend (left ys ws)
    exact (two.1 _ h).extend (right ys ws)
  · intro g hg
    rcases List.mem_append.mp hg with h | h
    · exact (one.2.1 _ h).extend (left ys ws)
    exact (two.2.1 _ h).extend (right ys ws)
  · intro t ht
    rcases List.mem_append.mp ht with h | h
    · rcases one.2.2 _ h with old | ⟨g, hg, same⟩
      · exact .inl (old.extend (left xs zs))
      · exact .inr ⟨g, List.mem_append_left _ hg, same⟩
    rcases two.2.2 _ h with old | ⟨g, hg, same⟩
    · exact .inl (old.extend (right xs zs))
    · exact .inr ⟨g, List.mem_append_right _ hg, same⟩

theorem corresponds.signatures {fixed : List AnalyticProfile}
    (prev : signatures xs fixed) (same : corresponds x a xs ys) :
    signatures ys (fixed.map (AnalyticProfile.front x) ++ a) :=
  signatures.replay prev same.1 same.2.1 (fun t ht =>
    (same.2.2 t ht).imp_right fun extra => .inr extra)

theorem covers.sites {f : U.Expression} {g : E.Expression}
    (cover : covers x U E a f.calls g.calls)
    (adm : Stage.wellFormed U.slots U.anchors f)
    (present : ∀ z ∈ a, ∃ op ∈ g.calls, (mk E op).profile = some z) :
    corresponds x a (f.calls.map (mk U)) (g.calls.map (mk E)) := by
  have valid := U.calls_wellFormed f adm
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨op, seen, rfl⟩ := List.mem_map.mp hs
    obtain ⟨t, ht, same⟩ := cover.1 op seen
    exact atSite.of_mem (List.mem_map_of_mem ht) (same op rfl (valid op seen))
  · intro z hz
    obtain ⟨op, seen, same⟩ := present z hz
    exact atSite.of_mem (List.mem_map_of_mem seen) same
  · intro t ht
    obtain ⟨op, seen, rfl⟩ := List.mem_map.mp ht
    exact (cover.2 op seen).imp_left fun ⟨s, hs, same⟩ =>
      atSite.of_mem (List.mem_map_of_mem hs) (same s rfl (valid s hs))

#print axioms corresponds.append
#print axioms corresponds.signatures
#print axioms covers.sites

end Hilbert16.CleanRoom.AnalyticSite
