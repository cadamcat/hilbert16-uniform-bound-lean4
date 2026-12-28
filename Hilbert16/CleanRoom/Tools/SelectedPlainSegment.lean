import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.FrozenInto
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.SelectedHistorySuffix
/-! # Exact replay of a plain segment at its selected initial fields -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {Z K E : Endpoint source}

namespace Endpoint.SelectedFields

variable {U V : Endpoint source} {t : ℕ → ℕ}

theorem flag_count (h : U.SelectedFields V t) : U.m = V.m := by
  obtain ⟨_,_,rfl,_,_,_⟩ := h
  rfl

theorem free_count (h : U.SelectedFields V t) : U.k = V.k := by
  obtain ⟨_,_,rfl,_,_,_⟩ := h
  rfl

end Endpoint.SelectedFields

namespace Segment

set_option backward.isDefEq.respectTransparency false in
/-- The selected copy of a plain segment starts on the selected
completed clock. The same actual fields and input map make every
new hit an exact hit, and retain the literal change list. -/
theorem replay_plain_selected (S : Segment Z Z E) (Sp : S.Plain) (Sh : S.Hits)
    (t : ℕ → ℕ) (ht : StrictMono t) (start : Z.SelectedFields K (S.index ∘ t)) :
    ∃ (E' : Endpoint source) (V : Segment K K E') (v : ℕ → ℕ), StrictMono v ∧ V.Plain ∧ V.Hits ∧
      E.SelectedFields E' (t ∘ v) ∧ V.index = v ∧ HEq V.input S.input ∧ HEq V.changes S.changes ∧
      ∀ j ≤ (E.instructions.drop Z.path.length).length, ∃ s : ℕ → ℕ, StrictMono s ∧
        (E.atStep (Z.path.length+j)).SelectedFields (E'.atStep (K.path.length+j)) s := by
  have actual : Z.SelectedFields K (Z.indexAt E S.earlier ∘ t) := by rwa [Sp.index] at start
  obtain ⟨E',g,v,hv,sel,list,maps,tick,stages⟩ := S.earlier.replay_selected t ht actual
  let V : Segment K K E' :=
    { retention := Retention.identity K
      clock := id
      initial := Or.inl ⟨rfl,HEq.rfl,rfl⟩
      earlier := g
      sameFlag := g.current.choose.symm
      sameFree := g.oldFree.choose
      changes := S.changes.map (Change.cast start.flag_count start.free_count)
      expands := by
        rw [Change.flatMap_cast,list,← S.expands]
        change K.instructions ++ S.changes.flatMap Change.instructions =
          K.instructions ++ (Z.instructions ++ S.changes.flatMap Change.instructions).drop Z.path.length
        rw [show Z.path.length = Z.instructions.length from (List.length_map _).symm,List.drop_left] }
  have Vp : V.Plain := ⟨rfl,rfl⟩
  have Vi : V.index = v := Vp.index.trans tick
  have map' : HEq V.input S.input := by
    rw [Vp.input,Sp.input]
    exact maps
  have changes : HEq V.changes S.changes := by
    obtain ⟨_,H,rfl,_,_,_⟩ := start
    change HEq (S.changes.map (Change.cast rfl rfl)) S.changes
    have eq : Change.cast (rfl : Z.m=Z.m) (rfl : Z.k=Z.k) = id := funext fun _ => rfl
    rw [eq,List.map_id]
  refine ⟨E',V,v,hv,Vp,Vp.hits ?_,sel,Vi,map',changes,stages⟩
  obtain ⟨BK,HK,rfl,_,pointsK,_⟩ := start
  obtain ⟨BE,HE,rfl,_,pointsE,_⟩ := sel
  have eq := eq_of_heq map'
  intro q
  rw [Vi]
  change V.input (BE.point q) = BK.point (v q)
  rw [eq,pointsE,pointsK]
  exact Sh.exact_hit (t (v q))

#print axioms replay_plain_selected

end Segment
end Hilbert16.CleanRoom
