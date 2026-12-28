import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.StoreStep
import Hilbert16.CleanRoom.StoreTransport
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.CompletedRowNeighborhood
import Hilbert16.CleanRoom.Tools.FormulaCommonRoom
import Hilbert16.CleanRoom.Tools.FreshStageSolve
import Hilbert16.CleanRoom.Tools.RestrictionRegimePullback
import Hilbert16.CleanRoom.Tools.StageCommonAlong
import Hilbert16.CleanRoom.Transport
/-! # Persistence of common-input comparisons through actual operations -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageHistory
open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Tag Tag' : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d+1) → RealPacketField Tag G N c} {Z : Fin (d+1) → RealPacketField Tag' G N c}
  {B : PacketRegimeWitness (Y 0).core} {B' : PacketRegimeWitness (Z 0).core}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Corresponding actual stores preserve the comparison along every
regime. The stored formula is compared as a germ at the common
admitted input, including its independent derivatives. -/
theorem store_common_along (H : StageHistory source Y B) (H' : StageHistory source Z B')
    (common : Stage.CommonAlong Y Z) (f : PacketFormula (d+1) N M K)
    (adm : Stage.wellFormed Y B f) (ok : (H.packet f).isSome) (pos : ((H.packet f).get ok).Positive)
    (can : Stage.canStore Y B f ok)
    (adm' : Stage.wellFormed Z B' f) (ok' : (H'.packet f).isSome) (pos' : ((H'.packet f).get ok').Positive)
    (can' : Stage.canStore Z B' f ok') :
    Stage.CommonAlong (Stage.store Y B f ok can) (Stage.store Z B' f ok' can') := by
  intro W
  apply eventually_of_subseq
  intro φ hφ
  let E := H'.absorb f adm' ok' pos' can'
  let old := (Endpoint.at_last_step (H'.absorb_path f adm' ok' pos' can')).choose
  obtain ⟨t,ht,V,read⟩ := old.regime_pullback (reindex W φ hφ)
  have idMap := H'.absorb_inputAt f adm' ok' pos' can' old
  rw [idMap,Function.id_comp] at read
  let test (x : Space (N+K)) := x ∈ (Y 0).core.realDomain →
    (∀ i, (Y i).value x = (Z i).value x) ∧ (Y 0).scale x = (Z 0).scale x
  refine ⟨t,?_⟩
  filter_upwards [PacketRegimeWitness.eventually_interior_of_regimes V test common] with a cmp hx
  have hy : W.point (φ (t a)) ∈ (Stage.store Z B' f ok' can' 0).core.realDomain := W.admissible _
  have oldInside := (Stage.store_restriction Y B f ok H.ready can).real_subset hx
  have near : ∀ᶠ y in 𝓝 (W.point (φ (t a))), (∀ i, (Y i).value y = (Z i).value y) ∧ (Y 0).scale y = (Z 0).scale y := by
    have nearTest := mem_interior_iff_mem_nhds.mp cmp
    change ∀ᶠ y in 𝓝 (V.point a), y ∈ (Z 0).core.realDomain ∧ test y at nearTest
    rw [read] at nearTest
    filter_upwards [nearTest,(Y 0).core.realDomain_open.mem_nhds oldInside] with y eq hi
    exact eq.2 hi
  have same := near.self_of_nhds
  refine ⟨fun i => ?_,?_⟩
  · induction i using Fin.lastCases with
    | last =>
      rw [H.store_last_value f adm ok pos can _ hx,H'.store_last_value f adm' ok' pos' can' _ hy]
      exact (PacketFormula.eval_congr_germ near f).self_of_nhds
    | cast j =>
      rw [Stage.store_value_castSucc Y B f ok can j,Stage.store_value_castSucc Z B' f ok' can' j]
      exact same.1 j
  · rw [Stage.store_scale Y B f ok can hx,Stage.store_scale Z B' f ok' can' hy]
    exact same.2

variable {l : ℕ} {c' : Space l}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Corresponding actual ordinary moves with the same input map
preserve comparison on every common admitted regime. -/
theorem move_common_along (H : StageHistory source Y B) (H' : StageHistory source Z B')
    (common : Stage.CommonAlong Y Z) (move move' : Move c c')
    (ok : (move.calculate Y).isSome) (ok' : (move'.calculate Z).isSome)
    (points : RegimeAt (move.slots Y ok 0).core (move.sample K B.point))
    (points' : RegimeAt (move'.slots Z ok' 0).core (move'.sample K B'.point))
    (maps : move.input K = move'.input K) : Stage.CommonAlong (move.slots Y ok) (move'.slots Z ok') := by
  intro W
  apply eventually_of_subseq
  intro φ hφ
  let earlier := H'.move_earlier move' ok' points'
  obtain ⟨s,hs,V,read⟩ := earlier.regime_pullback (reindex W φ hφ)
  rw [H'.move_inputAt move' ok' points' earlier] at read
  refine ⟨s,?_⟩
  filter_upwards [common V] with a cmp hx
  let x := W.point (φ (s a))
  have hy : x ∈ (move'.slots Z ok' 0).core.realDomain := W.admissible _
  rw [read] at cmp
  have same := cmp (by rw [← maps]; exact (move.actual Y ok 0 hx).1)
  refine ⟨fun i => ?_,?_⟩
  · have cx : x ∈ (move.slots Y ok i).core.realDomain := (move.ready Y ok).2.2.2 i |>.symm.subset hx
    have cy : x ∈ (move'.slots Z ok' i).core.realDomain := (move'.ready Z ok').2.2.2 i |>.symm.subset hy
    rw [(move.actual Y ok i cx).2,(move'.actual Z ok' i cy).2,maps]
    exact same.1 i
  · have a := (((move.calculate Y).get ok).property.2 0).2.2.1 x hx |>.2
    have b := (((move'.calculate Z).get ok').property.2 0).2.2.1 x hy |>.2
    change (move.slots Y ok 0).core.realScaleFunction x = (Y 0).scale (move.input K x) at a
    change (move'.slots Z ok' 0).core.realScaleFunction x = (Z 0).scale (move'.input K x) at b
    rw [RealPacketField.scale_eq_real _ _ hx,RealPacketField.scale_eq_real _ _ hy,a,b,maps]
    exact same.2

#print axioms store_common_along
#print axioms move_common_along

end StageHistory
end Hilbert16.CleanRoom
