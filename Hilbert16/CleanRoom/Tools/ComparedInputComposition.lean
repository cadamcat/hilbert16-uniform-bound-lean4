import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.RegimeNear
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.ComparedHistorySolve
import Hilbert16.CleanRoom.Tools.RestrictionRegimePullback
/-! # Composition of the relative calculated input maps -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {I I' U U' V V' : Endpoint source}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Relative input maps compose through the actual intermediate
pullback regime. The later comparison supplies admission of the old
intermediate input and the earlier comparison then applies there. -/
theorem InputMapsAlong.trans {h : I.Earlier U} {h' : U.Earlier V}
    {g : I'.Earlier U'} {g' : U'.Earlier V'}
    (first : InputMapsAlong h g) (last : InputMapsAlong h' g') :
    InputMapsAlong (h.trans h') (g.trans g') := by
  obtain ⟨u,i,map⟩ := first
  obtain ⟨v,u',map'⟩ := last
  refine ⟨v,i,fun W => ?_⟩
  apply eventually_of_subseq
  intro φ hφ
  obtain ⟨s,hs,L,read⟩ := g'.regime_pullback (reindex W φ hφ)
  refine ⟨s,?_⟩
  filter_upwards [map L,(hφ.comp hs).tendsto_atTop.eventually (map' W)] with a before after adm
  let x := W.point (φ (s a))
  have here : L.point a = U'.inputAt V' g' x := congrFun read a
  have step := after adm
  change cast u (U'.inputAt V' g' x) = U.inputAt V h' (cast v x) at step
  have oldInside : cast u (L.point a) ∈ U.field.core.realDomain := by
    rw [here,step]
    exact h'.inside _ adm
  have result := before oldInside
  rw [here] at result
  change cast i (I'.inputAt V' (g.trans g') x) = I.inputAt V (h.trans h') (cast v x)
  rw [Endpoint.inputAt_trans g g',Endpoint.inputAt_trans h h',Function.comp_apply,Function.comp_apply]
  rw [result,step]

/-- A relative input-map equality is valid on a fixed ordinary
neighborhood of the selected reference points, provided the old
and new real inputs there are admitted. -/
theorem InputMapsAlong.ordinary_room {h : U.Earlier V} {g : U'.Earlier V'}
    (map : InputMapsAlong h g) (W : PacketRegimeWitness V'.field.core) :
    ∃ (e : Space (V'.n+V'.k) = Space (V.n+V.k)) (d : Space (U'.n+U'.k) = Space (U.n+U.k))
      (r : ℝ), 0 < r ∧ ∀ᶠ a in atTop, ∀ x ∈ V'.field.core.realDomain,
        cast e x ∈ V.field.core.realDomain →
        (∀ j, dist (x (Fin.castAdd V'.k j)) (V'.b j) < r) →
        (∀ j, |x (Fin.natAdd V'.n j) - W.point a (Fin.natAdd V'.n j)| ≤ 1) →
        cast d (U'.inputAt V' g x) = U.inputAt V h (cast e x) := by
  obtain ⟨e,d,cmp⟩ := map
  let p (x : Space (V'.n+V'.k)) := cast e x ∈ V.field.core.realDomain →
    cast d (U'.inputAt V' g x) = U.inputAt V h (cast e x)
  obtain ⟨r,hr,room⟩ := ordinary_free_box W p cmp 1
  exact ⟨e,d,r,hr,room.mono fun _ h x hx adm a b => h x hx a b adm⟩

#print axioms InputMapsAlong.trans
#print axioms InputMapsAlong.ordinary_room

end Hilbert16.CleanRoom.Endpoint
