import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.OrdinaryColumns
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ResidualPartials
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.CompletedBackgroundPartial
import Hilbert16.CleanRoom.Tools.CompletedRealRetainedComparison
import Hilbert16.CleanRoom.Tools.CompletedResidualEdges
import Hilbert16.CleanRoom.Tools.RestrictionRegimePullback
/-! # The inserted free background partial after unchanged operations -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageHistory
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T Tag Tag' : Type} {m n k M N K d d' : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {G : FlagSignature M K} {c c' : Space N}
  {Y : Fin (d+1) → RealPacketField Tag G N c}
  {Z : Fin (d'+1) → RealPacketField Tag' G N c'}
  {B : PacketRegimeWitness (Y 0).core} {D : PacketRegimeWitness (Z 0).core}
  {X : Endpoint source}

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On an actual stage reached without replacing any independent
inputs, a freshly inserted free coordinate still has zero partial
in every dependent background. The retained free input admission
is tested at the prescribed real reference points, and the added
ordinary rows use their retained passive models. -/
theorem inserted_free_partials_unchanged (H : StageHistory source Y B) (H' : StageHistory source Z D)
    (ret : Retention X H.endpoint)
    (earlier : H.endpoint.Earlier H'.endpoint) (map : H.endpoint.inputAt H'.endpoint earlier = id)
    (compare : ret.MatchesAlongFree) (passive : ret.Passive)
    (rows : ∀ i, i ∉ range ret.node → i ∉ range G.freeNode →
      ∃ f : Space (N-X.n) → ℝ, AnalyticAt ℝ f 0 ∧ RowAlong (Y 0).core (N-X.n) f i)
    (W : PacketRegimeWitness (Z 0).core)
    (admission : ∀ a, ret.FreeAdmitted (W.point a))
    (j : Fin K) (fresh : j ∉ range ret.free) :
    ∀ᶠ a in atTop, ∀ i, i ∉ range G.freeNode →
      Target.backgroundPartial (Z 0).core (W.point a) (Pi.single (Fin.natAdd N j) 1) i = 0 := by
  obtain ⟨same,scale⟩ := earlier.current
  have inside (x : Space (N+K)) (hx : x ∈ (Z 0).core.realDomain) :
      x ∈ (Y 0).core.realDomain := by
    have read := earlier.inside x hx
    rwa [map] at read
  have background (i : Fin M) (dep : i ∉ range G.freeNode) (x : Space (N+K))
      (hx : x ∈ (Z 0).core.realDomain) :
      (Z 0).core.realBackgroundFunction x i = (Y 0).core.realBackgroundFunction x i := by
    apply dependent_background (inside x hx) hx dep
    have values : (Z 0).scale x = (Y 0).scale x := by
      funext a
      have read := scale x hx a
      rw [map,Fin.cast_eq_self] at read
      exact read.symm
    rwa [RealPacketField.scale_eq_real _ _ hx,RealPacketField.scale_eq_real _ _ (inside x hx)] at values
  have derivative (i : Fin M) (dep : i ∉ range G.freeNode) (x : Space (N+K))
      (hx : x ∈ (Z 0).core.realDomain) :
      Target.backgroundPartial (Z 0).core x (Pi.single (Fin.natAdd N j) 1) i =
        Target.backgroundPartial (Y 0).core x (Pi.single (Fin.natAdd N j) 1) i := by
    have near : ∀ᶠ y in 𝓝 x, y ∈ (Z 0).core.realDomain := (Z 0).core.realDomain_open.mem_nhds hx
    have germ : (fun y => (Z 0).core.realBackgroundFunction y i) =ᶠ[𝓝 x]
        fun y => (Y 0).core.realBackgroundFunction y i := near.mono fun y hy => background i dep y hy
    change (fderiv ℝ (fun y => (Z 0).core.realBackgroundFunction y i) x) _ =
      (fderiv ℝ (fun y => (Y 0).core.realBackgroundFunction y i) x) _
    rw [Filter.EventuallyEq.fderiv_eq germ]
  apply eventually_of_subseq
  intro φ hφ
  obtain ⟨s,hs,V,read⟩ := earlier.regime_pullback (reindex W φ hφ)
  rw [map,Function.id_comp] at read
  have oldAdmit : ∀ᶠ a in atTop, ret.FreeAdmitted (V.point a) := Eventually.of_forall fun a => by
    rw [read]
    exact admission (φ (s a))
  have oldZero := ret.inserted_free_partials compare passive rows V oldAdmit j fresh
  refine ⟨s,?_⟩
  filter_upwards [oldZero] with a ha i dep
  rw [derivative i dep _ (W.admissible _)]
  rw [← show V.point a = W.point (φ (s a)) by exact congrFun read a]
  exact ha i dep

#print axioms inserted_free_partials_unchanged

end Hilbert16.CleanRoom.StageHistory
