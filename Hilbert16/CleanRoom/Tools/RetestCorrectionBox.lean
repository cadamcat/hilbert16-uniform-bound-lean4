import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestFreeCorrectionCase
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.RegimeNear
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
/-! # A common ordinary box about every admitted corrected regime -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} {p : Retention E D}

/-- The comparison along every admitted regime yields a fixed ordinary
ball and a possibly changing free radius around any matched regime. -/
theorem MatchesAlongFree.boxAt (h : p.MatchesAlongFree) (W : PacketRegimeWitness D.field.core)
    (admit : ∀ᶠ a in atTop, p.FreeAdmitted (W.point a)) : p.BoxAt W.point := by
  let pred (x : Space (D.n+D.k)) := p.FreeAdmitted x →
    p.project x ∈ E.field.core.realDomain ∧ D.input x = E.input (p.project x) ∧ p.matchesAt x
  have test (V : PacketRegimeWitness D.field.core) : ∀ᶠ a in atTop, pred (V.point a) := by
    filter_upwards [h V] with a ha free
    exact (ha free).self_of_nhds |>.2
  obtain ⟨r,hr,room⟩ := ordinary_free_box W pred test 1
  obtain ⟨s,hs,ord⟩ := Metric.isOpen_iff.mp D.field.core.ordinaryDomain_open D.b D.field.core.ordinary_contains
  have freeProj (x : Space (D.n+D.k)) : E.field.freeInput (p.project x) = D.field.freeInput x ∘ p.free :=
    by funext j; simp [Retention.project,RealPacketField.freeInput,Function.comp_apply]
  let U := D.field.core.freeDomain ∩ (fun x : Space D.k => x ∘ p.free) ⁻¹' E.field.core.freeDomain
  have openU : IsOpen U := D.field.core.freeDomain_open.inter
    (E.field.core.freeDomain_open.preimage (continuous_pi fun j => continuous_apply (p.free j)))
  refine ⟨min r s,lt_min hr hs,?_⟩
  filter_upwards [room,admit] with a all admitted
  have free : D.field.freeInput (W.point a) ∈ U := by
    refine ⟨((D.field.core.real_domain_product _).mp (W.admissible a)).2,?_⟩
    change E.field.freeInput (p.project (W.point a)) ∈ _ at admitted
    rw [freeProj] at admitted
    exact admitted
  obtain ⟨ε,hε,near⟩ := Metric.isOpen_iff.mp openU (D.field.freeInput (W.point a)) free
  refine ⟨min ε 1,lt_min hε one_pos,fun x ordinary close => ?_⟩
  have free' := near (mem_ball.mpr (lt_min_iff.mp close).1)
  have inside : x ∈ D.field.core.realDomain := (D.field.core.real_domain_product x).mpr
    ⟨ord (mem_ball.mpr (lt_min_iff.mp ordinary).2),free'.1⟩
  have compare := all x inside
    (fun j => (dist_le_pi_dist (D.field.ordinaryInput x) D.b j).trans_lt (lt_min_iff.mp ordinary).1)
    (fun i => (dist_le_pi_dist (D.field.freeInput x) (D.field.freeInput (W.point a)) i).trans
      (lt_min_iff.mp close).2.le) (by unfold FreeAdmitted; rw [freeProj]; exact free'.2)
  exact ⟨inside,compare.1,compare.2.1,compare.2.2.1,compare.2.2.2⟩

#print axioms MatchesAlongFree.boxAt

end Hilbert16.CleanRoom.Retention
