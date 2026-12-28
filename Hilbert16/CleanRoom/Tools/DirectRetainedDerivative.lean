import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ResidualLog
import Hilbert16.CleanRoom.ResidualPartials
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.CompletedReplayHits
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionStageInduction
/-! # The retained scales in the added independent direction

The exact chronological comparison is a composition with the linear
projection to the retained independent coordinates. The projection
annihilates every newly introduced independent coordinate, so its
scale derivative in that direction is zero on the matched reference
sequence. Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:138–155`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {W D : Endpoint source} {p : Retention W D}

/-- The actual retained scales are locally constant in any added
independent direction at all sufficiently late matched anchors. -/
theorem chronological.retained_scale_partial {s : ℕ → ℕ} (chron : p.chronological s)
    (primitive : ∃ (g : Retention W.first D.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g)
    (ξ : Fin (D.n+D.k)) (fresh : ξ ∉ range p.position) :
    ∀ᶠ a in atTop, ∀ i, Target.scalePartial D.field.core (D.anchors.point a)
      (Pi.single ξ 1) (p.node i) = 0 := by
  obtain ⟨g,u,prim,ins⟩ := primitive
  have matched := chron.matchesAlongFree_of_adjacent prim ins (Retention.adjacentComparison (source := source))
  let L := coordinateSelector (𝕜 := ℝ) p.position
  have proj : p.project (𝕜 := ℝ) = ⇑L := p.project_eq
  have single : L (Pi.single ξ 1) = 0 := by
    funext j
    have ne : p.position j ≠ ξ := fun e => fresh ⟨j,e⟩
    simp [L, coordinateSelector_apply, Pi.single_eq_of_ne ne]
  filter_upwards [matched D.anchors,chron.1.2.1] with a compare anchor i
  have free : p.FreeAdmitted (D.anchors.point a) := by
    unfold FreeAdmitted
    rw [anchor]
    exact ((W.field.core.real_domain_product _).mp (W.anchors.admissible _)).2
  have eq : (fun y => D.field.core.realScaleFunction y (p.node i)) =ᶠ[𝓝 (D.anchors.point a)]
      (fun y => W.field.core.realScaleFunction y i) ∘ L := by
    filter_upwards [compare free] with y hy
    have val := hy.2.2.2.1 i
    rw [RealPacketField.scale_eq_real _ _ hy.1, RealPacketField.scale_eq_real _ _ hy.2.1,proj] at val
    exact val
  have inside := (compare free).self_of_nhds.2.1
  rw [proj] at inside
  have diff := (differentiableAt_pi.mp (W.field.core.realScale_analytic _ inside).differentiableAt) i
  rw [Target.scalePartial,eq.fderiv_eq,fderiv_comp _ diff L.differentiableAt,
    L.hasFDerivAt.fderiv,ContinuousLinearMap.comp_apply,single,map_zero]

#print axioms chronological.retained_scale_partial

end Hilbert16.CleanRoom.Retention
