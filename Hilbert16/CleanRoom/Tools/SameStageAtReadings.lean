import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.RegimeNear
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
/-! # A stage comparison at any anchors on which the old anchors are hit

A comparison which holds near every sufficiently late point of every regime
admitted in the retained free room is a stage comparison at any anchors of the
new chart whose projections are anchors of the old chart on its own clock. The
common room is taken anew at these anchors: a property which holds eventually
along every regime holds on a fixed ordinary ball about the base, at every point
whose free inputs are near those of the anchors, and the free domains are open.
Source: `04-calculus.tex:561–586,1107–1137`, `05-elimination.tex:96–98,233–262`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A comparison along all admitted regimes is a stage comparison at every
pair of anchors related by the projection and the clocks. -/
theorem sameStage_of_matches {E D : Endpoint source} (g : Retention E D) {t : ℕ → ℕ}
    (ht : StrictMono t) (along : g.MatchesAlongFree)
    (points : ∀ᶠ a in atTop, g.project (D.anchors.point a) = E.anchors.point (t a))
    (clock : ∀ᶠ a in atTop, D.index a = E.index (t a)) (arrays : ∀ i, g.arrays i) :
    g.SameStage t := by
  refine ⟨ht, points, clock, ?_, arrays⟩
  let Q : Space (D.n + D.k) → Prop := fun y => y ∈ D.field.core.realDomain ∧
    g.project y ∈ E.field.core.realDomain ∧ D.input y = E.input (g.project y) ∧ g.matchesAt y
  obtain ⟨r₀, hr₀, box⟩ := ordinary_free_box D.anchors (fun y => g.FreeAdmitted y → Q y)
    (fun W => by
      filter_upwards [along W] with q hq adm
      exact (hq adm).self_of_nhds) 1
  obtain ⟨r₁, hr₁, ball₁⟩ := Metric.isOpen_iff.mp D.field.core.ordinaryDomain_open D.b
    D.field.core.ordinary_contains
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, ?_⟩
  filter_upwards [box, points] with a ha hp
  have inD := D.anchors.admissible a
  have inE : g.project (D.anchors.point a) ∈ E.field.core.realDomain := by
    rw [hp]
    exact E.anchors.admissible (t a)
  obtain ⟨ε₁, hε₁, ball₂⟩ := Metric.isOpen_iff.mp E.field.core.freeDomain_open _
    ((E.field.core.real_domain_product _).mp inE).2
  obtain ⟨ε₂, hε₂, ball₃⟩ := Metric.isOpen_iff.mp D.field.core.freeDomain_open _
    ((D.field.core.real_domain_product _).mp inD).2
  refine ⟨min (min ε₁ ε₂) 1, lt_min (lt_min hε₁ hε₂) one_pos, fun x ordinary free => ?_⟩
  have fε₁ : dist (D.field.freeInput x) (D.field.freeInput (D.anchors.point a)) < ε₁ :=
    free.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have fε₂ : dist (D.field.freeInput x) (D.field.freeInput (D.anchors.point a)) < ε₂ :=
    free.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have f1 : dist (D.field.freeInput x) (D.field.freeInput (D.anchors.point a)) < 1 :=
    free.trans_le (min_le_right _ _)
  have inDx : x ∈ D.field.core.realDomain := by
    refine (D.field.core.real_domain_product _).mpr ⟨ball₁ ?_, ball₃ fε₂⟩
    exact ordinary.trans_le (min_le_right _ _)
  have adm : g.FreeAdmitted x := by
    apply ball₂
    show dist (fun j => g.project x (Fin.natAdd E.n j))
      (fun j => g.project (D.anchors.point a) (Fin.natAdd E.n j)) < ε₁
    refine lt_of_le_of_lt ((dist_pi_le_iff dist_nonneg).mpr fun j => ?_) fε₁
    simp only [Retention.project, Fin.append_right]
    exact dist_le_pi_dist (D.field.freeInput x) (D.field.freeInput (D.anchors.point a)) (g.free j)
  obtain ⟨_, inEx, input, scales, values⟩ := ha x inDx
    (fun j => (dist_le_pi_dist (D.field.ordinaryInput x) D.b j).trans_lt
      (ordinary.trans_le (min_le_left _ _)))
    (fun i => by
      have e := dist_le_pi_dist (D.field.freeInput x) (D.field.freeInput (D.anchors.point a)) i
      rw [Real.dist_eq] at e
      exact e.trans f1.le) adm
  exact ⟨inDx, inEx, input, scales, values⟩

#print axioms sameStage_of_matches

end Hilbert16.CleanRoom.Retention
