import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.TargetNormalization
import Hilbert16.CleanRoom.Tools.AffineRowDerivative
import Hilbert16.CleanRoom.Tools.RestrictionMatchesAlong
/-! # Retained background derivatives in an added independent input

The retained triangular rows depend on the old independent inputs
through their projection. Differentiating on a common real room
annihilates a direction outside that projection. The comparison
along all actual regimes makes the vanishing uniform near the
anchors. Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:138–155`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D J : Endpoint source} (p : Retention D J)

/-- The matching retained scales determine their dependent
backgrounds, using the retained triangular coefficient matrix. -/
theorem background_eq_of_matches {x : Space (J.n+J.k)}
    (hx : x ∈ J.field.core.realDomain) (hy : p.project x ∈ D.field.core.realDomain)
    (same : p.matchesAt x) (i : Fin D.m) (dep : i ∉ range D.F.freeNode) :
    J.field.core.realBackgroundFunction x (p.node i) =
      D.field.core.realBackgroundFunction (p.project x) i := by
  have actual (j : Fin D.m) : J.field.core.realScaleFunction x (p.node j) =
      D.field.core.realScaleFunction (p.project x) j := by
    have eq := same.1 j
    rwa [RealPacketField.scale_eq_real _ _ hx,RealPacketField.scale_eq_real _ _ hy] at eq
  have new := Target.dependent J.field.core x hx (p.node i) (p.dependent i dep)
  have old := Target.dependent D.field.core (p.project x) hy i dep
  have sum : (∑ j, J.F.coefficient (p.node i) j * J.field.core.realScaleFunction x j) =
      ∑ j, D.F.coefficient i j * J.field.core.realScaleFunction x (p.node j) := by
    classical
    let nodes := Finset.univ.map p.node.toEmbedding
    calc
      _ = ∑ j ∈ nodes, J.F.coefficient (p.node i) j * J.field.core.realScaleFunction x j := by
        symm
        apply Finset.sum_subset (Finset.subset_univ nodes)
        intro j _ outside
        have fresh : j ∉ range p.node := by
          rintro ⟨a,rfl⟩
          exact outside (Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩)
        rw [p.unused i dep j fresh,zero_mul]
      _ = _ := by
        rw [Finset.sum_map]
        apply Finset.sum_congr rfl
        intro j _
        exact congrArg (· * J.field.core.realScaleFunction x (p.node j)) (p.coefficients i dep j)
  rw [sum] at new
  simp_rw [actual] at new
  linarith

/-- At a common admitted real point the background derivative in a
new residual direction is zero. -/
theorem background_partial_zero {x : Space (J.n+J.k)}
    (inside : p.project x ∈ D.field.core.realDomain)
    (room : ∀ᶠ y in 𝓝 x, y ∈ J.field.core.realDomain ∧
      p.project y ∈ D.field.core.realDomain ∧ p.matchesAt y)
    {ξ : Fin (J.n+J.k)} (fresh : ξ ∉ range p.position)
    (i : Fin D.m) (dep : i ∉ range D.F.freeNode) :
    fderiv ℝ (fun y => J.field.core.realBackgroundFunction y (p.node i)) x (Pi.single ξ 1) = 0 := by
  let f := fun y => D.field.core.realBackgroundFunction y i
  let π := coordinateSelector (𝕜 := ℝ) p.position
  have eq : (fun y => J.field.core.realBackgroundFunction y (p.node i)) =ᶠ[𝓝 x] f ∘ π := by
    filter_upwards [room] with y hy
    rw [← p.project_eq]
    exact p.background_eq_of_matches hy.1 hy.2.1 hy.2.2 i dep
  have diff : DifferentiableAt ℝ f (π x) := by
    rw [← p.project_eq]
    exact differentiableAt_pi.mp (D.field.core.realBackground_analytic _ inside).differentiableAt i
  have zero : π (Pi.single ξ 1) = 0 := by
    funext j
    change (Pi.single ξ (1 : ℝ) : Space (J.n+J.k)) (p.position j) = 0
    have ne : p.position j ≠ ξ := fun h => fresh ⟨j,h⟩
    simp [Pi.single_eq_of_ne ne]
  rw [eq.fderiv_eq,fderiv_comp x diff π.differentiableAt,ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply,zero,map_zero]

/-- If the retained comparison is valid along every admitted regime,
its retained backgrounds have no edge to an added residual throughout
the uniform neighborhoods used by the normalized chain. -/
theorem retained_noBackgroundEdge (matched : p.MatchesAlong)
    {ξ : Fin (J.n+J.k)} (fresh : ξ ∉ range p.position)
    (i : Fin D.m) (dep : i ∉ range D.F.freeNode) :
    noBackgroundEdge J.anchors.point J.field.core.realDomain ξ
      (fun y => J.field.core.realBackgroundFunction y (p.node i)) := by
  let g : Space (J.n+J.k) → ℝ := fun x =>
    fderiv ℝ (fun y => J.field.core.realBackgroundFunction y (p.node i)) x (Pi.single ξ 1)
  have zero (W : PacketRegimeWitness J.field.core) : ∀ᶠ a in atTop, g (W.point a) = 0 := by
    filter_upwards [matched W] with a ha
    exact p.background_partial_zero ha.1 (ha.2.mono fun _ hy => ⟨hy.1,hy.2.1,hy.2.2.2⟩) fresh i dep
  obtain ⟨r,hr,near⟩ := uniform_germs_of_regimes J.anchors (f := g) (g := fun _ => 0) zero
  exact ⟨r,hr,near.mono fun _ ha x hx hd => (ha x hx hd).self_of_nhds⟩

#print axioms background_eq_of_matches
#print axioms background_partial_zero
#print axioms retained_noBackgroundEdge

end Hilbert16.CleanRoom.Retention
