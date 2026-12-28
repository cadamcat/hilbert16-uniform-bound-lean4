import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ResidualPartials
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.TargetNormalization
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.CompletedRowNeighborhood
import Hilbert16.CleanRoom.Tools.RestrictionMatchesFree
/-! # The inserted free component of a matched reference regime -/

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
theorem matched_background_value {x : Space (J.n+J.k)}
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
theorem matched_background_partial {x : Space (J.n+J.k)}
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
    exact p.matched_background_value hy.1 hy.2.1 hy.2.2 i dep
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

/-- The derivative in an inserted independent direction vanishes
on the cofinal points of the actual admitted retained comparison. -/
theorem matched_partial_on_regime (cmp : p.MatchesAlongFree) (W : PacketRegimeWitness J.field.core)
    (admission : ∀ᶠ a in atTop, p.FreeAdmitted (W.point a))
    {ξ : Fin (J.n+J.k)} (fresh : ξ ∉ range p.position) (i : Fin D.m) (dep : i ∉ range D.F.freeNode) :
    ∀ᶠ a in atTop, fderiv ℝ (fun y => J.field.core.realBackgroundFunction y (p.node i)) (W.point a) (Pi.single ξ 1) = 0 := by
  filter_upwards [cmp W,admission] with a compare adm
  have near := compare adm
  exact p.matched_background_partial near.self_of_nhds.2.1
    (near.mono fun _ hy => ⟨hy.1,hy.2.1,hy.2.2.2⟩) fresh i dep

/-- An inserted row that is an analytic function of the additional
ordinary block has zero derivative in every free input at its
actual reference regimes. This includes the inserted free residual. -/
theorem added_row_free_partial_on_regime {e : ℕ} {f : Space e → ℝ} {i : Fin J.m}
    (size : e = J.n-D.n) (passive : p.Passive) (row : RowAlong J.field.core e f i)
    (analytic : AnalyticAt ℝ f 0) (W : PacketRegimeWitness J.field.core) (j : Fin J.k) :
    ∀ᶠ a in atTop, fderiv ℝ (fun y => J.field.core.realBackgroundFunction y i) (W.point a)
      (Pi.single (Fin.natAdd J.n j) 1) = 0 := by
  let π := coordinateSelector (𝕜 := ℝ) (fun l : Fin e => Fin.castAdd J.k (Fin.castLE row.choose l))
  have origin (l : Fin e) : J.b (Fin.castLE row.choose l) = 0 := by
    apply passive.2
    rintro ⟨u,eq⟩
    have val := congrArg Fin.val eq
    rw [passive.1] at val
    change J.n-D.n + u.val = l.val at val
    have bound := l.isLt
    omega
  have converge : Tendsto (π ∘ W.point) atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro l
    have lim := tendsto_pi_nhds.mp W.ordinary_converges (Fin.castLE row.choose l)
    rw [origin] at lim
    exact lim
  have zero : π (Pi.single (Fin.natAdd J.n j) 1) = 0 := by
    funext l
    change (Pi.single (Fin.natAdd J.n j) (1:ℝ) : Space (J.n+J.k)) (Fin.castAdd J.k (Fin.castLE row.choose l)) = 0
    apply Pi.single_eq_of_ne
    intro eq
    have read := congrArg Fin.val eq
    have h := (Fin.castLE row.choose l).isLt
    simp only [Fin.val_natAdd,Fin.val_castAdd] at read
    omega
  filter_upwards [row.neighborhood W,converge.eventually analytic.eventually_analyticAt] with a eq an
  have equality : (fun y => J.field.core.realBackgroundFunction y i) =ᶠ[𝓝 (W.point a)] f ∘ π := eq.mono fun _ hy => hy.2
  change AnalyticAt ℝ f (π (W.point a)) at an
  rw [equality.fderiv_eq,fderiv_comp (W.point a) an.differentiableAt π.differentiableAt,ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply,zero,map_zero]

/-- All dependent backgrounds have zero partial in an inserted free
coordinate, on the actual cofinal completed references with admitted
old free inputs. The retained and inserted row comparisons are both
used at precisely this reference regime. -/
theorem inserted_free_partials (cmp : p.MatchesAlongFree) (passive : p.Passive)
    (rows : ∀ i, i ∉ range p.node → i ∉ range J.F.freeNode →
      ∃ f : Space (J.n-D.n) → ℝ, AnalyticAt ℝ f 0 ∧ RowAlong J.field.core (J.n-D.n) f i)
    (W : PacketRegimeWitness J.field.core) (admission : ∀ᶠ a in atTop, p.FreeAdmitted (W.point a))
    (j : Fin J.k) (fresh : j ∉ range p.free) :
    ∀ᶠ a in atTop, ∀ i, i ∉ range J.F.freeNode →
      Target.backgroundPartial J.field.core (W.point a) (Pi.single (Fin.natAdd J.n j) 1) i = 0 := by
  have unused : Fin.natAdd J.n j ∉ range p.position := by
    rintro ⟨l,eq⟩
    induction l using Fin.addCases with
    | left l =>
      simp only [Retention.position,Fin.addCases_left] at eq
      have val := congrArg Fin.val eq
      have lt := (p.ordinary l).isLt
      simp only [Fin.val_castAdd,Fin.val_natAdd] at val
      omega
    | right l =>
      simp only [Retention.position,Fin.addCases_right] at eq
      exact fresh ⟨l,Fin.ext (by have val := congrArg Fin.val eq; simp only [Fin.val_natAdd] at val; omega)⟩
  apply eventually_all.mpr
  intro i
  by_cases dep : i ∈ range J.F.freeNode
  · exact Eventually.of_forall fun _ h => (h dep).elim
  by_cases retained : i ∈ range p.node
  · obtain ⟨l,rfl⟩ := retained
    have oldDep : l ∉ range D.F.freeNode := by
      rintro ⟨a,rfl⟩
      exact dep ⟨p.free a,(p.freeNode a).symm⟩
    filter_upwards [p.matched_partial_on_regime cmp W admission unused l oldDep] with a h _
    exact h
  · obtain ⟨f,an,row⟩ := rows i retained dep
    filter_upwards [p.added_row_free_partial_on_regime rfl passive row an W j] with a h _
    exact h

#print axioms matched_background_value
#print axioms matched_background_partial
#print axioms matched_partial_on_regime
#print axioms added_row_free_partial_on_regime
#print axioms inserted_free_partials

end Hilbert16.CleanRoom.Retention
