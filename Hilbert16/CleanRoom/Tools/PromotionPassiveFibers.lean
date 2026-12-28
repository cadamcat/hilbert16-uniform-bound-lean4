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
import Hilbert16.CleanRoom.Tools.RetainedBackgroundDerivative
import Hilbert16.CleanRoom.UnusedMonomials
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
/-! # Independence along a retained-coordinate fiber

Holding all retained coordinates fixed leaves the old real
expressions constant on the fiber of the independent-coordinate
projection. This property passes to their partial derivatives
on an open real room. Source: `04-calculus.tex:1121–1133`,
`05-elimination.tex:138–155`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

/-- Constancy on the fibers of a coordinate projection within the
admitted room, which may have several components. -/
def FiberConstant {N M : ℕ} (π : Space N →L[ℝ] Space M) (U : Set (Space N)) (f : Space N → ℝ) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, π x = π y → f x = f y

namespace FiberConstant

variable {N M : ℕ} {π : Space N →L[ℝ] Space M} {U : Set (Space N)} {f : Space N → ℝ}

/-- A partial derivative has the same fiber constancy within
any open room on which the original function has it. -/
theorem derivative (h : FiberConstant π U f) (op : IsOpen U) (v : Space N) :
    FiberConstant π U (fun x => fderiv ℝ f x v) := by
  intro x hx y hy pair
  let a := y-x
  have move : x+a = y := add_sub_cancel _ _
  have kernel : π a = 0 := by rw [map_sub,← pair,sub_self]
  have near : ∀ᶠ z in 𝓝 x, z+a ∈ U :=
    ((continuous_id.add continuous_const).tendsto x).eventually
      (op.mem_nhds (show x+a ∈ U by rwa [move]))
  have eq : f =ᶠ[𝓝 x] fun z => f (z+a) := by
    filter_upwards [op.mem_nhds hx,near] with z hz ha
    apply h z hz _ ha
    rw [map_add,kernel,add_zero]
  change fderiv ℝ f x v = fderiv ℝ f y v
  rw [eq.fderiv_eq,fderiv_comp_add_right,move]

/-- The derivative in an unretained direction is zero at every
admitted point of the open room. -/
theorem partial_zero (h : FiberConstant π U f) (op : IsOpen U)
    {x : Space N} (hx : x ∈ U) (diff : DifferentiableAt ℝ f x)
    {v : Space N} (zero : π v = 0) : fderiv ℝ f x v = 0 := by
  let g := fun t : ℝ => x+t • v
  have atZero : g 0 = x := by simp [g]
  have line : HasDerivAt g v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  have same : f ∘ g =ᶠ[𝓝 (0 : ℝ)] fun _ => f x := by
    filter_upwards [line.continuousAt.eventually (op.mem_nhds (show g 0 ∈ U by rwa [atZero]))] with t ht
    apply h _ ht x hx
    change π (x+t • v) = π x
    rw [map_add,map_smul,zero,smul_zero,add_zero]
  have hd : DifferentiableAt ℝ f (g 0) := by rwa [atZero]
  have sol := (hd.hasFDerivAt.comp_hasDerivAt 0 line).congr_of_eventuallyEq same.symm
  rw [atZero] at sol
  exact sol.unique (hasDerivAt_const _ _)

end FiberConstant

namespace Retention

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)

def selector : Space (D.n+D.k) →L[ℝ] Space (E.n+E.k) := coordinateSelector p.position

theorem selector_apply (x : Space (D.n+D.k)) : p.selector x = p.project x :=
  (congrFun p.project_eq x).symm

/-- Every retained scalar and retained scale reads only the common
projection inside a neighborhood of each late actual regime point. -/
def FibersOn (U : Set (Space (D.n+D.k))) : Prop :=
  (∀ i, FiberConstant p.selector U (D.slots (p.slot i)).value) ∧
  ∀ i, FiberConstant p.selector U (fun x => D.field.scale x (p.node i))

def LocalFibers : Prop :=
  ∀ W : PacketRegimeWitness D.field.core, ∀ᶠ a in atTop,
    ∃ U : Set (Space (D.n+D.k)), IsOpen U ∧ W.point a ∈ U ∧ U ⊆ D.field.core.realDomain ∧ p.FibersOn U

/-- Any retained ordinary or free selection annihilates an
independent direction outside the retained positions. -/
theorem selector_zero {ξ : Fin (D.n+D.k)} (fresh : ξ ∉ range p.position) :
    p.selector (Pi.single ξ 1) = 0 := by
  funext j
  change (Pi.single ξ (1 : ℝ) : Space (D.n+D.k)) (p.position j) = 0
  simp [Pi.single_apply,show p.position j ≠ ξ from fun eq => fresh ⟨j,eq⟩]

/-- The retained triangular dependency makes a retained background
constant on a fiber whenever the retained scales are constant. -/
theorem FibersOn.background {U : Set (Space (D.n+D.k))} (h : p.FibersOn U) (inside : U ⊆ D.field.core.realDomain)
    (i : Fin E.m) (dep : i ∉ range E.F.freeNode) :
    FiberConstant p.selector U (fun x => D.field.core.realBackgroundFunction x (p.node i)) := by
  intro x hx y hy same
  have hx' := inside hx
  have hy' := inside hy
  have actual (j : Fin E.m) : D.field.core.realScaleFunction x (p.node j) = D.field.core.realScaleFunction y (p.node j) := by
    have read := h.2 j x hx y hy same
    change D.field.scale x (p.node j) = D.field.scale y (p.node j) at read
    rwa [RealPacketField.scale_eq_real _ _ hx',RealPacketField.scale_eq_real _ _ hy'] at read
  have left := Target.dependent D.field.core x hx' (p.node i) (p.dependent i dep)
  have right := Target.dependent D.field.core y hy' (p.node i) (p.dependent i dep)
  have total : (∑ j, D.F.coefficient (p.node i) j * D.field.core.realScaleFunction x j) =
      ∑ j, D.F.coefficient (p.node i) j * D.field.core.realScaleFunction y j := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases keep : j ∈ range p.node
    · obtain ⟨l,rfl⟩ := keep
      rw [actual l]
    · rw [p.unused i dep j keep,zero_mul,zero_mul]
  rw [actual i,total] at left
  linarith

/-- The uniform edge test follows from local fiber constancy along
all admitted regimes, including those outside the old free room. -/
theorem LocalFibers.retained_edge (h : p.LocalFibers) {ξ : Fin (D.n+D.k)}
    (fresh : ξ ∉ range p.position) (i : Fin E.m) (dep : i ∉ range E.F.freeNode) :
    noBackgroundEdge D.anchors.point D.field.core.realDomain ξ
      (fun x => D.field.core.realBackgroundFunction x (p.node i)) := by
  let g := fun x => fderiv ℝ (fun y => D.field.core.realBackgroundFunction y (p.node i)) x (Pi.single ξ 1)
  have zero (W : PacketRegimeWitness D.field.core) : ∀ᶠ a in atTop, g (W.point a) = 0 := by
    filter_upwards [h W] with a ha
    obtain ⟨U,op,hu,inside,fiber⟩ := ha
    exact (FibersOn.background p fiber inside i dep).partial_zero op hu
      (differentiableAt_pi.mp (D.field.core.realBackground_analytic _ (W.admissible a)).differentiableAt (p.node i))
      (p.selector_zero fresh)
  obtain ⟨r,hr,near⟩ := uniform_germs_of_regimes D.anchors (f := g) (g := fun _ => 0) zero
  exact ⟨r,hr,near.mono fun _ ha x hx hd => (ha x hx hd).self_of_nhds⟩

#print axioms FiberConstant.derivative
#print axioms FiberConstant.partial_zero
#print axioms Retention.FibersOn.background
#print axioms Retention.LocalFibers.retained_edge

end Retention
end Hilbert16.CleanRoom
