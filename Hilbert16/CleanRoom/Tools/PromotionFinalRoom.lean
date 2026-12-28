import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Division
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.ReadingCut
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.RealRestriction
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.RegimeNear
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.RestrictionCofinalRoom
import Hilbert16.CleanRoom.Tools.RestrictionTailRoom
import Hilbert16.CleanRoom.Unit
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The common final room of a promoted physical calculation

A real identity on every admitted regime holds on a common
ordinary product with a fixed radius at the selected free
anchors. This final cut retains the power-sized source rooms and
the computed leading coefficient of the scalar.
Source: `05-elimination.tex:495–526,627–635,836–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  (E : Endpoint source)

/-- The selected common product room contains a uniform fixed
radius relative to the preceding real domain at all late anchors.
In particular every existing power-sized source room may be cut
at this radius without changing its exponent. -/
theorem cofinal_product_room_fixed (test : Space (E.n+E.k) → Prop)
    (holds : ∀ W : PacketRegimeWitness E.field.core, ∀ᶠ a in atTop, test (W.point a)) :
    ∃ (N : ℕ) (U : Set (Space E.n)) (V : Set (Space E.k)) (cut : Stage.cuttable E.slots U V),
      (∀ a, E.anchors.point (a+N) ∈ productSet U V) ∧
      (∀ x ∈ productSet U V, test x) ∧ ∃ δ : ℝ, 0 < δ ∧
        ∀ᶠ a in atTop, ∀ x ∈ E.field.core.realDomain,
          dist x (E.anchors.point a) < δ → x ∈ productSet U V := by
  obtain ⟨r,hr,box⟩ := ordinary_free_box E.anchors test holds 1
  let U := E.field.core.ordinaryDomain ∩ ball E.b r
  have openU : IsOpen U := E.field.core.ordinaryDomain_open.inter isOpen_ball
  have base : E.b ∈ U := ⟨E.field.core.ordinary_contains,mem_ball_self hr⟩
  have ord := E.anchors.ordinary_converges.eventually (openU.mem_nhds base)
  obtain ⟨N,tail⟩ := eventually_atTop.mp (box.and ord)
  let V := E.field.core.freeDomain ∩ ⋃ a : ℕ, ball (E.field.freeInput (E.anchors.point (a+N))) 1
  have openV : IsOpen V := E.field.core.freeDomain_open.inter (isOpen_iUnion fun _ => isOpen_ball)
  have inside : Inside E.field.core U V := ⟨openU,base,openV,fun x hx =>
    (E.field.core.real_domain_product _).mpr ⟨hx.1.1,hx.2.1⟩⟩
  have points (a : ℕ) : E.anchors.point (a+N) ∈ productSet U V := by
    refine ⟨(tail _ (Nat.le_add_left _ _)).2, ((E.field.core.real_domain_product _).mp
      (E.anchors.admissible _)).2, ?_⟩
    exact mem_iUnion.mpr ⟨a,mem_ball_self one_pos⟩
  let strict : StrictMono (fun a => a+N) := fun _ _ hab => Nat.add_lt_add_right hab _
  let selected := E.selectAnchors (fun a => a+N) strict
  have cut : Stage.cuttable E.slots U V := selected.history.restrictions U V inside points
  refine ⟨N,U,V,cut,points,?_,min (r/2) 1,lt_min (half_pos hr) one_pos,?_⟩
  · intro x hx
    obtain ⟨a,near⟩ := mem_iUnion.mp hx.2.2
    apply (tail _ (Nat.le_add_left _ _)).1 x (inside.2.2.2 hx)
    · intro j
      exact (dist_le_pi_dist (E.field.ordinaryInput x) E.b j).trans_lt (mem_ball.mp hx.1.2)
    · intro j
      have d := (dist_le_pi_dist (E.field.freeInput x) (E.field.freeInput (E.anchors.point (a+N))) j).trans_lt (mem_ball.mp near)
      rw [Real.dist_eq] at d
      exact d.le
  have ordSmall := Metric.tendsto_nhds.mp E.anchors.ordinary_converges (r/2) (half_pos hr)
  filter_upwards [ordSmall,eventually_ge_atTop N] with a ha hN x hx near
  obtain ⟨ho,hf⟩ := (E.field.core.real_domain_product _).mp hx
  have distanceOrd : dist (E.field.ordinaryInput x) (E.field.ordinaryInput (E.anchors.point a)) ≤ dist x (E.anchors.point a) := by
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro j
    exact dist_le_pi_dist x (E.anchors.point a) (Fin.castAdd E.k j)
  have distanceFree : dist (E.field.freeInput x) (E.field.freeInput (E.anchors.point a)) ≤ dist x (E.anchors.point a) := by
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro j
    exact dist_le_pi_dist x (E.anchors.point a) (Fin.natAdd E.n j)
  refine ⟨⟨ho,mem_ball.mpr ?_⟩,hf,?_⟩
  · have step := dist_triangle (E.field.ordinaryInput x) (E.field.ordinaryInput (E.anchors.point a)) E.b
    have bound := distanceOrd.trans_lt (near.trans_le (min_le_left _ _))
    change dist (E.field.ordinaryInput (E.anchors.point a)) E.b < r/2 at ha
    exact step.trans_lt (by linarith)
  · apply mem_iUnion.mpr
    refine ⟨a-N,mem_ball.mpr ?_⟩
    rw [Nat.sub_add_cancel hN]
    exact distanceFree.trans_lt (near.trans_le (min_le_right _ _))

/-- The paired leading coefficient is unchanged by the selected
product cut, and its nonzero value still gives a unit. -/
theorem selectedCut_unit (calculus : Packages.FormulaPacketClosure source)
    {s : ℕ → ℕ} (hs : StrictMono s) {U : Set (Space E.n)} {V : Set (Space E.k)}
    (cut : Stage.cuttable E.slots U V) (points : ∀ a, E.anchors.point (s a) ∈ productSet U V)
    (i : Fin (E.d+1)) (unit : E.UnitAt i) : (E.selectedCut hs cut points).endpoint.UnitAt i := by
  obtain ⟨nz,ok,positive,lim⟩ := unit
  have coeff := (E.normalized i nz (Option.some_get ok).symm).2.1
  have leading : ∀ sign, Germ.value (((E.slots i).core.tree.array sign).coeff (E.firstExponent i nz) : Germ (𝓝 E.b) ℂ) ≠ 0 := by
    intro sign
    rw [← coeff sign]
    exact (lim sign).1
  let Z := (E.selectedCut hs cut points).endpoint
  have nz' : ¬ (Z.slots i).core.tree.array.IsZero := nz
  let ν := Z.firstExponent i nz'
  let μ := E.firstExponent i nz
  have firstNew : FirstPairedExponent (Z.slots i).core ν := (first_paired_exponent _ nz').choose_spec
  have firstOld : FirstPairedExponent (Z.slots i).core μ := (first_paired_exponent (E.slots i).core nz).choose_spec
  have same : ν = μ := by
    apply le_antisymm
    · by_contra! h
      obtain ⟨s,nonzero⟩ := firstOld.1
      exact nonzero (firstNew.2 s _ (lt_of_not_ge h))
    · by_contra! h
      obtain ⟨s,nonzero⟩ := firstNew.1
      exact nonzero (firstOld.2 s _ (lt_of_not_ge h))
  apply Z.unit_of_first i calculus nz'
  intro sign
  change Germ.value (((Z.slots i).core.tree.array sign).coeff ν : Germ (𝓝 Z.b) ℂ) ≠ 0
  rw [same]
  exact leading sign

#print axioms cofinal_product_room_fixed
#print axioms selectedCut_unit

end Hilbert16.CleanRoom.Endpoint
