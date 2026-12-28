import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RetestDeterminations
import Hilbert16.CleanRoom.Calculus.RetestFiniteRecipe
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CurrentPrimitive
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrozenInto
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RetestLeaf
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.ActivePrimitiveReference
import Hilbert16.CleanRoom.Tools.PrefixFreeDrift
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RetestRelation
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Transport
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The primitive free slice on the retest clock

Matching fixes the original free inputs. The other retained inputs
may move by a quantity tending to zero, so the unit slice still
allows independent unit perturbations in the fresh inputs.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:383–400`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

private theorem Origin.unit_slice {U : Type} {M K N : ℕ} {G : FlagSignature M K}
    {c : Space N} {X : RealPacketField U G N c} {B : PacketRegimeWitness X.core}
    (O : Origin source X B) :
    ∀ᶠ a in atTop, ∀ x : Space K, dist x (X.freeInput (B.point a)) < 1 →
      (∀ j, x (O.oldFree j) = X.freeInput (B.point a) (O.oldFree j)) → x ∈ X.core.freeDomain := by
  cases O with
  | initial positive =>
    refine Eventually.of_forall fun a x _ same => ?_
    have eq : x = (prepareUniform P source.1.uniform).freeInput (A.point a) := funext same
    rw [eq]
    exact ((P.core.real_domain_product _).mp (A.admissible a)).2
  | expanded positive S free allowed ok =>
    let test := Refinement.tested source S free ok
    let shift : ℕ → ℕ := fun a => a + test.2.2.2.2.2.2.2.choose
    have hs : StrictMono shift := fun _ _ h => Nat.add_lt_add_right h _
    have points := test.2.2.2.2.2.2.2.choose_spec.choose_spec.1
    have room := Refinement.tested_slice source S free ok
    filter_upwards [hs.tendsto_atTop.eventually room] with a ha x near same
    have eq : (Refinement.field source S free ok).freeInput
        ((Refinement.anchors source S free ok).point a) =
        fun j => S.flag.sequence.scale (shift a) (S.signature.freeNode j) := by
      change packetFreeInput (test.2.2.2.2.2.2.2.choose_spec.choose.point a) = _
      rw [points a]
      funext j
      simp [Refinement.point, packetFreeInput, shift]
    rw [eq] at near same
    exact ha x near same

private theorem StageChain.start_slice {U : Type} {M K N d : ℕ} {G : FlagSignature M K}
    {c : Space N} {Y : Fin (d + 1) → RealPacketField U G N c}
    {B : PacketRegimeWitness (Y 0).core} {free : Fin k ↪o Fin K}
    (H : StageChain source free Y B) (initial : H.path = []) :
    ∀ᶠ a in atTop, ∀ x : Space K, dist x ((Y 0).freeInput (B.point a)) < 1 →
      (∀ j, x (free j) = (Y 0).freeInput (B.point a) (free j)) → x ∈ (Y 0).core.freeDomain := by
  cases H <;> try simp [StageChain.path, Position.append] at initial
  rename_i origin eq
  rw [eq]
  exact origin.unit_slice

/-- The selected primitive keeps the original fixed inputs on the
common clock of every matching. -/
theorem Retention.Primitive.sliceAlong {E J : Endpoint source} {g : Retention E.first J}
    {sub u v : ℕ → ℕ} (prim : g.Primitive sub) (hu : StrictMono u) (hv : StrictMono v)
    (matchAt : Matching (E := E) (J := J) u v) : SliceAlong g u v := by
  let h := E.first_earlier_active
  obtain ⟨hk, _, drift⟩ := h.freeDrift
  let old (a : ℕ) := J.field.freeInput (J.anchors.point (u a))
  let active (a : ℕ) := E.field.freeInput (E.anchors.point (v a))
  let same := prim.2.2.2.1
  have oldEq : ∀ᶠ a in atTop, ∀ i : Fin E.first.k,
      old a (g.free i) = E.first.field.freeInput (E.first.anchors.point (E.first.indexAt E h (v a))) i := by
    filter_upwards [hu.tendsto_atTop.eventually same.2.1, hu.tendsto_atTop.eventually same.2.2.1]
      with a proj idx i
    have times : sub (u a) = E.first.indexAt E h (v a) := E.first.history.strict.injective
      (idx.symm.trans ((matchAt a).1.trans (congrFun h.index_eq (v a))))
    rw [times] at proj
    have e := congrFun proj (Fin.natAdd E.first.n i)
    simp only [Retention.project, Fin.append_right] at e
    exact e
  have near : ∀ᶠ a in atTop, ∀ i : Fin E.first.k,
      dist (active a (Fin.cast hk i)) (old a (g.free i)) < 1 := by
    apply eventually_all.mpr
    intro i
    have limit := ((drift (Fin.cast hk i)).comp hv.tendsto_atTop).norm.eventually
      (gt_mem_nhds (by simp : ‖(0 : ℝ)‖ < 1))
    filter_upwards [limit, oldEq] with a close he
    rw [he i, dist_eq_norm]
    change ‖E.anchors.point (v a) (Fin.natAdd E.n (Fin.cast hk i)) -
      E.first.anchors.point (E.first.indexAt E h (v a)) (Fin.natAdd E.first.n i)‖ < 1
    simpa only [Fin.cast_cast, Fin.cast_eq_self, Function.comp_def, norm_zero] using close
  have slice := J.history.chain.start_slice prim.2.1
  filter_upwards [near, hu.tendsto_atTop.eventually slice] with a close room x retained fresh
  apply room x
  · apply (dist_pi_lt_iff one_pos).mpr
    intro j
    change dist (x j) (old a j) < 1
    by_cases keep : j ∈ range g.free
    · obtain ⟨i, rfl⟩ := keep
      rw [retained i (Fin.cast hk i) rfl]
      exact close i
    · rw [Real.dist_eq]
      exact fresh j keep
  · intro j
    change x (J.oldFree j) = old a (J.oldFree j)
    have align : Fin.cast hk (E.first.oldFree j) = E.oldFree j := h.oldFree.choose_spec j
    calc
      x (J.oldFree j) = x (g.free (E.first.oldFree j)) := congrArg x (g.oldFree j).symm
      _ = active a (Fin.cast hk (E.first.oldFree j)) := retained _ _ rfl
      _ = active a (E.oldFree j) := congrArg (active a) align
      _ = old a (J.oldFree j) := ((matchAt a).2 j).symm

namespace InductionCases

/-- The retest on the chosen clock supplies the determined retest
for each matching, using the unit slice of the selected primitive. -/
theorem retests_of_along
    (along : ∀ (I J : Endpoint source) (g : Retention I.first J), RetestAlong I J g) : Retests source := by
  classical
  intro E J g sub
  by_cases prim : g.Primitive sub
  · exact (along E J g).determined fun _ _ hu hv same => prim.sliceAlong hu hv same
  · exact fun matchAt _ => (prim matchAt.1).elim

#print axioms Retention.Primitive.sliceAlong
#print axioms retests_of_along

end InductionCases
end Hilbert16.CleanRoom
