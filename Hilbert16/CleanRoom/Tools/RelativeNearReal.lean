import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestDeterminations
import Hilbert16.CleanRoom.Calculus.RetestFreeCorrectionCase
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.CorrectedPrimitiveTests
import Hilbert16.CleanRoom.Tools.RelativeCommonRootReal
import Hilbert16.CleanRoom.Tools.RelativeRealScales
/-! # The common fixed ordinary room of two primitive tests

The analytic germ formulas agree in a fixed ordinary neighborhood
of the limiting input. This suffices at every admitted common free
input, including the corrected references. Source:
`04-calculus.tex:1121–1137`, `05-elimination.tex:383–401`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {O E D : Endpoint source} (p : Retention E D)

/-- The real comparison holds in a fixed ordinary neighborhood of
the limiting ordinary input, with all admitted common free inputs. -/
def CommonRealNear : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ x ∈ D.field.core.realDomain, p.project x ∈ E.field.core.realDomain →
    dist (D.field.ordinaryInput x) D.b < R →
    D.input x = E.input (p.project x) ∧
      (∀ i, D.field.scale x (p.node i) = E.field.scale (p.project x) i) ∧
      ∀ i, (D.slots (p.slot i)).value x = (E.slots i).value (p.project x)

/-- The two root tests fix the original scalar and retained background
rows. The new comparison of the earlier inserted ordinary germs only
has to hold on a common ordinary neighborhood. -/
theorem commonRealNear_of_root_tests (r : Retention O E) (s : Retention O D)
    (ordinary : ∀ i, p.ordinary (r.ordinary i) = s.ordinary i)
    (free : ∀ j, p.free (r.free j) = s.free j)
    (node : ∀ i, p.node (r.node i) = s.node i)
    (slot : ∀ i, p.slot (r.slot i) = s.slot i) (all : Function.Surjective r.slot)
    (oldRoom : ∀ x ∈ E.field.core.realDomain, r.project x ∈ O.field.core.realDomain)
    (old : r.CommonReal) (new : s.CommonReal)
    (oldBg : ∀ x ∈ E.field.core.realDomain, ∀ i,
      E.field.core.realBackgroundFunction x (r.node i) = O.field.core.realBackgroundFunction (r.project x) i)
    (newBg : ∀ x ∈ D.field.core.realDomain, ∀ i,
      D.field.core.realBackgroundFunction x (s.node i) = O.field.core.realBackgroundFunction (s.project x) i)
    (insertedBg : ∀ᶠ u in 𝓝 D.b, ∀ i, i ∉ range r.node → i ∉ range E.F.freeNode →
      ∀ x ∈ D.field.core.realDomain, p.project x ∈ E.field.core.realDomain →
      D.field.ordinaryInput x = u →
      D.field.core.realBackgroundFunction x (p.node i) = E.field.core.realBackgroundFunction (p.project x) i) :
    p.CommonRealNear := by
  obtain ⟨R,Rpos,localBg⟩ := Metric.mem_nhds_iff.mp insertedBg
  refine ⟨R,Rpos,fun x hx hy near => ?_⟩
  have projection := r.project_comp p s ordinary free x
  have oldCompare := old (p.project x) hy (oldRoom _ hy)
  have newCompare := new x hx (projection ▸ oldRoom _ hy)
  have bg (i : Fin E.m) (dep : i ∉ range E.F.freeNode) :
      D.field.core.realBackgroundFunction x (p.node i) = E.field.core.realBackgroundFunction (p.project x) i := by
    by_cases h : i ∈ range r.node
    · obtain ⟨j,rfl⟩ := h
      rw [node,newBg x hx,oldBg _ hy,projection]
    · exact localBg (mem_ball.mpr near) i h dep x hx hy rfl
  refine ⟨newCompare.1.trans ((congrArg O.input projection).symm.trans oldCompare.1.symm),fun i => ?_,fun j => ?_⟩
  · exact (congrFun (RealPacketField.scale_eq_real D.field x hx) (p.node i)).trans
      ((p.realScale_of_background hx hy bg i).trans (congrFun (RealPacketField.scale_eq_real E.field (p.project x) hy) i).symm)
  · obtain ⟨i,rfl⟩ := all j
    rw [slot,newCompare.2.2 i,oldCompare.2.2 i,projection]

/-- A common real comparison on one fixed ordinary neighborhood
supplies the comparison boxes at all actual reference centers. -/
theorem boxAt_of_commonRealNear (common : p.CommonRealNear) {y : ℕ → Space (D.n+D.k)}
    (inside : ∀ a, y a ∈ D.field.core.realDomain)
    (projected : ∀ a, p.project (y a) ∈ E.field.core.realDomain) : p.BoxAt y := by
  obtain ⟨R,Rpos,compare⟩ := common
  obtain ⟨rD,hrD,roomD⟩ := Metric.mem_nhds_iff.mp
    (D.field.core.ordinaryDomain_open.mem_nhds D.field.core.ordinary_contains)
  obtain ⟨rE,hrE,roomE⟩ := Metric.mem_nhds_iff.mp
    (E.field.core.ordinaryDomain_open.mem_nhds E.field.core.ordinary_contains)
  refine ⟨min R (min rD rE),lt_min Rpos (lt_min hrD hrE),Eventually.of_forall fun a => ?_⟩
  have adD := ((D.field.core.real_domain_product _).mp (inside a)).2
  have adE := ((E.field.core.real_domain_product _).mp (projected a)).2
  obtain ⟨εD,hεD,freeD⟩ := Metric.mem_nhds_iff.mp (D.field.core.freeDomain_open.mem_nhds adD)
  obtain ⟨εE,hεE,freeE⟩ := Metric.mem_nhds_iff.mp (E.field.core.freeDomain_open.mem_nhds adE)
  refine ⟨min εD εE,lt_min hεD hεE,fun x ho hf => ?_⟩
  have hx : x ∈ D.field.core.realDomain := (D.field.core.real_domain_product _).mpr
    ⟨roomD (mem_ball.mpr (ho.trans_le (le_trans (min_le_right _ _) (min_le_left _ _)))),
      freeD (mem_ball.mpr (hf.trans_le (min_le_left _ _)))⟩
  have pord : dist (E.field.ordinaryInput (p.project x)) E.b ≤ dist (D.field.ordinaryInput x) D.b := by
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro j
    have e := dist_le_pi_dist (D.field.ordinaryInput x) D.b (p.ordinary j)
    rw [p.base j] at e
    simpa only [RealPacketField.ordinaryInput,packetOrdinaryInput,project,Fin.append_left] using e
  have pfree : dist (E.field.freeInput (p.project x)) (E.field.freeInput (p.project (y a))) ≤
      dist (D.field.freeInput x) (D.field.freeInput (y a)) := by
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro j
    simpa only [RealPacketField.freeInput,packetFreeInput,project,Fin.append_right] using
      (dist_le_pi_dist (D.field.freeInput x) (D.field.freeInput (y a)) (p.free j))
  have hy : p.project x ∈ E.field.core.realDomain := (E.field.core.real_domain_product _).mpr
    ⟨roomE (mem_ball.mpr ((pord.trans_lt ho).trans_le (le_trans (min_le_right _ _) (min_le_right _ _)))),
      freeE (mem_ball.mpr ((pfree.trans_lt hf).trans_le (min_le_right _ _)))⟩
  exact ⟨hx,hy,compare x hx hy (ho.trans_le (min_le_left _ _))⟩

/-- The same fixed ordinary room and exact numerical/array receipts
supply the real and formal parts of the relative primitive test. -/
theorem sameStage_of_commonRealNear (sub : ℕ → ℕ) (strict : StrictMono sub)
    (anchor : ∀ a, p.project (D.anchors.point a) = E.anchors.point (sub a))
    (index : ∀ a, D.index a = E.index (sub a))
    (common : p.CommonRealNear) (arrays : ∀ i, p.arrays i) : p.SameStage sub := by
  refine ⟨strict,Eventually.of_forall anchor,Eventually.of_forall index,?_,arrays⟩
  exact p.boxAt_of_commonRealNear common D.anchors.admissible
    (fun a => (anchor a).symm ▸ E.anchors.admissible (sub a))

/-- The fixed ordinary neighborhood of the common primitive tests
also pays the actual corrected-prefix input construction. -/
theorem correctedInputs_of_commonRealNear {X J : Endpoint source} (g : Retention X.first J)
    {sub : ℕ → ℕ} (initial : g.Primitive sub) (common : g.CommonRealNear)
    (slice : ∀ᶠ a in atTop, ∀ x : Space J.k,
      dist x (J.field.freeInput (J.anchors.point a)) < 1 →
      (∀ i, x (J.oldFree i) = J.field.freeInput (J.anchors.point a) (J.oldFree i)) →
      x ∈ J.field.core.freeDomain) : g.CorrectedInputsRetested (E := X) := by
  exact g.correctedInputs_of_boxes initial (fun _ inside projected => g.boxAt_of_commonRealNear common inside projected) slice

#print axioms commonRealNear_of_root_tests
#print axioms boxAt_of_commonRealNear
#print axioms sameStage_of_commonRealNear
#print axioms correctedInputs_of_commonRealNear

end Hilbert16.CleanRoom.Retention
