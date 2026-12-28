import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.BoundedPhysicalJets
import Hilbert16.CleanRoom.Tools.PhysicalCurveDirections
import Hilbert16.CleanRoom.Tools.PhysicalNormalizedFront
import Hilbert16.CleanRoom.Tools.RegularCurveGeometry
/-! # The physical regular inverse along the fresh independent input -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology ContDiff

variable {T : Type} {m n k r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {W U E Z J D Y : Endpoint source}
  {C : Segment Z J D} {V : Segment W U E} {L : Layout C 0 r}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 8000000 in
/-- The actual curve of the original normalized scalar follows the
regular inverse at the exact physical hits. Its derivative
coordinate has the same jet as the old transverse component
of the thickness curve, and every remaining coordinate retains
the power-small derivative comparison. -/
theorem physical_regular_curve (R : LiftRequest W U L)
    (calculus : Packages.FormulaPacketClosure source)
    (chron : R.Chronological V) (hits : V.Hits)
    {p : ℕ} (z : Fin Y.n) (prior : Y.Earlier W)
    (clock : ℕ → ℕ) (hclock : StrictMono clock)
    (physical : ∀ a, Y.inputAt W prior (W.anchors.point a) = Y.anchors.point (clock a))
    (regular : ∀ x ∈ W.field.core.realDomain,
      ambientJet (List.replicate (p-1) (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value
        (Y.inputAt W prior x) = x R.center.transverseIndex)
    (retained : ∀ i : Fin (Y.n+Y.k), i ≠ Fin.castAdd Y.k z →
      ∃ j : Fin (W.n+W.k), j ≠ R.center.transverseIndex ∧ ∀ x, Y.inputAt W prior x i = x j)
    (trans : R.retention.position R.center.transverseIndex = R.augmented.transverseIndex)
    {ρ : ℕ → ℝ} {power order accuracy : ℕ} (compare : R.compareAt V D E ρ power order accuracy)
    (fresh : R.mode.fresh=1) (j : Fin E.n) (first : j.val=0) (large : 1 < accuracy)
    (positive : ∀ᶠ a in atTop, 0 < V.hitScale ρ a) (decay : Tendsto (V.hitScale ρ) atTop (𝓝 0))
    (width : Tendsto (fun a => R.width.current U (V.atStart (E.anchors.point a)) / V.hitScale ρ a) atTop (𝓝 1))
    (equation : ∀ x ∈ E.field.core.realDomain,
      V.atStart x R.augmented.transverseIndex = R.width.current U (V.atStart x) * x (Fin.castAdd E.k j)) :
    let line := fun a (τ : ℝ) => E.anchors.point a + τ • Pi.single (Fin.castAdd E.k j) 1
    let g := fun a (τ : ℝ) => Y.inputAt W prior (V.input (line a τ))
    let F₀ := ambientJet (List.replicate (p-1) (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value
    let h := fun a (τ : ℝ) => g a τ (Fin.castAdd Y.k z)
    (∀ a, AnalyticAt ℝ (g a) 0 ∧ g a 0 = Y.anchors.point (clock (V.index a))) ∧
    (∃ K : ℝ, 0 < K ∧ ∀ᶠ a in atTop, ∀ q, 0 < q → q ≤ order →
      ‖iteratedDeriv q (g a) 0 - iteratedDeriv q (h a) 0 • Pi.single (Fin.castAdd Y.k z) 1‖ ≤
        K * V.hitScale ρ a ^ accuracy) ∧
    (∀ q, 0 < q → q ≤ order →
      Tendsto (fun a => iteratedDeriv q (F₀ ∘ g a) 0 / V.hitScale ρ a) atTop (𝓝 (if q=1 then 1 else 0)) ∧
      Tendsto (fun a => iteratedDeriv q (R.width.current U ∘ V.atStart ∘ line a) 0 / V.hitScale ρ a) atTop (𝓝 0)) := by
  dsimp only
  let dir : Space (E.n+E.k) := Pi.single (Fin.castAdd E.k j) 1
  let line (a : ℕ) (τ : ℝ) := E.anchors.point a + τ • dir
  let gu (a : ℕ) := V.atStart ∘ line a
  let gx (a : ℕ) := Y.inputAt W prior ∘ V.input ∘ line a
  let F₀ := ambientJet (List.replicate (p-1) (Fin.castAdd Y.k z)) (Y.slots (Fin.last Y.d)).value
  let hu (a : ℕ) (τ : ℝ) := gu a τ R.augmented.transverseIndex
  let hx (a : ℕ) (τ : ℝ) := gx a τ (Fin.castAdd Y.k z)
  have readInput (x : Space (E.n+E.k)) : V.input x = R.retention.project (V.atStart x) := by
    unfold Segment.input
    rw [chron.1]
  have lineAn (a : ℕ) : AnalyticAt ℝ (line a) 0 := by
    change AnalyticAt ℝ (fun τ : ℝ => E.anchors.point a + ((ContinuousLinearMap.id ℝ ℝ).smulRight dir) τ) 0
    exact analyticAt_const.add (ContinuousLinearMap.analyticAt _ _)
  have lineZero (a : ℕ) : line a 0 = E.anchors.point a := by simp [line]
  have gUAn (a : ℕ) : AnalyticAt ℝ (gu a) 0 := by
    have read := V.earlier.analytic_input _ (E.anchors.admissible a)
    rw [← lineZero a] at read
    exact read.comp (lineAn a)
  have gXAn (a : ℕ) : AnalyticAt ℝ (gx a) 0 := by
    have read := hits.analytic _ (E.anchors.admissible a)
    have old := prior.analytic_input _ (hits.inside (E.anchors.admissible a))
    have joined := old.comp read
    rw [← lineZero a] at joined
    exact joined.comp (lineAn a)
  have base (a : ℕ) : gx a 0 = Y.anchors.point (clock (V.index a)) := by
    change Y.inputAt W prior (V.input (line a 0)) = _
    rw [lineZero,hits.exact_hit]
    exact physical _
  let f := Y.inputAt W prior ∘ R.retention.project
  have gxEq (a : ℕ) : gx a = f ∘ gu a := by
    funext τ
    change Y.inputAt W prior (V.input (line a τ)) = _
    rw [readInput]
    rfl
  have reads : ∀ i, i ≠ Fin.castAdd Y.k z →
      ∃ j, j ≠ R.augmented.transverseIndex ∧ ∀ x, f x i = x j := by
    intro i ne
    obtain ⟨j,hj,read⟩ := retained i ne
    refine ⟨R.retention.position j,?_,?_⟩
    · rw [← trans]
      exact fun eq => hj (R.retention.position_injective eq)
    · intro x
      change Y.inputAt W prior (R.retention.project x) i = _
      rw [read,R.retention.project_eq]
      rfl
  have derivativeRead (a : ℕ) : F₀ ∘ gx a =ᶠ[𝓝 0] hu a := by
    have inside : ∀ᶠ τ in 𝓝 (0:ℝ), line a τ ∈ E.field.core.realDomain := by
      apply (lineAn a).continuousAt.tendsto.eventually
      apply E.field.core.realDomain_open.mem_nhds
      rw [lineZero]
      exact E.anchors.admissible a
    filter_upwards [inside] with t ht
    have read := regular (V.input (line a t)) (hits.inside ht)
    change F₀ (gx a t) = _ at read
    change F₀ (gx a t) = hu a t
    rw [read,readInput,R.retention.project_eq]
    change (V.atStart (line a t)) (R.retention.position R.center.transverseIndex) = _
    rw [trans]
    rfl
  obtain ⟨K,hK,small,jets⟩ := R.normalized_front_jet_with_width calculus compare fresh j first large
    positive decay width equation
  refine ⟨fun a => ⟨gXAn a,base a⟩,⟨K,hK,?_⟩,?_⟩
  · filter_upwards [small] with a ha q hq le
    have cmp := curve_remainder_of_reads f (gu a) (Fin.castAdd Y.k z) R.augmented.transverseIndex q
      (gUAn a).contDiffAt (by rw [← gxEq]; exact (gXAn a).contDiffAt) reads
    rw [← gxEq] at cmp
    have readHu : iteratedDeriv q (hu a) 0 = iteratedDeriv q (gu a) 0 R.augmented.transverseIndex :=
      iteratedDeriv_linear_postcomp (gu a) (ContinuousLinearMap.proj R.augmented.transverseIndex) q (gUAn a).contDiffAt
    have readHx : iteratedDeriv q (hx a) 0 = iteratedDeriv q (gx a) 0 (Fin.castAdd Y.k z) :=
      iteratedDeriv_linear_postcomp (gx a) (ContinuousLinearMap.proj (Fin.castAdd Y.k z)) q (gXAn a).contDiffAt
    rw [← readHu,← readHx] at cmp
    exact cmp.trans (ha q hq le)
  · intro q hq le
    refine ⟨?_,(jets q hq le).2.2⟩
    refine (jets q hq le).1.congr fun a => ?_
    change iteratedDeriv q (hu a) 0 / V.hitScale ρ a = iteratedDeriv q (F₀ ∘ gx a) 0 / V.hitScale ρ a
    rw [(derivativeRead a).iteratedDeriv_eq q]

#print axioms physical_regular_curve

end Hilbert16.CleanRoom.LiftRequest
