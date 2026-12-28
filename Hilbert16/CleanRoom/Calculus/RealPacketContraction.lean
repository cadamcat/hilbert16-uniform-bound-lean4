import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RealScaleVariation
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Equation
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.EquationAppend
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Field
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RealComparisonRoom
import Hilbert16.CleanRoom.Calculus.RealContractionMargin
import Hilbert16.CleanRoom.Calculus.RealLimitGerms
import Hilbert16.CleanRoom.Calculus.RealLimitRadius
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
import Hilbert16.CleanRoom.Calculus.RealUnknownJetComparison
import Hilbert16.CleanRoom.Calculus.UniformOrdinaryJets
import Hilbert16.EliminationCharts.ImplicitGraphScales
import Hilbert16.EliminationCharts.OrdinaryRequestRooms
/-! # The real contraction of the selected square from ordinary limits -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ImplicitRoots
open scoped Topology ContDiff

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}

/-- All real target sequences give the strict comparisons on the same
unknown ball once the actual scalar ordinary limits are available. The ball and
the ordinary room lie in a given neighbourhood of the hit, the limiting equation
has its own estimates there, and the room contains every strict comparison.
Source: `04-calculus.tex:561–586,675–687`. -/
theorem realPacketRoom_near (S : RealSquarePacketSystem P)
    (L : ∀ i, OrdinaryPacketLimit (S.field i))
    (free : ∀ i, S.context.freeDomain ⊆ (S.tuple.core i).freeDomain)
    (request : PacketRequest m (n + q) k (Fin.append b root))
    {near : Set (Space (n + q))} (nearOpen : IsOpen near) (nearBase : Fin.append b root ∈ near) :
    ∃ (r : ℝ) (V : Set (Space n)) (R : PacketRealImplicitRoom S), 0 < r ∧ IsOpen V ∧ b ∈ V ∧
      (∀ c ∈ V, ∀ x ∈ closedBall root r, Fin.append c x ∈ near ∧
        ‖(squareRealLinearization P).toContinuousLinearMap -
          fderiv ℝ (fun v => P.limitingEquation (Fin.append c v)) x‖ ≤
            1 / (8 * (‖(squareRealLinearization P).symm.toContinuousLinearMap‖ + 1))) ∧
      (∀ c ∈ V, ‖P.limitingEquation (Fin.append c root)‖ ≤
        r / (16 * (‖(squareRealLinearization P).symm.toContinuousLinearMap‖ + 1))) ∧
      ∀ y, StrictRealComparison S.equation (squareRealDomain S) (squareRealLinearization P) root r y →
        y ∈ R.problem.sourceDomain := by
  classical
  choose O _ valueBounds using
    fun i : Fin q => ordinaryJets_uniform_at_fixed_free (L i) 0 request
  choose Q _ derivativeBounds using
    fun i : Fin q => ordinaryJets_uniform_at_fixed_free (L i) 1 request
  obtain ⟨W, openW, baseW, matching⟩ := squareRealLimit_neighborhood S L
  let c₀ := Fin.append b root
  let U := W ∩ S.context.ordinaryDomain ∩
    ⋂ i : Fin q, (S.tuple.core i).ordinaryDomain ∩
      ((fun z : Space (n + q) => fun j => (z j : ℂ)) ⁻¹'
        ((O i).ordinary.smaller ∩ (Q i).ordinary.smaller))
  have continuousComplexify : Continuous (fun z : Space (n + q) => fun j => (z j : ℂ)) := by
    fun_prop
  have openU : IsOpen U := (openW.inter S.context.ordinaryDomain_open).inter
    (isOpen_iInter_of_finite fun i => (S.tuple.core i).ordinaryDomain_open.inter
      (((O i).ordinary.smaller_open.inter (Q i).ordinary.smaller_open).preimage continuousComplexify))
  have baseU : c₀ ∈ U :=
    ⟨⟨baseW, S.context.ordinary_contains⟩, mem_iInter.mpr fun i =>
      ⟨(S.tuple.core i).ordinary_contains, (O i).ordinary.contains_germ, (Q i).ordinary.contains_germ⟩⟩
  obtain ⟨r, rpos, V, openV, baseV, limitBounds, residualLimit⟩ :=
    squareRealLimit_radius P (nearOpen.inter openU) ⟨nearBase, baseU⟩
  have derivativeLimit := fun c (hc : c ∈ V) x (hx : x ∈ closedBall root r) =>
    And.intro (limitBounds c hc x hx).1.2 (limitBounds c hc x hx).2
  suffices cofinal : ∀ R : PacketRequest m (n + q) k (Fin.append b root),
      ∃ R' : PacketRequest m (n + q) k (Fin.append b root), R.Refines R' ∧
        ∀ T : PacketTargets S.context R', ∀ᶠ a in atTop,
          StrictRealComparison S.equation (squareRealDomain S) (squareRealLinearization P)
            root r (eraseGraphState (T.point a)) by
    obtain ⟨R, admits⟩ := realPacketRoom_admits S request rpos cofinal
    exact ⟨r, V, R, rpos, openV, baseV,
      fun c hc x hx => ⟨(limitBounds c hc x hx).1.1, (limitBounds c hc x hx).2.2⟩, residualLimit, admits⟩
  intro R
  let ordinary : Space (n + q) → Space n := fun z j => z (Fin.castAdd q j)
  let U' := ordinary ⁻¹' V
  have openU' : IsOpen U' := openV.preimage (by fun_prop)
  have baseU' : c₀ ∈ U' := by
    change ordinary (Fin.append b root) ∈ V
    simpa only [ordinary, Fin.append_left] using baseV
  obtain ⟨R', refines, sourceRoom⟩ :=
    Hilbert16.EliminationCharts.request_refine_ordinary_neighborhood R U' openU' baseU'
  refine ⟨R', refines, fun T => ?_⟩
  let J := squareRealLinearization P
  let ε₀ := r / (16 * (‖J.symm.toContinuousLinearMap‖ + 1))
  let ε₁ := 1 / (8 * (‖J.symm.toContinuousLinearMap‖ + 1))
  have ε₀pos : 0 < ε₀ := by dsimp [ε₀]; positivity
  have ε₁pos : 0 < ε₁ := by dsimp [ε₁]; positivity
  have allValues := eventually_all.mpr fun i : Fin q => valueBounds i ε₀pos (free i) T
  have allDerivatives := eventually_all.mpr fun i : Fin q => derivativeBounds i ε₁pos (free i) T
  filter_upwards [allValues, allDerivatives] with a values derivatives
  let y := eraseGraphState (T.point a)
  let w := packetFreeInput (T.point a)
  let c := packetOrdinaryInput y
  have readFree : packetFreeInput y = w := by
    funext j
    simp only [y, eraseGraphState, w, packetFreeInput, Fin.append_right]
  have hc : c ∈ V := by
    have old := sourceRoom (packetOrdinaryInput (T.point a)) (T.ordinary_range a)
    change ordinary (packetOrdinaryInput (T.point a)) ∈ V at old
    have same : c = ordinary (packetOrdinaryInput (T.point a)) := by
      funext j
      simp only [c, y, eraseGraphState, packetOrdinaryInput, ordinary, Fin.append_left]
    exact same ▸ old
  have inputs (x : Space q) : realOrdinaryGraphInput y x = Fin.append (Fin.append c x) w := by
    simp only [realOrdinaryGraphInput, c, readFree]
  have freeT : w ∈ S.context.freeDomain :=
    ((S.context.real_domain_product _).mp (T.point_admissible a)).2
  have room (x : Space q) (hx : x ∈ closedBall root r) : Fin.append y x ∈ squareRealDomain S := by
    have admitted := (derivativeLimit c hc x hx).1
    change squareRealProjection n k q (Fin.append y x) ∈
      S.context.realDomain ∩ ⋂ i, (S.tuple.core i).realDomain
    rw [squareRealProjection_append, inputs]
    refine ⟨(S.context.real_domain_product _).mpr ?_, mem_iInter.mpr fun i =>
      ((S.tuple.core i).real_domain_product _).mpr ?_⟩
    · simpa only [Fin.append_left, Fin.append_right] using And.intro admitted.1.2 freeT
    · simpa only [Fin.append_left, Fin.append_right] using
        And.intro (mem_iInter.mp admitted.2 i).1 (free i freeT)
  refine strictRealComparison_of_errors S.equation _ J root rpos y
    (fun x => P.limitingEquation (Fin.append c x)) room
    (fun x hx => (derivativeLimit c hc x hx).2.2) ?_ (residualLimit c hc) ?_
  · intro x hx
    obtain ⟨admitted, diff, _⟩ := derivativeLimit c hc x hx
    apply squareUnknownDerivative_comparison S P.limitingEquation y x (room x hx) diff ε₁pos
    intro i
    rw [inputs, ← (matching i).2 _ admitted.1.1 1]
    exact (derivatives i _ (mem_iInter.mp admitted.2 i).2.2).le
  · have admitted := (derivativeLimit c hc root (mem_closedBall_self rpos.le)).1
    apply (pi_norm_le_iff_of_nonneg ε₀pos.le).mpr
    intro i
    have bound := values i _ (mem_iInter.mp admitted.2 i).2.1
    have scalar : (S.equation (Fin.append y root) - P.limitingEquation (Fin.append c root)) i =
        (S.field i).value (Fin.append (Fin.append c root) w) - (L i).value (Fin.append c root) := by
      rw [Pi.sub_apply, S.equation_append, inputs, (matching i).1 admitted.1.1]
    rw [scalar]
    let t := Fin.append c root
    let f := fun u => (S.field i).value (Fin.append u w) - (L i).value u
    have expression : (S.field i).ordinaryJet 0 (Fin.append t w) - iteratedFDeriv ℝ 0 (L i).value t =
        iteratedFDeriv ℝ 0 f t := by
      have ordinary : (S.field i).ordinaryInput (Fin.append t w) = t := by
        funext j
        exact Fin.append_left _ _ _
      have freeInput : (S.field i).freeInput (Fin.append t w) = w := by
        funext j
        exact Fin.append_right _ _ _
      ext word
      simp only [RealPacketField.ordinaryJet, ordinary, freeInput, ContinuousMultilinearMap.sub_apply,
        iteratedFDeriv_zero_apply, f]
    change ‖(S.field i).ordinaryJet 0 (Fin.append t w) - iteratedFDeriv ℝ 0 (L i).value t‖ < ε₀ at bound
    rw [expression, norm_iteratedFDeriv_zero] at bound
    exact bound.le

/-- The real contraction room of the selected square.
Source: `04-calculus.tex:561–586,675–687`. -/
theorem realPacketRoom_of_ordinaryLimits (S : RealSquarePacketSystem P)
    (L : ∀ i, OrdinaryPacketLimit (S.field i))
    (free : ∀ i, S.context.freeDomain ⊆ (S.tuple.core i).freeDomain)
    (request : PacketRequest m (n + q) k (Fin.append b root)) :
    Nonempty (PacketRealImplicitRoom S) :=
  let ⟨_, _, R, _⟩ := realPacketRoom_near S L free request isOpen_univ (mem_univ _)
  ⟨R⟩

#print axioms realPacketRoom_near
#print axioms realPacketRoom_of_ordinaryLimits

end Hilbert16.CleanRoom
