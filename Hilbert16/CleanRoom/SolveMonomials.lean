import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.OrdinaryPull
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionCompose
import Hilbert16.CleanRoom.RegionDeriv
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.SolveFieldsNear
import Hilbert16.CleanRoom.SolveFrozen
import Hilbert16.CleanRoom.SolveGraphs
import Hilbert16.CleanRoom.SolveRootMaps
import Hilbert16.CleanRoom.SolveScalarNear
import Hilbert16.CleanRoom.SolveSlotNear
import Hilbert16.CleanRoom.SolveSlotsReplay
import Hilbert16.CleanRoom.SolvedPrefix
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Transport
/-! # The monomial comparisons of a replay across a solve

The scales of a solved stage are the scales before, read along the graph of
the root: the solved chart retains the scale functions of the old slots on
its room. So a monomial in the scales of the solved center stage is the old
monomial read along the center graph, and the comparisons of the lifted
slots with the selected center monomials pass across the solve like the
slot comparisons.
Source: `04-calculus.tex:943–953,1068–1105`, `05-elimination.tex:319–332,528–556`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

section Agree

variable {N : ℕ} {a : ℕ → Space N} {ρ : ℕ → ℝ} {power : ℕ} {slice : ℕ → Set (Space N)}

/-- A comparison passes to families agreeing near every point of the cut
balls; their smoothness comes from the comparison. -/
theorem NearIn.of_agree' {order A : ℕ} {f f' g g' : ℕ → Space N → ℝ}
    (h : NearIn a ρ power slice order A f' g')
    (agreeF : ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ x ∈ region a ρ power slice c i,
      f i =ᶠ[𝓝 x] f' i)
    (agreeG : ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ x ∈ region a ρ power slice c i,
      g' i =ᶠ[𝓝 x] g i)
    (nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i) :
    NearIn a ρ power slice order A f g := by
  obtain ⟨c, K, hc, hK, ev⟩ := h
  obtain ⟨c₁, hc₁, ev₁⟩ := agreeF
  obtain ⟨c₂, hc₂, ev₂⟩ := agreeG
  refine ⟨min c (min c₁ c₂), K, lt_min hc (lt_min hc₁ hc₂), hK, ?_⟩
  filter_upwards [ev, ev₁, ev₂, nonneg] with i e e₁ e₂ hρ x hx
  have scale : 0 ≤ ρ i ^ power := pow_nonneg hρ power
  obtain ⟨sf, sg, d⟩ := e x (mem_region_of_le scale (min_le_left _ _) hx)
  have h₁ := e₁ x (mem_region_of_le scale ((min_le_right _ _).trans (min_le_left _ _)) hx)
  have h₂ := e₂ x (mem_region_of_le scale ((min_le_right _ _).trans (min_le_right _ _)) hx)
  refine ⟨sf.congr_of_eventuallyEq h₁, sg.congr_of_eventuallyEq h₂.symm, fun j hj => ?_⟩
  have diff : (fun z => f i z - g i z) =ᶠ[𝓝 x] fun z => f' i z - g' i z := by
    filter_upwards [h₁, h₂] with z a b
    rw [a, b]
  rw [(diff.iteratedFDeriv ℝ j).self_of_nhds]
  exact d j hj

end Agree

section Scale

variable {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {indices : Fin q → Fin (d + 1)} {ready : Stage.SolverReady Y} {reg : Stage.Regular Y indices}

/-- On its room, a solved slot has the scales of the slot before at the
graph input. -/
theorem scalar_scale_eq (J : Stage.Solution Y indices ready reg) (i : Fin (d + 1))
    {y : Space (n + k)} (hy : y ∈ (J.scalar i).core.realDomain) :
    (J.scalar i).scale y = (Y i).scale (realOrdinaryGraphInput y (J.2.1.value y)) := by
  have v := (J.2.2.2.property.2.1 i).real y hy
  rw [← (Stage.scalar_scale (J.scalar i) y hy).2]
  exact v.2.2

/-- Near a point of the solved room, a monomial in the solved scales is the
monomial before read along the graph of the root. -/
theorem monomial_eventuallyEq (J : Stage.Solution Y indices ready reg) (γ : Space m)
    {y : Space (n + k)} (hy : y ∈ (J.scalar 0).core.realDomain) :
    monomialValue (J.scalar 0) γ =ᶠ[𝓝 y]
      fun y => monomialValue (Y 0) γ (realOrdinaryGraphInput y (J.2.1.value y)) := by
  filter_upwards [(J.scalar 0).core.realDomain_open.mem_nhds hy] with y' hy'
  simp only [monomialValue, scalar_scale_eq J 0 hy']

end Scale

variable {TU : Type} {MU NU KU dU q : ℕ} {GU : FlagSignature MU KU} {bU : Space NU}
  {u : Space q} {YU : Fin (dU + 1) → RealPacketField TU GU (NU + q) (Fin.append bU u)}
  {idx : Fin q → Fin (dU + 1)} {readyU : Stage.SolverReady YU} {regU : Stage.Regular YU idx}
  {TW : Type} {MW NW KW dW : ℕ} {GW : FlagSignature MW KW} {bW : Space NW}
  {uW : Space q} {YW : Fin (dW + 1) → RealPacketField TW GW (NW + q) (Fin.append bW uW)}
  {idxW : Fin q → Fin (dW + 1)} {readyW : Stage.SolverReady YW} {regW : Stage.Regular YW idxW}

/-- A monomial read along the center graph agrees, near the points of the
selected solved center room, with the selected solved center monomial. -/
theorem select_monomial_eventuallyEq (JU : Stage.Solution YU idx readyU regU) {NW KW : ℕ}
    (σ : Fin NU → Fin NW) (τF : Fin KU → Fin KW) (γ : Space MU) {y : Space (NW + KW)}
    (hy : select σ τF y ∈ (JU.scalar 0).core.realDomain) :
    (fun y => (monomialValue (YU 0) γ ∘ select (passiveSigma σ q) τF)
        (realOrdinaryGraphInput y (JU.2.1.value (select σ τF y)))) =ᶠ[𝓝 y]
      monomialValue (JU.scalar 0) γ ∘ select σ τF := by
  have e := (monomial_eventuallyEq JU γ hy).comp_tendsto ((select σ τF).continuous.tendsto y)
  have eq : (fun y => (monomialValue (YU 0) γ ∘ select (passiveSigma σ q) τF)
      (realOrdinaryGraphInput y (JU.2.1.value (select σ τF y)))) =
      (fun y => monomialValue (YU 0) γ (realOrdinaryGraphInput y (JU.2.1.value y))) ∘
        select σ τF := by
    funext y
    simp only [Function.comp_apply, select_graphInput]
  rw [eq]
  exact e.symm

/-- The monomial comparisons of a replay pass across a solve. -/
theorem solve_monomials_replay (JW : Stage.Solution YW idxW readyW regW)
    (JU : Stage.Solution YU idx readyU regU) (σ : Fin NU → Fin NW) (τF : Fin KU → Fin KW)
    (τB : Fin (dU + 1) → Fin (dW + 1)) (hidx : ∀ l, idxW l = τB (idx l))
    {r : ℕ} (τM : Fin r → Fin (dW + 1)) (γs : Fin r → Space MU)
    {k₁ : ℕ} (freeW : Fin k₁ → Fin KW) {α : ℕ → Space (NW + KW)} {v : ℕ → Space q}
    {ρ : ℕ → ℝ} {power budget budget' : ℕ} (hbudget : budget' + power + 2 ≤ budget)
    (lim : Tendsto ρ atTop (𝓝 0)) (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1)
    (hvW : Tendsto v atTop (𝓝 JW.1.problem.root))
    (hvU : Tendsto v atTop (𝓝 JU.1.problem.root))
    (zero : ∀ᶠ i in atTop, solveFields YU idx readyU regU
      (select (passiveSigma σ q) τF (realOrdinaryGraphInput (α i) (v i))) = 0)
    (roomW : RoomIn (fun i => realOrdinaryGraphInput (α i) (v i)) ρ power
      (frozenSlice freeW fun i => realOrdinaryGraphInput (α i) (v i)) (YW 0).core.realDomain)
    (roomU : RoomIn (fun i => realOrdinaryGraphInput (α i) (v i)) ρ power
      (frozenSlice freeW fun i => realOrdinaryGraphInput (α i) (v i))
      (select (passiveSigma σ q) τF ⁻¹' (YU 0).core.realDomain))
    (slots : ∀ o A, o + A ≤ budget → ∀ l,
      NearIn (fun i => realOrdinaryGraphInput (α i) (v i)) ρ power
        (frozenSlice freeW fun i => realOrdinaryGraphInput (α i) (v i)) o A
        (fun _ => (YW (τB l)).value) (fun _ => (YU l).value ∘ select (passiveSigma σ q) τF) ∧
      GrowIn (fun i => realOrdinaryGraphInput (α i) (v i)) ρ power
        (frozenSlice freeW fun i => realOrdinaryGraphInput (α i) (v i)) o 0
        (fun _ => (YU l).value ∘ select (passiveSigma σ q) τF))
    (monomials : ∀ o A, o + A ≤ budget → ∀ t,
      NearIn (fun i => realOrdinaryGraphInput (α i) (v i)) ρ power
        (frozenSlice freeW fun i => realOrdinaryGraphInput (α i) (v i)) o A
        (fun _ => (YW (τM t)).value)
        (fun _ => monomialValue (YU 0) (γs t) ∘ select (passiveSigma σ q) τF) ∧
      GrowIn (fun i => realOrdinaryGraphInput (α i) (v i)) ρ power
        (frozenSlice freeW fun i => realOrdinaryGraphInput (α i) (v i)) o 0
        (fun _ => monomialValue (YU 0) (γs t) ∘ select (passiveSigma σ q) τF))
    (roomW' : RoomIn α ρ power (frozenSlice freeW α) (JW.scalar 0).core.realDomain)
    (roomU' : RoomIn α ρ power (frozenSlice freeW α)
      (select σ τF ⁻¹' (JU.scalar 0).core.realDomain)) :
    ∀ o A, o + A ≤ budget' → ∀ t,
      NearIn α ρ power (frozenSlice freeW α) o A (fun _ => (JW.scalar (τM t)).value)
        (fun _ => monomialValue (JU.scalar 0) (γs t) ∘ select σ τF) ∧
      GrowIn α ρ power (frozenSlice freeW α) o 0
        (fun _ => monomialValue (JU.scalar 0) (γs t) ∘ select σ τF) := by
  have nonneg : ∀ᶠ i in atTop, 0 ≤ ρ i := unit.mono fun _ h => h.1.le
  have srcW : RoomIn α ρ power (frozenSlice freeW α) JW.1.problem.sourceDomain := by
    obtain ⟨c, hc, ev⟩ := roomW'
    exact ⟨c, hc, ev.mono fun i hi y hy => JW.source_of_scalar (hi hy)⟩
  have srcU : RoomIn α ρ power (frozenSlice freeW α)
      (select σ τF ⁻¹' JU.1.problem.sourceDomain) := by
    obtain ⟨c, hc, ev⟩ := roomU'
    exact ⟨c, hc, ev.mono fun i hi y hy => JU.source_of_scalar (hi hy)⟩
  intro o A hoA t
  obtain ⟨A₁, hA₁⟩ : ∃ x, max A (power + 1) = x := ⟨_, rfl⟩
  have hAA : A ≤ A₁ := by rw [← hA₁]; exact le_max_left _ _
  have hpA : power < A₁ := by
    rw [← hA₁]; exact lt_of_lt_of_le (Nat.lt_succ_self power) (le_max_right _ _)
  have hA₁b : o + 1 + A₁ ≤ budget := by
    rw [← hA₁]
    rcases le_total A (power + 1) with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  have fieldsNear := (solveFields_of_slots (readyW := readyW) (regW := regW) (readyU := readyU)
    (regU := regU) (passiveSigma σ q) τF τB hidx roomW roomU
    (fun l => (slots (o + 1) A₁ hA₁b l).1) (fun l => (slots (o + 1) A₁ hA₁b l).2) nonneg).1
  have fieldsGrow := (solveFields_of_slots (readyW := readyW) (regW := regW) (readyU := readyU)
    (regU := regU) (passiveSigma σ q) τF τB hidx roomW roomU
    (fun l => (slots (o + 1 + 1) 0 (by omega) l).1)
    (fun l => (slots (o + 1 + 1) 0 (by omega) l).2) nonneg).2
  obtain ⟨cU, hcU, evU⟩ := roomU'
  have agreeU : ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ y ∈ region α ρ power (frozenSlice freeW α) c i,
      (fun y => (monomialValue (YU 0) (γs t) ∘ select (passiveSigma σ q) τF)
        (realOrdinaryGraphInput y (JU.2.1.value (select σ τF y)))) =ᶠ[𝓝 y]
      monomialValue (JU.scalar 0) (γs t) ∘ select σ τF :=
    ⟨cU, hcU, evU.mono fun i hi y hy => select_monomial_eventuallyEq JU σ τF (γs t) (hi hy)⟩
  refine ⟨?_, ?_⟩
  · have hJ := (monomials o A₁ (by omega) t).1
    have gJ := (monomials (o + 2) 0 (by omega) t).2
    have base := solve_slot_near JW JU σ τF freeW hpA lim unit hvW hvU zero srcW srcU
      fieldsNear fieldsGrow hJ gJ
    obtain ⟨cW, hcW, evW⟩ := roomW'
    have nearS := NearIn.of_agree' base
      ⟨cW, hcW, evW.mono fun i hi y hy => scalar_eventuallyEq JW (τM t) (hi hy)⟩ agreeU nonneg
    exact NearIn.of_le nearS le_rfl hAA unit
  · have gJ := (monomials o 0 (by omega) t).2
    obtain ⟨-, growU⟩ := solve_graph_growD JW JU σ τF freeW (Nat.le_add_left 1 o) hpA lim unit
      hvW hvU zero srcW srcU fieldsNear fieldsGrow (Nat.le_succ o)
    obtain ⟨mapsU, -⟩ := solve_graph_maps JW JU σ τF freeW (Nat.le_add_left 1 o) hpA lim unit
      hvW hvU zero srcW srcU fieldsNear fieldsGrow
    have pulled := GrowIn.comp_right' gJ growU mapsU unit
    rw [mul_zero, add_zero] at pulled
    exact GrowIn.of_eventuallyEq pulled agreeU nonneg

#print axioms NearIn.of_agree'
#print axioms scalar_scale_eq
#print axioms monomial_eventuallyEq
#print axioms select_monomial_eventuallyEq
#print axioms solve_monomials_replay

end Hilbert16.CleanRoom
