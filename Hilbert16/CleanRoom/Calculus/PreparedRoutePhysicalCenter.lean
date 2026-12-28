import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterInterval
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterNumerical
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalFromReading
import Hilbert16.CleanRoom.Calculus.PreparedRouteExactEquations
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaReads
import Hilbert16.CleanRoom.Calculus.PreparedRouteFrozenLimit
import Hilbert16.CleanRoom.Calculus.PreparedRouteHistory
import Hilbert16.CleanRoom.Calculus.PreparedRoutePhysicalJetLimits
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Calculus.PreparedRouteRegularStep
import Hilbert16.CleanRoom.Calculus.RetestPositive
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Direction
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReverseTaylor
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.EliminationCharts.PacketReferenceTargets
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # A physical Taylor interval on the selected prepared derivative graph -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft.PreparedRegularStep

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open scoped Topology

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space 1}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {later : LaterWordsFamily}
  {idx : Fin 1 → Fin (d + 1)} {ready : Stage.SolverReady Y} {reg : Stage.Regular Y idx}
  (step : PreparedRegularStep (@later m n k b) (Stage.system Y idx ready reg) Y B)

variable {rootTag : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField rootTag F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  (H : PreparedChain later source free Y B)

/-- At the selected derivative center the physical interval inherits
the differentiated bounds of the normalized prepared field. The
returned clock only discards an initial segment of the selected graph.
Source: `04-calculus.tex:197–205,356–402,561–586,675–687`;
`05-elimination.tex:737–784,818–869`. -/
theorem exists_physical_center_line_from_slot
    (i : Fin (d + 1)) (p l : ℕ)
    {g : Space (n + 1) → ℝ} (an : AnalyticAt ℝ g (Fin.append b u))
    (coeff : ∀ side, ((Y i).core.tree.array side).coeff 0 = realCoefficientGerm g an)
    (lower : iteratedFDeriv ℝ (p - 1) g (Fin.append b u) (fun _ => Pi.single (Fin.last n) 1) = 0)
    (top : iteratedFDeriv ℝ p g (Fin.append b u) (fun _ => Pi.single (Fin.last n) 1) ≠ 0)
    (equation : ∀ x ∈ (Y 0).core.realDomain, (Y (idx 0)).value x =
      ambientJet (List.replicate (p - 1) (Fin.castAdd k (Fin.last n))) (Y i).value x) :
    let Q := Y i
    let W := packetRestriction_regime_tail (H.ready.1.2.2.1 i) B 0
      (fun a => (H.ready.1.2.2.2 i).symm.subset (B.admissible a))
    let f : PacketFormula (d + 1) (n + 1) m k :=
      (PacketFormula.base i).centerSum (Fin.last n) p l (p - 1)
    ∃ (N : ℕ) (C : PreparedCenterLine Q W (Fin.last n) p l
      (fun a => value Y f (step.centerInput (a + N)))),
      C.clock = step.clock ∘ (fun a => a + N) ∧ C.center = step.centerInput ∘ (fun a => a + N) := by
  let z := Fin.last n
  let Q := Y i
  let W := packetRestriction_regime_tail (H.ready.1.2.2.1 i) B 0
    (fun a => (H.ready.1.2.2.2 i).symm.subset (B.admissible a))
  let f : PacketFormula (d + 1) (n + 1) m k :=
    (PacketFormula.base i).centerSum z p l (p - 1)
  have cut := H.ready.1.2.2.1 i
  have law := H.ready.1.1.complex i
  have read : EqOn Q.value Q.value Q.core.realDomain := fun _ _ => rfl
  have convergenceW := Route.selected_directional_jet_tendsto_frozen (B := B) law cut read
    (H.ready.2 i) an coeff z (p - 1) B.point id strictMono_id B.ordinary_converges (fun _ => rfl)
  rw [lower] at convergenceW
  have zeroLimit (j : Fin 1) : Tendsto (fun a => (Y (idx j)).value (B.point a)) atTop (𝓝 0) := by
    rw [Subsingleton.elim j 0]
    exact convergenceW.congr fun a => (equation _ (B.admissible a)).symm
  obtain ⟨small, ordinary, interval⟩ := step.center_line_near zeroLimit
  let c := iteratedFDeriv ℝ p g (Fin.append b u) (fun _ => Pi.single z 1)
  have hc : c ≠ 0 := top
  have limitTop : Tendsto (fun a => ambientJet (List.replicate p (Fin.castAdd k z))
      Q.value (step.centerInput a)) atTop (𝓝 c) :=
    Route.selected_directional_jet_tendsto_frozen (B := B) law cut read (H.ready.2 i)
      an coeff z p step.centerInput step.clock step.strict ordinary
      (fun a => funext (step.centerInput_free a))
  obtain ⟨next, nextLaw, nextCut, nextRead, nextPos, _⟩ :=
    Route.exists_selected_independent_jet law cut read (H.ready.2 i) (List.replicate (p + 1) (Fin.castAdd k z))
  have bounded := boundedNear_of_restriction (A := B) nextCut nextRead nextLaw nextPos
  obtain ⟨r, M, hr, _, near⟩ := bounded
  obtain ⟨s, hs, room⟩ := Metric.isOpen_iff.mp Q.core.ordinaryDomain_open _ Q.core.ordinary_contains
  have all : ∀ᶠ a in atTop, ∀ t ∈ uIcc (0 : ℝ) (step.centerDisplacement a),
      let x := coordinateLine (Fin.castAdd k z) (step.centerInput a) 1 t
      x ∈ Q.core.realDomain ∧ |ambientJet (List.replicate (p + 1) (Fin.castAdd k z)) Q.value x| ≤ M := by
    filter_upwards [interval (min r s) (lt_min hr hs), step.strict.tendsto_atTop.eventually near] with a h near t ht
    let x := coordinateLine (Fin.castAdd k z) (step.centerInput a) 1 t
    have there : packetOrdinaryInput x ∈ ball (Fin.append b u) (min r s) := h t ht
    have freeEq : packetFreeInput x = packetFreeInput (B.point (step.clock a)) := step.center_line_free a t
    have freeMem : packetFreeInput (B.point (step.clock a)) ∈ Q.core.freeDomain :=
      ((Q.core.real_domain_product _).mp (W.admissible (step.clock a))).2
    have atFree : packetFreeInput x ∈ Q.core.freeDomain := by
      rwa [freeEq]
    have hx : x ∈ Q.core.realDomain := (Q.core.real_domain_product x).mpr
      ⟨room (ball_subset_ball (min_le_right _ _) there), atFree⟩
    refine ⟨hx, ?_⟩
    have exactInput : Fin.append (packetOrdinaryInput x) (packetFreeInput (B.point (step.clock a))) = x := by
      rw [← freeEq]
      exact Fin.append_castAdd_natAdd
    have bound := near (packetOrdinaryInput x) (ball_subset_ball (min_le_left _ _) there)
    change |ambientJet (List.replicate (p + 1) (Fin.castAdd k z)) Q.value
      (Fin.append (packetOrdinaryInput x) (packetFreeInput (B.point (step.clock a))))| ≤ M at bound
    rw [exactInput] at bound
    exact bound
  obtain ⟨N, all⟩ := eventually_atTop.mp all
  let shift (a : ℕ) := a + N
  have strict : StrictMono shift := fun _ _ h => Nat.add_lt_add_right h _
  have members (a : ℕ) := all (shift a) (Nat.le_add_left _ _)
  have gap (a : ℕ) : ambientJet (List.replicate (p - 1) (Fin.castAdd k z)) Q.value (step.centerInput a) = 0 := by
    have reads := equation _ ((step.scalarMap 0).admissible _ (step.regime.admissible a))
    exact reads.symm.trans (step.equation_at_input_zero _ (step.regime.admissible a) 0)
  refine ⟨N, ⟨step.clock ∘ shift, step.strict.comp strict, step.centerInput ∘ shift,
    step.centerDisplacement ∘ shift, fun a => step.center_line_hit (shift a),
    small.comp strict.tendsto_atTop, fun a t ht => (members a t ht).1,
    ⟨M, Eventually.of_forall fun a t ht => (members a t ht).2⟩,
    fun a => gap (shift a), ⟨c, hc, limitTop.comp strict.tendsto_atTop⟩, ?_⟩, rfl, rfl⟩
  intro a
  simp only [value, eval_centerSum, eval_iterate_deriv, PacketFormula.eval, Function.comp_apply, shift]

set_option linter.unusedVariables false in
/-- The selected center read with a local formation witness. -/
theorem exists_physical_center_line
    (formation : PreparedFormulaFormation (@later m (n + 1) k (Fin.append b u)) Y B)
    (i : Fin (d + 1)) (p l : ℕ)
    {g : Space (n + 1) → ℝ} (an : AnalyticAt ℝ g (Fin.append b u))
    (coeff : ∀ side, ((Y i).core.tree.array side).coeff 0 = realCoefficientGerm g an)
    (lower : iteratedFDeriv ℝ (p - 1) g (Fin.append b u) (fun _ => Pi.single (Fin.last n) 1) = 0)
    (top : iteratedFDeriv ℝ p g (Fin.append b u) (fun _ => Pi.single (Fin.last n) 1) ≠ 0)
    (equation : ∀ x ∈ (Y 0).core.realDomain, (Y (idx 0)).value x =
      ambientJet (List.replicate (p - 1) (Fin.castAdd k (Fin.last n))) (Y i).value x) :
    let Q := Y i
    let W := packetRestriction_regime_tail (H.ready.1.2.2.1 i) B 0
      (fun a => (H.ready.1.2.2.2 i).symm.subset (B.admissible a))
    let f : PacketFormula (d + 1) (n + 1) m k :=
      (PacketFormula.base i).centerSum (Fin.last n) p l (p - 1)
    ∃ (N : ℕ) (C : PreparedCenterLine Q W (Fin.last n) p l
      (fun a => value Y f (step.centerInput (a + N)))),
      C.clock = step.clock ∘ (fun a => a + N) ∧ C.center = step.centerInput ∘ (fun a => a + N) := by
  clear formation
  exact step.exists_physical_center_line_from_slot H i p l an coeff lower top equation

#print axioms exists_physical_center_line_from_slot
#print axioms exists_physical_center_line

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft.PreparedRegularStep
