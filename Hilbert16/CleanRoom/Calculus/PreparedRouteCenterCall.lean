import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterNumerical
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterVisibility
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalFromReading
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaReads
import Hilbert16.CleanRoom.Calculus.PreparedRouteHistory
import Hilbert16.CleanRoom.Calculus.PreparedRoutePhysicalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Calculus.PreparedRouteRegularStep
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.EliminationCharts.PacketReferenceTargets
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The selected even sum of the prepared lower-dimensional center -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m₀ n₀ k₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {b : Space n} {u : Space 1} {P : RealPacketField T F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {later : LaterWordsFamily} {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core}
  {idx : Fin 1 → Fin (d + 1)} {ready : Stage.SolverReady Y} {reg : Stage.Regular Y idx}

/-- On exact nonzero transverse hits the selected center call uses
the actual solved even-sum slot. Its visible numerical floor and the
cofinal comparison are paid before requesting a lower chart.
Source: `04-calculus.tex:197–241,675–687`; `05-elimination.tex:737–784,818–869`. -/
theorem prepared_visible_center_call_from_slot
    (H : PreparedChain later source free Y B)
    (step : PreparedRegularStep (@later m n k b) (Stage.system Y idx ready reg) Y B)
    (i j : Fin (d + 1)) (p l : ℕ) (high : 1 < p) (multiple : ∀ e, 1 ≤ e → e ≤ p → e ∣ l)
    (positive : 0 < l)
    {g : Space (n + 1) → ℝ} (an : AnalyticAt ℝ g (Fin.append b u))
    (coeff : ∀ side, ((Y i).core.tree.array side).coeff 0 = realCoefficientGerm g an)
    (lower : iteratedFDeriv ℝ (p - 1) g (Fin.append b u) (fun _ => Pi.single (Fin.last n) 1) = 0)
    (top : iteratedFDeriv ℝ p g (Fin.append b u) (fun _ => Pi.single (Fin.last n) 1) ≠ 0)
    (equation : ∀ x ∈ (Y 0).core.realDomain, (Y (idx 0)).value x =
      ambientJet (List.replicate (p - 1) (Fin.castAdd k (Fin.last n))) (Y i).value x)
    (sumSlot : ∀ x ∈ (Y 0).core.realDomain, (Y j).value x =
      value Y ((PacketFormula.base i).centerSum (Fin.last n) p l (p - 1)) x)
    (zeros : ∀ a, (Y i).value (B.point a) = 0)
    (transverse : ∀ᶠ a in atTop, (Y (idx 0)).value (B.point a) ≠ 0) :
    ∃ (selected : ℕ → ℕ) (_ : StrictMono selected) (width : NumericalWidth) (K : ℝ),
      let out := fun a => (step.slots j).value (step.regime.point (selected a))
      0 < K ∧ (∀ a, width.value a = |(Y (idx 0)).value (B.point (step.clock (selected a)))|) ∧
        (∀ a, width.value a ^ (2 * l) ≤ K * |out a|) ∧ Visible width out := by
  let Q := Y i
  let W := packetRestriction_regime_tail (H.ready.1.2.2.1 i) B 0
    (fun a => (H.ready.1.2.2.2 i).symm.subset (B.admissible a))
  let f : PacketFormula (d + 1) (n + 1) m k :=
    (PacketFormula.base i).centerSum (Fin.last n) p l (p - 1)
  obtain ⟨N, C, clock, center⟩ := step.exists_physical_center_line_from_slot H i p l an coeff lower top equation
  let shift (a : ℕ) := a + N
  have grows : StrictMono shift := fun _ _ h => Nat.add_lt_add_right h _
  have literal (a : ℕ) : C.transverse a = (Y (idx 0)).value (B.point (step.clock (shift a))) := by
    change ambientJet _ Q.value (W.point (C.clock a)) = _
    rw [clock]
    exact (equation _ (B.admissible (step.clock (shift a)))).symm
  have nonzero : ∀ᶠ a in atTop, C.transverse a ≠ 0 := by
    simpa only [literal, Function.comp_apply] using (step.strict.comp grows).tendsto_atTop.eventually transverse
  have tends := selected_directional_jet_tendsto_frozen (B := B) (H.ready.1.1.complex i)
    (H.ready.1.2.2.1 i) (fun _ _ => rfl) (H.ready.2 i) an coeff (Fin.last n) (p - 1)
    B.point id strictMono_id B.ordinary_converges (fun _ => rfl)
  rw [lower] at tends
  have decays : Tendsto C.transverse atTop (𝓝 0) := by
    refine (tends.comp C.strict.tendsto_atTop).congr ?_
    intro a
    rfl
  obtain ⟨t, ht, width, K, hK, widthRead, pay, visible⟩ :=
    C.exact_visible_clock high multiple positive zeros nonzero decays
  have atCenter (a : ℕ) : (step.slots j).value (step.regime.point a) =
      value Y f (step.centerInput a) := by
    have room := (step.ready.2.2.2 j).symm.subset (step.regime.admissible a)
    exact ((step.scalarMap j).actual_pullback _ room).trans
      (sumSlot _ ((step.scalarMap 0).admissible _ (step.regime.admissible a)))
  have samplesEq : (fun a => (step.slots j).value (step.regime.point ((shift ∘ t) a))) =
      (fun a => value Y f (step.centerInput (a + N))) ∘ t :=
    funext fun a => atCenter (shift (t a))
  refine ⟨shift ∘ t, grows.comp ht, width, K, hK,
    fun a => (widthRead a).trans (congrArg abs (literal (t a))), ?_, ?_⟩
  · intro a
    rw [samplesEq]
    exact pay a
  · rw [samplesEq]
    exact visible

set_option linter.unusedVariables false in
/-- The selected center read with a local formation witness. -/
theorem prepared_visible_center_call
    (H : PreparedChain later source free Y B)
    (step : PreparedRegularStep (@later m n k b) (Stage.system Y idx ready reg) Y B)
    (formation : PreparedFormulaFormation (@later m (n + 1) k (Fin.append b u)) Y B)
    (i j : Fin (d + 1)) (p l : ℕ) (high : 1 < p) (multiple : ∀ e, 1 ≤ e → e ≤ p → e ∣ l)
    (positive : 0 < l)
    {g : Space (n + 1) → ℝ} (an : AnalyticAt ℝ g (Fin.append b u))
    (coeff : ∀ side, ((Y i).core.tree.array side).coeff 0 = realCoefficientGerm g an)
    (lower : iteratedFDeriv ℝ (p - 1) g (Fin.append b u) (fun _ => Pi.single (Fin.last n) 1) = 0)
    (top : iteratedFDeriv ℝ p g (Fin.append b u) (fun _ => Pi.single (Fin.last n) 1) ≠ 0)
    (equation : ∀ x ∈ (Y 0).core.realDomain, (Y (idx 0)).value x =
      ambientJet (List.replicate (p - 1) (Fin.castAdd k (Fin.last n))) (Y i).value x)
    (sumSlot : ∀ x ∈ (Y 0).core.realDomain, (Y j).value x =
      value Y ((PacketFormula.base i).centerSum (Fin.last n) p l (p - 1)) x)
    (zeros : ∀ a, (Y i).value (B.point a) = 0)
    (transverse : ∀ᶠ a in atTop, (Y (idx 0)).value (B.point a) ≠ 0) :
    ∃ (selected : ℕ → ℕ) (strict : StrictMono selected) (width : NumericalWidth) (K : ℝ),
      let out := fun a => (step.slots j).value (step.regime.point (selected a))
      0 < K ∧ (∀ a, width.value a = |(Y (idx 0)).value (B.point (step.clock (selected a)))|) ∧
        (∀ a, width.value a ^ (2 * l) ≤ K * |out a|) ∧ Visible width out := by
  clear formation
  exact prepared_visible_center_call_from_slot H step i j p l high multiple positive an coeff
    lower top equation sumSlot zeros transverse

#print axioms prepared_visible_center_call_from_slot
#print axioms prepared_visible_center_call

end Hilbert16.CleanRoom.Route
