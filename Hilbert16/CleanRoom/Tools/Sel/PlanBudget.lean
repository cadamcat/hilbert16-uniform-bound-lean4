import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Collected
import Hilbert16.CleanRoom.CollectedAdmission
import Hilbert16.CleanRoom.CollectedPlan
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorSets
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PlanBudget
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.BothEstimates
import Hilbert16.CleanRoom.Tools.Sel.FormulaBudget
import Hilbert16.CleanRoom.Tools.Sel.FormulaNodes
import Hilbert16.CleanRoom.Tools.Sel.FormulaStep
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.SelCovers
/-! # The finite jet request through every operation, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:264–281,309–332,452–493`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy pw B : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {f g : U.Expression} {S : Set (Space U.m)}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

namespace finiteRequestSel

theorem deriv (i : Fin U.n) (arg : R.finiteRequestSel fr U pw B order accuracy f S) :
    R.finiteRequestSel fr U pw B order accuracy (.deriv i f) S := by
  intro o ho
  obtain ⟨n, hn, next⟩ := arg (o + 1) (by omega)
  refine ⟨n, by omega, fun b => ?_⟩
  obtain ⟨l, c, step⟩ := next b
  refine ⟨l, c, ?_⟩
  intro a ha one valid E h dim p time slot calc₀ eq test o' high a' paid mark inputs charges
  exact evaluatesSel.deriv calc₀ eq test i
    (step a ha one valid calc₀ eq test o' high a' paid mark inputs charges)

theorem freeDeriv (i : Fin U.k) (arg : R.finiteRequestSel fr U pw B order accuracy f S) :
    R.finiteRequestSel fr U pw B order accuracy (.freeDeriv i f) S := by
  intro o ho
  obtain ⟨n, hn, next⟩ := arg (o + 1) (by omega)
  refine ⟨n, by omega, fun b => ?_⟩
  obtain ⟨l, c, step⟩ := next b
  refine ⟨l, c, ?_⟩
  intro a ha one valid E h dim p time slot calc₀ eq test o' high a' paid mark inputs charges
  exact evaluatesSel.freeDeriv calc₀ eq test i
    (step a ha one valid calc₀ eq test o' high a' paid mark inputs charges)

theorem distribute (many : 2 ≤ ((f.mul g).exposed U.instructions).factorCount)
    (terms : R.finiteRequestSel fr U pw B order accuracy ((f.mul g).exposed U.instructions).collected S) :
    R.finiteRequestSel fr U pw B order accuracy (.mul f g) S := by
  intro o ho
  obtain ⟨n, hn, next⟩ := terms o ho
  refine ⟨n, hn, fun b => ?_⟩
  obtain ⟨l, c, step⟩ := next b
  refine ⟨l, c, ?_⟩
  intro a ha one valid E h dim p time slot calc₀ eq test o' high a' paid mark inputs charges
  exact evaluatesSel.distribute calc₀ eq test many
    (step a ha one (U.collected_admissible _ valid) calc₀ eq test o' high a' paid mark inputs charges)

set_option maxHeartbeats 1700000 in

theorem analytic {s : ℕ} (G : ComplexSpace s → ℂ) (O : Set (ComplexSpace s))
    {fs : Fin s → U.Expression} {sets : Fin s → Set (Space U.m)}
    (args : ∀ i, R.finiteRequestSel fr U pw B order accuracy (fs i) (sets i)) :
    R.finiteRequestSel fr U pw B order accuracy (.analytic s G O fs) (⋃ i, sets i) := by
  intro o ho
  choose height _ next using fun i => args i (o + 1) (by omega)
  refine ⟨max o (Finset.univ.sup height), le_max_left _ _, fun b => ?_⟩
  choose loss cost step using fun i => next i b
  refine ⟨0, Finset.univ.sup cost + 1, ?_⟩
  intro a ha one valid E h dim p time slot calc₀ eq test o' high a' paid mark inputs charges
  rw [factorSets.iUnion]
  refine evaluatesSel.analytic (sets := fun i => factorSets mark (sets i)) (cost := loss) calc₀ eq test one ho ha valid (fun i => ?_)
  have h₁ : height i ≤ Finset.univ.sup height := Finset.le_sup (f := height) (Finset.mem_univ _)
  have h₂ : cost i ≤ Finset.univ.sup cost := Finset.le_sup (f := cost) (Finset.mem_univ _)
  exact step i (a + 1) (by omega) (by omega) (valid.2.2.2.1 i) calc₀ eq test
    o' (by omega) a' (by omega) mark inputs (fun γ hγ => charges γ (Set.mem_iUnion.mpr ⟨i, hγ⟩))

end finiteRequestSel

theorem request_of_plan_sel (R : LiftRequest X I L) (pw B order accuracy : ℕ)
    (plan : PacketFormula.Plan (Factors.named U.m U.instructions) f S) :
    R.finiteRequestSel fr U pw B order accuracy f S := by
  induction plan with
  | base i => exact .base i
  | ordinary i => exact .ordinary i
  | const c => exact .const c
  | monomial γ => exact .monomial γ
  | add _ _ left right => exact left.add right
  | mul sep _ _ left right => exact left.mul sep right
  | deriv i _ arg => exact arg.deriv i
  | freeDeriv i _ arg => exact arg.freeDeriv i
  | analytic _ args => exact .analytic _ _ args
  | distribute many _ terms => exact .distribute many terms

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.finiteRequestSel.deriv
#print axioms Hilbert16.CleanRoom.LiftRequest.finiteRequestSel.freeDeriv
#print axioms Hilbert16.CleanRoom.LiftRequest.finiteRequestSel.distribute
#print axioms Hilbert16.CleanRoom.LiftRequest.finiteRequestSel.analytic
#print axioms Hilbert16.CleanRoom.LiftRequest.request_of_plan_sel
