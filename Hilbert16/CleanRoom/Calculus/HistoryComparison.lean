import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.Center
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeTrial
import Hilbert16.Blueprint.FlagCalculus.LocalTubeSheets
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagCalculus.TubeComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.OldBandRead
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Root
import Hilbert16.LocalElimination.TestLaws
/-! # The original histories on a complex comparison tube -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

/-- Local representatives of the fixed old raw tuple on the entire
comparison tube. Source: `04-calculus.tex:839–855,894–939,998–1004`. -/
structure OriginalTubeChart {Tag : Type} {m n k q : ℕ} (F : FlagSignature m k)
    (band : Fin m) (raw : Fin q → LiftedFunction Tag ((n + q) + k))
    (equation : ComplexTubeEquation (n + k) q) where
  lift : Tag
  represented : ∀ y x, (y, x) ∈ equation.tube → ∀ i,
    ∃ r : RepresentativeAt (raw i) lift (ordinaryGraphInput y x), equation.equation (y, x) i = r.value
  first_domain : band.val = 0 → equation.sourceDomain ⊆ equation.firstDomain
  retained_room : ∀ y z, y ∈ equation.sourceDomain → z ∈ equation.sourceDomain →
    (∀ i : Fin n, y (Fin.castAdd k i) = z (Fin.castAdd k i)) →
    (∀ i : Fin k, band ≤ F.freeNode i → y (Fin.natAdd n i) = z (Fin.natAdd n i)) →
    ∀ x, (y, x) ∈ equation.tube → (z, x) ∈ equation.tube ∧ equation.equation (z, x) = equation.equation (y, x)

/-- The tube chart uses the actual old raw tuple of the stage square.
Source: `04-calculus.tex:839–855,915–939`. -/
def OriginalTubeChart.toLocalTubeChart {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k}
    {b : Space n} {u : Space q} {P : OrdinaryImplicitProblem Tag F n q b u}
    {sign : Bool} {band : Fin m} {equation : ComplexTubeEquation (n + k) q}
    (chart : OriginalTubeChart F band (fun i => (P.equation i).raw sign ⟨band.castSucc, 0⟩) equation) :
    LocalTubeChart P sign band equation where
  lift := chart.lift
  represented := chart.represented
  first_domain := chart.first_domain
  retained_room := chart.retained_room

variable {Tag₀ : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField Tag₀ F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)
  (indices : Fin q → Fin (d + 1))
  (problem : RealRegularImplicitProblem (n + k) q) (branch : RealOrdinaryBranch problem)

/-- The selected old tests fill the whole unknown fiber at each sample.
All of them have the same free path and the prescribed composite real
jets. Their common actual mark joins the original local representatives
into the comparison equation before its complex root is selected.
Source: `04-calculus.tex:223–241,795–855,889–939`. -/
structure HistoryComparison {R : PacketRequest m n k b} (test : PacketTest F n b R)
    (oldDemand : Fin q → PacketRequest m (n + q) k (Fin.append b u))
    (previousOrder broadOrder N : ℕ) (broadConstant : ℝ)
    (sign : Bool) (band : Fin m) (z : ℂ)
    (raw : Fin q → LiftedFunction Tag ((n + q) + k)) where
  equation : ComplexTubeEquation (n + k) q
  chart : OriginalTubeChart F band raw equation
  source : test.input z ∈ equation.sourceDomain
  trial : ComplexTubeTrial equation N
  reference : trial.reference (test.input z) = fun t => branch.value (packetRealSourcePath test t)
  anchor : trial.anchor (test.input z) = z.re
  height : trial.height (test.input z) = z.im
  broad_room : ∀ x, ‖x - branchTaylor branch.value test (broadOrder - 1) z‖ ≤
    broadConstant * |z.im| ^ broadOrder → (test.input z, x) ∈ equation.tube
  narrow_in_broad : ‖trial.center (test.input z) - branchTaylor branch.value test (broadOrder - 1) z‖ +
    trial.constant * |z.im| ^ N ≤ broadConstant * |z.im| ^ broadOrder
  jacobian : ComplexSpace q ≃L[ℂ] ComplexSpace q
  jacobian_used : equation.linearization = jacobian.restrictScalars ℝ
  jacobian_real : ∀ v : Space q, jacobian (fun j => (v j : ℂ)) =
    fun j => (problem.linearization v j : ℂ)

namespace HistoryComparison

variable {H indices problem branch} {R : PacketRequest m n k b} {test : PacketTest F n b R}
  {oldDemand : Fin q → PacketRequest m (n + q) k (Fin.append b u)}
  {previousOrder broadOrder N : ℕ} {broadConstant : ℝ} {sign : Bool} {band : Fin m} {z : ℂ}
  {raw : Fin q → LiftedFunction Tag ((n + q) + k)}
  (V : HistoryComparison problem branch test oldDemand
    previousOrder broadOrder N broadConstant sign band z raw)

/-- The exact old readings are selected together at all trial points.
Source: `04-calculus.tex:839–855`. -/
def OldReads (H : StageHistory source Y B) (indices : Fin q → Fin (d + 1)) :=
  ∀ x, (test.input z, x) ∈ V.equation.tube → ∀ i,
  OldBandRead (H.laws (indices i)) (oldDemand i) sign band 0 z (ordinaryGraphInput (test.input z) x)

/-- The readings of the same path and composite real jets use the old
comparison determination. Source: `04-calculus.tex:839–855,927–939`. -/
def KeepsReadings (old : V.OldReads H indices) : Prop :=
  (∀ x hx i, (old x hx i).mark = V.chart.lift) ∧
  (∀ x hx i, ((old x hx i).state.family.test ()).path.freeLog = test.path.freeLog) ∧
  ∀ x hx i a, a ≤ previousOrder → ∀ j : Fin (n + q),
    realJet a (fun t => (((old x hx i).state.family.test ()).ordinary.real_reference t j : ℂ)) z.re =
      realJet a (fun t => ((Fin.append (test.ordinary.real_reference t)
        (branch.value (packetRealSourcePath test t))) j : ℂ)) z.re

variable {V}

/-- The complete old trial value is the zeroth independent jet read from
its chosen history, including at the Taylor center and at any root.
Source: `04-calculus.tex:839–859,894–912`. -/
theorem old_value (old : V.OldReads H indices) (kept : V.KeepsReadings old)
    (literal : ∀ i, raw i = (Y (indices i)).core.raw sign ⟨band.castSucc, 0⟩)
    (x : ComplexSpace q) (hx : (test.input z, x) ∈ V.equation.tube) (i : Fin q) :
    V.equation.equation (test.input z, x) i = (old x hx i).jet [] := by
  have literalRaw : raw = fun i => (Y (indices i)).core.raw sign ⟨band.castSucc, 0⟩ := funext literal
  subst raw
  obtain ⟨r, hr⟩ := (old x hx i).representative
  obtain ⟨actual, eq⟩ := V.chart.represented (test.input z) x hx i
  have tags := actual.same_lift.trans ((kept.1 x hx i).symm.trans r.same_lift.symm)
  have same := ((Y (indices i)).core.raw sign ⟨band.castSucc, 0⟩).overlap
    actual.representative r.representative tags ⟨actual.contains, r.contains⟩
  exact eq.trans (same.trans (hr []).symm)

end HistoryComparison

#print axioms HistoryComparison.old_value

end Hilbert16.CleanRoom
