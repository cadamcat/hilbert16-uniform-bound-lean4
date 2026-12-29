import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LocalTubeSheets
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.CleanRoom.History
/-! # The original histories on a complex comparison tube -/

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

variable {V}

end HistoryComparison

end Hilbert16.CleanRoom
