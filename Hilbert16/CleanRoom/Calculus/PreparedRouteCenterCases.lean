import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteExactRank
import Hilbert16.CleanRoom.Calculus.PreparedRouteFormulaReads
import Hilbert16.CleanRoom.Calculus.PreparedRouteHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Calculus.PreparedRouteReaders
import Hilbert16.CleanRoom.Calculus.PreparedRouteRegularStep
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The two center calls at prepared exact hits -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.PacketFormula Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T Tag : Type} {m₀ n₀ k₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {b : Space n} {u : Space 1} {P : RealPacketField T F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {later : LaterWordsFamily} {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core}

/-- The nonzero transverse case supplies the actual lower graph,
selected even-sum samples and numerical bound on those same samples.
Source: `05-elimination.tex:737–759,833–868`. -/
structure PreparedVisibleCenterCase (H : PreparedChain later source free Y B)
    (equation sumSlot : Fin (d + 1)) (l : ℕ)
    (regular : Stage.Regular Y (fun _ : Fin 1 => equation)) where
  step : PreparedRegularStep (@later m n k b)
    (Stage.system Y (fun _ : Fin 1 => equation) H.solverReady regular) Y B
  selected : ℕ → ℕ
  strict : StrictMono selected
  width : NumericalWidth
  width_eq : ∀ a, width.value a = |(Y equation).value (B.point (step.clock (selected a)))|
  K : ℝ
  positive : 0 < K
  bounded : ∀ a, width.value a ^ (2*l) ≤ K * |(step.slots sumSlot).value (step.regime.point (selected a))|
  visible : Visible width (fun a => (step.slots sumSlot).value (step.regime.point (selected a)))

/-- The selected regular derivative either vanishes cofinally and
gives a strict dimension exit, or its actual center sum pays the
lower visible call at the chosen width.
Source: `05-elimination.tex:710–759,833–868`. -/
theorem prepared_center_cases_from_slots
    (H : PreparedChain later source free Y B) (through : H.Through)
    (rootZero : ∀ a, P.value (A.point a) = 0)
    (served : PreparedServedHistories later source) (solves : PreparedSolvesReachedSquares later source)
    (i j e : Fin (d + 1)) (p l : ℕ) (high : 1 < p)
    (multiple : ∀ t, 1 ≤ t → t ≤ p → t ∣ l) (positive : 0 < l)
    (regular : Stage.Regular Y (fun _ : Fin 1 => e))
    {g : Space (n + 1) → ℝ} (an : AnalyticAt ℝ g (Fin.append b u))
    (coeff : ∀ side, ((Y i).core.tree.array side).coeff 0 = realCoefficientGerm g an)
    (lower : iteratedFDeriv ℝ (p - 1) g (Fin.append b u) (fun _ => Pi.single (Fin.last n) 1) = 0)
    (top : iteratedFDeriv ℝ p g (Fin.append b u) (fun _ => Pi.single (Fin.last n) 1) ≠ 0)
    (equation : ∀ x ∈ (Y 0).core.realDomain, (Y e).value x =
      ambientJet (List.replicate (p - 1) (Fin.castAdd k (Fin.last n))) (Y i).value x)
    (sumSlot : ∀ x ∈ (Y 0).core.realDomain, (Y j).value x =
      value Y ((PacketFormula.base i).centerSum (Fin.last n) p l (p - 1)) x)
    (zeros : ∀ a, (Y i).value (B.point a) = 0) :
    (∃ J : PreparedEndpoint later source, J.chain.Through ∧ J.n < n + 1) ∨
      Nonempty (PreparedVisibleCenterCase H e j l regular) := by
  by_cases frequent : ∃ᶠ a in atTop, (Y e).value (B.point a) = 0
  · obtain ⟨clock, grows, step, sub, strict, hit, _⟩ :=
      prepared_center_of_frequent_zero H through rootZero served solves e regular frequent
    let J := H.subsequence clock grows
    let K := (J.implicit (fun _ : Fin 1 => e) J.solverReady regular step).subsequence sub strict
    exact Or.inl ⟨K.endpoint, hit, Nat.lt_succ_self _⟩
  · obtain ⟨step, _⟩ := prepared_history_step H served solves (fun _ : Fin 1 => e) regular
    obtain ⟨t, strict, width, K, positiveK, width_eq, bounded, visible⟩ :=
      prepared_visible_center_call_from_slot H step i j p l high multiple positive an coeff lower top
        equation sumSlot zeros (not_frequently.mp frequent)
    exact Or.inr ⟨⟨step, t, strict, width, width_eq, K, positiveK, bounded, visible⟩⟩

set_option linter.unusedVariables false in
/-- The selected center read with a local formation witness. -/
theorem prepared_center_cases
    (H : PreparedChain later source free Y B) (through : H.Through)
    (rootZero : ∀ a, P.value (A.point a) = 0)
    (shape : PreparedFormulaFormation (@later m (n + 1) k (Fin.append b u)) Y B)
    (served : PreparedServedHistories later source) (solves : PreparedSolvesReachedSquares later source)
    (i j e : Fin (d + 1)) (p l : ℕ) (high : 1 < p)
    (multiple : ∀ t, 1 ≤ t → t ≤ p → t ∣ l) (positive : 0 < l)
    (regular : Stage.Regular Y (fun _ : Fin 1 => e))
    {g : Space (n + 1) → ℝ} (an : AnalyticAt ℝ g (Fin.append b u))
    (coeff : ∀ side, ((Y i).core.tree.array side).coeff 0 = realCoefficientGerm g an)
    (lower : iteratedFDeriv ℝ (p - 1) g (Fin.append b u) (fun _ => Pi.single (Fin.last n) 1) = 0)
    (top : iteratedFDeriv ℝ p g (Fin.append b u) (fun _ => Pi.single (Fin.last n) 1) ≠ 0)
    (equation : ∀ x ∈ (Y 0).core.realDomain, (Y e).value x =
      ambientJet (List.replicate (p - 1) (Fin.castAdd k (Fin.last n))) (Y i).value x)
    (sumSlot : ∀ x ∈ (Y 0).core.realDomain, (Y j).value x =
      value Y ((PacketFormula.base i).centerSum (Fin.last n) p l (p - 1)) x)
    (zeros : ∀ a, (Y i).value (B.point a) = 0) :
    (∃ J : PreparedEndpoint later source, J.chain.Through ∧ J.n < n + 1) ∨
      Nonempty (PreparedVisibleCenterCase H e j l regular) := by
  clear shape
  exact prepared_center_cases_from_slots H through rootZero served solves i j e p l high multiple positive
    regular an coeff lower top equation sumSlot zeros

#print axioms prepared_center_cases_from_slots
#print axioms prepared_center_cases

end Hilbert16.CleanRoom.Route
