import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaState
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Shift
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.JointLawFormationState
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Determinations, domain tests and normalization on a common chart -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T Tag : Type} {m n k m₀ n₀ k₀ s d : ℕ} {F : FlagSignature m k} {b : Space n}
  {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {R W : RealPacketField Tag F n b}

theorem PacketFormula.collect_result {α : Type*} {fs : Fin s → Option α} {Z : Fin s → α}
    (computed : collect fs = some Z) (i : Fin s) : fs i = some (Z i) := by
  classical
  unfold collect at computed
  split at computed <;> [skip; contradiction]
  cases Option.some.inj computed
  exact (Option.some_get _).symm

namespace StageHistory

variable (H : StageHistory source Y B)

/-- Two operands of the same history have equal lift functions on
the entire independent space. This uses the computed restrictions
of both formulas. Source: `04-calculus.tex:95–109,223–241,245–313`. -/
theorem lifts {f g : PacketFormula (d + 1) n m k}
    (hf : H.packet f = some R) (hg : H.packet g = some W) :
    R.core.realLift = W.core.realLift :=
  (H.packet_result f hf).1.lift.trans (H.packet_result g hg).1.lift.symm

/-- At every point of the calculated output all arguments, evaluated
on their independent inputs, are in the analytic domain.
Source: `04-calculus.tex:197–209,623–652`. -/
theorem analytic_domain {G : ComplexSpace s → ℂ} {U : Set (ComplexSpace s)}
    {fs : Fin s → PacketFormula (d + 1) n m k}
    (ok : H.packet (.analytic s G U fs) = some R) (x : Space (n + k))
    (hx : x ∈ R.core.realDomain) :
    (fun i => (H.value (fs i) x : ℂ)) ∈ U ∧
      (R.value x : ℂ) = G (fun i => (H.value (fs i) x : ℂ)) := by
  obtain ⟨S, pick, analytic, values⟩ := PacketFormula.analytic_currentInputs ok
  have args := analytic.2.2.2.2.1
  have actual := analytic.2.2.2.2.2.2.1 x hx
  have eq : (fun i => (S.cores (pick i)).realFunction x) = fun i => (H.value (fs i) x : ℂ) := by
    change (fun i => (S.cores (pick i)).realFunction x) = fun i => (PacketFormula.value Y (fs i) x : ℂ)
    funext i
    have inside : x ∈ (S.cores (pick i)).realDomain := (args i).2 hx
    rw [← (S.cores (pick i)).realFunction_identity x inside, (S.field (pick i)).actual x inside,
      values i inside]
  rw [← eq, ← R.actual x hx, R.core.realFunction_identity x hx]
  exact actual

theorem excluded {G : ComplexSpace s → ℂ} {U : Set (ComplexSpace s)}
    {fs : Fin s → PacketFormula (d + 1) n m k}
    (ok : H.packet (.analytic s G U fs) = some R) (x : Space (n + k))
    (outside : (fun i => (H.value (fs i) x : ℂ)) ∉ U) :
    x ∉ R.core.realDomain :=
  fun hx => outside (H.analytic_domain ok x hx).1

theorem opposite (calculus : Packages.FormulaPacketClosure source) (γ : Space m) (sign : Bool) :
    (H.packet (.mul (.monomial γ) (.monomial (-γ)))).map
      (fun Z => (Z.core.tree.array sign).coeff 0) = some 1 := by
  obtain ⟨ok, _⟩ := (calculus.1 H.endpoint).1 (.mul (.monomial γ) (.monomial (-γ))) ⟨trivial,trivial⟩
  let f : PacketFormula (d + 1) n m k := .mul (.monomial γ) (.monomial (-γ))
  have eq : H.packet f = some ((H.packet f).get ok) := (Option.some_get ok).symm
  exact Option.map_eq_some_iff.mpr ⟨_, eq, PacketFormula.opposite Y B γ sign eq⟩

#print axioms lifts
#print axioms excluded
#print axioms opposite

end StageHistory
end Hilbert16.CleanRoom
