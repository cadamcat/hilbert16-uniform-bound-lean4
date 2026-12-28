import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
/-! # The finite raw operands chosen from the old stage -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag₀ : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField Tag₀ F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {m n k d s : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

/-- Fix the list of raw expressions before choosing additional finite
requests or narrowing test families. Each designated operand is
computed from the actual old stage. The list can contain negative
prefixes.
Source: `04-calculus.tex:34–39,210–241,1068–1087`. -/
structure SelectedOldOperands (H : StageHistory source Y B) (size : ℕ) where
  formula : Fin size → PacketFormula (d + 1) n m k
  interpreted : ∀ i, (H.packet (formula i)).isSome

namespace SelectedOldOperands

variable {H : StageHistory source Y B} (old : SelectedOldOperands H s)

def field (i : Fin s) : RealPacketField Tag F n b :=
  (H.packet (old.formula i)).get (old.interpreted i)

theorem result (i : Fin s) :
    Result (fun j => (Y j).core) B (H.value (old.formula i)) (old.field i) :=
  H.packet_result (old.formula i) (Option.some_get (old.interpreted i)).symm

/-- All operands have the values of the specified old formulas on
their actual admitted common tail.
Source: `04-calculus.tex:34–39,223–241,1068–1087`. -/
theorem real_values_on_common_tail :
    ∀ᶠ a in atTop, ∀ i : Fin s, B.point a ∈ (old.field i).core.realDomain ∧
      (old.field i).value (B.point a) = H.value (old.formula i) (B.point a) := by
  have admitted : ∀ᶠ a in atTop, ∀ i : Fin s, B.point a ∈ (old.field i).core.realDomain :=
    (eventually_all_finite (Set.finite_univ : (Set.univ : Set (Fin s)).Finite)).mpr
      (fun i _ => PacketFormula.result_tail Y B (old.result i)) |>.mono (fun _ h i => h i (mem_univ i))
  exact admitted.mono fun a ha i => ⟨ha i, (old.result i).2.2.1 (ha i)⟩

end SelectedOldOperands

#print axioms SelectedOldOperands.result
#print axioms SelectedOldOperands.real_values_on_common_tail

end Hilbert16.CleanRoom
