import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FreeRules
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveDerivGerms
import Hilbert16.CleanRoom.Calculus.PreparedMarkedExceptional
import Hilbert16.CleanRoom.Calculus.ScheduledInside
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.OwningSymbols.FreeAtlas
import Hilbert16.OwningSymbols.Pending.FreeSymbolAtlas
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.DependentConstruction
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.FreeEvaluation
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # Mixed terms from free nodes

Only symbols owned strictly before the current band occur in a
mixed term. For a free node such a symbol is a constant on the
zero prefix and vanishes on all other prefixes.
Source: `04-calculus.tex:356–402,561–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus
  Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom.JointGrowth
open Hilbert16.RetestCompatibility.DerivativePassive

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {hm : 0 < m}

theorem freeSymbol_after (D : PacketData C) (slot : ComplexDerivativeSlot (n + k))
    {l j : Fin m} (free : l ∈ range F.freeNode) (earlier : l < j) (sign : Bool) (β : Space j.val)
    (t : Tag) (x : ComplexSpace (n + k)) (u : List (ComplexDerivativeSlot (n + k))) :
    ‖germJet ((retainedSymbols C D l slot).atlas.raw sign ⟨j.castSucc, β⟩) t x u‖ ≤ 1 := by
  classical
  change ‖germJet ((retainedOwningTail C D l slot).atlas.raw sign ⟨j.castSucc, β⟩) t x u‖ ≤ 1
  rw [retainedOwningTail_free C D l slot free]
  let S := (freeSymbolAtlas_exists C l slot free.choose free.choose_spec).some
  let α : PacketLabel m := ⟨j.castSucc, β⟩
  have other : α ≠ ⟨l.castSucc, 0⟩ := by
    intro h
    exact earlier.ne (Fin.ext (congrArg (fun a : PacketLabel m => a.1.val) h.symm))
  change ‖germJet (S.atlas.raw sign α) t x u‖ ≤ 1
  obtain ⟨r, tag, domain⟩ := S.other_cover sign α other t
  let c := if α.2 = 0 then freeSymbolValue slot free.choose else 0
  have rep : RepresentativeAt (S.atlas.raw sign α) t x :=
    ⟨r, by rw [domain]; exact mem_univ _, tag⟩
  rw [germJet_eq rep]
  have value : (S.atlas.raw sign α).value rep.representative = fun _ => c :=
    funext (S.other_value sign α other rep.representative)
  rw [value]
  by_cases hu : u = []
  · subst u
    change ‖c‖ ≤ 1
    unfold c
    split
    · exact FreeSymbols.norm_freeSymbolValue_le_one _ _
    · simp
  · rw [complexIndependentJet_const u c x hu]
    simp

/-- An uncapped mark at the preceding node can affect a mixed product
only if a dependent node precedes that mark. -/
def FreeBeforeMarks (F : FlagSignature m k) : Prop :=
  ∀ p : Fin m, p.val + 1 < m → p ∈ range F.freeNode → ∀ l < p, l ∈ range F.freeNode

theorem freeBeforeMarks_two (small : m ≤ 2) : FreeBeforeMarks F := by
  intro p hp _ l hl
  omega

theorem FreeBeforeMarks.noLoss (h : FreeBeforeMarks F)
    {P : FreePath F} {cut : ℝ} (explicit : ExplicitPath P cut)
    {l j : Fin m} (earlier : l < j) (dependent : l ∉ range F.freeNode) :
    P.enteringExceptional j = 1 := by
  have pos : 0 < j.val := by omega
  let p : Fin m := ⟨j.val - 1, by omega⟩
  have next : p.val + 1 = j.val := by dsimp [p]; omega
  have unmarked : p ∉ range F.freeNode := by
    intro free
    rcases (show l ≤ p by omega).eq_or_lt with eq | lt
    · exact dependent (eq.symm ▸ free)
    · exact dependent (h p (by omega) free l lt)
  obtain ⟨_, _, _, _, _, _, marks, _⟩ := explicit
  rw [FreePath.enteringExceptional, dite_eq_left pos, FreePath.exceptional, marks p unmarked]

#print axioms freeSymbol_after
#print axioms FreeBeforeMarks.noLoss

end Hilbert16.CleanRoom.Route
