import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.SelectedOldOperands
import Hilbert16.CleanRoom.Calculus.StageGraphConsumer
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Root
/-! # A joint request for stored scalars and old raw expressions -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.SelectedOldOperands

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag₀ : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField Tag₀ F₀ n₀ b₀} {A : PacketRegimeWitness P.core} {origin : RootCertificate P A}
  {Tag : Type} {m n k d size : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}
  {H : StageHistory origin Y B}

/-- Put the stored slots and the additional old raw expressions in one
finite request on the same initial stage and in their given order.
Source: `04-calculus.tex:34–39,210–241,1068–1105`. -/
def withStored (old : SelectedOldOperands H size) : SelectedOldOperands H ((d + 1) + size) where
  formula := Fin.addCases PacketFormula.base old.formula
  interpreted i := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.addCases_left]
      rfl
    · simpa only [Fin.addCases_right] using old.interpreted j

@[simp] theorem withStored_field_left (old : SelectedOldOperands H size) (i : Fin (d + 1)) :
    old.withStored.field (Fin.castAdd size i) = Y i := by
  simp only [field, withStored, Fin.addCases_left]
  rfl

@[simp] theorem withStored_field_right (old : SelectedOldOperands H size) (i : Fin size) :
    old.withStored.field (Fin.natAdd (d + 1) i) = old.field i := by
  simp only [field, withStored, Fin.addCases_right]

#print axioms withStored_field_left
#print axioms withStored_field_right

end Hilbert16.CleanRoom.SelectedOldOperands
