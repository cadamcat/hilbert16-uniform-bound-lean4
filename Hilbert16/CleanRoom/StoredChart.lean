import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchoredMap
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StoredValues
/-! # Exact monomial representations through the ordinary chart operations -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Factors

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts

variable {T S : Type} {m n l k d : ℕ} {F : FlagSignature m k} {b : Space n} {c : Space l}
  {Y : Fin (d+1) → RealPacketField T F n b} {B : PacketRegimeWitness (Y 0).core}
  {known : ℕ → Option (Space m)}

def Describes (Y : Fin (d+1) → RealPacketField T F n b) (known : ℕ → Option (Space m)) : Prop :=
  ∀ x ∈ (Y 0).core.realDomain, ∀ i : Fin (d+1), ∀ γ, known i.val = some γ →
    (Y i).value x = Real.exp (-(∑ j, γ j * (Y 0).scale x j))

/-- The stored scalar and all logarithmic scales use one and
the same pullback before and after the operation.
Source: `05-elimination.tex:48–58,408–423`. -/
theorem Describes.transport (h : Describes Y known)
    {Z : Fin (d+1) → RealPacketField S F l c} (input : Space (l+k) → Space (n+k))
    (inside : ∀ x ∈ (Z 0).core.realDomain, input x ∈ (Y 0).core.realDomain)
    (value : ∀ x ∈ (Z 0).core.realDomain, ∀ i, (Z i).value x = (Y i).value (input x))
    (scale : ∀ x ∈ (Z 0).core.realDomain, (Z 0).core.realScaleFunction x =
      (Y 0).scale (input x)) : Describes Z known := by
  intro x hx i γ named
  have eq : (Z 0).scale x = (Y 0).scale (input x) := by
    funext j
    rw [← scale x hx]
    unfold RealPacketField.scale
    rw [dite_eq_left hx,(Z 0).core.realScale_identity x hx j]
  rw [value x hx i,eq]
  exact h _ (inside _ hx) i γ named

theorem remember_absorb (known : ℕ → Option (Space m)) (f : PacketFormula (d+1) n m k) :
    remember known (.absorb f) = Function.update known (d+1) (f.pureExponent known) := by
  rw [remember,dite_eq_left rfl,PacketFormula.pureExponent_reindex]

theorem Describes.append (h : Describes Y known) (ready : Stage.Ready Y)
    (f : PacketFormula (d+1) n m k) (ok : (f.interpret Y B).isSome)
    (can : Stage.canStore Y B f ok) :
    Describes (Stage.store Y B f ok can) (remember known (.absorb f)) := by
  intro x hx i γ
  have cut := Stage.store_restriction Y B f ok ready can
  have inside := cut.real_subset hx
  rw [scale_on_cut (X := Y 0) (Z := Stage.store Y B f ok can 0) cut hx,remember_absorb]
  change Function.update known (d+1) (f.pureExponent known) i.val = some γ →
    (Stage.stored Y B f ok i).value x = _
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.val_last,Function.update_self,Stage.stored,Fin.snoc_last]
    intro eq
    have result := PacketFormula.result Y B ready.1 ready.2.2.1 ready.2.2.2 (fun i _ => ready.2.1 i) f
      (Option.some_get ok).symm
    have mem : x ∈ ((f.interpret Y B).get ok).core.realDomain :=
      (Stage.store_domain Y B f ok can 0).subset hx
    exact (result.2.2.1 mem).trans
      (f.pureExponent_value known (fun i => (Y i).value) (Y 0).scale x (h _ inside) γ eq)
  | cast j =>
    rw [Fin.val_castSucc,Function.update_of_ne (Nat.ne_of_lt j.isLt),
      Stage.stored,Fin.snoc_castSucc]
    exact h _ inside j γ

#print axioms Describes.append
#print axioms Describes.transport

end Hilbert16.CleanRoom.Factors
