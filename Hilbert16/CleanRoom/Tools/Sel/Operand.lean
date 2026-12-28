import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Collected
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.DifferentiatedFormulas
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.Relative
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.Retest.PrefixSupport
/-! # Corresponding operands in the chronological Taylor construction, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
-/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U W : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

namespace LiftRequest

/-- Correct an inverted factor exactly where it occurs. The
multiplier can be associated with an adjacent unit of a width.
If a promotion already has a correction_sel, its new correction_sel
multiplies the replay of the preceding one.
Source: `05-elimination.tex:283–314,451–462`. -/

def correctsSel (R : LiftRequest X I L) (fr : Fin kF → Fin X.k) (V : Segment X I E)
    (ρ : ℕ → ℝ) (power order accuracy : ℕ) (p : CommonInputs U W R.mode.fresh)
    (γ : Space U.m) (ν : Space W.m) (v : W.Expression) : Prop :=
  HEq ν γ ∧ Correction W (some v) ∧
  R.relativeSel fr V p ρ power order accuracy (U.history.value (.monomial γ)) ν v

/-- Compare the actual operand tree of a store. A later use
reads its assigned slot. Sums, products, derivatives and analytic
calls preserve the position of every operand, including two uses
in one store. Sum, product and chain rules may first distribute
the independent derivatives. Their summands can use separately
corrected jets. Collection of literal exponentials is exact before
any correction_sel. Source: `05-elimination.tex:264–332,452–493`. -/

inductive OperandSel (R : LiftRequest X I L) (fr : Fin kF → Fin X.k) (V : Segment X I E) (slot : ℕ → ℕ)
    (ρ : ℕ → ℝ) (power order accuracy : ℕ) (p : CommonInputs U W R.mode.fresh) :
    U.Expression → W.Expression → Type where
  | base {i : Fin (U.d + 1)} {j : Fin (W.d + 1)} (same : slot i.val = j.val) :
      OperandSel R fr V slot ρ power order accuracy p (.base i) (.base j)
  | ordinary (i) :
      OperandSel R fr V slot ρ power order accuracy p (.ordinary i) (.ordinary (p.ordinary i))
  | const (a) : OperandSel R fr V slot ρ power order accuracy p (.const a) (.const a)
  | add {f g u v}
      (left : OperandSel R fr V slot ρ power order accuracy p f u)
      (right : OperandSel R fr V slot ρ power order accuracy p g v) :
      OperandSel R fr V slot ρ power order accuracy p (.add f g) (.add u v)
  | mul {f g u v} (split : separated f g)
      (left : OperandSel R fr V slot ρ power order accuracy p f u)
      (right : OperandSel R fr V slot ρ power order accuracy p g v) :
      OperandSel R fr V slot ρ power order accuracy p (.mul f g) (.mul u v)
  | deriv {f g} (i) (arg : OperandSel R fr V slot ρ power order accuracy p f g) :
      OperandSel R fr V slot ρ power order accuracy p (.deriv i f) (.deriv (p.ordinary i) g)
  | freeDeriv {f g} (i) (arg : OperandSel R fr V slot ρ power order accuracy p f g) :
      OperandSel R fr V slot ρ power order accuracy p (.freeDeriv i f) (.freeDeriv (Fin.cast p.free.symm i) g)
  | derivSum {f g z} (i)
      (arg : OperandSel R fr V slot ρ power order accuracy p (.add (.deriv i f) (.deriv i g)) z) :
      OperandSel R fr V slot ρ power order accuracy p (.deriv i (.add f g)) z
  | derivProduct {f g z} (i)
      (arg : OperandSel R fr V slot ρ power order accuracy p
        (.add (.mul (.deriv i f) g) (.mul f (.deriv i g))) z) :
      OperandSel R fr V slot ρ power order accuracy p (.deriv i (.mul f g)) z
  | derivComposition {s G O fs z} (i)
      (arg : OperandSel R fr V slot ρ power order accuracy p
        (PacketFormula.chainRule (PacketFormula.deriv i) s G O fs) z) :
      OperandSel R fr V slot ρ power order accuracy p (.deriv i (.analytic s G O fs)) z
  | freeDerivSum {f g z} (i)
      (arg : OperandSel R fr V slot ρ power order accuracy p (.add (.freeDeriv i f) (.freeDeriv i g)) z) :
      OperandSel R fr V slot ρ power order accuracy p (.freeDeriv i (.add f g)) z
  | freeDerivProduct {f g z} (i)
      (arg : OperandSel R fr V slot ρ power order accuracy p
        (.add (.mul (.freeDeriv i f) g) (.mul f (.freeDeriv i g))) z) :
      OperandSel R fr V slot ρ power order accuracy p (.freeDeriv i (.mul f g)) z
  | freeDerivComposition {s G O fs z} (i)
      (arg : OperandSel R fr V slot ρ power order accuracy p
        (PacketFormula.chainRule (PacketFormula.freeDeriv i) s G O fs) z) :
      OperandSel R fr V slot ρ power order accuracy p (.freeDeriv i (.analytic s G O fs)) z
  | analytic {s t : ℕ} {G H O O' fs gs} (σ : Fin s ↪o Fin t)
      (calls : R.compareArgumentsSel fr V ρ power order accuracy
        ⟨U,⟨s,G,O,fs⟩⟩ ⟨W,⟨t,H,O',gs⟩⟩ σ)
      (args : ∀ i, OperandSel R fr V slot ρ power order accuracy p (fs i) (gs (σ i))) :
      OperandSel R fr V slot ρ power order accuracy p (.analytic s G O fs) (.analytic t H O' gs)
  | jet {f} {j : Fin (W.d + 1)} (old : fromJet J U V f j.val) :
      OperandSel R fr V slot ρ power order accuracy p f (.base j)
  | unchanged {γ ν} (ok : R.correctsSel fr V ρ power order accuracy p γ ν (.const 1)) :
      OperandSel R fr V slot ρ power order accuracy p (.monomial γ) (.monomial ν)
  | corrected {γ ν v} (ok : R.correctsSel fr V ρ power order accuracy p γ ν v) :
      OperandSel R fr V slot ρ power order accuracy p (.monomial γ) (.mul v (.monomial ν))
  /-- A structural width keeps its strictly positive monomial
  outside the corrected unit, even when a term of the unit
  contains a larger inverse. Source: `05-elimination.tex:49–51,283–306`. -/
  | correctedWidth {γ ν v f g}
      (split : separated f (.monomial γ) ∨ 0 < exponentOfCoordinates U.m γ)
      (ok : R.correctsSel fr V ρ power order accuracy p γ ν v)
      (arg : OperandSel R fr V slot ρ power order accuracy p f g) :
      OperandSel R fr V slot ρ power order accuracy p
        (.mul f (.monomial γ)) (.mul (.mul g v) (.monomial ν))
  | correctedAgain {γ ν v f g a b}
      (split : separated (.mul f a) (.monomial γ) ∨ 0 < exponentOfCoordinates U.m γ)
      (inside : separated f a) (ok : R.correctsSel fr V ρ power order accuracy p γ ν v)
      (unit : OperandSel R fr V slot ρ power order accuracy p f g)
      (prior : OperandSel R fr V slot ρ power order accuracy p a b) :
      OperandSel R fr V slot ρ power order accuracy p
        (.mul (.mul f a) (.monomial γ)) (.mul (.mul g (.mul b v)) (.monomial ν))
  | storedProduct {f g : U.Expression} {z}
      (many : 2 ≤ ((PacketFormula.mul f g).exposed U.instructions).factorCount)
      (arg : OperandSel R fr V slot ρ power order accuracy p
        ((PacketFormula.mul f g).exposed U.instructions) z) :
      OperandSel R fr V slot ρ power order accuracy p (.mul f g) z
  | collect {f : U.Expression} {g} (many : 2 ≤ f.factorCount)
      (arg : OperandSel R fr V slot ρ power order accuracy p f.collected g) :
      OperandSel R fr V slot ρ power order accuracy p f g

end LiftRequest

end Hilbert16.CleanRoom


