import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Collected
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.DifferentiatedFormulas
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.Relative
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.Retest.PrefixSupport
/-! # Corresponding operands in the chronological Taylor construction -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U W : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r}

abbrev Endpoint.Expression (B : Endpoint source) :=
  PacketFormula (B.d + 1) B.n B.m B.k

/-- An independent derivative of an ambient input can have its
own reverse polynomial. The old coordinates precede the transverse
one. The order of differentiation and the original slot or whole
nonnegative monomial agree.
Source: `05-elimination.tex:264–281,305–316,452–461`. -/
inductive AmbientJet (J U : Endpoint source) (d m k : ℕ) :
    U.Expression → PacketFormula d (J.n + 1) m k → Type where
  | base {i : Fin (U.d + 1)} {j : Fin d} (old : i.val ≤ J.d) (same : j.val = i.val) :
      AmbientJet J U d m k (.base i) (.base j)
  | monomial {γ : Space U.m} {ν : Space m}
      (whole : 0 ≤ exponentOfCoordinates U.m γ) (same : HEq ν γ) :
      AmbientJet J U d m k (.monomial γ) (.monomial ν)
  | deriv {f g} {i : Fin U.n} {j : Fin (J.n + 1)} (same : i.val = j.val)
      (arg : AmbientJet J U d m k f g) :
      AmbientJet J U d m k (.deriv i f) (.deriv j g)
  | freeDeriv {f g} {i : Fin U.k} {j : Fin k} (same : i.val = j.val)
      (arg : AmbientJet J U d m k f g) :
      AmbientJet J U d m k (.freeDeriv i f) (.freeDeriv j g)

namespace LiftRequest

/-- An extra Taylor slot is computed on the independent ambient
chart, before the transverse solve. No extra slot can replace a
stored analytic call or an inverted divisor.
Source: `05-elimination.tex:264–281,305–316`. -/
def fromJet (J U : Endpoint source) (V : Segment X I E) (f : U.Expression) (slot : ℕ) : Prop :=
  (match f with | .monomial _ | .deriv .. | .freeDeriv .. => True | _ => False) ∧
  ∃ (j depth : ℕ) (g : PacketFormula slot (J.n + 1) I.m I.k),
    0 < depth ∧ V.structuralIndex j = 0 ∧
    V.changes[j]? = some (.store (g.reverseTaylor (Fin.last J.n) depth)) ∧
    Nonempty (AmbientJet J U slot I.m I.k f g) ∧
    (match f with
     | .monomial _ => True
     | _ =>
       J.Earlier U ∧ U.n = J.n ∧
       ∀ a ∈ U.instructions.drop J.instructions.length,
         match a with | .absorb _ | .select | .narrow .. => True | _ => False)

/-- Correct an inverted factor exactly where it occurs. The
multiplier can be associated with an adjacent unit of a width.
If a promotion already has a correction, its new correction
multiplies the replay of the preceding one.
Source: `05-elimination.tex:283–314,451–462`. -/
def corrects (R : LiftRequest X I L) (V : Segment X I E)
    (ρ : ℕ → ℝ) (power order accuracy : ℕ) (p : CommonInputs U W R.mode.fresh)
    (γ : Space U.m) (ν : Space W.m) (v : W.Expression) : Prop :=
  HEq ν γ ∧ Correction W (some v) ∧
  R.relative V p ρ power order accuracy (U.history.value (.monomial γ)) ν v

/-- At every inverted product the exponent belongs to one
factor. Use the collection rule first if both sides contribute.
Source: `05-elimination.tex:283–293,451–462`. -/
def separated {d : ℕ} (f g : PacketFormula d n m k) : Prop :=
  ∀ a ∈ f.products, ∀ b ∈ g.products,
    exponentOfCoordinates m (a.1 + b.1) < 0 → a.1 = 0 ∨ b.1 = 0

/-- Compare the actual operand tree of a store. A later use
reads its assigned slot. Sums, products, derivatives and analytic
calls preserve the position of every operand, including two uses
in one store. Sum, product and chain rules may first distribute
the independent derivatives. Their summands can use separately
corrected jets. Collection of literal exponentials is exact before
any correction. Source: `05-elimination.tex:264–332,452–493`. -/
inductive Operand (R : LiftRequest X I L) (V : Segment X I E) (slot : ℕ → ℕ)
    (ρ : ℕ → ℝ) (power order accuracy : ℕ) (p : CommonInputs U W R.mode.fresh) :
    U.Expression → W.Expression → Type where
  | base {i : Fin (U.d + 1)} {j : Fin (W.d + 1)} (same : slot i.val = j.val) :
      Operand R V slot ρ power order accuracy p (.base i) (.base j)
  | ordinary (i) :
      Operand R V slot ρ power order accuracy p (.ordinary i) (.ordinary (p.ordinary i))
  | const (a) : Operand R V slot ρ power order accuracy p (.const a) (.const a)
  | add {f g u v}
      (left : Operand R V slot ρ power order accuracy p f u)
      (right : Operand R V slot ρ power order accuracy p g v) :
      Operand R V slot ρ power order accuracy p (.add f g) (.add u v)
  | mul {f g u v} (split : separated f g)
      (left : Operand R V slot ρ power order accuracy p f u)
      (right : Operand R V slot ρ power order accuracy p g v) :
      Operand R V slot ρ power order accuracy p (.mul f g) (.mul u v)
  | deriv {f g} (i) (arg : Operand R V slot ρ power order accuracy p f g) :
      Operand R V slot ρ power order accuracy p (.deriv i f) (.deriv (p.ordinary i) g)
  | freeDeriv {f g} (i) (arg : Operand R V slot ρ power order accuracy p f g) :
      Operand R V slot ρ power order accuracy p (.freeDeriv i f) (.freeDeriv (Fin.cast p.free.symm i) g)
  | derivSum {f g z} (i)
      (arg : Operand R V slot ρ power order accuracy p (.add (.deriv i f) (.deriv i g)) z) :
      Operand R V slot ρ power order accuracy p (.deriv i (.add f g)) z
  | derivProduct {f g z} (i)
      (arg : Operand R V slot ρ power order accuracy p
        (.add (.mul (.deriv i f) g) (.mul f (.deriv i g))) z) :
      Operand R V slot ρ power order accuracy p (.deriv i (.mul f g)) z
  | derivComposition {s G O fs z} (i)
      (arg : Operand R V slot ρ power order accuracy p
        (PacketFormula.chainRule (PacketFormula.deriv i) s G O fs) z) :
      Operand R V slot ρ power order accuracy p (.deriv i (.analytic s G O fs)) z
  | freeDerivSum {f g z} (i)
      (arg : Operand R V slot ρ power order accuracy p (.add (.freeDeriv i f) (.freeDeriv i g)) z) :
      Operand R V slot ρ power order accuracy p (.freeDeriv i (.add f g)) z
  | freeDerivProduct {f g z} (i)
      (arg : Operand R V slot ρ power order accuracy p
        (.add (.mul (.freeDeriv i f) g) (.mul f (.freeDeriv i g))) z) :
      Operand R V slot ρ power order accuracy p (.freeDeriv i (.mul f g)) z
  | freeDerivComposition {s G O fs z} (i)
      (arg : Operand R V slot ρ power order accuracy p
        (PacketFormula.chainRule (PacketFormula.freeDeriv i) s G O fs) z) :
      Operand R V slot ρ power order accuracy p (.freeDeriv i (.analytic s G O fs)) z
  | analytic {s t : ℕ} {G H O O' fs gs} (σ : Fin s ↪o Fin t)
      (calls : R.compareArguments V ρ power order accuracy
        ⟨U,⟨s,G,O,fs⟩⟩ ⟨W,⟨t,H,O',gs⟩⟩ σ)
      (args : ∀ i, Operand R V slot ρ power order accuracy p (fs i) (gs (σ i))) :
      Operand R V slot ρ power order accuracy p (.analytic s G O fs) (.analytic t H O' gs)
  | jet {f} {j : Fin (W.d + 1)} (old : fromJet J U V f j.val) :
      Operand R V slot ρ power order accuracy p f (.base j)
  | unchanged {γ ν} (ok : R.corrects V ρ power order accuracy p γ ν (.const 1)) :
      Operand R V slot ρ power order accuracy p (.monomial γ) (.monomial ν)
  | corrected {γ ν v} (ok : R.corrects V ρ power order accuracy p γ ν v) :
      Operand R V slot ρ power order accuracy p (.monomial γ) (.mul v (.monomial ν))
  /-- A structural width keeps its strictly positive monomial
  outside the corrected unit, even when a term of the unit
  contains a larger inverse. Source: `05-elimination.tex:49–51,283–306`. -/
  | correctedWidth {γ ν v f g}
      (split : separated f (.monomial γ) ∨ 0 < exponentOfCoordinates U.m γ)
      (ok : R.corrects V ρ power order accuracy p γ ν v)
      (arg : Operand R V slot ρ power order accuracy p f g) :
      Operand R V slot ρ power order accuracy p
        (.mul f (.monomial γ)) (.mul (.mul g v) (.monomial ν))
  | correctedAgain {γ ν v f g a b}
      (split : separated (.mul f a) (.monomial γ) ∨ 0 < exponentOfCoordinates U.m γ)
      (inside : separated f a) (ok : R.corrects V ρ power order accuracy p γ ν v)
      (unit : Operand R V slot ρ power order accuracy p f g)
      (prior : Operand R V slot ρ power order accuracy p a b) :
      Operand R V slot ρ power order accuracy p
        (.mul (.mul f a) (.monomial γ)) (.mul (.mul g (.mul b v)) (.monomial ν))
  | storedProduct {f g : U.Expression} {z}
      (many : 2 ≤ ((PacketFormula.mul f g).exposed U.instructions).factorCount)
      (arg : Operand R V slot ρ power order accuracy p
        ((PacketFormula.mul f g).exposed U.instructions) z) :
      Operand R V slot ρ power order accuracy p (.mul f g) z
  | collect {f : U.Expression} {g} (many : 2 ≤ f.factorCount)
      (arg : Operand R V slot ρ power order accuracy p f.collected g) :
      Operand R V slot ρ power order accuracy p f g

#print axioms Operand

end LiftRequest
end Hilbert16.CleanRoom
