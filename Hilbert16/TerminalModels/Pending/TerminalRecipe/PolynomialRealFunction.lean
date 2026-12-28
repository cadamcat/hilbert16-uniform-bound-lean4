import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketCentralOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.ContextSources
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RealPacketConstructors
import Hilbert16.Blueprint.Systems
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
/-! # Reality of a polynomial construction on real residual operands -/

noncomputable section

namespace Hilbert16.TerminalModels.TerminalRecipe

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Representatives of one lifted function at one point have one value. -/
private theorem representative_value_agreement {Tag : Type} {d : ℕ}
    {g : LiftedFunction Tag d} {lift : Tag} {x : ComplexSpace d}
    (r s : RepresentativeAt g lift x) : r.value = s.value :=
  g.overlap r.representative s.representative
    (r.same_lift.trans s.same_lift.symm) ⟨r.contains, s.contains⟩

/-- Equal lifted functions at equal lifts have equal representative values. -/
private theorem representative_value_cast {Tag : Type} {d : ℕ}
    {g g' : LiftedFunction Tag d} (hg : g = g') {lift lift' : Tag} (hl : lift = lift')
    {z : ComplexSpace d} (r : RepresentativeAt g lift z) (s : RepresentativeAt g' lift' z) :
    r.value = s.value := by
  subst hg
  subst hl
  exact representative_value_agreement r s

/-- Propositionally equal cores have the same real central value at a point. -/
private theorem central_value_of_core_eq {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C₀ C₁ : PacketCore Tag F n b}
    (hC : C₀ = C₁) {x : Space (n + k)} (hx₀ : x ∈ C₀.realDomain)
    (hx₁ : x ∈ C₁.realDomain) :
    (C₀.realCentral x hx₀).value = (C₁.realCentral x hx₁).value :=
  representative_value_cast (congrArg (fun C => C.central) hC)
    (congrArg (fun C => C.realLift x) hC) (C₀.realCentral x hx₀) (C₁.realCentral x hx₁)

/- Proof sketch. Split the realization into its mapped and framed operations;
for either operation use `core.realFunction_identity` and
`actual.real_identity`. At each input, rewrite by `input_core` and the real
field's `actual` identity. The assumed real polynomial value has zero
imaginary part. No evaluation map is inferred for a frame operation.
Source: `04-calculus.tex:245–313`; `11-counting.tex:872–879`. -/
/-- A polynomial operation on the exact cores of real fields has real values
when its finite polynomial takes real tuples to real numbers. -/
theorem PolynomialRealization.real_function {Tag : Type} {m n k s : ℕ}
    {F : FlagSignature m k} {b : Space n} {C Q : PacketCore Tag F n b}
    {D : PacketData Q} (A : PacketTuple C s)
    (Y : Fin s → RealPacketField Tag F n b)
    (input_core : ∀ j, A.core j = (Y j).core) (p : PacketPolynomial s)
    (real : ∀ v : Fin s → ℝ, (p.eval (fun j => (v j : ℂ))).im = 0)
    (P : PolynomialRealization A p Q D) :
    ∀ x ∈ Q.realDomain, (Q.realFunction x).im = 0 := by
  intro x hx
  have hval : Q.realFunction x =
      p.eval (fun j => ((A.core j).realCentral x (P.actual.input_room j hx)).value) := by
    rw [← Q.realFunction_identity x hx]
    exact P.actual.real_identity x hx
  have hargs :
      (fun j => ((A.core j).realCentral x (P.actual.input_room j hx)).value) =
        fun j => ((Y j).value x : ℂ) := by
    funext j
    have hxY : x ∈ (Y j).core.realDomain := (input_core j) ▸ P.actual.input_room j hx
    exact (central_value_of_core_eq (input_core j) (P.actual.input_room j hx) hxY).trans
      ((Y j).actual x hxY)
  rw [hval, hargs]
  exact real (fun j => (Y j).value x)

end Hilbert16.TerminalModels.TerminalRecipe
