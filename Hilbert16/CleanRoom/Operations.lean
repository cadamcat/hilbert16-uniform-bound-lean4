import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.IndependentDerivatives.Assembly
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.EliminationCharts.PacketRestrictionComposition
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.CleanRoom.FormulaSyntax
/-!
# Scalar operations on calculated operands

A formula is interpreted one operation at a time. At each arithmetic
node the restrictions of the operands use their original full lift
functions. The output may shorten the free tail.
-/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}

namespace Calculation

variable (X : Fin (s + 1) → PacketCore Tag F n b) (A : PacketRegimeWitness (X 0))
    (v : Space (n + k) → ℝ) (spec : PacketCore Tag F n b → Prop)

/-- The selected core must realize the operation on the whole room
that it returns, including its formal coefficient rule. The operands,
recut to its room, and the output are recorded, over every chart of the
frame over which the operands are listed. Positivity is required for
real bounds on an ordinary neighborhood.
Source: `04-calculus.tex:185–241,407–432,561–586,623–652`. -/
def Done (K : PacketCore Tag F n b) : Prop :=
  PacketRestriction (X 0) K ∧
  (∃ h : ∀ i, Inside (X i) K.ordinaryDomain K.freeDomain, JointGrowth.RecordedAppend X K h) ∧
  (∀ x ∈ K.realDomain, K.realFunction x = (v x : ℂ)) ∧
  (PacketFormula.BoundedNear A.point b v → K.tree.array.IsPositive) ∧ spec K

variable {X A v spec} in
theorem Done.output {K : PacketCore Tag F n b} (h : Done X A v spec K) : UniformDatumLaw K := by
  obtain ⟨_, ⟨_, record, -⟩, _⟩ := h
  simpa only [Fin.snoc_last] using record.uniform (Fin.last (s + 1))

variable {X A v spec} in
theorem Done.complex {K : PacketCore Tag F n b} (h : Done X A v spec K) : ComplexDatumLaw K := by
  obtain ⟨datum, path, start, rebase, growth, _⟩ := h.output
  exact ⟨datum, path, start, rebase, growth⟩

variable {X A v spec} in
/-- The real field realized from the selected output and its calculated datum. -/
def Done.field {K : PacketCore Tag F n b} (h : Done X A v spec K) :
    RealPacketField Tag F n b :=
  realize K h.complex fun x hx => by rw [h.2.2.1 x hx, Complex.ofReal_im]

variable {X A v spec} in
theorem Done.field_value {K : PacketCore Tag F n b} (h : Done X A v spec K) :
    EqOn h.field.value v K.realDomain :=
  fun x hx => (congrArg Complex.re (h.2.2.1 x hx)).trans (Complex.ofReal_re _)

open Classical in
def run : Option (RealPacketField Tag F n b) :=
  if ready : ∃ K, Done X A v spec K then
    some ready.choose_spec.field
  else none

theorem run_spec {R : RealPacketField Tag F n b} (ok : run X A v spec = some R) :
    Done X A v spec R.core ∧ EqOn R.value v R.core.realDomain := by
  classical
  unfold run at ok
  split at ok <;> [skip; contradiction]
  rename_i h
  cases Option.some.inj ok
  exact ⟨h.choose_spec, h.choose_spec.field_value⟩

variable (C : PacketCore Tag F n b)

/-- Use the descending construction of the owning symbols. At
a dependent node the coefficient recursion uses exactly the
already constructed tails of its later nodes.
Source: `04-calculus.tex:356–390`. -/
def symbols (law : ComplexDatumLaw C) : OwningDerivativeSymbols C :=
  Hilbert16.RetestCompatibility.DerivativePassive.retainedSymbols C law.choose

/-- Select the packet together with its originating tail and
actual differentiated transitions, before the next operation.
Source: `04-calculus.tex:356–402`. -/
def selectedDerivative (law : ComplexDatumLaw C) (i : Fin (n + k)) :
    IndependentDerivativePacket C (symbols C law) (i,false) :=
  (Hilbert16.Blueprint.Packages.packet_independent_differentiation_retained C law.choose (i,false)).choose

def derivative (law : ComplexDatumLaw C) (i : Fin (n + k)) : PacketCore Tag F n b :=
  (selectedDerivative C law i).core

def derivativeStep (i : Fin (n + k)) (K : PacketCore Tag F n b) : Prop :=
  ∃ law : ComplexDatumLaw C, K = derivative C law i

/-- A monomial is formed on its own chart with the literal logarithms
of that chart. Source: `04-calculus.tex:315–354`. -/
def exponential (γ : Space m) (K : PacketCore Tag F n b) : Prop :=
  Nonempty (PacketLateralCentralFormula C K
    (fun sign => Hilbert16.Blueprint.PacketFormula.normalization sign C.firstBand (fun i => -γ i))) ∧
    K.tree.array = (Hilbert16.ExponentialMonomial.taylorTree C γ).array

/-- Both coefficients and local computations use this exact pair.
Source: `04-calculus.tex:245–313`. -/
def binary (X Y : PacketCore Tag F n b) (p : PacketPolynomial 2) (K : PacketCore Tag F n b) :
    Prop :=
  PacketRestriction C X ∧ PacketRestriction C Y ∧ RootExpression.joint p ![X,Y] K

/-- The Taylor rule uses the operand coefficients as germs on ordinary
inputs. The local representatives here are the zero representatives of
the operand cores. Source: `04-calculus.tex:245–285,636–647`. -/
def coefficient (Y : Fin s → PacketCore Tag F n b) (G : ComplexSpace s → ℂ)
    (sign : Bool) (ν : Retest.FlagExponent m) : Germ (𝓝 b) ℂ :=
  let support := {μ : Retest.FlagExponent m |
    0 < μ ∧ ∃ i, ((Y i).tree.array sign).coeff μ ≠ 0}
  have finite : Retest.PrefixLeftFinite support := by
    have union : Retest.PrefixLeftFinite
        (⋃ i ∈ (Set.univ : Set (Fin s)), {μ | ((Y i).tree.array sign).coeff μ ≠ 0}) :=
      Retest.PrefixLeftFinite.biUnion Set.finite_univ
        (fun i _ => ((Y i).tree.array sign).prefixLeftFinite)
    exact union.mono fun μ h => by
      obtain ⟨i, hi⟩ := h.2
      exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨mem_univ i, hi⟩⟩
  let words := (Retest.finite_coefficientWords finite.isPWO (fun _ h => h.1) ν).toFinset
  ∑ word ∈ words, ∑ color : Fin word.length → Fin s,
    ((fun t : Space n => (1 / (word.length.factorial : ℂ)) *
      analyticCoordinateJet (List.ofFn color) G
        (fun i => ((Y i).coefficient true 0).value (fun j => (t j : ℂ)))) : Germ (𝓝 b) ℂ) *
    ∏ j : Fin word.length, (((Y (color j)).tree.array sign).coeff (word.get j) : Germ (𝓝 b) ℂ)

end Calculation
end Hilbert16.CleanRoom
