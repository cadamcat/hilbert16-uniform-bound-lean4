import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketLateralCentralFormula
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.PrimitiveTable
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.ExponentialMonomial.TaylorTree
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Realization of the initial finite scalar library

On the chart used by a primitive substitution, the two terminal
coefficient arrays are those of its retestable library. At a polynomial
node, all representatives use the tag of the result, and the same
operands give the two Hahn series and the independent real function.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination Hilbert16.OneRateLayers

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b}

/-- The free room of a cut keeps a tail of every target sequence of the core: for every request, the free inputs of
every target sequence lie in `W` from some index on. Source: `03-separation.tex:92–94`, `04-calculus.tex:34–77`. -/
def PrimitiveTable.CutFreeTails (K : PacketCore Tag F n b) (W : Set (Space k)) : Prop :=
  ∀ {R : PacketRequest m n k b} (A : PacketTargets K R), ∀ᶠ q in atTop, packetFreeInput (A.point q) ∈ W

/-- The residual formula records the chart and its coefficient array
before the estimates for the entire family are selected. The record
is the core of a chart packet cut to an ordinary neighbourhood and a
free room as in `PrimitiveTable.Realized`.
Source: `02-flags.tex:27–28`, `03-separation.tex:92–94`, `11-counting.tex:838–879`. -/
def PrimitiveTable.Represents {a : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
    (L : PrimitiveTable model) (input : PrimitiveFlagMap model C) (word : List (Fin a))
    (Q : PacketCore Tag F n b) : Prop :=
  L.Valid ∧ Q.tree.array = L m n k F b C input word ∧
  ∃ (E : FlagChartExtension C) (V : Set (Space k)) (U : ChartFramePacket input word E V)
    (O : Set (Space n)) (W : Set (Space k)) (inside : Inside U.core O W),
    PrimitiveTable.CutFreeTails U.core W ∧ HEq Q (recut U.core O W inside)

/-- A primitive occurrence retains the actual chart packet used in
the polynomial, cut to smaller domains. The record's two arrays come
from the same substitution in the primitive table. Its core is the
core of that chart packet cut to an open ordinary neighbourhood `O`
of the base point, which cuts the first `n` (ordinary) coordinates,
and an open domain `W` of the free inputs, which cuts the last `k`
coordinates and keeps a tail of every target sequence of the chart.
The cut narrows these two domains and nothing else: no input is
changed, and the values, anchors, angles, logarithms, marks and
lifts are those of the chart packet. The uniform bounds are those
of this very chart packet. The full rooms give the chart packet
itself (`PrimitiveTable.Realized.of_heq`), and a cut of a cut is a
cut (`recut_recut_eq`).
Source: `02-flags.tex:27–28`, `03-separation.tex:92–94`,
`04-calculus.tex:93–122,1107–1144`, `08-mixed.tex:1428–1534`,
`11-counting.tex:863–894`. -/
def PrimitiveTable.Realized {a : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
    (L : PrimitiveTable model) (input : PrimitiveFlagMap model C) (word : List (Fin a))
    (Q : PacketCore Tag F n b) : Prop :=
  L.Valid ∧ Q.tree.array = L m n k F b C input word ∧
  ∃ (E : FlagChartExtension C) (V : Set (Space k)) (U : ChartFramePacket input word E V)
    (O : Set (Space n)) (W : Set (Space k)) (inside : Inside U.core O W),
    PrimitiveTable.CutFreeTails U.core W ∧ HEq Q (recut U.core O W inside) ∧ FullForwardData U.data

/-- The full rooms of a core. -/
theorem inside_self (K : PacketCore Tag F n b) : Inside K K.ordinaryDomain K.freeDomain :=
  ⟨K.ordinaryDomain_open, K.ordinary_contains, K.freeDomain_open, fun x hx => (K.real_domain_product x).mpr hx⟩

/-- A cut of a cut is inside the first core. -/
theorem Inside.of_recut {K : PacketCore Tag F n b} {U U' : Set (Space n)} {W W' : Set (Space k)}
    (h : Inside K U W) (h' : Inside (recut K U W h) U' W') : Inside K U' W' :=
  ⟨h'.1, h'.2.1, h'.2.2.1, fun _ hx => h.2.2.2 (h'.2.2.2 hx)⟩

/-- A cut of a cut is a cut. -/
theorem recut_recut_eq {K : PacketCore Tag F n b} {U U' : Set (Space n)} {W W' : Set (Space k)}
    (h : Inside K U W) (h' : Inside (recut K U W h) U' W') :
    recut (recut K U W h) U' W' h' = recut K U' W' (h.of_recut h') :=
  rfl

/-- Every target sequence keeps its free inputs in the free domain of the core. -/
theorem PrimitiveTable.cutFreeTails_self (K : PacketCore Tag F n b) :
    PrimitiveTable.CutFreeTails K K.freeDomain :=
  fun A => Eventually.of_forall fun q => ((K.real_domain_product _).mp (A.point_admissible q)).2

theorem PrimitiveTable.CutFreeTails.mono {K : PacketCore Tag F n b} {W W' : Set (Space k)}
    (h : PrimitiveTable.CutFreeTails K W) (sub : W ⊆ W') : PrimitiveTable.CutFreeTails K W' :=
  fun A => (h A).mono fun _ hq => sub hq

theorem PrimitiveTable.CutFreeTails.inter {K : PacketCore Tag F n b} {W W' : Set (Space k)}
    (h : PrimitiveTable.CutFreeTails K W) (h' : PrimitiveTable.CutFreeTails K W') :
    PrimitiveTable.CutFreeTails K (W ∩ W') :=
  fun A => (h A).and (h' A)

/-- The occurrence on the full rooms of a chart packet. -/
theorem PrimitiveTable.Realized.of_heq {a : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
    {L : PrimitiveTable model} {input : PrimitiveFlagMap model C} {word : List (Fin a)}
    {E : FlagChartExtension C} {V : Set (Space k)} {Q : PacketCore Tag F n b} (valid : L.Valid)
    (array : Q.tree.array = L m n k F b C input word) (U : ChartFramePacket input word E V) (same : HEq Q U.core)
    (uniform : FullForwardData U.data) : L.Realized input word Q :=
  ⟨valid, array, E, V, U, U.core.ordinaryDomain, U.core.freeDomain, inside_self U.core,
    PrimitiveTable.cutFreeTails_self U.core, same.trans (heq_of_eq (recut_self U.core (inside_self U.core)).symm),
    uniform⟩

namespace RootExpression

/-- All input determinations are the ones reached by this formula.
Source: `04-calculus.tex:95–109,245–313`. -/
def joint {s : ℕ} (p : PacketPolynomial s) (Y : Fin s → PacketCore Tag F n b)
    (Q : PacketCore Tag F n b) : Prop :=
  (∀ i, Q.realDomain ⊆ (Y i).realDomain) ∧
  (∀ r x, x ∈ Q.central.domain r →
    ∃ (W : Set (ComplexSpace (n + k))) (rep : ∀ i, (Y i).central.Representative),
      IsOpen W ∧ x ∈ W ∧ W ⊆ Q.central.domain r ∧
      (∀ i, (Y i).central.tag (rep i) = Q.central.tag r ∧ W ⊆ (Y i).central.domain (rep i)) ∧
      EqOn (Q.central.value r) (fun y => p.eval (fun i => (Y i).central.value (rep i) y)) W) ∧
  (∀ x ∈ Q.realDomain, Q.realFunction x = p.eval (fun i => (Y i).realFunction x)) ∧
  (∀ sign, (Q.tree.array sign).toHahnSeries = p.series (fun i => (Y i).tree.array sign)) ∧
  ∀ i, (Y i).logarithm = Q.logarithm ∧ (Y i).backgroundAtlas = Q.backgroundAtlas ∧
    (Y i).background = Q.background ∧ (Y i).realLift = Q.realLift

/-- The fixed ordinary germ occurs only at exponent zero.
Source: `04-calculus.tex:185–209`, `11-counting.tex:853–862`. -/
def ordinary (g : Space n → ℝ) (G : ComplexSpace n → ℂ) (hg : AnalyticAt ℝ g b)
    (Q : PacketCore Tag F n b) : Prop :=
  (∀ r x, x ∈ Q.central.domain r → Q.central.value r x = G (fun i => x (Fin.castAdd k i))) ∧
  (∀ sign, (Q.tree.array sign).coeff 0 = realCoefficientGerm g hg) ∧
  ∀ sign ν, ν ≠ 0 → (Q.tree.array sign).coeff ν = 0

/-- The two determinations of a monomial are calculated on the
current background, with the displayed Taylor coefficients.
Source: `04-calculus.tex:315–354`, `11-counting.tex:870–879`. -/
def displayed (γ : Space m) (Q : PacketCore Tag F n b) : Prop :=
  ∃ B : PacketCore Tag F n b,
    Nonempty (PacketLateralCentralFormula B Q
      (fun sign => Hilbert16.Blueprint.PacketFormula.normalization sign B.firstBand (fun i => -γ i))) ∧
    Q.tree.array = (Hilbert16.ExponentialMonomial.taylorTree B γ).array

/-- Each child of a polynomial is checked at the very core used by
the central formula and the signed coefficient calculation.
Source: `04-calculus.tex:95–109,245–354,1107–1137`,
`11-counting.tex:838–894`. -/
def built : RootExpression C → PacketCore Tag F n b → Prop
  | .primitive model input word, Q =>
      ∃ L : PrimitiveTable model, L.Represents input word Q
  | .coordinate i, Q => ordinary (fun t => t i) (fun z => z i)
      ((ContinuousLinearMap.proj i : Space n →L[ℝ] ℝ).analyticAt b) Q
  | .analytic g G U hg _ _ _ _, Q => ordinary g G hg Q ∧
      ∀ r x, x ∈ Q.central.domain r → (fun i => x (Fin.castAdd k i)) ∈ U
  | .monomial γ, Q => displayed γ Q
  | .polynomial p fs, Q =>
      ∃ Y : Fin _ → PacketCore Tag F n b, joint p Y Q ∧
        ∀ i, built (fs i) (Y i) ∧
          ∀ x ∈ (Y i).realDomain, (Y i).realFunction x = ((fs i).eval x : ℂ)

/-- Scalar realization on the independent chart, before any
restriction to old solutions. Source: `11-counting.tex:863–880`. -/
def realizes (f : RootExpression C) (P : RealPacketField Tag F n b) : Prop :=
  f.built P.core ∧ EqOn P.value f.eval P.core.realDomain

end RootExpression

/-- The selected scalar uses the logarithm and background atlases
of the very chart used by the primitive calls. This keeps the
determinations required at independent trial points, including
the ones away from the original real sequence.
Source: `04-calculus.tex:93–122,141–173,839–855`,
`11-counting.tex:838–880`. -/
def RootFrame (C : RealFlagCoordinates F n b) (K : PacketCore Tag F n b) : Prop :=
  Tag = FlagLift F ∧ ∃ (E : FlagChartExtension C) (reg : FlagChartRegular E),
    HEq K.logarithm (fun (_ : Bool) (_ : Fin m) i => flagFrameLogarithm E reg i) ∧
    HEq K.backgroundAtlas (flagFrameBackgroundAtlas E reg) ∧
    ∀ x ∈ K.realDomain, HEq (K.realLift x) (none : FlagLift F)

/-- Restricting the scalar or forming a polynomial on the same
chart retains the logarithms, the backgrounds and the real mark.
Source: `04-calculus.tex:95–109,245–313,856–889`. -/
theorem RootFrame.of_restriction {K Z : PacketCore Tag F n b} (h : RootFrame C K)
    (cut : PacketRestriction K Z) : RootFrame C Z := by
  obtain ⟨tag, E, reg, logs, atlas, real⟩ := h
  refine ⟨tag, E, reg, ?_, ?_, ?_⟩
  · rw [cut.logarithm]
    exact logs
  · rw [cut.backgroundAtlas]
    exact atlas
  · intro x hx
    rw [cut.lift]
    exact real x (cut.real_subset hx)

/-- On a complex representative of an ordinary germ, freeze
the free coordinates and vary the ordinary ones. This realizes the
given analytic domain when it is the germ's open analytic locus.
Source: `04-calculus.tex:95–109,185–209`. -/
theorem RootExpression.ordinary.analytic_at {g : Space n → ℝ} {G : ComplexSpace n → ℂ}
    {hg : AnalyticAt ℝ g b} {Q : PacketCore Tag F n b}
    (h : RootExpression.ordinary g G hg Q) (r) (x : ComplexSpace (n+k))
    (hx : x ∈ Q.central.domain r) : AnalyticAt ℂ G (fun j => x (Fin.castAdd k j)) := by
  let z : ComplexSpace n := fun j => x (Fin.castAdd k j)
  let slice : ComplexSpace n → ComplexSpace (n+k) :=
    fun t => Fin.append t (fun j => x (Fin.natAdd n j))
  have hs : AnalyticAt ℂ slice z := by
    refine AnalyticAt.pi fun j => ?_
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Fin.append_left]
      exact (ContinuousLinearMap.proj (R := ℂ) j).analyticAt z
    · simp only [Fin.append_right]
      exact analyticAt_const
  have inside : slice z ∈ Q.central.domain r :=
    (show slice z = x from Fin.append_castAdd_natAdd).symm ▸ hx
  have room := hs.continuousAt.eventually ((Q.central.domain_open r).eventually_mem inside)
  apply ((Q.central_holomorphic r _ inside).comp hs).congr
  filter_upwards [room] with y hy
  simpa only [Function.comp_apply,slice,Fin.append_left] using h.1 r (slice y) hy

#print axioms RootExpression.ordinary.analytic_at
#print axioms RootFrame.of_restriction
#print axioms RootExpression.built
#print axioms inside_self
#print axioms recut_recut_eq
#print axioms PrimitiveTable.cutFreeTails_self
#print axioms PrimitiveTable.Realized.of_heq

end Hilbert16.CleanRoom
