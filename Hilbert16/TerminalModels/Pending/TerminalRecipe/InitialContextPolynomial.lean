import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.ContextSources
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RealPacketConstructors
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
import Hilbert16.TerminalAtlas.InitialChartField
import Hilbert16.TerminalAtlas.InitialChartFieldOf
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ConstantConstruction
/-! # The literal initial chart as a constant polynomial -/

noncomputable section

namespace Hilbert16.TerminalModels.TerminalRecipe

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OneRateLayers Hilbert16.TerminalAtlas
open scoped Topology

private theorem initialChartFieldOf_actual {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n}
    (C : RealFlagCoordinates F n b) (hm : 0 < m) (E : FlagChartExtension C)
    {V : Set (Space k)} (hV : IsOpen V) (hVsub : V ⊆ C.freeDomain)
    (htail : ∀ᶠ q in atTop, (fun j => C.reference q (Fin.natAdd n j)) ∈ V)
    (r : (initialChartFieldOf C hm E hV hVsub htail).field.core.central.Representative)
    (x : ComplexSpace (n + k))
    (_hx : x ∈ (initialChartFieldOf C hm E hV hVsub htail).field.core.central.domain r) :
    (initialChartFieldOf C hm E hV hVsub htail).field.core.central.value r x = (1 : ℂ) := by
  change (if (PacketLabel.root m).2 = 0 then (1 : ℂ) else 0) = 1
  have hzero : (PacketLabel.root m).2 = 0 := by
    ext ⟨val, h⟩
    exact False.elim (Nat.not_lt_zero val h)
  rw [hzero]
  rfl

private theorem initialChartFieldOf_formal {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n}
    (C : RealFlagCoordinates F n b) (hm : 0 < m) (E : FlagChartExtension C)
    {V : Set (Space k)} (hV : IsOpen V) (hVsub : V ⊆ C.freeDomain)
    (htail : ∀ᶠ q in atTop, (fun j => C.reference q (Fin.natAdd n j)) ∈ V)
    (sign : Bool) :
    ((initialChartFieldOf C hm E hV hVsub htail).field.core.tree.array sign).toHahnSeries =
      (PacketPolynomial.constant (1 : ℂ) : PacketPolynomial 0).series
        (Fin.elim0 : Fin 0 → Retest.CoefficientArray m (ComplexOrdinaryGerm b)) := by
  rw [(initialChartFieldOf C hm E hV hVsub htail).array_one sign]
  change ((Retest.CoefficientArray.constantHom m (ComplexOrdinaryGerm b) 1).toHahnSeries) =
    HahnSeries.single 0 (ComplexOrdinaryGerm.ofFun (fun (_ : Space n) => (1 : ℂ)) analyticAt_const)
  rw [map_one (Retest.CoefficientArray.constantHom m (ComplexOrdinaryGerm b))]
  rw [Retest.CoefficientArray.toHahnSeries_one]
  have hgerm : (ComplexOrdinaryGerm.ofFun (fun (_ : Space n) => (1 : ℂ)) analyticAt_const : ComplexOrdinaryGerm b) = 1 :=
    Subtype.ext rfl
  rw [hgerm]
  rfl

/- Proof sketch. Use the empty packet tuple over the literal initial field.
Build a mapped PolynomialPacket with that SAME field's core, data and path
supply, the identity evaluation map and identity packet restriction. Its
central representatives are identically one on univ (initialChartRaw), so
the constant polynomial has the required local and real identities. Its
formal array is constantHom 1 on both signs; compare Hahn coefficients.
No logarithm atom, other packet choice or library closure is needed.
Source: 04-calculus.tex:90–158,245–313; 11-counting.tex:838–879. -/
/-- The initial chart's literal full field retains its own constant
polynomial realization, with no input operands. -/
theorem initialChartFieldOf_polynomialRecipe {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n}
    (C : RealFlagCoordinates F n b) (hm : 0 < m) (E : FlagChartExtension C)
    {V : Set (Space k)} (hV : IsOpen V) (hVsub : V ⊆ C.freeDomain)
    (htail : ∀ᶠ q in atTop, (fun j => C.reference q (Fin.natAdd n j)) ∈ V) :
    Nonempty (RealPolynomialRecipe
      (initialChartFieldOf C hm E hV hVsub htail).field
      (fun j : Fin 0 => j.elim0) (.constant 1)
      (initialChartFieldOf C hm E hV hVsub htail).field) := by
  let P := (initialChartFieldOf C hm E hV hVsub htail).field
  have hactual : ∀ r x, x ∈ P.core.central.domain r → P.core.central.value r x = (1 : ℂ) :=
    initialChartFieldOf_actual C hm E hV hVsub htail
  have hformal : ∀ sign, (P.core.tree.array sign).toHahnSeries =
      (PacketPolynomial.constant (1 : ℂ) : PacketPolynomial 0).series
        (Fin.elim0 : Fin 0 → Retest.CoefficientArray m (ComplexOrdinaryGerm b)) :=
    initialChartFieldOf_formal C hm E hV hVsub htail
  exact ⟨literalConstantRecipe P 1 hactual hformal⟩

end Hilbert16.TerminalModels.TerminalRecipe
