import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RealPacketConstructors
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.Pending.ConstantCoeffExponent
import Hilbert16.OneRateLayers.Pending.FlagBackgroundGerm
import Hilbert16.OneRateLayers.Pending.FlagLogAnalytic
import Hilbert16.OneRateLayers.Pending.FlagLogDomainOpen
import Hilbert16.OneRateLayers.Pending.FlagRealDomainChart
import Hilbert16.OneRateLayers.Pending.FlagReferenceCovered
import Hilbert16.OneRateLayers.Pending.OrdinaryPreimageAnalytic
import Hilbert16.OneRateLayers.Pending.OrdinaryPreimageOpen
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.TaylorGerm
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData
/-!
# The initial constant field with its selected chart frame

The full field retains the actual background atlas, logarithms, principal lift
and product room before any weaker existential choice.
Source: 04-calculus.tex:90–158; 11-counting.tex:838–871.
-/

noncomputable section

namespace Hilbert16.TerminalAtlas

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OneRateLayers
open scoped Topology

/-- The constant-one field and its literal frame on the prescribed chart room. -/
structure InitialChartField {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : RealFlagCoordinates F n b) (E : FlagChartExtension C)
    (V : Set (Space k)) where
  regular : FlagChartRegular E
  field : RealPacketField (FlagLift F) F n b
  flag : FieldFlagIdentity field C
  background_atlas : field.core.backgroundAtlas = flagFrameBackgroundAtlas E regular
  logarithm : field.core.logarithm = fun _ _ i => flagFrameLogarithm E regular i
  real_lift : field.core.realLift = fun _ => none
  ordinary_domain : field.core.ordinaryDomain = Metric.ball b E.radius
  free_domain : field.core.freeDomain = V
  real_domain : field.core.realDomain = flagRealDomain E V
  value_one : ∀ x ∈ field.core.realDomain, field.value x = 1
  array_one : ∀ sign, field.core.tree.array sign =
    Retest.CoefficientArray.constantHom m (ComplexOrdinaryGerm b) 1

/-- Full data on the constructed core gives the field with every literal
frame choice retained. -/
def InitialChartField.ofData {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : RealFlagCoordinates F n b) (hm : 0 < m) (E : FlagChartExtension C)
    {V : Set (Space k)} (hV : IsOpen V) (hVsub : V ⊆ C.freeDomain)
    (htail : ∀ᶠ q in atTop, (fun j => C.reference q (Fin.natAdd n j)) ∈ V)
    (D : PacketData (initialChartCore C hm E V hV hVsub)) : InitialChartField C E V := by
  let core := initialChartCore C hm E V hV hVsub
  let real : ∀ x ∈ core.realDomain, (core.realFunction x).im = 0 := fun _ _ => rfl
  let field := RealPacketField.ofCore core D real
  exact
  { regular :=
      { log_open := isOpen_flagLogDomain E
        log_analytic := analyticOnNhd_flagLogarithms E
        preimage_open := isOpen_complexOrdinaryPreimage E.domain_open
        background_analytic := fun l =>
          analyticOnNhd_comp_complexOrdinaryPart (E.background_analytic l)
        background_germ := flagBackground_germ E
        constant_coefficient := constantHom_coeff_exponent }
    field := field
    flag :=
      { domain := flagRealDomain_subset E hVsub
        scales := fun x hx => funext fun i =>
          RealPacketField.scale_eq_realScale field hx i
        backgrounds := core.realBackground_identity
        covered := flagReference_covered E htail }
    background_atlas := rfl
    logarithm := rfl
    real_lift := rfl
    ordinary_domain := rfl
    free_domain := rfl
    real_domain := rfl
    value_one := fun _ _ => rfl
    array_one := fun _ => rfl }

/-- A bare chart supplies its initial field with full packet data and all
literal frame choices, before selecting a weaker field witness.
Source: 04-calculus.tex:90–158; 11-counting.tex:838–871. -/
theorem initialChartField_exists {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : RealFlagCoordinates F n b) (hm : 0 < m) (E : FlagChartExtension C)
    {V : Set (Space k)} (hV : IsOpen V) (hVsub : V ⊆ C.freeDomain)
    (htail : ∀ᶠ q in atTop, (fun j => C.reference q (Fin.natAdd n j)) ∈ V) :
    Nonempty (InitialChartField C E V) :=
  ⟨InitialChartField.ofData C hm E hV hVsub htail
    (initialChartData_exists C hm E hV hVsub htail).some⟩

end Hilbert16.TerminalAtlas
