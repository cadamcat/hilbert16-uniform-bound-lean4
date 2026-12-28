import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SeparationResults
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ZeroTargets
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.IdentityPrefix
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Unit
import Hilbert16.EliminationCharts.PacketReferenceTargets
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Formal zero and the exact and visible assertions in dimension zero -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

private theorem target_value {R : PacketRequest m n k b}
    (targets : PacketTargets P.core R) (a : ℕ) :
    targets.actualValue a = (P.value (targets.point a) : ℂ) := by
  let hx := targets.point_admissible a
  let r := targets.central a
  let v := P.core.realCentral (targets.point a) hx
  have mark : P.core.central.tag r.representative = P.core.central.tag v.representative :=
    r.same_lift.trans ((targets.lift_real a).trans v.same_lift.symm)
  exact (P.core.central.overlap r.representative v.representative mark
    ⟨r.contains,v.contains⟩).trans (P.actual _ hx)

namespace Endpoint

variable (X : Endpoint source) (i : Fin (X.d + 1))

/-- The selected slot has an actual tail of zeros, by separation on
the datum of its certified core. Source: `03-separation.tex:222–227`,
`05-elimination.tex:687–690`. -/
theorem samples_zero (zero : (X.slots i).core.tree.array.IsZero) :
    ∀ᶠ a in atTop, X.samples i a = 0 := by
  let W := packetRestriction_regime_tail (X.history.compatible i) X.anchors 0
    (fun a => (X.history.slot_domain i).symm.subset (X.anchors.admissible a))
  obtain ⟨R, _, hR⟩ := realZeroSeparation (X.history.laws i).choose zero
    (PacketRequest.nonempty X.m X.n X.k X.b).some
  apply packetRegime_eventually_of_targets W R (fun x => (X.slots i).value x = 0)
  intro Q
  filter_upwards [hR Q] with a ha
  rw [target_value (P := X.slots i)] at ha
  exact Complex.ofReal_eq_zero.mp ha

theorem not_zero_of_visible {δ : NumericalWidth} (vis : Visible δ (X.samples i)) :
    ¬ (X.slots i).core.tree.array.IsZero := by
  intro zero
  obtain ⟨K,_,bound⟩ := vis
  obtain ⟨a,ha,hb⟩ := ((X.samples_zero i zero).and bound).exists
  rw [ha, abs_zero] at hb
  exact (pow_pos (δ.positive a) K).not_ge hb

/-- With no ordinary input, a nonzero leading germ cannot vanish at
the base point. Source: `05-elimination.tex:687–708`. -/
theorem unit_in_dimension_zero (calculus : Packages.FormulaPacketClosure source)
    (dim : X.n = 0) (nz : ¬ (X.slots i).core.tree.array.IsZero) : X.UnitAt i := by
  have : Subsingleton (Space X.n) := by rw [dim]; infer_instance
  obtain ⟨ok, pos, _, ⟨L⟩, coeff, _⟩ := X.leading_normalization calculus i nz
  have first : FirstPairedExponent (X.slots i).core (X.firstExponent i nz) :=
    (first_paired_exponent _ nz).choose_spec
  obtain ⟨sg, nonzero⟩ := first.1
  have ne : L.value X.b ≠ 0 := by
    intro vanish
    apply nonzero
    rw [← coeff sg, L.zero_coefficient]
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards with x
    rw [Subsingleton.elim x X.b, vanish, Complex.ofReal_zero]
  apply X.unit_of_first i calculus nz
  intro sign
  rw [← coeff sign, L.zero_coefficient]
  exact Complex.ofReal_ne_zero.mpr ne

theorem exact_in_dimension_zero (calculus : Packages.FormulaPacketClosure source)
    (dim : X.n = 0) (zero : ∀ a, X.samples i a = 0) : ExactOutput X i := by
  apply exact_of_zero
  by_contra nz
  exact X.no_unit_of_zero i zero (X.unit_in_dimension_zero i calculus dim nz)

theorem visible_in_dimension_zero (calculus : Packages.FormulaPacketClosure source)
    (dim : X.n = 0) (δ : NumericalWidth) (vis : Visible δ (X.samples i)) :
    VisibleOutput X i :=
  visible_of_unit X i (X.unit_in_dimension_zero i calculus dim (X.not_zero_of_visible i vis))

#print axioms samples_zero
#print axioms unit_in_dimension_zero
#print axioms exact_in_dimension_zero
#print axioms visible_in_dimension_zero

end Endpoint
end Hilbert16.CleanRoom
