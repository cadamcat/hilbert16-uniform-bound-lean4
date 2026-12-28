import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterRatio
import Hilbert16.CleanRoom.Calculus.PreparedRouteChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.PreparedRouteLeadingFromFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Calculus.PreparedRouteVisibleRecipe
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Visible values on a reached prepared chart -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.CleanRoom.PacketFormula Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {later : LaterWordsFamily}

/-- The selected samples of a slot, before a numerical floor is realized.
Source: `05-elimination.tex:593–605,627–628`. -/
def preparedSamples (E : PreparedEndpoint later source) (i : Fin (E.d + 1)) : ℕ → ℝ :=
  (E.slots i).value ∘ E.anchors.point

/-- Local conditioning at fixed starting free inputs. The source and
image neighborhoods have separate power bounds on these slices. Forward
and inverse derivatives have power bounds in the same numerical size.
Source: `05-elimination.tex:59–98,184–218,634–635`. -/
def PreparedVisibleConditioning (X E : PreparedEndpoint later source)
    (map : RealPacketMap (X.slots 0) (E.slots 0)) (ρ : ℕ → ℝ) : Prop :=
  ∀ order : ℕ, ∃ (C c c' : ℝ) (N N' D : ℕ), 0 < C ∧ 0 < c ∧ 0 < c' ∧
    ∀ᶠ a in atTop,
      let x := E.anchors.point a
      let U := {y ∈ ball x (c * ρ a ^ N) | ∀ j : Fin X.k,
        y (Fin.natAdd E.n (map.oldFree j)) = x (Fin.natAdd E.n (map.oldFree j))}
      let V := {y ∈ ball (map.map x) (c' * ρ a ^ N') |
        packetFreeInput (n := X.n) (k := X.k) y = packetFreeInput (map.map x)}
      U ⊆ (E.slots 0).core.realDomain ∧
      (∀ j, 1 ≤ j → j ≤ order → ∀ y ∈ U,
        ‖iteratedFDeriv ℝ j map.map y‖ ≤ C * (ρ a ^ D)⁻¹) ∧
      ∃ inverse : Space (X.n + X.k) → Space (E.n + E.k),
        inverse (map.map x) = x ∧ MapsTo inverse V U ∧ RightInvOn inverse map.map V ∧
        ContDiffOn ℝ order inverse V ∧
        ∀ j, 1 ≤ j → j ≤ order → ∀ y ∈ V,
          ‖iteratedFDeriv ℝ j inverse y‖ ≤ C * (ρ a ^ D)⁻¹

/-- A visible exit consists of a full-dimensional regular chart with exact
hits at a selected subsequence and a nonnegative-order monomial times a
positive normalized packet with nonzero limiting value.
Source: `05-elimination.tex:627–635,687–708`. -/
structure PreparedVisibleOutput (X : PreparedEndpoint later source) (i : Fin (X.d + 1)) where
  /-- The chart's reached prepared history and active ordinary count.
  Source: `05-elimination.tex:628,635,676–679`. -/
  endpoint : PreparedEndpoint later source
  ordinary_le : endpoint.n ≤ X.n
  /-- The actual map retains the old independent free inputs and scales.
  Source: `05-elimination.tex:43–58,84–98,628,676–679`. -/
  map : RealPacketMap (X.slots 0) (endpoint.slots 0)
  clock : ℕ → ℕ
  strict : StrictMono clock
  hit : ∀ a, map.map (endpoint.anchors.point a) = X.anchors.point (clock a)
  root_clock : endpoint.chain.index = X.chain.index ∘ clock
  root_map : ∀ x ∈ (endpoint.slots 0).core.realDomain,
    endpoint.chain.rootMap.map x = X.chain.rootMap.map (map.map x)
  /-- The transported scalar and its actual normalized packet on that room.
  Source: `05-elimination.tex:629–633,687–707`. -/
  scalar : Fin (endpoint.d + 1)
  unit : Fin (endpoint.d + 1)
  pullback : ∀ x ∈ (endpoint.slots 0).core.realDomain,
    (endpoint.slots scalar).value x = (X.slots i).value (map.map x)
  exponent : FlagExponent endpoint.m
  nonnegative : 0 ≤ exponent
  first : FirstPairedExponent (endpoint.slots scalar).core exponent
  factor : ∀ x ∈ (endpoint.slots 0).core.realDomain,
    (endpoint.slots scalar).value x = (endpoint.slots 0).monomial exponent x *
      (endpoint.slots unit).value x
  germ : Space endpoint.n → ℝ
  analytic : AnalyticAt ℝ germ endpoint.b
  leading : ∀ sign, ((endpoint.slots scalar).core.tree.array sign).coeff exponent =
    realCoefficientGerm germ analytic
  unit_coefficient : ∀ sign, ((endpoint.slots unit).core.tree.array sign).coeff 0 =
    realCoefficientGerm germ analytic
  nonzero : germ endpoint.b ≠ 0
  /-- Widths and divisions of the actual added instructions cost at
  most powers of the original visible samples.
  Source: `05-elimination.tex:59–69,634–635,797–806,832–834`. -/
  recipe : PreparedVisibleRecipe X endpoint map
  moderate : recipe.Moderate (fun a => min 1 |preparedSamples X i (clock a)|)
  conditioning : PreparedVisibleConditioning X endpoint map
    (fun a => min 1 |preparedSamples X i (clock a)|)

/-- The visible assertion, before specializing to a derivative center.
The prepared laws apply to the reached history. Its raw readiness is
provided by `PreparedChain.ready`. The numerical floor enters only the
visibility hypothesis. Source: `04-calculus.tex:185–241`;
`05-elimination.tex:593–605,618–635,676–679`. -/
def PreparedVisibleAssertion (later : LaterWordsFamily) (source : RootCertificate P A)
    : Prop :=
  PreparedRouteLaws later source →
  ∀ (X : PreparedEndpoint later source) (i : Fin (X.d + 1)) (δ : NumericalWidth),
    Visible δ (preparedSamples X i) → Nonempty (PreparedVisibleOutput X i)

#print axioms PreparedVisibleAssertion

end Hilbert16.CleanRoom.Route
