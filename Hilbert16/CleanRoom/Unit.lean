import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.Normalization.TendstoRegimeValue
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Division
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.EliminationCharts.PacketReferenceTargets
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The unit test after leading normalization -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- A positive result converges at the old selected anchors even when
its own admissible real product has shrunk in the free directions.
Source: `04-calculus.tex:197–205,561–586`, `05-elimination.tex:60–67`. -/
theorem limit_at_anchors {Q : RealPacketField Tag F n b}
    (cut : PacketRestriction P.core Q.core) (L : OrdinaryPacketLimit Q) (sign : Bool) :
    Tendsto (fun a => (Q.value (A.point a) : ℂ)) atTop
      (𝓝 (Germ.value ((Q.core.tree.array sign).coeff 0 : Germ (𝓝 b) ℂ))) := by
  obtain ⟨N, V, point⟩ :=
    packetRestriction_regime_tail_exists cut A (PacketRequest.nonempty m n k b).some
  rw [L.zero_coefficient]
  change Tendsto _ _ (𝓝 (L.value b : ℂ))
  apply (tendsto_add_atTop_iff_nat N).mp
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (L.tendsto_regime_value V)).congr ?_
  intro a
  change (Q.value (V.point a) : ℂ) = _
  rw [point]

namespace Endpoint

variable (X : Endpoint source) (i : Fin (X.d + 1))

/-- The nonzero ordinary coefficient at the limiting hit detects a
regular unit in the actual result of the normalizing division.
Source: `05-elimination.tex:687–705`. -/
theorem unit_of_first (calculus : Packages.FormulaPacketClosure source)
    (hz : ¬ (X.slots i).core.tree.array.IsZero)
    (unit : ∀ sign, Germ.value (((X.slots i).core.tree.array sign).coeff
      (X.firstExponent i hz) : Germ (𝓝 X.b) ℂ) ≠ 0) : X.UnitAt i := by
  obtain ⟨ok, pos, _, ⟨lim⟩, coeff, _⟩ := X.leading_normalization calculus i hz
  have res := X.history.packet_result _ (Option.some_get ok).symm
  refine ⟨hz, ok, pos, fun sign => ⟨?_, ?_⟩⟩
  · rw [coeff]
    exact unit sign
  · exact limit_at_anchors (P := X.field) (A := X.anchors) res.1 lim sign

/-- At a unit exit, arbitrarily late real zeros of the old scalar
are impossible. Source: `05-elimination.tex:698–708`. -/
theorem eventually_nonzero (unit : X.UnitAt i) : ∀ᶠ a in atTop, X.samples i a ≠ 0 := by
  obtain ⟨nz, ok, _, lim⟩ := unit
  let R := (X.history.packet (X.division i nz)).get ok
  have res := X.history.packet_result _ (Option.some_get ok).symm
  have actual := (X.normalized i nz (Option.some_get ok).symm).2.2
  obtain ⟨ne, tends⟩ := lim true
  filter_upwards [PacketFormula.result_tail X.slots X.anchors res, tends.eventually_ne ne]
    with a inside nonzero
  change (X.slots i).value (X.anchors.point a) ≠ 0
  rw [actual _ inside]
  exact mul_ne_zero (Real.exp_ne_zero _) fun h =>
    nonzero ((congrArg Complex.ofReal h).trans Complex.ofReal_zero)

theorem no_unit_of_zero (zero : ∀ a, X.samples i a = 0) : ¬ X.UnitAt i := by
  intro unit
  obtain ⟨a, ne⟩ := (X.eventually_nonzero i unit).exists
  exact ne (zero a)

#print axioms unit_of_first
#print axioms no_unit_of_zero

end Endpoint
end Hilbert16.CleanRoom
