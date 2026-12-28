import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BoundedStore
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.PositiveWords
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TrackingLimit
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Exact rearrangements of a regular multiplier

A formula giving the same real function has the same bound
on independent ordinary boxes. For each fixed ordinary input
the two calculated functions have a unique limit. This identifies
both signed coefficients after collecting the monomial factors.
Source: `04-calculus.tex:197–209,561–586,607–615`,
`05-elimination.tex:264–281,283–306,452–461`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E : Endpoint source}
  {f g : PacketFormula (E.d + 1) E.n E.m E.k}

theorem Correction.of_value_eq (calculus : Packages.FormulaPacketClosure source)
    (test : Correction E (some f)) (good : Stage.wellFormed E.slots E.anchors g)
    (same : E.history.value f = E.history.value g) : Correction E (some g) := by
  obtain ⟨u, hu, _, ok, pos, one⟩ := test
  obtain rfl := eq_of_heq hu
  have bound : PacketFormula.BoundedNear E.anchors.point E.b (E.history.value g) := by
    rw [← same]
    exact E.history.jet_bounded u ok pos []
  obtain ⟨ok', pos', _⟩ := E.history.formed_of_bounded (calculus.1 E).1 g good bound
  obtain ⟨L⟩ := E.history.formula_limit u ok pos
  obtain ⟨M⟩ := E.history.formula_limit g ok' pos'
  have old := (E.history.packet_result u (Option.some_get ok).symm).pointwise_limit L
  have new := (E.history.packet_result g (Option.some_get ok').symm).pointwise_limit M
  rw [same] at old
  refine ⟨g, HEq.rfl, good, ok', pos', fun sign => ?_⟩
  rw [← one sign, L.zero_coefficient, M.zero_coefficient]
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  filter_upwards [old, new] with t first second
  exact congrArg Complex.ofReal (tendsto_nhds_unique second first)

#print axioms Correction.of_value_eq

end Hilbert16.CleanRoom
