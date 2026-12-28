import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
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
import Hilbert16.CleanRoom.CorrectionInverse
import Hilbert16.CleanRoom.CorrectionProduct
import Hilbert16.CleanRoom.CorrectionValue
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormationConsequences
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.OrdinaryLimit
import Hilbert16.CleanRoom.PositiveWords
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Shift
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TrackingLimit
import Hilbert16.CleanRoom.UnitCalls
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The constant coefficient of a stored unit

On the room of the current positions it suffices to identify
the values of the two regular formulas. Restrict to a fixed
ordinary ball at the free anchors before comparing their
ordinary limits on both determinations.
Source: `04-calculus.tex:197–209,561–586,607–615`,
`05-elimination.tex:264–281,295–314,451–462`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E : Endpoint source}
  {f g : E.Expression}

theorem Correction.of_room_eq (calculus : Packages.FormulaPacketClosure source)
    (test : Correction E (some f)) (good : Stage.wellFormed E.slots E.anchors g)
    (same : EqOn (E.history.value f) (E.history.value g) E.field.core.realDomain) :
    Correction E (some g) := by
  obtain ⟨u, hu, _, ok, pos, one⟩ := test
  obtain rfl := eq_of_heq hu
  have room := E.field.core.ordinaryDomain_open.mem_nhds E.field.core.ordinary_contains
  have read (t : Space E.n) (ht : t ∈ E.field.core.ordinaryDomain) (i : ℕ) :
      E.history.value u (Fin.append t (packetFreeInput (E.anchors.point i))) =
      E.history.value g (Fin.append t (packetFreeInput (E.anchors.point i))) := by
    apply same
    apply (E.field.core.real_domain_product _).mpr
    simp only [Fin.append_left, Fin.append_right]
    exact ⟨ht, ((E.field.core.real_domain_product _).mp (E.anchors.admissible i)).2⟩
  have bound : PacketFormula.BoundedNear E.anchors.point E.b (E.history.value g) := by
    obtain ⟨r, hr, inside⟩ := Metric.mem_nhds_iff.mp room
    have old : PacketFormula.BoundedNear E.anchors.point E.b (E.history.value u) :=
      E.history.jet_bounded u ok pos []
    obtain ⟨s, K, hs, hK, limit⟩ := old
    refine ⟨min r s, K, lt_min hr hs, hK, ?_⟩
    filter_upwards [limit] with i hi t ht
    obtain ⟨left, right⟩ := lt_min_iff.mp (mem_ball.mp ht)
    exact (congrArg abs (read t (inside (mem_ball.mpr left)) i)).symm.trans_le
      (hi _ (mem_ball.mpr right))
  obtain ⟨ok', pos', _⟩ := E.history.formed_of_bounded (calculus.1 E).1 g good bound
  obtain ⟨L⟩ := E.history.formula_limit u ok pos
  obtain ⟨M⟩ := E.history.formula_limit g ok' pos'
  have old := (E.history.packet_result u (Option.some_get ok).symm).pointwise_limit L
  have new := (E.history.packet_result g (Option.some_get ok').symm).pointwise_limit M
  refine ⟨g, HEq.rfl, good, ok', pos', fun sign => ?_⟩
  rw [← one sign, L.zero_coefficient, M.zero_coefficient]
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  filter_upwards [old, new, room] with t first second ht
  exact congrArg Complex.ofReal
    (tendsto_nhds_unique second (first.congr (read t ht)))

theorem Correction.ne_zero_of_inverse {ok : (E.history.packet f.unitInverse).isSome}
    {x : Space (E.n + E.k)}
    (hx : x ∈ ((E.history.packet f.unitInverse).get ok).core.realDomain) :
    E.history.value f x ≠ 0 := by
  have mem := (E.history.analytic_domain (fs := fun _ : Fin 1 => f)
    (G := fun z => (z 0)⁻¹) (U := {z | z 0 ≠ 0}) (Option.some_get ok).symm x hx).1
  change (E.history.value f x : ℂ) ≠ 0 at mem
  exact fun eq => mem (by rw [eq, Complex.ofReal_zero])

theorem Correction.empty_product (E : Endpoint source)
    (calculus : Packages.FormulaPacketClosure source) :
    Correction E (some (PacketFormula.monomial (count := E.d + 1) (n := E.n)
      (k := E.k) (0 : Space E.m))) := by
  obtain ⟨ok, _, _⟩ := (calculus.1 E).1 (.monomial 0) trivial
  have coeff (s : Bool) := PacketFormula.order_of_monomial E.slots E.anchors 0
    (Option.some_get ok).symm s
  simp only [exponentOfCoordinates_zero] at coeff
  exact ⟨_, HEq.rfl, trivial, ok, fun s => (coeff s).1, fun s => (coeff s).2⟩

#print axioms Correction.of_room_eq
#print axioms Correction.ne_zero_of_inverse
#print axioms Correction.empty_product

end Hilbert16.CleanRoom
