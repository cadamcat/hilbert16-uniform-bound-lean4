import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticBox
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.OrdinaryBox
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.RestrictionRegimePullback
import Hilbert16.CleanRoom.Tools.UnitFromQuotient
import Hilbert16.CleanRoom.Unit
import Hilbert16.CleanRoom.WidthFormation
import Hilbert16.EliminationCharts.PacketReferenceTargets
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The finite reference unit after promotion

The regular multiplier has its positive limiting value on every
regime. Pulling it through a computed suffix keeps that limit, and
an actual field factorization by the promoted monomial gives a
bounded quotient on a genuine ordinary neighborhood.
Source: `05-elimination.tex:627–635,687–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {U E : Endpoint source}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected positive unit limit is the analytic coefficient at
zero and therefore applies to every regime of the same chart. -/
theorem Width.Regular.unit_every_regime (w : StageWidth U) (reg : w.Regular U)
    (calculus : Packages.FormulaPacketClosure source) :
    ∃ c : ℝ, 0 < c ∧ ∀ W : PacketRegimeWitness U.field.core,
      Tendsto (U.history.value w.unit ∘ W.point) atTop (𝓝 c) := by
  obtain ⟨c,hc,lim⟩ := reg.2.2
  obtain ⟨ok,result,pay⟩ := (calculus.1 U).1 w.unit reg.1
  let Q := (U.history.packet w.unit).get ok
  have positive : Q.Positive := result.2.2.2 reg.2.1
  obtain ⟨L⟩ := (pay positive).2
  have initial : Tendsto (fun a => (Q.value (U.anchors.point a) : ℂ)) atTop (𝓝 (c : ℂ)) := by
    refine ((Complex.continuous_ofReal.tendsto c).comp lim).congr' ?_
    filter_upwards [PacketFormula.result_tail U.slots U.anchors result] with a ha
    exact congrArg Complex.ofReal (result.2.2.1 ha).symm
  have eq := tendsto_nhds_unique (limit_at_anchors (P := U.field) (A := U.anchors) result.1 L true) initial
  refine ⟨c,hc,fun W => ?_⟩
  have t := limit_at_anchors (P := U.field) (A := W) result.1 L true
  rw [eq] at t
  have real := (Complex.continuous_re.tendsto (c : ℂ)).comp t
  change Tendsto (fun a => Q.value (W.point a)) atTop (𝓝 c) at real
  refine real.congr' ?_
  filter_upwards [packetRestriction_eventually_mem_regime result.1 W
    (PacketRequest.nonempty U.m U.n U.k U.b).some] with a ha
  exact result.2.2.1 ha

/-- Pullbacks through the computed coordinate maps preserve a common
unit limit on every actual regime, by cofinal regime extraction. -/
theorem Endpoint.Earlier.common_limit_pullback (h : U.Earlier E) (f : Space (U.n+U.k) → ℝ) (c : ℝ)
    (lim : ∀ W : PacketRegimeWitness U.field.core, Tendsto (f ∘ W.point) atTop (𝓝 c))
    (W : PacketRegimeWitness E.field.core) :
    Tendsto (f ∘ U.inputAt E h ∘ W.point) atTop (𝓝 c) := by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨φ,_,ht⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨s,hs,V,eq⟩ := h.regime_pullback (reindex W (ns ∘ φ) ht)
  refine ⟨φ ∘ s,?_⟩
  have read := lim V
  rw [eq] at read
  exact read

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- If the actual field has the displayed monomial times a multiplier
with a nonzero common limit, its own first coefficient is a unit. -/
theorem Endpoint.unit_of_regime_factor (E : Endpoint source) (i : Fin (E.d+1))
    (calculus : Packages.FormulaPacketClosure source) (γ : Retest.FlagExponent E.m)
    (f : Space (E.n+E.k) → ℝ) (c : ℝ) (hc : c ≠ 0)
    (fact : ∀ x ∈ E.field.core.realDomain, (E.slots i).value x = E.field.monomial γ x * f x)
    (lim : ∀ W : PacketRegimeWitness E.field.core, Tendsto (f ∘ W.point) atTop (𝓝 c)) : E.UnitAt i := by
  let q := E.history.value (.mul (.base i) (.monomial (-exponentCoordinates E.m γ)))
  have read (x : Space (E.n+E.k)) (hx : x ∈ E.field.core.realDomain) : q x = f x := by
    change (E.slots i).value x * Real.exp (-(∑ j, (-exponentCoordinates E.m γ) j * E.field.scale x j)) = f x
    rw [fact _ hx]
    unfold RealPacketField.monomial
    simp only [Pi.neg_apply,neg_mul,Finset.sum_neg_distrib,neg_neg]
    rw [mul_comm _ (f x),mul_assoc, ← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
  have qlim (W : PacketRegimeWitness E.field.core) : Tendsto (q ∘ W.point) atTop (𝓝 c) :=
    (lim W).congr fun a => (read _ (W.admissible a)).symm
  have test (W : PacketRegimeWitness E.field.core) : ∀ᶠ a in atTop, |q (W.point a)| ≤ |c|+1 := by
    have bound := (qlim W).abs.eventually (gt_mem_nhds (show |c| < |c|+1 by linarith))
    exact bound.mono fun _ ha => ha.le
  obtain ⟨r,hr,bounds⟩ := ordinary_box E.anchors (fun x => |q x| ≤ |c|+1) test
  exact E.unit_of_bounded_quotient calculus i γ c hc ⟨r,|c|+1,hr,by positivity,bounds⟩ (qlim E.anchors)

#print axioms Width.Regular.unit_every_regime
#print axioms Endpoint.Earlier.common_limit_pullback
#print axioms Endpoint.unit_of_regime_factor

end Hilbert16.CleanRoom
