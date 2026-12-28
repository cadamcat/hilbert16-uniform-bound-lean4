import Hilbert16.Blueprint.ComplexGerms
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
import Hilbert16.CleanRoom.AnalyticBox
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.OrdinaryBox
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.PromotedUnitRead
import Hilbert16.Retest.FormalArray
/-! # The bound and limiting value of a transported regular formula

A bounded calculated expression has one limiting coefficient on all
regimes of its chart. The actual history map pulls this limit to every
regime of its completed chart. The ordinary box lemma then supplies
a uniform bound for the transported expression itself.
Source: `04-calculus.tex:197–209,561–615`, `05-elimination.tex:593–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {J K : Endpoint source}

/-- The selected limit of a bounded expression is the same on every
actual regime. -/
theorem Endpoint.formula_limit_every_regime (J : Endpoint source)
    (calculus : Packages.FormulaPacketClosure source)
    (f : PacketFormula (J.d+1) J.n J.m J.k) (adm : Stage.wellFormed J.slots J.anchors f)
    (bounded : PacketFormula.BoundedNear J.anchors.point J.b (J.history.value f))
    {c : ℝ} (lim : Tendsto (J.history.value f ∘ J.anchors.point) atTop (𝓝 c))
    (W : PacketRegimeWitness J.field.core) : Tendsto (J.history.value f ∘ W.point) atTop (𝓝 c) := by
  obtain ⟨ok,_,_⟩ := (calculus.1 J).1 f adm
  have conv := J.history.tendsto_on_regime f ok bounded J.anchors true
  have same := tendsto_nhds_unique conv (Complex.continuous_ofReal.continuousAt.tendsto.comp lim)
  have tail := J.history.tendsto_on_regime f ok bounded W true
  rw [same] at tail
  exact Complex.continuous_re.continuousAt.tendsto.comp tail

/-- The exact transported value of a bounded expression remains
bounded on the new ordinary room and has the same selected limit. -/
theorem Endpoint.Earlier.bounded_formula_pullback (h : J.Earlier K)
    (calculus : Packages.FormulaPacketClosure source)
    (f : PacketFormula (J.d+1) J.n J.m J.k) (adm : Stage.wellFormed J.slots J.anchors f)
    (bounded : PacketFormula.BoundedNear J.anchors.point J.b (J.history.value f))
    {c : ℝ} (lim : Tendsto (J.history.value f ∘ J.anchors.point) atTop (𝓝 c))
    (g : Space (K.n+K.k) → ℝ)
    (read : EqOn g (J.history.value f ∘ J.inputAt K h) K.field.core.realDomain) :
    PacketFormula.BoundedNear K.anchors.point K.b g ∧ Tendsto (g ∘ K.anchors.point) atTop (𝓝 c) := by
  have every (W : PacketRegimeWitness K.field.core) : Tendsto (g ∘ W.point) atTop (𝓝 c) := by
    have moved := h.common_limit_pullback (J.history.value f) c
      (J.formula_limit_every_regime calculus f adm bounded lim) W
    exact moved.congr fun a => (read (W.admissible a)).symm
  obtain ⟨r,hr,test⟩ := ordinary_box K.anchors (fun y => |g y| ≤ |c|+1) fun W =>
    ((every W).abs.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le
  exact ⟨⟨r,|c|+1,hr,by positivity,test⟩,every K.anchors⟩

/-- The transported unit of a positive regular width has a positive
regular limit on the completed chart. -/
theorem Width.Regular.of_current_unit (h : J.Earlier K)
    (calculus : Packages.FormulaPacketClosure source) {w : StageWidth J} {v : StageWidth K}
    (reg : w.Regular J) (adm : Stage.wellFormed K.slots K.anchors v.unit)
    (read : EqOn (K.history.value v.unit) (J.history.value w.unit ∘ J.inputAt K h) K.field.core.realDomain) :
    v.Regular K := by
  obtain ⟨c,hc,lim⟩ := reg.2.2
  obtain ⟨bounded,conv⟩ := h.bounded_formula_pullback calculus w.unit reg.1 reg.2.1 lim
    (K.history.value v.unit) read
  exact ⟨adm,bounded,c,hc,conv⟩

#print axioms Endpoint.formula_limit_every_regime
#print axioms Endpoint.Earlier.bounded_formula_pullback
#print axioms Width.Regular.of_current_unit

end Hilbert16.CleanRoom
