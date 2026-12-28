import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.OrdinaryBox
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.ReverseValue
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.BoundedFormulaPullback
import Hilbert16.CleanRoom.Tools.FormulaCoordinateRead
import Hilbert16.CleanRoom.Tools.FormulaDifferentiationRoom
import Hilbert16.CleanRoom.Tools.FormulaThroughAdmission
import Hilbert16.CleanRoom.Tools.PromotedUnitRead
import Hilbert16.CleanRoom.Tools.RestrictionRegimePullback
import Hilbert16.EliminationCharts.PacketReferenceTargets
/-! # Transport of a formula on local rooms of all regimes

The inverse derivative formulas need only be read on a neighborhood
of each sufficiently late regime point. The differentiated operands
are also analytic there. These local readings suffice for the common
limits and genuine ordinary-box bounds required to admit transported
analytic formulas. Source: `04-calculus.tex:197–209,561–615`,
`05-elimination.tex:264–281,636–649`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {J U : Endpoint source}

/-- The actual analytic packet rooms give the differentiability of
all subexpressions even on a neighborhood of each late regime point. -/
theorem Endpoint.formula_nodes_near (J : Endpoint source)
    (calculus : Packages.FormulaPacketClosure source)
    (f : J.Expression) (adm : Stage.wellFormed J.slots J.anchors f)
    (W : PacketRegimeWitness J.field.core) :
    ∀ᶠ a in atTop, ∀ᶠ x in 𝓝 (W.point a),
      PacketFormula.differentiableNodes (fun i => (J.slots i).value) J.field.scale {x} f := by
  induction f with
  | base _ | ordinary _ | const _ | monomial _ => exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => trivial
  | add f g hf hg | mul f g hf hg =>
    filter_upwards [hf adm.1,hg adm.2] with a ha hb
    filter_upwards [ha,hb] with x h₁ h₂
    exact ⟨h₁,h₂⟩
  | deriv i f hf | freeDeriv i f hf =>
    obtain ⟨ok,result,_⟩ := (calculus.1 J).1 f adm
    filter_upwards [hf adm,packetRestriction_eventually_mem_regime result.1 W
      (PacketRequest.nonempty J.m J.n J.k J.b).some] with a ha inside
    filter_upwards [ha,((J.history.packet f).get ok).core.realDomain_open.mem_nhds inside] with x old now
    refine ⟨old,fun y hy => ?_⟩
    obtain rfl : y = x := hy
    exact (J.history.analytic_on_room f ok _ now).differentiableAt
  | analytic s G S fs ih =>
    filter_upwards [eventually_all.mpr fun i => ih i (adm.2.2.2.1 i)] with a ha
    exact eventually_all.mpr ha

/-- These local analytic tests also hold after the actual earlier
input map, using cofinal regime extraction. -/
theorem Endpoint.Earlier.formula_nodes_near_pullback (h : J.Earlier U)
    (calculus : Packages.FormulaPacketClosure source)
    (f : J.Expression) (adm : Stage.wellFormed J.slots J.anchors f)
    (W : PacketRegimeWitness U.field.core) :
    ∀ᶠ a in atTop, ∀ᶠ x in 𝓝 (W.point a), PacketFormula.differentiableNodes
      (fun i => (J.slots i).value) J.field.scale {J.inputAt U h x} f := by
  apply eventually_of_subseq
  intro s hs
  obtain ⟨t,ht,V,eq⟩ := h.regime_pullback (reindex W s hs)
  have old := J.formula_nodes_near calculus f adm V
  rw [eq] at old
  refine ⟨t,?_⟩
  filter_upwards [old] with a ha
  have cont := (h.analytic_input (W.point (s (t a))) (W.admissible _)).continuousAt
  exact cont.tendsto.eventually ha

/-- Actual readings that agree eventually along every regime have
the same bounded ordinary room and common limit. -/
theorem Endpoint.Earlier.bounded_formula_pullback_eventual (h : J.Earlier U)
    (calculus : Packages.FormulaPacketClosure source)
    (f : J.Expression) (adm : Stage.wellFormed J.slots J.anchors f)
    (bounded : PacketFormula.BoundedNear J.anchors.point J.b (J.history.value f))
    {c : ℝ} (lim : Tendsto (J.history.value f ∘ J.anchors.point) atTop (𝓝 c))
    (g : Space (U.n+U.k) → ℝ)
    (read : ∀ W : PacketRegimeWitness U.field.core, ∀ᶠ a in atTop,
      g (W.point a) = J.history.value f (J.inputAt U h (W.point a))) :
    PacketFormula.BoundedNear U.anchors.point U.b g ∧ Tendsto (g ∘ U.anchors.point) atTop (𝓝 c) := by
  have every (W : PacketRegimeWitness U.field.core) : Tendsto (g ∘ W.point) atTop (𝓝 c) := by
    have moved := h.common_limit_pullback (J.history.value f) c
      (J.formula_limit_every_regime calculus f adm bounded lim) W
    exact moved.congr' ((read W).mono fun _ hv => hv.symm)
  obtain ⟨r,hr,test⟩ := ordinary_box U.anchors (fun y => |g y| ≤ |c|+1) fun W =>
    ((every W).abs.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ hv => hv.le
  exact ⟨⟨r,|c|+1,hr,by positivity,test⟩,every U.anchors⟩

namespace PacketFormula

variable {Tag Tag' : Type} {M N N' K K' D D' : ℕ}
  {G : FlagSignature M K} {G' : FlagSignature M K'} {c : Space N} {c' : Space N'}
  {Y : Fin (D+1) → RealPacketField Tag G N c} {Z : Fin (D'+1) → RealPacketField Tag' G' N' c'}
  {B : PacketRegimeWitness (Y 0).core} {B' : PacketRegimeWitness (Z 0).core}
  (H : StageHistory source Y B) (H' : StageHistory source Z B') (h : H.endpoint.Earlier H'.endpoint)

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The transported formula has its exact reading on a neighborhood
of each selected late regime point. -/
theorem eval_through_local_history (calculus : Packages.FormulaPacketClosure source)
    (base : Fin (D+1) → PacketFormula (D'+1) N' M K')
    (ord : Fin N → PacketFormula (D'+1) N' M K')
    (inv : Fin (N+K) → Fin (N'+K') → PacketFormula (D'+1) N' M K')
    (bases : ∀ i x, x ∈ (Z 0).core.realDomain → H'.value (base i) x = (Y i).value (H.endpoint.inputAt H'.endpoint h x))
    (ordinary : ∀ i x, x ∈ (Z 0).core.realDomain → H'.value (ord i) x = H.endpoint.inputAt H'.endpoint h x (Fin.castAdd K i))
    (inverse : ∀ W : PacketRegimeWitness (Z 0).core, ∀ᶠ a in atTop, ∀ᶠ x in 𝓝 (W.point a),
      ∀ i, fderiv ℝ (H.endpoint.inputAt H'.endpoint h) x (fun j => H'.value (inv i j) x) = Pi.single i 1)
    (f : PacketFormula (D+1) N M K) (adm : Stage.wellFormed Y B f)
    (W : PacketRegimeWitness (Z 0).core) :
    ∀ᶠ a in atTop, ∀ᶠ x in 𝓝 (W.point a),
      H'.value (through base ord inv f) x = H.value f (H.endpoint.inputAt H'.endpoint h x) := by
  let φ := H.endpoint.inputAt H'.endpoint h
  have scale : ∀ x ∈ (Z 0).core.realDomain, (Z 0).scale x = (Y 0).scale (φ x) := by
    intro x hx
    obtain ⟨eq,read⟩ := h.current
    funext j
    have readj := read x hx j
    change (Y 0).scale (φ x) (Fin.cast eq j) = (Z 0).scale x j at readj
    have cast : Fin.cast eq j = j := by cases eq; rfl
    rw [cast] at readj
    exact readj.symm
  filter_upwards [h.formula_nodes_near_pullback calculus f adm W,inverse W] with a hn hi
  have domain : ∀ᶠ x in 𝓝 (W.point a), x ∈ (Z 0).core.realDomain := (Z 0).core.realDomain_open.mem_nhds (W.admissible a)
  have localRoom : ∀ᶠ x in 𝓝 (W.point a), x ∈ (Z 0).core.realDomain ∧
      differentiableNodes (fun i => (Y i).value) (Y 0).scale {φ x} f ∧
      ∀ i, fderiv ℝ φ x (fun j => H'.value (inv i j) x) = Pi.single i 1 :=
    domain.and (hn.and hi)
  obtain ⟨O,sub,op,inside⟩ := _root_.mem_nhds_iff.mp localRoom
  have nodes : differentiableNodes (fun i => (Y i).value) (Y 0).scale (φ '' O) f := by
    apply differentiableNodes.of_points f
    rintro _ ⟨x,hx,rfl⟩
    exact (sub hx).2.1
  have exactRead := eval_through base ord inv _ _ _ _ φ O op
    (fun x hx => (h.analytic_input _ (sub hx).1).differentiableAt)
    (fun i x hx => bases i x (sub hx).1) (fun i x hx => ordinary i x (sub hx).1)
    (fun x hx => scale x (sub hx).1) (fun i x hx => (sub hx).2.2 i) f nodes
  filter_upwards [op.mem_nhds inside] with x hx
  exact exactRead hx

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Admission is preserved by these local exact inverse readings.
Every analytic argument keeps its bound and limiting tuple on the
same genuine ordinary regime. -/
theorem admissible_through_local_history (calculus : Packages.FormulaPacketClosure source)
    (base : Fin (D+1) → PacketFormula (D'+1) N' M K')
    (ord : Fin N → PacketFormula (D'+1) N' M K')
    (inv : Fin (N+K) → Fin (N'+K') → PacketFormula (D'+1) N' M K')
    (baseAdm : ∀ i, Stage.wellFormed Z B' (base i)) (ordAdm : ∀ j, Stage.wellFormed Z B' (ord j))
    (invAdm : ∀ i j, Stage.wellFormed Z B' (inv i j))
    (bases : ∀ i x, x ∈ (Z 0).core.realDomain → H'.value (base i) x = (Y i).value (H.endpoint.inputAt H'.endpoint h x))
    (ordinary : ∀ i x, x ∈ (Z 0).core.realDomain → H'.value (ord i) x = H.endpoint.inputAt H'.endpoint h x (Fin.castAdd K i))
    (inverse : ∀ W : PacketRegimeWitness (Z 0).core, ∀ᶠ a in atTop, ∀ᶠ x in 𝓝 (W.point a),
      ∀ i, fderiv ℝ (H.endpoint.inputAt H'.endpoint h) x (fun j => H'.value (inv i j) x) = Pi.single i 1)
    (f : PacketFormula (D+1) N M K) (adm : Stage.wellFormed Y B f) :
    Stage.wellFormed Z B' (through base ord inv f) := by
  induction f with
  | base i => exact baseAdm i
  | ordinary j => exact ordAdm j
  | const _ | monomial _ => trivial
  | add f g hf hg => exact ⟨hf adm.1,hg adm.2⟩
  | mul f g hf hg => exact ⟨hf adm.1,hg adm.2⟩
  | deriv i f ih => exact (ih adm).inverseDirectional (inv (Fin.castAdd K i)) (invAdm _)
  | freeDeriv i f ih => exact (ih adm).inverseDirectional (inv (Fin.natAdd N i)) (invAdm _)
  | analytic s G S fs ih =>
    obtain ⟨op,analytic,real,each,bounded,z,inS,lim⟩ := adm
    have transfer (i : Fin s) :
        PacketFormula.BoundedNear B'.point c' (H'.value (through base ord inv (fs i))) ∧
          Tendsto (fun a => (H'.value (through base ord inv (fs i)) (B'.point a) : ℂ)) atTop (𝓝 (z i)) := by
      have complex := tendsto_pi_nhds.mp lim i
      have realLim : Tendsto (H.value (fs i) ∘ B.point) atTop (𝓝 (z i).re) :=
        Complex.continuous_re.continuousAt.tendsto.comp complex
      have eq := tendsto_nhds_unique (Complex.continuous_ofReal.continuousAt.tendsto.comp realLim) complex
      have read (W : PacketRegimeWitness (Z 0).core) :=
        (eval_through_local_history H H' h calculus base ord inv bases ordinary inverse (fs i) (each i) W).mono
          (fun _ hx => hx.self_of_nhds)
      obtain ⟨bound,conv⟩ := h.bounded_formula_pullback_eventual calculus (fs i) (each i) (bounded i) realLim
        (H'.value (through base ord inv (fs i))) read
      refine ⟨bound,?_⟩
      rw [← eq]
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp conv
    exact ⟨op,analytic,real,fun i => ih i (each i),fun i => (transfer i).1,
      z,inS,tendsto_pi_nhds.mpr fun i => (transfer i).2⟩

#print axioms Endpoint.formula_nodes_near
#print axioms Endpoint.Earlier.formula_nodes_near_pullback
#print axioms Endpoint.Earlier.bounded_formula_pullback_eventual
#print axioms eval_through_local_history
#print axioms admissible_through_local_history

end PacketFormula
end Hilbert16.CleanRoom
