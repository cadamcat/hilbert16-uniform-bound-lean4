import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.ReverseValue
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.FormulaCoordinateRead
import Hilbert16.CleanRoom.Tools.MatchedProductRoom
import Hilbert16.CleanRoom.Tools.RestrictionRegimePullback
import Hilbert16.EliminationCharts.PacketReferenceTargets
/-! # A common room for differentiation in a transported formula

Every differentiated operand of an admitted finite expression has
an actual calculated analytic packet on a cofinal room. A finite
intersection of these tests is preserved by the history pullback.
The selected product cut supplies all required differential nodes
throughout its real domain. Source: `04-calculus.tex:187–195,561–615`,
`05-elimination.tex:264–281,636–649`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

namespace PacketFormula

variable {d n m k : ℕ} {base : Fin d → Space (n+k) → ℝ} {scales : Space (n+k) → Space m}
  {U : Set (Space (n+k))}

/-- The finite list of differentiability tests can be assembled
pointwise on the entire room. -/
theorem differentiableNodes.of_points (f : PacketFormula d n m k)
    (each : ∀ x ∈ U, differentiableNodes base scales {x} f) : differentiableNodes base scales U f := by
  induction f with
  | base _ | ordinary _ | const _ | monomial _ => trivial
  | add f g hf hg | mul f g hf hg => exact ⟨hf (fun x hx => (each x hx).1),hg (fun x hx => (each x hx).2)⟩
  | deriv i f hf | freeDeriv i f hf =>
    exact ⟨hf (fun x hx => (each x hx).1),fun x hx => (each x hx).2 x (mem_singleton x)⟩
  | analytic s G S fs ih => exact fun i => ih i (fun x hx => each x hx i)

end PacketFormula

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {J K : Endpoint source}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every regime eventually enters the actual analytic rooms of all
differentiated subexpressions of an admitted formula. -/
theorem Endpoint.formula_differentiable_nodes (J : Endpoint source)
    (calculus : Packages.FormulaPacketClosure source)
    (f : PacketFormula (J.d+1) J.n J.m J.k) (adm : Stage.wellFormed J.slots J.anchors f)
    (W : PacketRegimeWitness J.field.core) :
    ∀ᶠ a in atTop, PacketFormula.differentiableNodes (fun i => (J.slots i).value) J.field.scale {W.point a} f := by
  induction f with
  | base _ | ordinary _ | const _ | monomial _ => exact Eventually.of_forall fun _ => trivial
  | add f g hf hg | mul f g hf hg =>
    filter_upwards [hf adm.1,hg adm.2] with a ha hb
    exact ⟨ha,hb⟩
  | deriv i f hf | freeDeriv i f hf =>
    obtain ⟨ok,result,_⟩ := (calculus.1 J).1 f adm
    filter_upwards [hf adm,packetRestriction_eventually_mem_regime result.1 W
      (PacketRequest.nonempty J.m J.n J.k J.b).some] with a ha inside
    refine ⟨ha,fun x hx => ?_⟩
    obtain rfl : x = W.point a := hx
    exact (J.history.analytic_on_room f ok _ inside).differentiableAt
  | analytic s G U fs ih => exact eventually_all.mpr fun i => ih i (adm.2.2.2.1 i)

set_option backward.isDefEq.respectTransparency false in
/-- All differentiated operands of the transported expression are
analytic on a selected product room, with the retained-free power
room carried by the same cut. -/
theorem Endpoint.Earlier.formula_differentiation_room (h : J.Earlier K)
    (calculus : Packages.FormulaPacketClosure source)
    (f : PacketFormula (J.d+1) J.n J.m J.k) (adm : Stage.wellFormed J.slots J.anchors f) :
    ∃ (N : ℕ) (U : Set (Space K.n)) (V : Set (Space K.k)) (cut : Stage.cuttable K.slots U V),
      (∀ a, K.anchors.point (a+N) ∈ productSet U V) ∧
      PacketFormula.differentiableNodes (fun i => (J.slots i).value) J.field.scale
        (J.inputAt K h '' productSet U V) f ∧
      ∀ {k' : ℕ} (g : Fin k' → Fin K.k) (ρ : ℕ → ℝ) (pw : ℕ),
        (∀ᶠ a in atTop, 0 ≤ ρ a ∧ ρ a ≤ 1) →
        RoomIn K.anchors.point ρ pw (frozenSlice g K.anchors.point) K.field.core.realDomain →
        RoomIn K.anchors.point ρ pw (frozenSlice g K.anchors.point) (productSet U V) := by
  let test (x : Space (K.n+K.k)) := PacketFormula.differentiableNodes (fun i => (J.slots i).value)
    J.field.scale {J.inputAt K h x} f
  have every (V : PacketRegimeWitness K.field.core) : ∀ᶠ a in atTop, test (V.point a) := by
    apply eventually_of_subseq
    intro s hs
    obtain ⟨t,ht,W,eq⟩ := h.regime_pullback (reindex V s hs)
    have old := J.formula_differentiable_nodes calculus f adm W
    rw [eq] at old
    exact ⟨t,old⟩
  obtain ⟨N,U,V,cut,points,all,room⟩ := K.matched_product_room test univ isOpen_univ
    (Eventually.of_forall fun _ => mem_univ _) fun W => (every W).mono fun _ h _ => h
  refine ⟨N,U,V,cut,points,PacketFormula.differentiableNodes.of_points f ?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact all x hx
  · intro k' g ρ pw unit before
    exact room g ρ pw unit (Eventually.of_forall fun _ _ _ => mem_univ _) before

#print axioms PacketFormula.differentiableNodes.of_points
#print axioms Endpoint.formula_differentiable_nodes
#print axioms Endpoint.Earlier.formula_differentiation_room

end Hilbert16.CleanRoom
