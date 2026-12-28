import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SelectionPosition
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RelativePrimitiveLibrary
import Hilbert16.CleanRoom.Tools.RestrictionAncestorFields
import Hilbert16.CleanRoom.Tools.RestrictionStageInduction
import Hilbert16.CleanRoom.Tools.RetestBackgroundSeries
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The initial retained background comparison on the common real room -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)

/-- The actual backgrounds are analytic ordinary functions with their
constant-exponent arrays at the primitive chart. A reference selection
preserves that same receipt. -/
def _root_.Hilbert16.CleanRoom.Endpoint.OrdinaryBackgrounds (U : Endpoint source) : Prop :=
  ∀ i : Fin U.m, ∃ (f : Space U.n → ℝ) (an : AnalyticAt ℝ f U.b),
    (∀ x ∈ U.field.core.realDomain, U.field.core.realBackgroundFunction x i = f (U.field.ordinaryInput x)) ∧
      ∀ sign, ((U.field.core.backgroundAtlas i).tree.array sign).toHahnSeries = HahnSeries.single 0 (realCoefficientGerm f an)

theorem _root_.Hilbert16.CleanRoom.Endpoint.ordinaryBackgrounds_of_empty (U : Endpoint source) (empty : U.path = []) : U.OrdinaryBackgrounds :=
  U.empty_background_series empty

theorem _root_.Hilbert16.CleanRoom.Endpoint.ordinaryBackgrounds_select (U : Endpoint source) (h : U.OrdinaryBackgrounds)
    (t : ℕ → ℕ) (strict : StrictMono t) : (U.selectAnchors t strict).OrdinaryBackgrounds := h

/-- The original comparison of the actual retained scales determines the
constant ordinary background germs on the common real room. -/
theorem backgroundSeries_of_ordinary {sub : ℕ → ℕ} (same : p.SameStage sub)
    (old : E.OrdinaryBackgrounds) (new : D.OrdinaryBackgrounds) : p.BackgroundSeries := by
  intro i dep sign
  obtain ⟨f,anF,readF,arrayF⟩ := old i
  obtain ⟨g,anG,readG,arrayG⟩ := new (p.node i)
  rw [arrayF,arrayG,p.reindexSeries_single,show raiseExponent p.node 0 = 0 from (raiseExponentAdd p.node).map_zero]
  congr 1
  apply Subtype.ext
  rw [p.coefficientPullback_val]
  let pi := coordinateSelector (𝕜 := ℝ) p.ordinary
  have atBase : pi D.b = E.b := funext p.base
  have tend : Tendsto pi (𝓝 D.b) (𝓝 E.b) := atBase ▸ pi.continuous.continuousAt
  obtain ⟨r,hr,room⟩ := same.2.2.2.1
  obtain ⟨a,ε,hε,compare⟩ := room.exists
  let ref := D.field.freeInput (D.anchors.point a)
  have real : ∀ t ∈ ball D.b r, g t = f (pi t) := by
    intro t ht
    let x : Space (D.n+D.k) := Fin.append t ref
    have ord : D.field.ordinaryInput x = t := funext fun _ => Fin.append_left _ _ _
    have free : D.field.freeInput x = ref := funext fun _ => Fin.append_right _ _ _
    have proj : E.field.ordinaryInput (p.project x) = pi t := by
      funext j
      simp [Retention.project,RealPacketField.ordinaryInput,pi,coordinateSelector_apply,x]
    obtain ⟨hx,hy,_,scale,slots⟩ := compare x (by rw [ord]; exact mem_ball.mp ht) (by rw [free,dist_self]; exact hε)
    have value := p.matched_background_value_RetestBackgroundSeries hx hy ⟨scale,slots⟩ i dep
    rw [readG _ hx,readF _ hy,ord,proj] at value
    exact value
  change ((fun t : Space D.n => (g t : ℂ)) : Germ (𝓝 D.b) ℂ) =
    ((Quotient.out ((fun t : Space E.n => (f t : ℂ)) : Germ (𝓝 E.b) ℂ) ∘ pi : Space D.n → ℂ) : Germ (𝓝 D.b) ℂ)
  apply Germ.coe_eq.mpr
  filter_upwards [ball_mem_nhds D.b hr,tend.eventually (Germ.coe_eq.mp (Quotient.out_eq ((fun t : Space E.n => (f t : ℂ)) : Germ (𝓝 E.b) ℂ)))] with x inside hx
  exact (congrArg Complex.ofReal (real x inside)).trans hx.symm

/-- The initial pair is primitive, except for a permitted leading
reference selection on the refined side. -/
theorem initial_ordinaryBackgrounds {skip : ℕ} (bound : skip ≤ 1) (selected : skip = 1 → D.instructions[0]? = some .select) :
    (E.atStep 0).OrdinaryBackgrounds ∧ (D.atStep skip).OrdinaryBackgrounds := by
  have emptyE : E.first.path = [] := E.first_empty
  have emptyD : D.first.path = [] := D.first_empty
  refine ⟨?_,?_⟩
  · rw [← E.first_eq_atStep]
    exact E.first.ordinaryBackgrounds_of_empty emptyE
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bound with rfl | rfl
    · rw [← D.first_eq_atStep]
      exact D.first.ordinaryBackgrounds_of_empty emptyD
    · obtain ⟨t,strict,eq⟩ := D.each_selection 0 .select (selected rfl) rfl
      have point : D.first.selectAnchors t strict = D.atStep 1 := by
        rw [D.first_eq_atStep]
        exact eq
      rw [← point]
      exact D.first.ordinaryBackgrounds_select (D.first.ordinaryBackgrounds_of_empty emptyD) t strict

#print axioms backgroundSeries_of_ordinary
#print axioms initial_ordinaryBackgrounds

end Hilbert16.CleanRoom.Retention
