import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CurrentPrimitive
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RetestLeaf
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.TargetNormalization
import Hilbert16.CleanRoom.Transport
import Hilbert16.EliminationCharts.BackgroundEvaluation
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.EliminationCharts.PacketPerturbationRegimes
/-!
# The comparison of the first charts after a front run

A retest may begin with cofinal selections and product cuts of the
retested inputs. The first charts are compared after this front run, on
the room it leaves: locally along every regime whose retained free inputs
lie in the old free room, together with one erasure identifying the real
marks wherever a point of that room projects into the old room. The source
compares at the anchored inputs, in ordinary neighbourhoods which may be
shrunk and on domains which may be narrowed, so no comparison on the whole
domain of an uncut first chart is asked. An uncut primitive match of the
first charts is this comparison after an empty front run.
Source: `03-separation.tex:91–93`, `04-calculus.tex:1107–1137`,
`05-elimination.tex:233–239,254–262`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E D : Endpoint source}

/-- On the real domain the scales of a field are its real scale function. -/
theorem RealPacketField.scale_eq_real {Tag : Type} {m k n : ℕ} {F : FlagSignature m k}
    {b : Space n} (P : RealPacketField Tag F n b) (x : Space (n + k))
    (hx : x ∈ P.core.realDomain) : P.scale x = P.core.realScaleFunction x := by
  funext i
  rw [RealPacketField.scale, dif_pos hx, P.core.realScale_identity x hx i]

/-- At the start the original input map is a linear coordinate
selection and its values are admitted by the original packet. -/
theorem Origin.linear_input {Tag : Type} {M N K : ℕ} {G : FlagSignature M K} {c : Space N}
    {Q : RealPacketField Tag G N c} {B : PacketRegimeWitness Q.core} (O : Origin source Q B) :
    (∃ L : Space (N+K) →L[ℝ] Space (n+k), O.input = ⇑L) ∧
      MapsTo O.input Q.core.realDomain P.core.realDomain := by
  cases O with
  | initial _ _ => exact ⟨⟨ContinuousLinearMap.id ℝ _,rfl⟩,fun _ h => h⟩
  | expanded _ S free _ ok =>
    refine ⟨⟨select S.retainedOrdinary free,?_⟩,?_⟩
    · funext x j
      induction j using Fin.addCases <;> simp [Origin.input,Refinement.project]
    · intro x hx
      exact ((Refinement.tested source S free ok).2.2.1 x hx).1

/-- The selected primitive scalar reads the actual original root
value on its own admitted real chart. -/
theorem Origin.value_input {Tag : Type} {M N K : ℕ} {G : FlagSignature M K} {c : Space N}
    {Q : RealPacketField Tag G N c} {B : PacketRegimeWitness Q.core} (O : Origin source Q B)
    (x : Space (N+K)) (hx : x ∈ Q.core.realDomain) : Q.value x = P.value (O.input x) := by
  cases O with
  | initial _ _ => rfl
  | expanded pos S free _ ok =>
    exact (congrArg Complex.re ((Refinement.tested source S free ok).2.2.1 x hx).2.2.1).trans
      (Complex.ofReal_re _)

/-- An empty history uses exactly its selected primitive's original
root formula. -/
theorem Endpoint.empty_value_input (E : Endpoint source) (empty : E.path = [])
    (x : Space (E.n+E.k)) (hx : x ∈ E.field.core.realDomain) : E.field.value x = P.value (E.input x) := by
  rcases E with ⟨Tag,M,K,N,d,G,c,Y,B,⟨free,H⟩⟩
  change H.path = [] at empty
  cases H
  case start O eq => exact O.value_input x hx
  all_goals simp [StageChain.path,Position.append] at empty

/-- An empty chronological list carries the starting frame and original
input selection. -/
theorem Endpoint.empty_frame (E : Endpoint source) (empty : E.path = []) :
    E.d = 0 ∧ FramedAt E.field.core E.anchors ∧
      (∃ L : Space (E.n+E.k) →L[ℝ] Space (n+k), E.input = ⇑L) ∧
      MapsTo E.input E.field.core.realDomain P.core.realDomain := by
  rcases E with ⟨Tag,M,K,N,d,G,c,Y,B,⟨free,H⟩⟩
  change H.path = [] at empty
  cases H
  case start O eq =>
    exact ⟨rfl,O.frame,O.linear_input⟩
  all_goals simp [StageChain.path,Position.append] at empty

namespace Retention

private theorem retained_row_sum (g : Retention E D) (i : Fin E.m)
    (dep : i ∉ range E.F.freeNode) (z : Space D.m) :
    ∑ j, D.F.coefficient (g.node i) j * z j =
      ∑ j, E.F.coefficient i j * z (g.node j) := by
  classical
  let S := Finset.univ.map g.node.toEmbedding
  calc
    _ = ∑ j ∈ S, D.F.coefficient (g.node i) j * z j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ S)
      intro j _ hj
      have outside : j ∉ range g.node := by
        rintro ⟨a,rfl⟩
        exact hj (Finset.mem_map.mpr ⟨a,Finset.mem_univ _,rfl⟩)
      rw [g.unused i dep j outside,zero_mul]
    _ = _ := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro j _
      change D.F.coefficient (g.node i) (g.node j) * z (g.node j) = _
      rw [g.coefficients i dep j]

private theorem background_eq_of_scale (g : Retention E D) {x : Space (D.n+D.k)}
    (hx : x ∈ D.field.core.realDomain) (hy : g.project x ∈ E.field.core.realDomain)
    (same : ∀ i, D.field.scale x (g.node i) = E.field.scale (g.project x) i)
    (i : Fin E.m) (dep : i ∉ range E.F.freeNode) :
    D.field.core.realBackgroundFunction x (g.node i) =
      E.field.core.realBackgroundFunction (g.project x) i := by
  have actual (j : Fin E.m) : D.field.core.realScaleFunction x (g.node j) =
      E.field.core.realScaleFunction (g.project x) j := by
    have eq := same j
    rwa [RealPacketField.scale_eq_real _ _ hx,RealPacketField.scale_eq_real _ _ hy] at eq
  have new := Target.dependent D.field.core x hx (g.node i) (g.dependent i dep)
  have old := Target.dependent E.field.core (g.project x) hy i dep
  rw [retained_row_sum g i dep] at new
  simp_rw [actual] at new
  linarith

private theorem scales_of_background (g : Retention E D) {x : Space (D.n+D.k)}
    (hx : x ∈ D.field.core.realDomain) (hy : g.project x ∈ E.field.core.realDomain)
    (background : ∀ i, i ∉ range E.F.freeNode →
      D.field.core.realBackgroundFunction x (g.node i) =
        E.field.core.realBackgroundFunction (g.project x) i) :
    ∀ i, D.field.scale x (g.node i) = E.field.scale (g.project x) i := by
  let z : Space E.m := fun i => D.field.core.realScaleFunction x (g.node i)
  let w : Space E.m := E.field.core.realScaleFunction (g.project x)
  have unique : z = w := by
    apply Hilbert16.EliminationCharts.triangular_scale_unique z w (E.field.core.realBackgroundFunction (g.project x))
    · intro i
      change 0 < D.field.core.realScaleFunction x (g.node i)
      rw [D.field.core.realScale_identity x hx]
      exact Real.exp_pos _
    · intro i
      change 0 < E.field.core.realScaleFunction (g.project x) i
      rw [E.field.core.realScale_identity _ hy]
      exact Real.exp_pos _
    · rintro i ⟨j,rfl⟩
      change D.field.core.realScaleFunction x (g.node (E.F.freeNode j)) =
        E.field.core.realScaleFunction (g.project x) (E.F.freeNode j)
      rw [g.freeNode j,Target.independent D.field.core x hx,Target.independent E.field.core _ hy]
      simp [Retention.project]
    · intro i dep
      change Real.log (D.field.core.realScaleFunction x (g.node i)) = _
      rw [Target.dependent D.field.core x hx _ (g.dependent i dep),retained_row_sum g i dep,background i dep]
    · exact Target.dependent E.field.core (g.project x) hy
  intro i
  rw [RealPacketField.scale_eq_real _ _ hx,RealPacketField.scale_eq_real _ _ hy]
  exact congrFun unique i

/-- On the common real room, near the ordinary base, starting scales
agree independently of the choice of free reference inputs. -/
theorem Primitive.common_scales {g : Retention E D} {s : ℕ → ℕ} (initial : g.Primitive s) :
    ∃ r : ℝ, 0 < r ∧ ∀ x, x ∈ D.field.core.realDomain →
      g.project x ∈ E.field.core.realDomain → dist (D.field.ordinaryInput x) D.b < r →
      ∀ i, D.field.scale x (g.node i) = E.field.scale (g.project x) i := by
  obtain ⟨_,⟨CE,_,_,_,_,_,readE⟩,_⟩ := E.empty_frame initial.1
  obtain ⟨_,⟨CD,_,_,_,_,_,readD⟩,_⟩ := D.empty_frame initial.2.1
  obtain ⟨r,hr,room⟩ := initial.2.2.2.1.2.2.2.1
  obtain ⟨a,ε,hε,shared⟩ := room.exists
  refine ⟨r,hr,?_⟩
  intro x hx hy close
  let y : Space (D.n+D.k) := Fin.append (D.field.ordinaryInput x) (D.field.freeInput (D.anchors.point a))
  have ord : D.field.ordinaryInput y = D.field.ordinaryInput x := by
    funext j
    simp [y,RealPacketField.ordinaryInput]
  have fr : D.field.freeInput y = D.field.freeInput (D.anchors.point a) := by
    funext j
    simp [y,RealPacketField.freeInput]
  obtain ⟨hd,he,_,scale,_⟩ := shared y (ord.symm ▸ close) (by rw [fr,dist_self]; exact hε)
  apply scales_of_background g hx hy
  intro i dep
  have bg := background_eq_of_scale g hd he scale i dep
  have dEq : D.field.core.realBackgroundFunction x (g.node i) = D.field.core.realBackgroundFunction y (g.node i) := by
    rw [(readD x hx).2,(readD y hd).2]
    exact congrArg (fun t => CD.background t (g.node i)) ord.symm
  have eOrd : packetOrdinaryInput (g.project y) = packetOrdinaryInput (g.project x) := by
    funext j
    simp [y,Retention.project,packetOrdinaryInput,RealPacketField.ordinaryInput]
  have eEq : E.field.core.realBackgroundFunction (g.project y) i =
      E.field.core.realBackgroundFunction (g.project x) i := by
    rw [(readE _ he).2,(readE _ hy).2]
    exact congrArg (fun t => CE.background t i) eOrd
  exact dEq.trans (bg.trans eEq)

/-- The primitive coordinate selections agree globally once their
agreement on one open common room is known. -/
theorem Primitive.input_eq {g : Retention E D} {s : ℕ → ℕ} (initial : g.Primitive s) :
    D.input = E.input ∘ g.project := by
  obtain ⟨_,_,⟨LE,eqE⟩,_⟩ := E.empty_frame initial.1
  obtain ⟨_,_,⟨LD,eqD⟩,_⟩ := D.empty_frame initial.2.1
  obtain ⟨r,hr,room⟩ := initial.2.2.2.1.2.2.2.1
  obtain ⟨a,⟨ε,hε,shared⟩,ha⟩ := (room.and (D.anchors.ordinary_converges.eventually (ball_mem_nhds _ hr))).exists
  let proj : Space (D.n+D.k) →L[ℝ] Space (E.n+E.k) := coordinateSelector g.position
  have eqP : g.project (𝕜 := ℝ) = ⇑proj := g.project_eq
  have ord : Continuous D.field.ordinaryInput := (coordinateSelector (Fin.castAdd D.k)).continuous
  have fr : Continuous D.field.freeInput := (coordinateSelector (Fin.natAdd D.n)).continuous
  have nearOrd := (ord.tendsto (D.anchors.point a)).eventually (isOpen_ball.mem_nhds ha)
  have nearFree := (fr.tendsto (D.anchors.point a)).eventually (ball_mem_nhds _ hε)
  have localEq : (⇑LD : Space (D.n+D.k) → Space (n+k)) =ᶠ[𝓝 (D.anchors.point a)] ⇑(LE.comp proj) := by
    filter_upwards [nearOrd,nearFree] with x ho hf
    have same := (shared x (mem_ball.mp ho) (mem_ball.mp hf)).2.2.1
    rw [eqD,eqE,eqP] at same
    exact same
  have linearEq : LD = LE.comp proj :=
    (LD.hasFDerivAt.congr_of_eventuallyEq localEq.symm).unique (LE.comp proj).hasFDerivAt
  rw [eqD,eqE,eqP,linearEq]
  rfl

/-- Both passive starting charts read the same original scalar at
their commuting retained input. -/
theorem Primitive.common_value {g : Retention E D} {s : ℕ → ℕ} (initial : g.Primitive s)
    {x : Space (D.n+D.k)} (hx : x ∈ D.field.core.realDomain)
    (hy : g.project x ∈ E.field.core.realDomain) : D.field.value x = E.field.value (g.project x) := by
  exact (D.empty_value_input initial.2.1 x hx).trans
    ((congrArg P.value (congrFun initial.input_eq x)).trans (E.empty_value_input initial.1 (g.project x) hy).symm)

/-- Only the free inputs of the retained chart need be admitted in
advance; the ordinary inputs approach its base along a regime. -/
def FreeAdmitted (g : Retention E D) (x : Space (D.n+D.k)) : Prop :=
  E.field.freeInput (g.project x) ∈ E.field.core.freeDomain

/-- Comparison near each sufficiently late point of any regime, provided
the retained free inputs belong to the old free room. -/
def MatchesAlongFree (g : Retention E D) : Prop :=
  ∀ W : PacketRegimeWitness D.field.core, ∀ᶠ a in atTop,
    g.FreeAdmitted (W.point a) →
      ∀ᶠ x in 𝓝 (W.point a), x ∈ D.field.core.realDomain ∧
        g.project x ∈ E.field.core.realDomain ∧ D.input x = E.input (g.project x) ∧ g.matchesAt x

theorem project_ordinary_limit (g : Retention E D) (W : PacketRegimeWitness D.field.core) :
    Tendsto (fun a => E.field.ordinaryInput (g.project (W.point a))) atTop (𝓝 E.b) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have lim := tendsto_pi_nhds.mp W.ordinary_converges (g.ordinary i)
  rw [g.base i] at lim
  simpa [RealPacketField.ordinaryInput,Retention.project] using lim

/-- Eventual ordinary admission follows from the open ordinary room
and the retained base identity. -/
theorem project_admitted_free (g : Retention E D) (W : PacketRegimeWitness D.field.core) :
    ∀ᶠ a in atTop, g.FreeAdmitted (W.point a) → g.project (W.point a) ∈ E.field.core.realDomain := by
  filter_upwards [g.project_ordinary_limit W |>.eventually
    (E.field.core.ordinaryDomain_open.mem_nhds E.field.core.ordinary_contains)] with a ord free
  exact (E.field.core.real_domain_product _).mpr ⟨ord,free⟩

theorem Primitive.matchesAlongFree {g : Retention E D} {s : ℕ → ℕ} (initial : g.Primitive s) :
    g.MatchesAlongFree := by
  obtain ⟨r,hr,scales⟩ := initial.common_scales
  have input := initial.input_eq
  have count := (E.empty_frame initial.1).1
  have count' := (D.empty_frame initial.2.1).1
  intro W
  filter_upwards [g.project_admitted_free W,W.ordinary_converges.eventually (ball_mem_nhds _ hr)] with a ha ho free
  have projected : Continuous (g.project (𝕜 := ℝ)) := by rw [g.project_eq]; exact ContinuousLinearMap.continuous _
  have ord : Continuous D.field.ordinaryInput := (coordinateSelector (Fin.castAdd D.k)).continuous
  filter_upwards [D.field.core.realDomain_open.mem_nhds (W.admissible a),
    projected.tendsto (W.point a) |>.eventually (E.field.core.realDomain_open.mem_nhds (ha free)),
    ord.tendsto (W.point a) |>.eventually (isOpen_ball.mem_nhds ho)] with x hx hy close
  refine ⟨hx,hy,congrFun input x,scales x hx hy (mem_ball.mp close),?_⟩
  intro i
  have old : i = 0 := Fin.ext (by have hi := i.isLt; omega)
  have new : g.slot i = 0 := Fin.ext (by have hi := (g.slot i).isLt; omega)
  rw [new,old]
  exact initial.common_value hx hy

end Retention

/-- The instructions allowed in front of the compared first charts:
cofinal selections and product cuts of the retested inputs. -/
def Instruction.Front : Instruction → Prop
  | .select | .narrow .. => True
  | _ => False

/-- `Q` is reached from the first chart of `I` by a front run of
selections, product cuts and point corrections. -/
def Endpoint.FrontOf (Q I : Endpoint source) : Prop :=
  Q.Earlier I ∧ ∀ i ∈ Q.instructions, i.Front ∨ i = .adjust

/-- The first chart of a calculation is one of its stages. -/
theorem Endpoint.first_earlier (X : Endpoint source) : X.first.Earlier X := by
  unfold Endpoint.first
  split
  · exact Or.inl rfl
  · rename_i p ps h
    exact Or.inr ⟨p,by rw [h]; exact List.mem_cons_self,rfl⟩

namespace Retention

/-- The first charts agree locally along every regime whose retained free
inputs lie in the old free room, and one erasure identifies their real
marks at every point of the later room which projects into the old room. -/
def FrontMatch (g : Retention E D) : Prop :=
  g.MatchesAlongFree ∧ ∃ erase : Fin (E.m+1) → D.Tag → E.Tag,
    ∀ x ∈ D.field.core.realDomain, g.project x ∈ E.field.core.realDomain →
      erase 0 (D.field.core.realLift x) = E.field.core.realLift (g.project x)

/-- The first chart of the start is compared, with the same insertion,
with the chart which a front run of selections and product cuts reaches
from the first chart of the retest. -/
def FirstCompared {X I : Endpoint source} (p : Retention X I) : Prop :=
  ∃ (Q : Endpoint source) (g : Retention X.first Q),
    Q.FrontOf I ∧ g.FrontMatch ∧ p.sameInsertion g

theorem Primitive.frontMatch {g : Retention E D} {s : ℕ → ℕ} (initial : g.Primitive s) :
    g.FrontMatch := by
  obtain ⟨erase,_,real⟩ := initial.erased
  exact ⟨initial.matchesAlongFree,erase,real⟩

/-- An uncut primitive match of the first charts is the comparison after
an empty front run. -/
theorem firstCompared_of_primitive {X I : Endpoint source} {p : Retention X I}
    (h : ∃ (g : Retention X.first I.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g) :
    p.FirstCompared := by
  obtain ⟨g,u,prim,ins⟩ := h
  refine ⟨I.first,g,⟨I.first_earlier,?_⟩,prim.frontMatch,ins⟩
  intro i hi
  rw [Endpoint.instructions,prim.2.1] at hi
  simp at hi

end Retention

#print axioms RealPacketField.scale_eq_real
#print axioms Endpoint.empty_frame
#print axioms Retention.Primitive.matchesAlongFree
#print axioms Endpoint.first_earlier
#print axioms Retention.Primitive.frontMatch
#print axioms Retention.firstCompared_of_primitive

end Hilbert16.CleanRoom
