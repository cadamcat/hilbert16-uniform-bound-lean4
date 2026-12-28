import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.UniformBoundsStartRestriction
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ArrayInverse
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.ArrayRules
import Hilbert16.CleanRoom.Calculus.ArrayRunLeading
import Hilbert16.CleanRoom.Calculus.FilledAtlas
import Hilbert16.CleanRoom.Calculus.FormalRules
import Hilbert16.CleanRoom.Calculus.JetFiltration
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.RawAdmissible
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.RawRules
import Hilbert16.CleanRoom.Calculus.RawTerminal
import Hilbert16.CleanRoom.Calculus.SegmentTaylor
import Hilbert16.CleanRoom.Calculus.SeriesCore
import Hilbert16.CleanRoom.Calculus.SeriesLabels
import Hilbert16.CleanRoom.OwningArrays
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The nodes of the solved graph

A reading with all representatives of one determination gives the re-expanded raw functions near every point where
the old ones are defined and the equations are regular. So a raw function of the solved core is, near a point, the
re-expanded raw function on the sheet of its depth. Two adjacent sheets of the graph over one input, with the old
logarithm on the inner one, are a point of the node; the identities of the point are the equations of the two sheets and
the formula of the owning symbols. The differentiated transition of the solved core at this input is the one of the
point.
Source: `04-calculus.tex:95–109,223–241,356–390,905–1004,1060–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)
open Hilbert16.RetestCompatibility.DerivativePassive
open scoped Topology

/-! ### All representatives of one determination -/

namespace Reading

variable {Tag : Type} {m k N : ℕ} {F : FlagSignature m k} {b : Space N} {σ : Type} {At : σ → PacketAtlas Tag F N b}
  {sign : Bool} {p : Fin (m + 1)}

/-- The reading with all representatives of one determination. -/
def full (t : Tag) : Reading At sign p where
  tag := t
  rep s α := {r | ((At s).raw sign ⟨p, α⟩).tag r = t}
  same _ _ _ h := h

theorem domain_full (s : σ) (α : Space p.val) (ρ : Reading At sign p) : domain s α ρ ⊆ domain s α (full (At := At) (sign := sign) ρ.tag) :=
  fun _ ⟨r, hr, hx⟩ => ⟨r, ρ.same s α r hr, hx⟩

theorem mem_full {s : σ} {α : Space p.val} {t : Tag} {x : ComplexSpace (N + k)}
    (r : RepresentativeAt ((At s).raw sign ⟨p, α⟩) t x) : x ∈ domain s α (full (At := At) (sign := sign) t) :=
  ⟨r.representative, r.same_lift, r.contains⟩

theorem value_full {s : σ} {α : Space p.val} {t : Tag} {x : ComplexSpace (N + k)}
    (r : RepresentativeAt ((At s).raw sign ⟨p, α⟩) t x) :
    value s α (full (At := At) (sign := sign) t) =ᶠ[𝓝 x] ((At s).raw sign ⟨p, α⟩).value r.representative :=
  mem_of_superset ((((At s).raw sign ⟨p, α⟩).domain_open r.representative).mem_nhds r.contains)
    (value_eq (ρ := full (At := At) (sign := sign) t) r.same_lift)

end Reading

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}

/-- In a band the reading with all representatives of one determination is near a point the packet's own raw function. -/
theorem Reading.value_packet {symbols : OwningDerivativeSymbols S.context} {A : PacketAtlas Tag F (n + q) (Fin.append b u)} {sign : Bool}
    {j : Fin m} {s : Source m q} {α : Space j.castSucc.val} {t : Tag} {x : ComplexSpace ((n + q) + k)}
    (r : RepresentativeAt ((packetAtlas symbols A s).raw sign ⟨j.castSucc, α⟩) t x) :
    Reading.value (At := sourceAtlas symbols A) (sign := sign) (p := j.castSucc) s α (.full t) =ᶠ[𝓝 x]
      ((packetAtlas symbols A s).raw sign ⟨j.castSucc, α⟩).value r.representative := by
  have key : ∀ g : LiftedFunction Tag ((n + q) + k), g = (sourceAtlas symbols A s).raw sign ⟨j.castSucc, α⟩ → ∀ r : RepresentativeAt g t x,
      Reading.value (At := sourceAtlas symbols A) (sign := sign) (p := j.castSucc) s α (.full t) =ᶠ[𝓝 x] g.value r.representative := by
    rintro _ rfl r
    exact Reading.value_full r
  exact key _ (sourceAtlas_band symbols A s sign j α).symm r

variable (symbols : OwningDerivativeSymbols S.context) (A : PacketAtlas Tag F (n + q) (Fin.append b u)) (clean : Bool)
  (hA : clean = true → A.tree.array.IsPositive)

/-! ### The raw functions of the solved core near a point -/

/-- At the root, and at the zero prefixes of a positive scalar, the re-expanded raw function is the old one.
Source: `04-calculus.tex:494–537,1086–1105`. -/
theorem seriesValue_kept (sign : Bool) {x : PacketLabel m} (h : Kept₀ clean x) :
    seriesValue symbols A clean sign x.1 x.2 = Reading.value .main x.2 := by
  have zero (p : Fin (m + 1)) : (rawArray (sourceAtlas symbols A) sign p .main (mainLabels m clean)).coeff 0 =
      Reading.value .main 0 := by
    have mem : (0 : FlagExponent m) ∈ mainLabels m clean := by
      cases clean with
      | false => trivial
      | true => exact (nonnegExponents m).zero_mem
    rw [rawArray_of_mem ⟨zero_reached _ _ _, mem⟩, prefixOf_zero]
  rcases h with rfl | ⟨rfl, j, rfl⟩
  · have e : (PacketLabel.root m).2 = 0 := funext fun l => l.elim0
    rw [e]
    exact zero _
  · have nonneg : ∀ ν, (rawArray (sourceAtlas symbols A) sign j.castSucc .main (mainLabels m true)).coeff ν ≠ 0 → 0 ≤ ν :=
      fun ν nz => (rawArray_ne nz).2
    unfold seriesValue seriesArray
    change ((rawRules symbols A sign j.castSucc).run (exponentCoordinates m (ofPrefix j.castSucc 0)) _ _ _).coeff 0 = _
    rw [ofPrefix_zero]
    exact ((rawRules symbols A sign j.castSucc).run_nonneg nonneg (p := j.castSucc.val) j.isLt.le).2.trans (zero _)

/-- A raw function of the solved slot on the old chart is near every regular point the re-expanded one, read with all
representatives of its determination. Source: `04-calculus.tex:95–109,1018–1049,1086–1105`. -/
theorem labelRaw_germ (sign : Bool) (x : PacketLabel m) (r : (labelRaw symbols A clean hA sign x).Representative)
    {w : ComplexSpace ((n + q) + k)} (hw : w ∈ (labelRaw symbols A clean hA sign x).domain r)
    (regular : zeroJacobian symbols A sign x.1 (.full ((labelRaw symbols A clean hA sign x).tag r)) w ≠ 0) :
    (labelRaw symbols A clean hA sign x).value r =ᶠ[𝓝 w]
      seriesValue symbols A clean sign x.1 x.2 (.full ((labelRaw symbols A clean hA sign x).tag r)) := by
  by_cases h : Kept₀ clean x
  · have key : ∀ (g : LiftedFunction Tag ((n + q) + k)) (_ : g = A.raw sign x) (r : g.Representative), w ∈ g.domain r →
        g.value r =ᶠ[𝓝 w] Reading.value (At := sourceAtlas symbols A) (sign := sign) (p := x.1) .main x.2 (.full (g.tag r)) := by
      have same : A.raw sign x = (sourceAtlas symbols A .main).raw sign x := by
        rcases h with rfl | ⟨_, j, rfl⟩
        · exact (filledRaw_root A sign).symm
        · exact (sourceAtlas_band symbols A .main sign j 0).symm
      rw [same]
      rintro _ rfl r hr
      exact (Reading.value_full (At := sourceAtlas symbols A) (s := .main) (α := x.2) ⟨r, hr, rfl⟩).symm
    rw [seriesValue_kept symbols A clean sign h]
    exact key _ (labelRaw_kept symbols A clean hA sign h) r hw
  · have key : ∀ (g : LiftedFunction Tag ((n + q) + k)) (_ : g = seriesLift symbols A clean hA sign x) (r : g.Representative),
        w ∈ g.domain r → zeroJacobian symbols A sign x.1 (.full (g.tag r)) w ≠ 0 →
          g.value r =ᶠ[𝓝 w] seriesValue symbols A clean sign x.1 x.2 (.full (g.tag r)) := by
      rintro _ rfl r hr reg
      have H := (readSet_spec symbols A clean hA sign x).1
      have inside : w ∈ rawDomain (readSet symbols A clean hA sign x) (.full r.val.tag) ∩
          regularPoints symbols A sign x.1 (.full r.val.tag) :=
        ⟨mem_iInter₂.mpr fun a ha => Reading.domain_full a.1 a.2 r.val (mem_iInter₂.mp hr.1 a ha), reg⟩
      filter_upwards [((H.isOpen r.val).inter (H.isOpen (.full r.val.tag))).mem_nhds ⟨hr, inside⟩] with y hy
      exact H.agree r.val (.full r.val.tag) rfl hy
    exact key _ (labelRaw_series symbols A clean hA sign h) r hw regular

variable {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}

/-- Two representatives of the graph with one determination give the same input near a common point. -/
theorem graphInput_germ {H : LiftedVectorFunction G.Lift (n + k) q} {y : ComplexSpace (n + k)} {r s : H.Representative}
    (same : H.tag r = H.tag s) (hr : y ∈ H.domain r) (hs : y ∈ H.domain s) : H.graphInput r =ᶠ[𝓝 y] H.graphInput s := by
  filter_upwards [((H.domain_open r).inter (H.domain_open s)).mem_nhds ⟨hr, hs⟩] with z hz
  exact congrArg (ordinaryGraphInput z) (H.overlap r s same hz)

/-- A pulled function is near a point the old one on the sheet of any representative of the graph with its
determination. Source: `04-calculus.tex:998–1004,1068–1073`. -/
theorem pulled_germ {H : LiftedVectorFunction G.Lift (n + k) q} {f : LiftedFunction Tag ((n + q) + k)}
    {f₀ : ComplexSpace ((n + q) + k) → ℂ} {L : G.Lift} {y : ComplexSpace (n + k)}
    (r : RepresentativeAt (H.pullback G.erase f) L y) (s : VectorRepresentativeAt H L y)
    (near : ∀ r₀ : f.Representative, f.tag r₀ = G.erase L → H.graphInput s.representative y ∈ f.domain r₀ →
      f.value r₀ =ᶠ[𝓝 (H.graphInput s.representative y)] f₀) :
    (H.pullback G.erase f).value r.representative =ᶠ[𝓝 y] fun z => f₀ (H.graphInput s.representative z) := by
  have hr : y ∈ H.domain r.representative.graph := r.contains.1
  have same : H.tag r.representative.graph = H.tag s.representative := r.same_lift.trans s.same_lift.symm
  have inputs := graphInput_germ same hr s.contains
  have cont : ContinuousAt (H.graphInput s.representative) y :=
    ((H.graphInput_smooth s.representative).continuousOn.continuousAt ((H.domain_open _).mem_nhds s.contains))
  have dom : H.graphInput s.representative y ∈ f.domain r.representative.scalar := by
    rw [← inputs.eq_of_nhds]
    exact r.contains.2
  filter_upwards [inputs, cont.eventually (near r.representative.scalar
    (r.representative.same_lift.trans (congrArg G.erase r.same_lift)) dom)] with z hz hf
  change f.value r.representative.scalar (H.graphInput r.representative.graph z) = _
  rw [hz]
  exact hf

/-- A raw function of the solved core near a point. Source: `04-calculus.tex:998–1004,1068–1105`. -/
theorem solvedRaw_germ {sign : Bool} {x : PacketLabel m} {L : G.Lift} {y : ComplexSpace (n + k)}
    (r : RepresentativeAt ((G.atDepth sign x.1).pullback G.erase (labelRaw symbols A clean hA sign x)) L y)
    (s : VectorRepresentativeAt (G.atDepth sign x.1) L y)
    (regular : zeroJacobian symbols A sign x.1 (.full (G.erase L)) ((G.atDepth sign x.1).graphInput s.representative y) ≠ 0) :
    ((G.atDepth sign x.1).pullback G.erase (labelRaw symbols A clean hA sign x)).value r.representative =ᶠ[𝓝 y]
      fun z => seriesValue symbols A clean sign x.1 x.2 (.full (G.erase L)) ((G.atDepth sign x.1).graphInput s.representative z) :=
  pulled_germ r s fun r₀ tag dom => by
    have := labelRaw_germ symbols A clean hA sign x r₀ dom (by rwa [tag])
    rwa [tag] at this

/-! ### Two adjacent sheets of the graph -/

variable (G) in
/-- Two adjacent sheets of the graph over one input, with the old logarithm of the node on the inner one.
Source: `04-calculus.tex:943–1004`. -/
structure GraphNode (sign : Bool) (j : Fin m) where
  point : ComplexSpace (n + k)
  lift : G.Lift
  nextLift : G.Lift
  inner : VectorRepresentativeAt (G.atDepth sign j.castSucc) lift point
  outer : VectorRepresentativeAt (G.atDepth sign j.succ) nextLift point
  log : RepresentativeAt (S.context.logarithm sign j j) (G.erase lift)
    ((G.atDepth sign j.castSucc).graphInput inner.representative point)

namespace GraphNode

variable {sign : Bool} {j : Fin m} (g : GraphNode G sign j)

/-- The point of the node. The old raw functions are read with all representatives of the erased determinations.
Source: `04-calculus.tex:943–1017`. -/
def toNode : NodePoint symbols A sign j where
  scale := (Complex.exp g.log.value).re
  point := g.point
  outer := (G.atDepth sign j.succ).graphInput g.outer.representative
  step r y := (G.atDepth sign j.castSucc).value g.inner.representative y r - (G.atDepth sign j.succ).value g.outer.representative y r
  rate x := Complex.exp ((S.context.logarithm sign j j).value g.log.representative x)
  here := .full (G.erase g.lift)
  next := .full (G.erase g.nextLift)

theorem toNode_inner : (g.toNode symbols A).inner = (G.atDepth sign j.castSucc).graphInput g.inner.representative := by
  funext y l
  change (G.atDepth sign j.succ).graphInput g.outer.representative y l +
    (1 : ℝ) • direction (unknownCoordinate n k) (fun r z => (z : NodePoint symbols A sign j).step r) (g.toNode symbols A) y l = _
  rw [one_smul]
  unfold direction LiftedVectorFunction.graphInput ordinaryGraphInput
  refine Fin.addCases (fun l => ?_) (fun l => ?_) l
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · rw [Finset.sum_eq_zero fun r _ => ite_eq_right fun e => ?_]
      · simp only [Fin.append_left, add_zero]
      · have := congrArg Fin.val e
        simp only [unknownCoordinate, Fin.val_castAdd, Fin.val_natAdd] at this
        have := l.isLt
        omega
    · rw [Finset.sum_eq_single l (fun r _ ne => ite_eq_right fun e => ne ?_) fun h => (h (Finset.mem_univ _)).elim]
      · have yes : unknownCoordinate n k l = Fin.castAdd k (Fin.natAdd n l) := rfl
        rw [ite_eq_left yes]
        simp only [Fin.append_left, Fin.append_right]
        exact add_sub_cancel _ _
      · have := congrArg Fin.val e
        simp only [unknownCoordinate, Fin.val_castAdd, Fin.val_natAdd] at this
        exact Fin.ext (by omega)
  · rw [Finset.sum_eq_zero fun r _ => ite_eq_right fun e => ?_]
    · simp only [Fin.append_right, add_zero]
    · have := congrArg Fin.val e
      simp only [unknownCoordinate, Fin.val_castAdd, Fin.val_natAdd] at this
      have := r.isLt
      omega

/-- The two sheets solve the equations at their determinations, and the owning symbols of the node are defined at the
inner point. Source: `04-calculus.tex:356–390,943–961`. -/
structure Solves : Prop where
  symbol : ∀ l im, (G.atDepth sign j.castSucc).graphInput g.inner.representative g.point ∈
    Reading.domain (At := sourceAtlas symbols A) (sign := sign) (p := j.castSucc) (.symbol j l im) 0 (.full (G.erase g.lift))
  inner_zero : ∀ r, ∀ᶠ y in 𝓝 g.point, Reading.value (At := sourceAtlas symbols A) (sign := sign) (p := j.castSucc)
    (.equation r) 0 (.full (G.erase g.lift)) ((G.atDepth sign j.castSucc).graphInput g.inner.representative y) = 0
  outer_zero : ∀ r, ∀ᶠ y in 𝓝 g.point, Reading.value (At := sourceAtlas symbols A) (sign := sign) (p := j.succ)
    (.equation r) 0 (.full (G.erase g.nextLift)) ((G.atDepth sign j.succ).graphInput g.outer.representative y) = 0

/-- The owning symbol is the derivative of the rate, up to the sign. Source: `04-calculus.tex:356–390`. -/
theorem symbol_value {t : Tag} {x : ComplexSpace ((n + q) + k)} (l : Fin q) (im : Bool)
    (log : RepresentativeAt (S.context.logarithm sign j j) t x)
    (inside : x ∈ Reading.domain (At := sourceAtlas symbols A) (sign := sign) (p := j.castSucc) (.symbol j l im) 0 (.full t)) :
    Reading.value (At := sourceAtlas symbols A) (sign := sign) (p := j.castSucc) (.symbol j l im) 0 (.full t) x =
      -slotD (unknownDerivativeSlot n k l im) (fun x => Complex.exp ((S.context.logarithm sign j j).value log.representative x)) x := by
  have key : ∀ g : LiftedFunction Tag ((n + q) + k), g = (symbols j (unknownDerivativeSlot n k l im)).atlas.raw sign ⟨j.castSucc, 0⟩ →
      ∀ r : g.Representative, g.tag r = t → x ∈ g.domain r → g.value r x = -slotD (unknownDerivativeSlot n k l im)
        (fun x => Complex.exp ((S.context.logarithm sign j j).value log.representative x)) x := by
    rintro _ rfl r tag dom
    obtain ⟨W, v, openW, xW, _, atoms, _, same⟩ := ((symbols j (unknownDerivativeSlot n k l im)).actual sign).local_formula r x dom
    obtain ⟨r', tag', dom', eq'⟩ := atoms (.logarithm sign j j) (by
      simp [owningSymbolFormula, PacketFormula.atoms])
    refine (same xW).trans ?_
    have near : (fun x => Complex.exp (v (.logarithm sign j j) x)) =ᶠ[𝓝 x]
        fun x => Complex.exp ((S.context.logarithm sign j j).value log.representative x) := by
      filter_upwards [(openW.inter ((S.context.logarithm sign j j).domain_open log.representative)).mem_nhds ⟨xW, log.contains⟩] with y hy
      refine congrArg Complex.exp ((eq' hy.1).trans ?_)
      exact (S.context.logarithm sign j j).overlap r' log.representative ((tag'.trans tag).trans log.same_lift.symm) ⟨dom' hy.1, hy.2⟩
    change (-1 : ℂ) * slotD (unknownDerivativeSlot n k l im) (fun x => Complex.exp (v (.logarithm sign j j) x)) x = _
    rw [(slotD_congr near _).eq_of_nhds]
    ring
  obtain ⟨r, tag, dom⟩ := inside
  exact (Reading.value_eq (ρ := .full t) tag dom).trans (key _ (sourceAtlas_band symbols A (.symbol j l im) sign j 0) r tag dom)

/-- The owning symbols of the node are the logarithmic derivatives of the extracted monomial, near the inner point. -/
theorem rate_symbol (l : Fin q) (h : ∀ im, (G.atDepth sign j.castSucc).graphInput g.inner.representative g.point ∈
      Reading.domain (At := sourceAtlas symbols A) (sign := sign) (p := j.castSucc) (.symbol j l im) 0 (.full (G.erase g.lift))) :
    ∀ᶠ x in 𝓝 ((G.atDepth sign j.castSucc).graphInput g.inner.representative g.point),
      wirt (unknownCoordinate n k l) (fun x => Complex.exp ((S.context.logarithm sign j j).value g.log.representative x)) x =
        -((1 / 2) * (Reading.value (At := sourceAtlas symbols A) (sign := sign) (p := j.castSucc) (.symbol j l false) 0
            (.full (G.erase g.lift)) x -
          Complex.I * Reading.value (At := sourceAtlas symbols A) (sign := sign) (p := j.castSucc) (.symbol j l true) 0
            (.full (G.erase g.lift)) x)) := by
  filter_upwards [((S.context.logarithm sign j j).domain_open g.log.representative).mem_nhds g.log.contains,
    (Reading.domain_open _ _ _).mem_nhds (h false), (Reading.domain_open _ _ _).mem_nhds (h true)] with x hx h1 h2
  rw [symbol_value symbols A l false ⟨g.log.representative, hx, g.log.same_lift⟩ h1,
    symbol_value symbols A l true ⟨g.log.representative, hx, g.log.same_lift⟩ h2]
  unfold wirt unknownDerivativeSlot unknownCoordinate
  ring

variable {symbols A} in
/-- The identities of the point. Source: `04-calculus.tex:356–390,943–977`. -/
theorem Solves.exact {g : GraphNode G sign j} (h : g.Solves symbols A) : (g.toNode symbols A).Exact := by
  refine ⟨?_, fun l => ?_, fun r => ?_, h.outer_zero⟩
  · rw [toNode_inner]
    rfl
  · rw [toNode_inner]
    exact g.rate_symbol symbols A l (h.symbol l)
  · rw [toNode_inner]
    exact h.inner_zero r

end GraphNode

#print axioms seriesValue_kept
#print axioms solvedRaw_germ
#print axioms GraphNode.Solves.exact

end Hilbert16.CleanRoom.Series
