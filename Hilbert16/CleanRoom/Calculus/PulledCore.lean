import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.ScalarGraphSources
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Graph
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
/-! # The core of an old scalar pulled back along the sheets of a graph

Every raw, background and logarithm of the core at a mark is the old representative at the erased mark composed with
the graph input of its band, on the open set where the sheet at the mark is defined and the old representative
contains the image; all such pairs are kept. Equal marks give equal values, since the sheets are recorded by the mark
and the old representatives agree at one erased mark. The tree keeps the children of the old tree; its coefficients
are the old ones pulled back along the ordinary limit, which is the terminal sheet, so the terminal raws are the
pulled coefficients. The real room is the room of the graph; there the central germ, the first band and the real
functions are read at the real graph input. Such a core is a pulled slot of the graph, and the pullbacks of the old
backgrounds and logarithms are its own.
Source: `04-calculus.tex:90–158,210–241,905–953,998–1004,1068–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Stage

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem}

/-- Every lifted function includes itself. -/
def LocalLiftedInclusion.self {Lift : Type} {d : ℕ} (f : LiftedFunction Lift d) : LocalLiftedInclusion f f where
  represented r x hx := ⟨f.domain r, r, f.domain_open r, hx, subset_rfl, subset_rfl, rfl, fun _ _ => rfl⟩

/-- A representative read at an equal point with an equal mark. -/
def recastAt {Lift : Type} {d : ℕ} {g : LiftedFunction Lift d} {lift lift' : Lift}
    {x x' : ComplexSpace d} (s : RepresentativeAt g lift x) (hx : x = x') (hl : lift = lift') :
    RepresentativeAt g lift' x' :=
  ⟨s.representative, hx ▸ s.contains, s.same_lift.trans hl⟩

theorem recastAt_value {Lift : Type} {d : ℕ} {g : LiftedFunction Lift d} {lift lift' : Lift}
    {x x' : ComplexSpace d} (s : RepresentativeAt g lift x) (hx : x = x') (hl : lift = lift') :
    (recastAt s hx hl).value = s.value := by
  subst hx
  rfl

theorem graphInput_complexify (y : Space (n + k)) (x : Space q) :
    ordinaryGraphInput (complexify y) (complexify x) = complexify (realOrdinaryGraphInput y x) := by
  funext i
  refine Fin.addCases (Fin.addCases (fun j => ?_) (fun j => ?_)) (fun j => ?_) i <;>
    simp only [ordinaryGraphInput, realOrdinaryGraphInput, packetOrdinaryInput, packetFreeInput, complexify,
      Fin.append_left, Fin.append_right]

theorem graphInput_free (y : ComplexSpace (n + k)) (x : ComplexSpace q) (l : Fin k) :
    ordinaryGraphInput y x (Fin.natAdd (n + q) l) = y (Fin.natAdd n l) := by
  simp only [ordinaryGraphInput, Fin.append_right]

/-- The old coefficient array pulled back along the ordinary limit, coefficient by coefficient. -/
def pulledArray (L : OrdinaryImplicitLimit P) (A : PairedArray m (n + q) (Fin.append b u)) : PairedArray m n b :=
  fun sign => ⟨fun ν => L.pullback ((A sign).coeff ν),
    (A sign).prefixLeftFinite.mono fun ν (hν : L.pullback ((A sign).coeff ν) ≠ 0) (h0 : (A sign).coeff ν = 0) =>
      hν (by rw [h0, map_zero])⟩

/-- The old tree with its coefficients pulled back along the ordinary limit. -/
def pulledTree (L : OrdinaryImplicitLimit P) (T : PacketTree m (n + q) (Fin.append b u)) : PacketTree m n b where
  children := T.children
  children_left_finite := T.children_left_finite
  array := pulledArray L T.array
  absent_leaf sign ν j h := by
    change L.pullback ((T.array sign).coeff (exponentOfCoordinates m ν)) = 0
    rw [T.absent_leaf sign ν j h, map_zero]

/-- An old terminal coefficient read on the ordinary limit. -/
def pulledCoefficient (L : OrdinaryImplicitLimit P) {c : ComplexOrdinaryGerm (Fin.append b u)}
    (C : OrdinaryCoefficient (n + q) (Fin.append b u) c) : OrdinaryCoefficient n b (L.pullback c) where
  domain := L.complexDomain ∩ L.complexInput ⁻¹' C.domain
  domain_open := L.complex_analytic.continuousOn.isOpen_inter_preimage L.complex_open C.domain_open
  contains_germ := by
    refine ⟨L.complex_contains, ?_⟩
    show L.complexInput (fun j => (b j : ℂ)) ∈ C.domain
    rw [L.reality b L.real_contains, L.real_base]
    exact C.contains_germ
  value t := C.value (L.complexInput t)
  analytic := C.analytic.comp (L.complex_analytic.mono inter_subset_left) fun _ h => h.2
  coefficient_germ := by
    have ht : Tendsto L.realInput (𝓝 b) (𝓝 (Fin.append b u)) := L.real_base ▸ L.real_analytic.continuousAt
    have hval : (L.pullback c).val = c.val.compTendsto L.realInput ht := rfl
    rw [hval]
    have hc : c.val = (fun s : Space (n + q) => C.value (fun j => (s j : ℂ)) : Germ (𝓝 (Fin.append b u)) ℂ) :=
      C.coefficient_germ.symm
    rw [hc, Germ.coe_compTendsto]
    apply Germ.coe_eq.mpr
    filter_upwards [L.real_open.mem_nhds L.real_contains] with t ht
    simp only [Function.comp_apply]
    rw [L.reality t ht]

theorem ordinaryLimit_input (L : OrdinaryImplicitLimit P) (t : ComplexSpace n) :
    Fin.append t (fun j => L.complexInput t (Fin.natAdd n j)) = L.complexInput t := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left, L.complex_source]
  · rw [Fin.append_right]

variable (G : LiftedImplicitGraph S R B)

/-- The depth of the root label is that of the first band. -/
theorem root_depth : (PacketLabel.root m).1 = S.context.firstBand.castSucc :=
  Fin.ext (by simp [PacketLabel.root, S.context.firstBand_zero])

/-- The root label is not a leaf: a core has a first band. -/
theorem root_ne_last (S : RealSquarePacketSystem P) : (PacketLabel.root m).1 ≠ Fin.last m := by
  rw [root_depth (S := S)]
  exact (Fin.castSucc_lt_last _).ne

/-- A lifted function cut to an open set. -/
def liftedCut {L : Type} {d : ℕ} (f : LiftedFunction L d) (U : Set (ComplexSpace d)) (hU : IsOpen U) :
    LiftedFunction L d where
  Representative := f.Representative
  tag := f.tag
  domain r := f.domain r ∩ U
  domain_open r := (f.domain_open r).inter hU
  value := f.value
  smooth r := (f.smooth r).mono inter_subset_left
  overlap r s h := (f.overlap r s h).mono (inter_subset_inter inter_subset_left inter_subset_left)

/-- Cutting to all inputs changes nothing. -/
theorem liftedCut_eq_self {L : Type} {d : ℕ} (f : LiftedFunction L d) {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (h : U = univ) : liftedCut f U hU = f := by
  subst h
  cases f
  simp only [liftedCut, inter_univ]

/-- A representative at a point of the cut set represents the cut function. -/
def cutRepresentative {L : Type} {d : ℕ} {f : LiftedFunction L d} {t : L} {x : ComplexSpace d}
    (r : RepresentativeAt f t x) {U : Set (ComplexSpace d)} (hU : IsOpen U) (hx : x ∈ U) :
    RepresentativeAt (liftedCut f U hU) t x :=
  ⟨r.representative, ⟨r.contains, hx⟩, r.same_lift⟩

theorem liftedCut_independent {L : Type} {d e : ℕ} {f : LiftedFunction L (d + e)} {node : Fin e → ℕ} {depth : ℕ}
    (h : f.IndependentBefore node depth) {U : Set (ComplexSpace (d + e))} (hU : IsOpen U) :
    (liftedCut f U hU).IndependentBefore node depth :=
  fun r x y hx hy ord free => h r x y hx.1 hy.1 ord free

/-- The inputs whose ordinary part lies in the coefficient domain of a leaf label; all inputs for every other label.
Source: `03-separation.tex:91–98`; `04-calculus.tex:90–109,1068–1076`. -/
def leafRoom {d : ℕ} (coefficient : Bool → Space m → Set (ComplexSpace d)) (sign : Bool) (α : PacketLabel m) :
    Set (ComplexSpace (d + k)) :=
  {y | ∀ ν, α = PacketLabel.leaf m ν → (fun j => y (Fin.castAdd k j)) ∈ coefficient sign ν}

theorem leafRoom_open {d : ℕ} {coefficient : Bool → Space m → Set (ComplexSpace d)}
    (h : ∀ sign ν, IsOpen (coefficient sign ν)) (sign : Bool) (α : PacketLabel m) :
    IsOpen (leafRoom (k := k) coefficient sign α) := by
  by_cases leaf : ∃ ν, α = PacketLabel.leaf m ν
  · obtain ⟨ν, rfl⟩ := leaf
    have e : leafRoom (k := k) coefficient sign (PacketLabel.leaf m ν) =
        (fun y : ComplexSpace (d + k) => fun j => y (Fin.castAdd k j)) ⁻¹' coefficient sign ν := by
      ext y
      refine ⟨fun hy => hy ν rfl, fun hy ν' same => ?_⟩
      have hν : ν = ν' := eq_of_heq (Sigma.mk.inj_iff.mp same).2
      subst hν
      exact hy
    rw [e]
    exact (h sign ν).preimage (continuous_pi fun j => continuous_apply _)
  · have e : leafRoom (k := k) coefficient sign α = univ :=
      eq_univ_of_forall fun y ν same => absurd ⟨ν, same⟩ leaf
    rw [e]
    exact isOpen_univ

/-- A label off the terminal depth keeps all inputs. -/
theorem leafRoom_of_ne {d : ℕ} (coefficient : Bool → Space m → Set (ComplexSpace d)) (sign : Bool)
    {α : PacketLabel m} (h : α.1 ≠ Fin.last m) : leafRoom (k := k) coefficient sign α = univ :=
  eq_univ_of_forall fun _ ν same => absurd (congrArg Sigma.fst same) h

theorem leafRoom_leaf {d : ℕ} {coefficient : Bool → Space m → Set (ComplexSpace d)} {sign : Bool} {ν : Space m}
    {y : ComplexSpace (d + k)} (h : y ∈ leafRoom (k := k) coefficient sign (PacketLabel.leaf m ν)) :
    (fun j => y (Fin.castAdd k j)) ∈ coefficient sign ν :=
  h ν rfl

/-- An old atlas pulled back along the sheets of the graph, each label along the sheet of its depth.
Source: `04-calculus.tex:90–109,905–922,998–1004,1068–1087`. -/
def pulledAtlas (A : PacketAtlas Tag F (n + q) (Fin.append b u)) : PacketAtlas G.Lift F n b where
  tree := pulledTree G.ordinary A.tree
  raw sign α := liftedCut ((G.atDepth sign α.1).pullback G.erase (A.raw sign α))
    (leafRoom (fun sign ν => (pulledCoefficient G.ordinary (A.coefficient sign ν)).domain) sign α)
    (leafRoom_open (fun sign ν => (pulledCoefficient G.ordinary (A.coefficient sign ν)).domain_open) sign α)
  raw_independent sign α := liftedCut_independent (LiftedVectorFunction.pullback_independent _ _ _ _ _
    (A.raw_independent sign α) fun r x y hx hy hord hfree => G.retained sign α.1 r x y hx hy hord hfree) _
  central := G.central.pullback G.erase A.central
  central_holomorphic :=
    LiftedVectorFunction.pullback_holomorphic _ _ _ G.central_holomorphic A.central_holomorphic
  root_coverage := by
    intro sign r x hx
    have inc := G.firstToCentral sign
    rw [← root_depth] at inc
    obtain ⟨W, c, -, xW, -, Wc, tag, eq⟩ := inc.represented r.graph x hx.1.1
    have image : G.central.graphInput c x = (G.atDepth sign (PacketLabel.root m).1).graphInput r.graph x := by
      simp only [LiftedVectorFunction.graphInput]
      rw [eq xW]
    obtain ⟨s⟩ := A.root_coverage sign r.scalar _ hx.1.2
    exact ⟨⟨⟨c, s.representative, s.same_lift.trans (r.same_lift.trans (congrArg G.erase tag.symm))⟩,
      ⟨Wc xW, by show G.central.graphInput c x ∈ A.central.domain s.representative; rw [image]; exact s.contains⟩,
      tag⟩⟩
  root_identity := by
    intro sign lift x r s
    have inc := G.firstToCentral sign
    rw [← root_depth] at inc
    obtain ⟨W, c, -, xW, -, Wc, tag, eq⟩ := inc.represented r.representative.graph x r.contains.1.1
    have same : G.central.value c x = G.central.value s.representative.graph x :=
      G.central.overlap c s.representative.graph (tag.trans (r.same_lift.trans s.same_lift.symm))
        ⟨Wc xW, s.contains.1⟩
    have image : (G.atDepth sign (PacketLabel.root m).1).graphInput r.representative.graph x =
        G.central.graphInput s.representative.graph x := by
      simp only [LiftedVectorFunction.graphInput]
      rw [eq xW, same]
    let r' : RepresentativeAt (A.raw sign (PacketLabel.root m)) (G.erase lift)
        (G.central.graphInput s.representative.graph x) :=
      ⟨r.representative.scalar, by rw [← image]; exact r.contains.1.2,
        r.representative.same_lift.trans (congrArg G.erase r.same_lift)⟩
    let s' : RepresentativeAt A.central (G.erase lift) (G.central.graphInput s.representative.graph x) :=
      ⟨s.representative.scalar, s.contains.2, s.representative.same_lift.trans (congrArg G.erase s.same_lift)⟩
    have h := A.root_identity sign (G.erase lift) _ r' s'
    change (A.raw sign (PacketLabel.root m)).value r.representative.scalar
        ((G.atDepth sign (PacketLabel.root m).1).graphInput r.representative.graph x) =
      A.central.value s.representative.scalar (G.central.graphInput s.representative.graph x)
    rw [image]
    exact h
  coefficient sign ν := pulledCoefficient G.ordinary (A.coefficient sign ν)
  terminal_identity := by
    intro sign ν r x hx hord
    have hv := G.terminal_value sign r.graph x hx.1.1
    have part : (fun j => (G.atDepth sign (PacketLabel.leaf m ν).1).graphInput r.graph x (Fin.castAdd k j)) =
        G.ordinary.complexInput (fun j => x (Fin.castAdd k j)) := by
      rw [← ordinaryLimit_input G.ordinary]
      funext i
      simp only [LiftedVectorFunction.graphInput, ordinaryGraphInput, Fin.append_left]
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [Fin.append_left]
      · simp only [Fin.append_right]
        change (G.atDepth sign (Fin.last m)).value r.graph x j = _
        rw [hv]
    have h := A.terminal_identity sign ν r.scalar _ hx.1.2 (by rw [part]; exact hord.2)
    change (A.raw sign (PacketLabel.leaf m ν)).value r.scalar
        ((G.atDepth sign (PacketLabel.leaf m ν).1).graphInput r.graph x) = _
    rw [h, part]
    rfl
  absent_raw := by
    intro sign j α a ha r x hx
    exact A.absent_raw sign j α a ha r.scalar _ hx.1.2

/-- Off the terminal depth the pulled raw is the plain pullback. -/
theorem pulledAtlas_raw_of_ne (A : PacketAtlas Tag F (n + q) (Fin.append b u)) (sign : Bool) {α : PacketLabel m}
    (h : α.1 ≠ Fin.last m) :
    (pulledAtlas G A).raw sign α = (G.atDepth sign α.1).pullback G.erase (A.raw sign α) :=
  liftedCut_eq_self _
    (leafRoom_open (fun sign ν => (pulledCoefficient G.ordinary (A.coefficient sign ν)).domain_open) sign α)
    (leafRoom_of_ne _ _ h)

/-- The first-band sheet of either sign reads the real branch at every real point of the graph. -/
theorem exists_firstSheet (C : PacketCore Tag F (n + q) (Fin.append b u)) (sign : Bool) {y : Space (n + k)}
    (hy : y ∈ G.realDomain) :
    ∃ r : VectorRepresentativeAt (G.atDepth sign C.firstBand.castSucc) (G.realLift y) (complexify y),
      r.value = complexify (B.value y) := by
  have e : C.firstBand.castSucc = S.context.firstBand.castSucc :=
    Fin.ext (by simp [C.firstBand_zero, S.context.firstBand_zero])
  rw [e]
  exact G.realFirstBand sign y hy.1 hy.2

/-- The root sheet of either sign reads the real branch at every real point of the graph. -/
theorem exists_rootSheet (sign : Bool) {y : Space (n + k)} (hy : y ∈ G.realDomain) :
    ∃ r : VectorRepresentativeAt (G.atDepth sign (PacketLabel.root m).1) (G.realLift y) (complexify y),
      r.value = complexify (B.value y) := by
  rw [root_depth]
  exact G.realFirstBand sign y hy.1 hy.2

/-- An old representative at the real graph input, read on a sheet through the real branch. -/
def realPull {V : LiftedVectorFunction G.Lift (n + k) q} {f : LiftedFunction Tag ((n + q) + k)} {old : Tag}
    {y : Space (n + k)} (g : VectorRepresentativeAt V (G.realLift y) (complexify y))
    (hg : g.value = complexify (B.value y))
    (s : RepresentativeAt f old (complexify (realOrdinaryGraphInput y (B.value y))))
    (hl : old = G.erase (G.realLift y)) : RepresentativeAt (V.pullback G.erase f) (G.realLift y) (complexify y) :=
  g.pullback (recastAt s (by rw [hg, graphInput_complexify]) hl)

theorem realPull_value {V : LiftedVectorFunction G.Lift (n + k) q} {f : LiftedFunction Tag ((n + q) + k)}
    {old : Tag} {y : Space (n + k)} (g : VectorRepresentativeAt V (G.realLift y) (complexify y))
    (hg : g.value = complexify (B.value y))
    (s : RepresentativeAt f old (complexify (realOrdinaryGraphInput y (B.value y))))
    (hl : old = G.erase (G.realLift y)) : (realPull G g hg s hl).value = s.value := by
  unfold realPull
  rw [VectorRepresentativeAt.pullback_value, recastAt_value]

/-- The real graph input of a point of the graph room. -/
abbrev graphPoint (y : Space (n + k)) : Space ((n + q) + k) := realOrdinaryGraphInput y (B.value y)

/-- An old core pulled back along the sheets of the graph, on the real room of the graph. The primitive determination
of a mark is the old one of its erased tag together with the path of the mark.
Source: `04-calculus.tex:90–158,210–241,905–953,998–1004,1068–1105`. -/
def pulledCore {Mark : Type} (path : G.Lift → Mark) (C : PacketCore Tag F (n + q) (Fin.append b u))
    (inside : ∀ y ∈ G.realDomain, realOrdinaryGraphInput y (B.value y) ∈ C.realDomain)
    (marks : ∀ y ∈ G.realDomain, C.realLift (realOrdinaryGraphInput y (B.value y)) = G.erase (G.realLift y)) :
    PacketCore G.Lift F n b where
  toPacketAtlas := pulledAtlas G C.toPacketAtlas
  PrimitiveLift := C.PrimitiveLift × Mark
  primitiveLift t := (C.primitiveLift (G.erase t), path t)
  backgroundAtlas l := pulledAtlas G (C.backgroundAtlas l)
  background_positive l sign ν hν := by
    change G.ordinary.pullback (((C.backgroundAtlas l).tree.array sign).coeff ν) = 0
    rw [C.background_positive l sign ν hν, map_zero]
  background_nonnegative_children := C.background_nonnegative_children
  background sign j l := (G.atDepth sign j.castSucc).pullback G.erase (C.background sign j l)
  background_raw_identity sign j l := by
    have e : (pulledAtlas G (C.backgroundAtlas l)).raw sign ⟨j.castSucc, 0⟩ =
        (G.atDepth sign j.castSucc).pullback G.erase ((C.backgroundAtlas l).raw sign ⟨j.castSucc, 0⟩) :=
      pulledAtlas_raw_of_ne G _ sign (Fin.castSucc_lt_last j).ne
    rw [e, C.background_raw_identity]
  background_independent sign j l := LiftedVectorFunction.pullback_independent _ _ _ _ _
    (C.background_independent sign j l) fun r x y hx hy hord hfree =>
      G.retained sign j.castSucc r x y hx hy hord hfree
  logarithm sign j l := (G.atDepth sign j.castSucc).pullback G.erase (C.logarithm sign j l)
  flag_identity := by
    intro sign j lift x L Bk
    rcases isEmpty_or_nonempty (Fin m) with hm | ⟨⟨i₀⟩⟩
    · exact ⟨fun l => (hm.false (F.freeNode l)).elim, fun i => (hm.false i).elim⟩
    obtain ⟨Pt, hPt⟩ : ∃ Pt, ordinaryGraphInput x
        ((G.atDepth sign j.castSucc).value (L i₀).representative.graph x) = Pt := ⟨_, rfl⟩
    have imgL (i : Fin m) :
        ordinaryGraphInput x ((G.atDepth sign j.castSucc).value (L i).representative.graph x) = Pt := by
      rw [← hPt, (G.atDepth sign j.castSucc).overlap _ _ ((L i).same_lift.trans (L i₀).same_lift.symm)
        ⟨(L i).contains.1, (L i₀).contains.1⟩]
    have imgB (i : Fin m) :
        ordinaryGraphInput x ((G.atDepth sign j.castSucc).value (Bk i).representative.graph x) = Pt := by
      rw [← hPt, (G.atDepth sign j.castSucc).overlap _ _ ((Bk i).same_lift.trans (L i₀).same_lift.symm)
        ⟨(Bk i).contains.1, (L i₀).contains.1⟩]
    let L' (i : Fin m) : RepresentativeAt (C.logarithm sign j i) (G.erase lift) Pt :=
      ⟨(L i).representative.scalar, by rw [← imgL i]; exact (L i).contains.2,
        (L i).representative.same_lift.trans (congrArg G.erase (L i).same_lift)⟩
    let B' (i : Fin m) : RepresentativeAt (C.background sign j i) (G.erase lift) Pt :=
      ⟨(Bk i).representative.scalar, by rw [← imgB i]; exact (Bk i).contains.2,
        (Bk i).representative.same_lift.trans (congrArg G.erase (Bk i).same_lift)⟩
    have vL (i : Fin m) : (L i).value = (L' i).value := by
      change (C.logarithm sign j i).value (L i).representative.scalar
          (ordinaryGraphInput x ((G.atDepth sign j.castSucc).value (L i).representative.graph x)) =
        (C.logarithm sign j i).value (L i).representative.scalar Pt
      rw [imgL i]
    have vB (i : Fin m) : (Bk i).value = (B' i).value := by
      change (C.background sign j i).value (Bk i).representative.scalar
          (ordinaryGraphInput x ((G.atDepth sign j.castSucc).value (Bk i).representative.graph x)) =
        (C.background sign j i).value (Bk i).representative.scalar Pt
      rw [imgB i]
    obtain ⟨h1, h2⟩ := C.flag_identity sign j (G.erase lift) Pt L' B'
    refine ⟨fun l => ?_, fun i hi => ?_⟩
    · rw [vL, h1 l, ← hPt, graphInput_free]
    · rw [vL, h2 i hi]
      simp only [vL, vB]
  firstBand := C.firstBand
  firstBand_zero := C.firstBand_zero
  realDomain := G.realDomain
  realDomain_open := G.realDomain_open
  ordinaryDomain := G.ordinaryDomain
  ordinaryDomain_open := G.ordinary_open
  ordinary_contains := G.ordinary_contains
  freeDomain := G.freeDomain
  freeDomain_open := G.free_open
  real_domain_product _ := Iff.rfl
  realLift := G.realLift
  realLift_locally_fixed x hx := by
    obtain ⟨W, hW, xW, fixed⟩ := G.realLift_fixed x hx.1 hx.2
    exact ⟨W ∩ G.realDomain, hW.inter G.realDomain_open, ⟨xW, hx⟩, fun y hy => ⟨hy.2, fixed y hy.1⟩⟩
  realCentral x hx := realPull G (G.real_central x hx.1 hx.2).choose (G.real_central x hx.1 hx.2).choose_spec
    (C.realCentral _ (inside x hx)) (marks x hx)
  realRawRoot sign x hx := by
    obtain ⟨g, hg⟩ := exists_rootSheet G sign hx
    obtain ⟨s⟩ := C.realRawRoot sign _ (inside x hx)
    have e : (pulledAtlas G C.toPacketAtlas).raw sign (PacketLabel.root m) =
        (G.atDepth sign (PacketLabel.root m).1).pullback G.erase (C.raw sign (PacketLabel.root m)) :=
      pulledAtlas_raw_of_ne G _ sign (root_ne_last S)
    rw [e]
    exact ⟨realPull G g hg s (marks x hx)⟩
  realFunction y := C.realFunction (realOrdinaryGraphInput y (B.value y))
  realFunction_analytic y hy := (C.realFunction_analytic _ (inside y hy)).comp
    (f := fun z => realOrdinaryGraphInput z (B.value z))
    (analyticAt_realOrdinaryGraphInput (B.analytic y (G.source_room y hy.1 hy.2)))
  realFunction_identity x hx := (realPull_value G _ _ _ _).trans (C.realFunction_identity _ _)
  realLogarithm x hx i := realPull G (exists_firstSheet G C true hx).choose (exists_firstSheet G C true hx).choose_spec
    (C.realLogarithm _ (inside x hx) i) (marks x hx)
  realBackground x hx i := realPull G (exists_firstSheet G C true hx).choose
    (exists_firstSheet G C true hx).choose_spec (C.realBackground _ (inside x hx) i) (marks x hx)
  realScaleFunction y := C.realScaleFunction (realOrdinaryGraphInput y (B.value y))
  realScale_analytic y hy := (C.realScale_analytic _ (inside y hy)).comp
    (f := fun z => realOrdinaryGraphInput z (B.value z))
    (analyticAt_realOrdinaryGraphInput (B.analytic y (G.source_room y hy.1 hy.2)))
  realScale_identity x hx i := by
    refine (C.realScale_identity _ (inside x hx) i).trans ?_
    exact congrArg (fun v : ℂ => Real.exp v.re) (realPull_value G _ _ _ _).symm
  realBackgroundFunction y := C.realBackgroundFunction (realOrdinaryGraphInput y (B.value y))
  realBackground_analytic y hy := (C.realBackground_analytic _ (inside y hy)).comp
    (f := fun z => realOrdinaryGraphInput z (B.value z))
    (analyticAt_realOrdinaryGraphInput (B.analytic y (G.source_room y hy.1 hy.2)))
  realBackground_identity x hx i := (realPull_value G _ _ _ _).trans (C.realBackground_identity _ _ i)
  real_logarithm_values x hx i :=
    (congrArg Complex.im (realPull_value G _ _ _ _)).trans (C.real_logarithm_values _ _ i)
  real_background_values x hx i :=
    (congrArg Complex.im (realPull_value G _ _ _ _)).trans (C.real_background_values _ _ i)
  real_background_bounded := by
    obtain ⟨M, M0, hM⟩ := C.real_background_bounded
    exact ⟨M, M0, fun x hx i => (congrArg (‖·‖) (realPull_value G _ _ _ _)).trans_le (hM _ _ i)⟩
  Cutoff := C.Cutoff
  cutoff c := G.central.pullback G.erase (C.cutoff c)
  cutoff_real c := LiftedVectorFunction.pullback_cutoff _ _ _ (C.cutoff_real c)

/-- A slot restricting the context, whose room holds the real graph inputs, pulled back along the sheets of the graph
is a pulled slot. Source: `04-calculus.tex:210–241,905–953,1068–1105`. -/
theorem pulledCore_slot {Mark : Type} (path : G.Lift → Mark) (Q : RealPacketField Tag F (n + q) (Fin.append b u))
    (restrict : PacketRestriction S.context Q.core)
    (inside : ∀ y ∈ G.realDomain, realOrdinaryGraphInput y (B.value y) ∈ Q.core.realDomain) :
    PulledSlot G Q (pulledCore G path Q.core inside fun y hy => by
      rw [restrict.lift]; exact (G.real_lift y hy.1 hy.2).symm) where
  central := LocalLiftedInclusion.self _
  background sign band l := by
    show LocalLiftedInclusion ((G.atDepth sign band.castSucc).pullback G.erase (Q.core.background sign band l)) _
    rw [restrict.background]
    exact LocalLiftedInclusion.self _
  logarithm sign band l := by
    show LocalLiftedInclusion ((G.atDepth sign band.castSucc).pullback G.erase (Q.core.logarithm sign band l)) _
    rw [restrict.logarithm]
    exact LocalLiftedInclusion.self _
  lift := rfl
  room := subset_rfl
  cofinal O := by
    obtain ⟨O', fit, targets⟩ := G.cofinal O
    exact ⟨O', fit, fun t => targets t⟩
  forget := ⟨Prod.fst, fun _ => rfl⟩
  real y hy := by
    have hx := inside y hy
    refine ⟨hx, ?_, ?_⟩
    · change Q.core.realFunction _ = _
      rw [← Q.core.realFunction_identity _ hx, Q.actual]
    · change Q.core.realScaleFunction _ = _
      funext i
      rw [RealPacketField.scale, dif_pos hx]
      exact Q.core.realScale_identity _ hx i
  zero h sign ν := by
    change G.ordinary.pullback ((Q.core.tree.array sign).coeff ν) = 0
    rw [h sign ν, map_zero]
  leading sign ν low := ⟨fun μ hμ => by
    change G.ordinary.pullback ((Q.core.tree.array sign).coeff μ) = 0
    rw [low μ hμ, map_zero], rfl⟩

/-- The pullbacks of the backgrounds and logarithms of the context are those of the pulled core. -/
def pulledCore_background_cover {Mark : Type} (path : G.Lift → Mark) (C : PacketCore Tag F (n + q) (Fin.append b u))
    (inside : ∀ y ∈ G.realDomain, realOrdinaryGraphInput y (B.value y) ∈ C.realDomain)
    (marks : ∀ y ∈ G.realDomain, C.realLift (realOrdinaryGraphInput y (B.value y)) = G.erase (G.realLift y))
    (sign : Bool) (j l : Fin m) :
    LocalLiftedInclusion ((G.atDepth sign j.castSucc).pullback G.erase (C.background sign j l))
      ((pulledCore G path C inside marks).background sign j l) :=
  LocalLiftedInclusion.self _

def pulledCore_logarithm_cover {Mark : Type} (path : G.Lift → Mark) (C : PacketCore Tag F (n + q) (Fin.append b u))
    (inside : ∀ y ∈ G.realDomain, realOrdinaryGraphInput y (B.value y) ∈ C.realDomain)
    (marks : ∀ y ∈ G.realDomain, C.realLift (realOrdinaryGraphInput y (B.value y)) = G.erase (G.realLift y))
    (sign : Bool) (j l : Fin m) :
    LocalLiftedInclusion ((G.atDepth sign j.castSucc).pullback G.erase (C.logarithm sign j l))
      ((pulledCore G path C inside marks).logarithm sign j l) :=
  LocalLiftedInclusion.self _

#print axioms pulledTree
#print axioms pulledCoefficient
#print axioms pulledAtlas
#print axioms pulledCore
#print axioms pulledCore_slot

end Hilbert16.CleanRoom.Stage
