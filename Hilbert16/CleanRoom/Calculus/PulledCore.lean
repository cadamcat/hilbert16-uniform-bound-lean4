import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.ScalarGraphSources
import Hilbert16.CleanRoom.Graph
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

end Hilbert16.CleanRoom.Stage
