import Hilbert16.CleanRoom.Calculus.PulledCore
import Hilbert16.CleanRoom.Calculus.RoomPulledCore
/-! # The pull of functions on the old chart given by label

The raws of a solved core at a nonzero prefix are not the old raws at the same label: they are functions on the old
chart, finite formulas in the old raws and the reciprocal Jacobian, composed with the sheet of their depth. So the pull
takes, for every label, a function on the old chart: at the root it is the old raw, read at the terminal sheet the
leaves are the coefficients of a tree on the new base, and the labels outside that tree vanish. Every such family,
pulled back along the sheets, is an atlas of the new base; with the old backgrounds, logarithms and real data it is a
core on any real room of the graph, and on the room of the graph it is a pulled slot whenever its tree starts as the
old one. An old atlas, with its tree pulled back along the ordinary limit, is one such family, and gives the pulled
core.
Source: `04-calculus.tex:90–158,210–241,905–1004,1009–1058,1068–1105`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Stage

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem}

/-- Functions on the old chart given by label, with a tree on the base of the graph. At the root they are the raws of
an old atlas; read at the terminal sheet, the leaves are the coefficients of the tree; the labels outside the tree
vanish. Source: `04-calculus.tex:1009–1058,1068–1105`. -/
structure LabelFunctions (G : LiftedImplicitGraph S R B) (A : PacketAtlas Tag F (n + q) (Fin.append b u)) where
  raw : Bool → PacketLabel m → LiftedFunction Tag ((n + q) + k)
  raw_independent : ∀ sign α, (raw sign α).IndependentBefore (fun l => (F.freeNode l).val) α.1.val
  root : ∀ sign, raw sign (PacketLabel.root m) = A.raw sign (PacketLabel.root m)
  tree : PacketTree m n b
  coefficient : ∀ sign ν, OrdinaryCoefficient n b ((tree.array sign).coeff (exponentOfCoordinates m ν))
  terminal_identity : ∀ sign ν r (w : ComplexSpace ((n + q) + k)) (t : ComplexSpace n),
    w ∈ (raw sign (PacketLabel.leaf m ν)).domain r → (fun j => w (Fin.castAdd k j)) = G.ordinary.complexInput t →
    t ∈ (coefficient sign ν).domain → (raw sign (PacketLabel.leaf m ν)).value r w = (coefficient sign ν).value t
  absent_raw : ∀ sign (j : Fin m) (α : Space j.val) a, a ∉ tree.children sign j α → ∀ r x,
    x ∈ (raw sign (PacketLabel.child j α a)).domain r → (raw sign (PacketLabel.child j α a)).value r x = 0

variable (G : LiftedImplicitGraph S R B)

/-- Functions on the old chart given by label, pulled back along the sheets of the graph, each label along the sheet
of its depth. Source: `04-calculus.tex:90–109,905–922,998–1004,1068–1093`. -/
def labelAtlas {A : PacketAtlas Tag F (n + q) (Fin.append b u)} (Φ : LabelFunctions G A) :
    PacketAtlas G.Lift F n b where
  tree := Φ.tree
  raw sign α := liftedCut ((G.atDepth sign α.1).pullback G.erase (Φ.raw sign α))
    (leafRoom (fun sign ν => (Φ.coefficient sign ν).domain) sign α)
    (leafRoom_open (fun sign ν => (Φ.coefficient sign ν).domain_open) sign α)
  raw_independent sign α := liftedCut_independent (LiftedVectorFunction.pullback_independent _ _ _ _ _
    (Φ.raw_independent sign α) fun r x y hx hy hord hfree => G.retained sign α.1 r x y hx hy hord hfree) _
  central := G.central.pullback G.erase A.central
  central_holomorphic :=
    LiftedVectorFunction.pullback_holomorphic _ _ _ G.central_holomorphic A.central_holomorphic
  root_coverage := by
    intro sign
    have e₁ : liftedCut ((G.atDepth sign (PacketLabel.root m).1).pullback G.erase (Φ.raw sign (PacketLabel.root m)))
        (leafRoom (fun sign ν => (Φ.coefficient sign ν).domain) sign (PacketLabel.root m))
        (leafRoom_open (fun sign ν => (Φ.coefficient sign ν).domain_open) sign (PacketLabel.root m)) = (G.atDepth sign (PacketLabel.root m).1).pullback G.erase (A.raw sign (PacketLabel.root m)) := by
      rw [liftedCut_eq_self _ _ (leafRoom_of_ne _ _ (root_ne_last S)), Φ.root sign]
    have e₂ : (pulledAtlas G A).raw sign (PacketLabel.root m) =
        (G.atDepth sign (PacketLabel.root m).1).pullback G.erase (A.raw sign (PacketLabel.root m)) :=
      pulledAtlas_raw_of_ne G A sign (root_ne_last S)
    show ∀ r x, x ∈ (liftedCut ((G.atDepth sign (PacketLabel.root m).1).pullback G.erase (Φ.raw sign (PacketLabel.root m)))
        (leafRoom (fun sign ν => (Φ.coefficient sign ν).domain) sign (PacketLabel.root m))
        (leafRoom_open (fun sign ν => (Φ.coefficient sign ν).domain_open) sign (PacketLabel.root m))).domain r →
      Nonempty (RepresentativeAt (G.central.pullback G.erase A.central) ((liftedCut ((G.atDepth sign (PacketLabel.root m).1).pullback G.erase (Φ.raw sign (PacketLabel.root m)))
        (leafRoom (fun sign ν => (Φ.coefficient sign ν).domain) sign (PacketLabel.root m))
        (leafRoom_open (fun sign ν => (Φ.coefficient sign ν).domain_open) sign (PacketLabel.root m))).tag r) x)
    have base := (pulledAtlas G A).root_coverage sign
    rw [e₂] at base
    rw [e₁]
    exact base
  root_identity := by
    intro sign
    have e₁ : liftedCut ((G.atDepth sign (PacketLabel.root m).1).pullback G.erase (Φ.raw sign (PacketLabel.root m)))
        (leafRoom (fun sign ν => (Φ.coefficient sign ν).domain) sign (PacketLabel.root m))
        (leafRoom_open (fun sign ν => (Φ.coefficient sign ν).domain_open) sign (PacketLabel.root m)) = (G.atDepth sign (PacketLabel.root m).1).pullback G.erase (A.raw sign (PacketLabel.root m)) := by
      rw [liftedCut_eq_self _ _ (leafRoom_of_ne _ _ (root_ne_last S)), Φ.root sign]
    have e₂ : (pulledAtlas G A).raw sign (PacketLabel.root m) =
        (G.atDepth sign (PacketLabel.root m).1).pullback G.erase (A.raw sign (PacketLabel.root m)) :=
      pulledAtlas_raw_of_ne G A sign (root_ne_last S)
    show ∀ lift x (r : RepresentativeAt (liftedCut ((G.atDepth sign (PacketLabel.root m).1).pullback G.erase (Φ.raw sign (PacketLabel.root m)))
        (leafRoom (fun sign ν => (Φ.coefficient sign ν).domain) sign (PacketLabel.root m))
        (leafRoom_open (fun sign ν => (Φ.coefficient sign ν).domain_open) sign (PacketLabel.root m))) lift x)
      (s : RepresentativeAt (G.central.pullback G.erase A.central) lift x), r.value = s.value
    have base := (pulledAtlas G A).root_identity sign
    rw [e₂] at base
    rw [e₁]
    exact base
  coefficient := Φ.coefficient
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
    exact Φ.terminal_identity sign ν r.scalar _ _ hx.1.2 part hord
  absent_raw := by
    intro sign j α a ha r x hx
    exact Φ.absent_raw sign j α a ha r.scalar _ hx.1.2

/-- Off the terminal depth the raw pulled by label is the plain pullback. -/
theorem labelAtlas_raw_of_ne {A : PacketAtlas Tag F (n + q) (Fin.append b u)} (Φ : LabelFunctions G A) (sign : Bool)
    {α : PacketLabel m} (h : α.1 ≠ Fin.last m) :
    (labelAtlas G Φ).raw sign α = (G.atDepth sign α.1).pullback G.erase (Φ.raw sign α) :=
  liftedCut_eq_self _ (leafRoom_open (fun sign ν => (Φ.coefficient sign ν).domain_open) sign α) (leafRoom_of_ne _ _ h)

variable (D : PullRoom G)

/-- Functions on the old chart given by label, pulled back along the sheets of the graph, with the old backgrounds,
logarithms and real data, on a real room with its branch.
Source: `04-calculus.tex:90–158,210–241,905–1004,1009–1058,1068–1105`. -/
def labelCore {Mark : Type} (path : G.Lift → Mark) (C : PacketCore Tag F (n + q) (Fin.append b u)) (Φ : LabelFunctions G C.toPacketAtlas)
    (Ψ : ∀ l, LabelFunctions G (C.backgroundAtlas l))
    (zero : ∀ sign (j l : Fin m), (Ψ l).raw sign ⟨j.castSucc, 0⟩ = (C.backgroundAtlas l).raw sign ⟨j.castSucc, 0⟩)
    (positive : ∀ l, (Ψ l).tree.array.IsPositive)
    (nonnegative : ∀ l sign (j : Fin m) a, a ∈ (Ψ l).tree.children sign j 0 → 0 ≤ a)
    (inside : ∀ y ∈ D.realDomain, realOrdinaryGraphInput y (D.value y) ∈ C.realDomain)
    (marks : ∀ y ∈ D.realDomain, C.realLift (realOrdinaryGraphInput y (D.value y)) = G.erase (D.realLift y)) :
    PacketCore G.Lift F n b where
  toPacketAtlas := labelAtlas G Φ
  PrimitiveLift := C.PrimitiveLift × Mark
  primitiveLift t := (C.primitiveLift (G.erase t), path t)
  backgroundAtlas l := labelAtlas G (Ψ l)
  background_positive := positive
  background_nonnegative_children := nonnegative
  background sign j l := (G.atDepth sign j.castSucc).pullback G.erase (C.background sign j l)
  background_raw_identity sign j l := by
    have e : (labelAtlas G (Ψ l)).raw sign ⟨j.castSucc, 0⟩ =
        (G.atDepth sign j.castSucc).pullback G.erase ((Ψ l).raw sign ⟨j.castSucc, 0⟩) :=
      labelAtlas_raw_of_ne G (Ψ l) sign (Fin.castSucc_lt_last j).ne
    rw [e, zero, C.background_raw_identity]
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
  realDomain := D.realDomain
  realDomain_open := D.realDomain_open
  ordinaryDomain := D.ordinaryDomain
  ordinaryDomain_open := D.ordinary_open
  ordinary_contains := D.ordinary_contains
  freeDomain := D.freeDomain
  freeDomain_open := D.free_open
  real_domain_product _ := Iff.rfl
  realLift := D.realLift
  realLift_locally_fixed x hx := by
    obtain ⟨W, hW, xW, fixed⟩ := D.realLift_fixed x hx.1 hx.2
    exact ⟨W ∩ D.realDomain, hW.inter D.realDomain_open, ⟨xW, hx⟩, fun y hy => ⟨hy.2, fixed y hy.1⟩⟩
  realCentral x hx := roomPull G D (D.real_central x hx.1 hx.2).choose (D.real_central x hx.1 hx.2).choose_spec
    (C.realCentral _ (inside x hx)) (marks x hx)
  realRawRoot sign x hx := by
    have e : (labelAtlas G Φ).raw sign (PacketLabel.root m) =
        (G.atDepth sign (PacketLabel.root m).1).pullback G.erase (C.raw sign (PacketLabel.root m)) := by
      rw [← Φ.root sign]
      exact labelAtlas_raw_of_ne G Φ sign (root_ne_last S)
    rw [e]
    obtain ⟨g, hg⟩ := roomRootSheet G D sign hx
    obtain ⟨s⟩ := C.realRawRoot sign _ (inside x hx)
    exact ⟨roomPull G D g hg s (marks x hx)⟩
  realFunction y := C.realFunction (realOrdinaryGraphInput y (D.value y))
  realFunction_analytic y hy := (C.realFunction_analytic _ (inside y hy)).comp
    (f := fun z => realOrdinaryGraphInput z (D.value z))
    (analyticAt_realOrdinaryGraphInput (D.analytic y hy.1 hy.2))
  realFunction_identity x hx := (roomPull_value G D _ _ _ _).trans (C.realFunction_identity _ _)
  realLogarithm x hx i := roomPull G D (roomFirstSheet G D C true hx).choose (roomFirstSheet G D C true hx).choose_spec
    (C.realLogarithm _ (inside x hx) i) (marks x hx)
  realBackground x hx i := roomPull G D (roomFirstSheet G D C true hx).choose
    (roomFirstSheet G D C true hx).choose_spec (C.realBackground _ (inside x hx) i) (marks x hx)
  realScaleFunction y := C.realScaleFunction (realOrdinaryGraphInput y (D.value y))
  realScale_analytic y hy := (C.realScale_analytic _ (inside y hy)).comp
    (f := fun z => realOrdinaryGraphInput z (D.value z))
    (analyticAt_realOrdinaryGraphInput (D.analytic y hy.1 hy.2))
  realScale_identity x hx i := by
    refine (C.realScale_identity _ (inside x hx) i).trans ?_
    exact congrArg (fun v : ℂ => Real.exp v.re) (roomPull_value G D _ _ _ _).symm
  realBackgroundFunction y := C.realBackgroundFunction (realOrdinaryGraphInput y (D.value y))
  realBackground_analytic y hy := (C.realBackground_analytic _ (inside y hy)).comp
    (f := fun z => realOrdinaryGraphInput z (D.value z))
    (analyticAt_realOrdinaryGraphInput (D.analytic y hy.1 hy.2))
  realBackground_identity x hx i := (roomPull_value G D _ _ _ _).trans (C.realBackground_identity _ _ i)
  real_logarithm_values x hx i :=
    (congrArg Complex.im (roomPull_value G D _ _ _ _)).trans (C.real_logarithm_values _ _ i)
  real_background_values x hx i :=
    (congrArg Complex.im (roomPull_value G D _ _ _ _)).trans (C.real_background_values _ _ i)
  real_background_bounded := by
    obtain ⟨M, M0, hM⟩ := C.real_background_bounded
    exact ⟨M, M0, fun x hx i => (congrArg (‖·‖) (roomPull_value G D _ _ _ _)).trans_le (hM _ _ i)⟩
  Cutoff := C.Cutoff
  cutoff c := G.central.pullback G.erase (C.cutoff c)
  cutoff_real c := LiftedVectorFunction.pullback_cutoff _ _ _ (C.cutoff_real c)

end Hilbert16.CleanRoom.Stage
