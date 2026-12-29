import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.CleanRoom.Calculus.TrialSheetReads
import Hilbert16.CleanRoom.Calculus.TerminalBounds
/-! # The node of the last band

At the last band the outer sheet is the terminal one: the ordinary limit of the graph, read at every determination. Its derivatives are
bounded on compact sets of the ordinary room, and it solves the terminal equations. On the segment from it to the inner sheet the old
raw functions of the terminal depth are ordinary coefficients, bounded and holomorphic, and the equations are close to the limiting
Jacobian when the segment stays near the ordinary point.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,90–127,210–241,675–687,889–1004`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.ScaleLoss
open Hilbert16.Retest (FlagExponent)
open scoped Topology

/-! ### Ordinary parts -/

theorem ordinaryPart_segment {N k : ℕ} (a a' : ComplexSpace (N + k)) (t : ℝ) :
    ordinaryPart N k (segmentAt a a' t) = segmentAt (ordinaryPart N k a) (ordinaryPart N k a') t := by
  funext i
  simp only [segmentAt, ordinaryPart, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, Pi.add_apply, Pi.smul_apply,
    Pi.sub_apply]

theorem ordinaryPart_graphInput {n k q : ℕ} (y : ComplexSpace (n + k)) (v : ComplexSpace q) :
    ordinaryPart (n + q) k (ordinaryGraphInput y v) = Fin.append (fun j => y (Fin.castAdd k j)) v := by
  funext i
  simp only [ordinaryPart, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply, ordinaryGraphInput, Fin.append_left]

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}

/-! ### The terminal sheet -/

variable (G) in
theorem complexInput_split (t : ComplexSpace n) :
    Fin.append t (fun j => G.ordinary.complexInput t (Fin.natAdd n j)) = G.ordinary.complexInput t := by
  funext l
  refine Fin.addCases (fun i => ?_) (fun i => ?_) l
  · rw [Fin.append_left, G.ordinary.complex_source]
  · rw [Fin.append_right]

/-- Near a point of the terminal sheet its value is the unknown part of the ordinary limit. Source: `04-calculus.tex:90–109,675–687`. -/
theorem terminal_near {sign : Bool} {p : Fin (m + 1)} (hp : p = Fin.last m) {L : G.Lift} {y : ComplexSpace (n + k)}
    (s : VectorRepresentativeAt (G.atDepth sign p) L y) :
    ∀ᶠ y' in 𝓝 y, (fun j => y' (Fin.castAdd k j)) ∈ G.ordinary.complexDomain ∧
      (G.atDepth sign p).value s.representative y' = fun j => G.ordinary.complexInput (fun i => y' (Fin.castAdd k i)) (Fin.natAdd n j) := by
  subst hp
  filter_upwards [((G.atDepth sign (Fin.last m)).domain_open s.representative).mem_nhds s.contains] with y' hy'
  exact ⟨G.terminal_room sign _ y' hy', G.terminal_value sign _ y' hy'⟩

/-- The input of the terminal sheet is the ordinary limit. -/
theorem terminal_input {sign : Bool} {p : Fin (m + 1)} (hp : p = Fin.last m) {L : G.Lift} {y : ComplexSpace (n + k)}
    (s : VectorRepresentativeAt (G.atDepth sign p) L y) :
    ∀ᶠ y' in 𝓝 y, (fun j => y' (Fin.castAdd k j)) ∈ G.ordinary.complexDomain ∧
      ordinaryPart (n + q) k ((G.atDepth sign p).graphInput s.representative y') =
        G.ordinary.complexInput (fun i => y' (Fin.castAdd k i)) := by
  filter_upwards [terminal_near hp s] with y' h
  refine ⟨h.1, ?_⟩
  change ordinaryPart (n + q) k (ordinaryGraphInput y' ((G.atDepth sign p).value s.representative y')) = _
  rw [ordinaryPart_graphInput, h.2, complexInput_split]

/-- The derivatives of the terminal sheet are bounded over a compact set of the ordinary room. Source: `04-calculus.tex:90–109,407–415`. -/
theorem exists_terminal_jets {Z : Set (ComplexSpace n)} (compact : IsCompact Z) (inside : Z ⊆ G.ordinary.complexDomain) (d : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ sign {p : Fin (m + 1)}, p = Fin.last m → ∀ {L : G.Lift} {y : ComplexSpace (n + k)}
      (s : VectorRepresentativeAt (G.atDepth sign p) L y), (fun j => y (Fin.castAdd k j)) ∈ Z →
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ d → ‖complexVectorJet w ((G.atDepth sign p).value s.representative) y‖ ≤ M := by
  classical
  have analytic (j : Fin q) : AnalyticOnNhd ℂ (fun t => G.ordinary.complexInput t (Fin.natAdd n j)) G.ordinary.complexDomain :=
    fun t ht => analyticAt_pi_iff.mp (G.ordinary.complex_analytic t ht) (Fin.natAdd n j)
  choose g smooth same using fun (j : Fin q) w => ordinary_jets (k := k) G.ordinary.complex_open (analytic j) w
  choose M hM using fun (j : Fin q) w => compact.exists_bound_of_continuousOn ((smooth j w).continuousOn.mono inside)
  let words := (List.finite_length_le (ComplexDerivativeSlot (n + k)) d).toFinset
  have pos : 0 ≤ ∑ j, ∑ w ∈ words, |M j w| := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨_, pos, fun sign p hp L y s hy w hw => (pi_norm_le_iff_of_nonneg pos).mpr fun j => ?_⟩
  have germ : (fun y' => (G.atDepth sign p).value s.representative y' j) =ᶠ[𝓝 y]
      fun y' => G.ordinary.complexInput (ordinaryPart n k y') (Fin.natAdd n j) :=
    (terminal_near hp s).mono fun y' h => congrFun h.2 j
  change ‖complexIndependentJet w (fun y' => (G.atDepth sign p).value s.representative y' j) y‖ ≤ _
  rw [(jet_germ w germ).eq_of_nhds]
  have here : w ∈ words := (List.finite_length_le _ d).mem_toFinset.mpr hw
  refine (le_of_eq (congrArg norm (same j w y (inside hy)))).trans ?_
  calc ‖g j w (ordinaryPart n k y)‖ ≤ |M j w| := (hM j w _ hy).trans (le_abs_self _)
    _ ≤ ∑ w ∈ words, |M j w| := Finset.single_le_sum (f := fun w => |M j w|) (fun _ _ => abs_nonneg _) here
    _ ≤ ∑ j, ∑ w ∈ words, |M j w| :=
      Finset.single_le_sum (f := fun j => ∑ w ∈ words, |M j w|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)

/-! ### The equations at the terminal depth -/

section Equations

variable (symbols : OwningDerivativeSymbols S.context) (A : PacketAtlas Tag F (n + q) (Fin.append b u))

/-- At the terminal depth the equations are read as their ordinary coefficients, at every determination.
Source: `04-calculus.tex:90–109,210–220`. -/
theorem terminal_equation {sign : Bool} {p : Fin (m + 1)} (hp : p = Fin.last m) (r : Fin q) {x : ComplexSpace ((n + q) + k)}
    (hx : ordinaryPart (n + q) k x ∈ coefficientRoom (packetAtlas symbols A (.equation r)) sign 0) (t : Tag) :
    x ∈ Reading.domain (At := sourceAtlas symbols A) (sign := sign) (p := p) (.equation r) 0 (.full t) ∧
      Reading.value (At := sourceAtlas symbols A) (sign := sign) (p := p) (.equation r) 0 (.full t) =ᶠ[𝓝 x]
        fun y => ((P.equation r).coefficient sign 0).value (ordinaryPart (n + q) k y) := by
  subst hp
  obtain ⟨rep, value⟩ := filled_leaf (packetAtlas symbols A (.equation r)) (nodes_pos S) sign 0 hx t
  let rep' : RepresentativeAt ((sourceAtlas symbols A (.equation r)).raw sign ⟨Fin.last m, 0⟩) t x := rep
  refine ⟨Reading.mem_full (At := sourceAtlas symbols A) (sign := sign) (p := Fin.last m) (s := .equation r) rep', ?_⟩
  refine (Reading.value_full (At := sourceAtlas symbols A) (sign := sign) (p := Fin.last m) (s := .equation r) rep').trans ?_
  refine (Filter.EventuallyEq.of_eq value).trans (Filter.EventuallyEq.of_eq (funext fun y => ?_))
  rfl

/-- At the terminal depth the equations of all unknowns, as one function. -/
theorem terminal_equations {sign : Bool} {p : Fin (m + 1)} (hp : p = Fin.last m) {x : ComplexSpace ((n + q) + k)}
    (hx : ∀ r, ordinaryPart (n + q) k x ∈ coefficientRoom (packetAtlas symbols A (.equation r)) sign 0) (t : Tag) :
    (fun x r => Reading.value (At := sourceAtlas symbols A) (sign := sign) (p := p) (.equation r) 0 (.full t) x) =ᶠ[𝓝 x]
      fun y r => ((P.equation r).coefficient sign 0).value (ordinaryPart (n + q) k y) := by
  filter_upwards [eventually_all.mpr fun r => (terminal_equation symbols A hp r (hx r) t).2] with y hy
  exact funext hy

/-- A terminal label is defined on the limiting sheet once the ordinary input is in the rooms of its finite old
labels and the limiting Jacobian has its margin. Source: `04-calculus.tex:90–109,889–906,943–977,1086–1105`. -/
theorem terminal_label_covered {clean : Bool} (positive : clean = true → A.tree.array.IsPositive)
    {c η : ℝ} (c0 : 0 < c) (η0 : 0 ≤ η) (regular : RegularBelow S (limitJacobian P) c η)
    {Z : Set (ComplexSpace (n + q))} {t : Finset (OldItem m q)} (over : LeavesOver symbols A clean (rawLabels t) Z)
    (margin : ∀ sign (x : ComplexSpace ((n + q) + k)), ordinaryPart (n + q) k x ∈ Z →
      ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - (limitJacobian P).symm.toContinuousLinearMap.comp
        ((fderiv ℝ (fun (y : ComplexSpace ((n + q) + k)) i => ((P.equation i).coefficient sign 0).value (ordinaryPart (n + q) k y)) x).comp
          (unknownInclusion n k q))‖ ≤ 1 / 2)
    {sign : Bool} {ν : Space m} {L : G.Lift} {y : ComplexSpace (n + k)}
    (covered : coverItems symbols A clean positive sign (PacketLabel.leaf m ν) ⊆ t)
    (s : VectorRepresentativeAt (G.atDepth sign (Fin.last m)) L y)
    (inRoom : G.ordinary.complexInput (ordinaryPart n k y) ∈ Z) :
    Nonempty (RepresentativeAt ((G.atDepth sign (Fin.last m)).pullback G.erase
      (labelRaw symbols A clean positive sign (PacketLabel.leaf m ν))) L y) := by
  classical
  let x := (G.atDepth sign (Fin.last m)).graphInput s.representative y
  have inZ : ordinaryPart (n + q) k x ∈ Z := by
    rw [show ordinaryPart (n + q) k x = G.ordinary.complexInput (ordinaryPart n k y) from
      (terminal_input rfl s).self_of_nhds.2]
    exact inRoom
  have rooms (a : Source m q × Space m) (ha : a ∈ coverSet symbols A clean positive sign (PacketLabel.leaf m ν)) :
      ordinaryPart (n + q) k x ∈ coefficientRoom (packetAtlas symbols A a.1) sign a.2 := by
    obtain ⟨_, label⟩ := coverSet_old symbols A clean positive sign (PacketLabel.leaf m ν) (Finset.mem_coe.mpr ha)
    have item : OldItem.raw a.1 (ofPrefix (Fin.last m) a.2) ∈ t :=
      covered (Finset.mem_image_of_mem (fun a => OldItem.raw a.1 (ofPrefix (Fin.last m) a.2)) ha)
    have h := over _ (mem_rawLabels item) sign label inZ
    rwa [prefixOf_ofPrefix] at h
  refine solvedRaw_covered symbols A clean positive (x := PacketLabel.leaf m ν) ⟨s, fun a ha => ?_, ?_⟩
  · exact ⟨(filled_leaf (packetAtlas symbols A a.1) (nodes_pos S) sign a.2 (rooms a ha) (G.erase L)).choose⟩
  · have eqRooms (r : Fin q) := rooms (.equation r, 0) (coverSet_equation symbols A clean positive sign (PacketLabel.leaf m ν) r)
    have equations (r : Fin q) := (terminal_equation symbols A (sign := sign) rfl r (eqRooms r) (G.erase L)).2
    have differentiable (r : Fin q) : DifferentiableAt ℂ
        (fun z => ((P.equation r).coefficient sign 0).value (ordinaryPart (n + q) k z)) x :=
      (((P.equation r).coefficient sign 0).analytic _ (coefficientRoom_subset _ _ _ (eqRooms r))).differentiableAt.comp x
        (ordinaryPart (n + q) k).differentiableAt
    have bound := regular symbols A sign (Fin.last m) (.full (G.erase L)) x _ equations
      (differentiableAt_pi.mpr fun r => (differentiable r).restrictScalars ℝ) (margin sign x inZ) fun r l => by
        rw [(wirtBar_congr (equations r) _).eq_of_nhds, wirtBar_holomorphic (differentiable r), norm_zero]
        exact η0
    intro h
    change zeroJacobian symbols A sign (Fin.last m) (.full (G.erase L)) x = 0 at h
    rw [h, norm_zero] at bound
    exact (not_le_of_gt c0) bound

end Equations

variable {V : ServedChart S.context} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {branch : Space (n + k) → Space q}
  {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {ρ : ℝ} {O : PacketRequest m (n + q) k (Fin.append b u)}
  {c : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b c ι} {N : ℕ}

namespace SheetService

end SheetService

end Hilbert16.CleanRoom.Series
