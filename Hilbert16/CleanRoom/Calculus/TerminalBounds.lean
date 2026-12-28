import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.Positive.OrdinaryCoefficientExtension
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.FilledAtlas
import Hilbert16.CleanRoom.Calculus.FormulaGerms
import Hilbert16.CleanRoom.Calculus.FringeReads
import Hilbert16.CleanRoom.Calculus.JetFiltration
import Hilbert16.CleanRoom.Calculus.LimitingComplexJacobian
import Hilbert16.CleanRoom.Calculus.OldComparisonJacobian
import Hilbert16.CleanRoom.Calculus.OldJacobianFromTerminal
import Hilbert16.CleanRoom.Calculus.PaidBounds
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.RawTerminal
import Hilbert16.CleanRoom.Calculus.RealPacketRoom
import Hilbert16.CleanRoom.Calculus.SegmentTaylor
import Hilbert16.CleanRoom.Calculus.SeriesLabels
import Hilbert16.CleanRoom.Calculus.SheetDemands
import Hilbert16.CleanRoom.Calculus.SheetPoints
import Hilbert16.CleanRoom.Calculus.TerminalJacobianColumns
import Hilbert16.CleanRoom.Calculus.TerminalJets
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Bounds at the terminal depth

At the terminal depth the sources are ordinary coefficients: holomorphic functions of the ordinary coordinates. On a compact set in their
rooms their derivatives are bounded, at every determination, and their defects vanish. Near the ordinary point the derivative of the
equations in the unknowns is close to the limiting Jacobian. The terminal sheet is the ordinary limit, whose derivatives are bounded on
compact sets.
Source: `03-separation.tex:91–98`; `04-calculus.tex:90–109,210–220,407–415,675–687,889–906,943–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.ScaleLoss
open Hilbert16.Retest (FlagExponent)
open scoped Topology

open private realUnknownJacobian_strict from Hilbert16.CleanRoom.Calculus.OldComparisonJacobian

/-! ### Ordinary holomorphic functions -/

theorem jet_null {d : ℕ} (w : List (ComplexDerivativeSlot d)) : complexIndependentJet w (0 : ComplexSpace d → ℂ) = 0 := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    funext x
    change fderiv ℝ (complexIndependentJet w 0) x _ = 0
    rw [ih]
    simp

/-- A holomorphic function has no conjugate derivatives. -/
theorem wirtBar_holomorphic {d : ℕ} {f : ComplexSpace d → ℂ} {x : ComplexSpace d} (h : DifferentiableAt ℂ f x) (c : Fin d) :
    wirtBar c f x = 0 := by
  have e : fderiv ℝ f x = (fderiv ℂ f x).restrictScalars ℝ := (h.hasFDerivAt.restrictScalars ℝ).fderiv
  have i : (Pi.single c Complex.I : ComplexSpace d) = Complex.I • Pi.single c (1 : ℂ) := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  unfold wirtBar slotD
  rw [e]
  change (1 / 2 : ℂ) * (fderiv ℂ f x (Pi.single c 1) + Complex.I * fderiv ℂ f x (Pi.single c Complex.I)) = 0
  rw [i, map_smul, smul_eq_mul, ← mul_assoc, Complex.I_mul_I]
  ring

section Leaves

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A preconnected set in the domain of a coefficient which contains the ordinary point lies in its room: where the germ is zero the
coefficient vanishes on the component of its domain at the ordinary point. Source: `04-calculus.tex:90–109`. -/
theorem subset_coefficientRoom (A : PacketAtlas Tag F n b) (sign : Bool) (ν : Space m) {Z : Set (ComplexSpace n)}
    (connected : IsPreconnected Z) (germ : Hilbert16.Blueprint.complexify b ∈ Z) (inside : Z ⊆ (A.coefficient sign ν).domain) :
    Z ⊆ coefficientRoom A sign ν := by
  intro z hz
  unfold coefficientRoom roomCoefficient
  refine ⟨inside hz, ?_⟩
  split_ifs with h0
  · let U := connectedComponentIn (A.coefficient sign ν).domain (Hilbert16.Blueprint.complexify b)
    have openU : IsOpen U := (A.coefficient sign ν).domain_open.connectedComponentIn
    have sub : Z ⊆ U := connected.subset_connectedComponentIn germ inside
    have zero : EqOn (A.coefficient sign ν).value 0 U :=
      ((A.coefficient sign ν).analytic.mono (connectedComponentIn_subset _ _)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_connectedComponentIn (mem_connectedComponentIn (inside germ))
        ((coefficient_vanishes (A.coefficient sign ν) h0).mono fun y hy => by simpa using hy)
    exact interior_maximal (fun y hy => zero hy) openU (sub hz)
  · trivial

/-- One terminal coefficient on a compact set in its room. Source: `04-calculus.tex:90–109,407–415`. -/
theorem exists_leaf_lifted (A : PacketAtlas Tag F n b) (positive : 0 < m) (sign : Bool) (ν : Space m) {Z : Set (ComplexSpace n)}
    (compact : IsCompact Z) (inside : Z ⊆ coefficientRoom A sign ν) (d : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (L : Tag) (x : ComplexSpace (n + k)), ordinaryPart n k x ∈ Z →
      LiftedBound ((filled A).raw sign (PacketLabel.leaf m ν)) L x d M 0 := by
  classical
  let f := (A.coefficient sign ν).value
  have dom := coefficientRoom_open A sign ν
  have analytic : AnalyticOnNhd ℂ f (coefficientRoom A sign ν) := (A.coefficient sign ν).analytic.mono (coefficientRoom_subset A sign ν)
  choose g smooth same using fun w => ordinary_jets (k := k) dom analytic w
  choose M hM using fun w => compact.exists_bound_of_continuousOn ((smooth w).continuousOn.mono inside)
  let words : Finset (List (ComplexDerivativeSlot (n + k))) := (List.finite_length_le _ d).toFinset
  refine ⟨∑ w ∈ words, |M w|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun L x hx => ?_⟩
  obtain ⟨r, value⟩ := filled_leaf A positive sign ν (x := x) (inside hx) L
  refine ⟨r, fun w hw => ?_⟩
  rw [value]
  refine ⟨?_, fun c => le_of_eq ?_⟩
  · have here : w ∈ words := (List.finite_length_le _ d).mem_toFinset.mpr hw
    change ‖complexIndependentJet w (fun y => f (ordinaryPart n k y)) x‖ ≤ _
    rw [same w x (inside hx)]
    exact ((hM w _ hx).trans (le_abs_self _)).trans (Finset.single_le_sum (f := fun w => |M w|) (fun _ _ => abs_nonneg _) here)
  · have near : wirtBar c (fun y : ComplexSpace (n + k) => f (ordinaryPart n k y)) =ᶠ[𝓝 x] 0 := by
      filter_upwards [(ordinaryPart n k).continuous.continuousAt.preimage_mem_nhds (dom.mem_nhds (inside hx))] with y hy
      exact wirtBar_holomorphic (((analytic _ hy).differentiableAt).comp y (ordinaryPart n k).differentiableAt) c
    change ‖complexIndependentJet w (wirtBar c fun y : ComplexSpace (n + k) => f (ordinaryPart n k y)) x‖ = 0
    rw [(jet_germ w near).eq_of_nhds, jet_null]
    simp

end Leaves

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}

/-! ### The sources at the terminal depth -/

section Items

variable (symbols : OwningDerivativeSymbols S.context) (A : PacketAtlas Tag F (n + q) (Fin.append b u))

/-- The terminal coefficients of some labels of the sources are read over a set, at the labels which the atlas reads at the last
depth. Source: `03-separation.tex:91–98`. -/
def LeavesOver (clean : Bool) (Y : Finset (Source m q × FlagExponent m)) (Z : Set (ComplexSpace (n + q))) : Prop :=
  ∀ x ∈ Y, ∀ sign, x.2 ∈ readLabels symbols A clean sign x.1 m →
    Z ⊆ coefficientRoom (packetAtlas symbols A x.1) sign (prefixOf (Fin.last m) x.2)

/-- The terminal raw functions of the sources at some labels are bounded over a compact set, at all determinations.
Source: `04-calculus.tex:90–109,407–415`. -/
theorem exists_leaves_bound {clean : Bool} {Y : Finset (Source m q × FlagExponent m)} {Z : Set (ComplexSpace (n + q))}
    (compact : IsCompact Z) (over : LeavesOver symbols A clean Y Z) (d : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Y, ∀ sign,
      x.2 ∈ readLabels symbols A clean sign x.1 m → ∀ (p : Fin (m + 1)), p = Fin.last m → ∀ (L : Tag)
      (y : ComplexSpace ((n + q) + k)), ordinaryPart (n + q) k y ∈ Z →
        LiftedBound ((sourceAtlas symbols A x.1).raw sign ⟨p, prefixOf p x.2⟩) L y d M 0 := by
  classical
  have positive := nodes_pos S
  have each (x : Y) (sign : Bool) : ∃ M : ℝ, 0 ≤ M ∧ (x.val.2 ∈ readLabels symbols A clean sign x.val.1 m →
      ∀ (L : Tag) (y : ComplexSpace ((n + q) + k)), ordinaryPart (n + q) k y ∈ Z →
        LiftedBound ((filled (packetAtlas symbols A x.val.1)).raw sign (PacketLabel.leaf m (prefixOf (Fin.last m) x.val.2))) L y d M 0) := by
    by_cases h : x.val.2 ∈ readLabels symbols A clean sign x.val.1 m
    · obtain ⟨M, M0, bound⟩ := exists_leaf_lifted (packetAtlas symbols A x.val.1) positive sign (prefixOf (Fin.last m) x.val.2) compact
        (over x.val x.property sign h) d
      exact ⟨M, M0, fun _ => bound⟩
    · exact ⟨0, le_rfl, fun h' => absurd h' h⟩
  choose M M0 bound using each
  refine ⟨∑ x : Y, ∑ sign, M x sign, Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun sign _ => M0 x sign, ?_⟩
  rintro x hx sign read _ rfl L y hy
  refine (bound ⟨x, hx⟩ sign read L y hy).mono le_rfl ?_ le_rfl
  have first := Finset.single_le_sum (f := fun sign => M ⟨x, hx⟩ sign) (fun s _ => M0 _ s) (Finset.mem_univ sign)
  have second := Finset.single_le_sum (f := fun x : Y => ∑ sign, M x sign) (fun x _ => Finset.sum_nonneg fun s _ => M0 x s)
    (Finset.mem_univ (⟨x, hx⟩ : Y))
  exact first.trans second

end Items

/-! ### The limiting Jacobian -/

variable (P) in
/-- The limiting Jacobian of the equations in the unknowns. Source: `04-calculus.tex:210–220,675–687`. -/
def limitJacobian : ComplexSpace q ≃L[ℝ] ComplexSpace q := (limitingComplexJacobian (squareRealLinearization P)).restrictScalars ℝ

variable (P) in
/-- Near the ordinary point the terminal equations have a derivative in the unknowns within one half of the limiting Jacobian.
Source: `04-calculus.tex:210–220,675–687,889–906`. -/
theorem exists_terminal_margin : ∃ r > 0, ∀ sign (w : ComplexSpace ((n + q) + k)),
    ordinaryPart (n + q) k w ∈ ball (Blueprint.complexify (Fin.append b u)) r →
      (∀ i, ordinaryPart (n + q) k w ∈ ((P.equation i).coefficient sign 0).domain) ∧
      ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - (limitJacobian P).symm.toContinuousLinearMap.comp
        ((fderiv ℝ (fun (y : ComplexSpace ((n + q) + k)) i => ((P.equation i).coefficient sign 0).value (ordinaryPart (n + q) k y)) w).comp
          (unknownInclusion n k q))‖ ≤ 1 / 2 := by
  classical
  obtain ⟨ε, ε0, margin⟩ := realUnknownJacobian_strict (limitJacobian P)
  obtain ⟨r, r0, columns⟩ := terminalUnknownColumns_near (m := m) (k := k) P ε0
  refine ⟨r, r0, fun sign w hw => ?_⟩
  have inside (i : Fin q) : ordinaryPart (n + q) k w ∈ ((P.equation i).coefficient sign 0).domain := mem_iInter.mp ((columns sign).1 hw) i
  refine ⟨inside, ?_⟩
  let f : ComplexSpace ((n + q) + k) → ComplexSpace q := fun y i => ((P.equation i).coefficient sign 0).value (ordinaryPart (n + q) k y)
  have diff : DifferentiableAt ℝ f w := differentiableAt_pi.mpr fun i =>
    ((((P.equation i).coefficient sign 0).analytic _ (inside i)).differentiableAt.comp w (ordinaryPart (n + q) k).differentiableAt).restrictScalars ℝ
  have column (j : Fin q) (im : Bool) :
      ‖((limitJacobian P).toContinuousLinearMap - (fderiv ℝ f w).comp (unknownInclusion n k q)) (Pi.single j (if im then Complex.I else 1))‖ ≤ ε := by
    refine (pi_norm_le_iff_of_nonneg ε0.le).mpr fun i => ?_
    have move : unknownInclusion n k q (Pi.single j (if im then Complex.I else 1)) = Pi.single (unknownCoordinate n k j) (if im then Complex.I else 1) := by
      rw [unknownInclusion_coordinates, Finset.sum_eq_single j]
      · rw [Pi.single_eq_same]
      · intro l _ ne
        rw [Pi.single_eq_of_ne ne, Pi.single_zero]
      · exact fun h => (h (Finset.mem_univ _)).elim
    have value : (fderiv ℝ f w).comp (unknownInclusion n k q) (Pi.single j (if im then Complex.I else 1)) i =
        complexIndependentJet [(Fin.castAdd k (Fin.natAdd n j), im)]
          (ordinaryCoefficientExtension ((P.equation i).coefficient sign 0).value) w := by
      change fderiv ℝ f w (unknownInclusion n k q _) i = _
      rw [move, ← slot_component diff i (unknownCoordinate n k j, im)]
      rfl
    exact (le_of_eq (congrArg (fun v => ‖limitJacobian P (Pi.single j (if im then Complex.I else 1)) i - v‖) value)).trans
      ((columns sign).2 w hw i j im)
  exact (margin _ (fun j => column j false) fun j => column j true).le

#print axioms subset_coefficientRoom
#print axioms exists_leaves_bound
#print axioms exists_terminal_margin

end Hilbert16.CleanRoom.Series
