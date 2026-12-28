import Hilbert16.Blueprint.Subdivision.Covers.Certified
import Hilbert16.Blueprint.Subdivision.Covers.InitialForms
import Hilbert16.Blueprint.Subdivision.Covers.ScalarCover
import Hilbert16.Blueprint.Subdivision.Covers.ScalarCoverRefinement
import Hilbert16.Blueprint.Subdivision.Covers.TerminalForms
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ActualRationalBoxJets
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockRationalBoxJets
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.DefinableBoxScales
import Hilbert16.ScalarSubdivision.DefinableCoefficients
import Hilbert16.ScalarSubdivision.DefinablePolynomialCalculus
import Hilbert16.ScalarSubdivision.RationalDataDefinability
import Hilbert16.ScalarSubdivision.RationalDiskData
import Hilbert16.ScalarSubdivision.RationalDiskTransforms
import Hilbert16.ScalarSubdivision.RationalRoomRestrictions
import Hilbert16.ScalarSubdivision.RationalScalarData
import Hilbert16.ScalarSubdivision.ScaledRationalScalarData
/-! # Finite scalar subdivisions with decreasing box rank -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

def identityPieceSubdivision (P : ScalarIdentityPiece A) : ScalarPieceSubdivision P where
  count := 1
  piece _ := P
  subset _ := Subset.rfl
  dense _ _ hz := mem_iUnion.mpr ⟨0, subset_closure hz⟩

/-- Finite physical refinements compose, including coverage of every old
frontier through density. Source: 09-subdivision.tex:543–555. -/
theorem ScalarPieceSubdivision.exists_compose {P : ScalarIdentityPiece A}
    (D : ScalarPieceSubdivision P) (E : ∀ j, ScalarPieceSubdivision (D.piece j)) :
    ∃ R : ScalarPieceSubdivision P,
      ∀ k, ∃ j l, R.piece k = (E j).piece l := by
  classical
  let I := (j : Fin D.count) × Fin (E j).count
  let e := Fintype.equivFin I
  let Q (k : Fin (Fintype.card I)) := (E (e.symm k).1).piece (e.symm k).2
  refine ⟨{
    count := Fintype.card I
    piece := Q
    subset := fun k => ((E (e.symm k).1).subset (e.symm k).2).trans (D.subset _)
    dense := ?_ }, fun k => ⟨(e.symm k).1, (e.symm k).2, rfl⟩⟩
  intro p z hz
  obtain ⟨j, hj⟩ := mem_iUnion.mp (D.dense p hz)
  obtain ⟨l, hl⟩ := mem_iUnion.mp ((E j).closure_subset p hj)
  refine mem_iUnion.mpr ⟨e ⟨j, l⟩, ?_⟩
  have hQ : Q (e ⟨j, l⟩) = (E j).piece l :=
    congrArg (fun t : I => (E t.1).piece t.2) (e.symm_apply_apply ⟨j, l⟩)
  change z ∈ closure {w | Fin.append p (planeCoordinates w) ∈ (Q (e ⟨j, l⟩)).region}
  rwa [hQ]

universe u

/-- A finite one-step subdivision with strictly decreasing nonterminal
ranks gives a finite terminal subdivision. Source: 09-subdivision.tex:543–555. -/
theorem exists_terminalSubdivision_of_rank {State : Type u}
    (piece : State → ScalarIdentityPiece A) (rank : State → ℕ)
    (terminal : ScalarIdentityPiece A → Prop)
    (step : ∀ s, ∃ D : ScalarPieceSubdivision (piece s),
      ∀ k, terminal (D.piece k) ∨
        ∃ t, piece t = D.piece k ∧ rank t < rank s) (s : State) :
    ∃ D : ScalarPieceSubdivision (piece s), ∀ k, terminal (D.piece k) := by
  classical
  suffices ∀ n s, rank s = n →
      ∃ D : ScalarPieceSubdivision (piece s), ∀ k, terminal (D.piece k) from this _ s rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s hs
    obtain ⟨D, hD⟩ := step s
    have hchildren (k : Fin D.count) :
        ∃ E : ScalarPieceSubdivision (D.piece k), ∀ l, terminal (E.piece l) := by
      rcases hD k with ht | ⟨t, ht, hr⟩
      · exact ⟨identityPieceSubdivision _, fun _ => ht⟩
      · have hrec := ih (rank t) (hr.trans_le hs.le) t rfl
        rw [← ht]
        exact hrec
    choose E hE using hchildren
    obtain ⟨R, hR⟩ := D.exists_compose E
    refine ⟨R, fun k => ?_⟩
    obtain ⟨j, l, hk⟩ := hR k
    rw [hk]
    exact hE j l

def terminalScalarPiece (P : ScalarIdentityPiece A) (ε : ℝ) : Prop :=
  (∀ x ∈ P.region, P.scalar (fun i => x (Fin.castAdd 2 i)) (P.coordinate x) = 0) ∨
    Nonempty (TerminalBoxForm P ε) ∨ Nonempty (AnnulusForm P ε)

/-- Every uniform box forbids an identically zero rational numerator at
represented physical points because its state jets cannot all vanish. -/
theorem RationalScalarData.numerator_ne_of_box {P : ScalarIdentityPiece A} {M q : ℕ}
    (R : RationalScalarData P M q) (B : UniformBoxForm P)
    {x : Space (a + 2)} (hx : x ∈ P.region) :
    R.numerator (clockBasePoint P x) ≠ 0 := by
  intro hzero
  let S : ScaledRationalScalarData P M q := {
    numerator := R.numerator
    denominator := R.denominator
    numerator_degree := R.numerator_degree
    denominator_degree := R.denominator_degree
    scale := fun _ => 1
    scale_positive := fun _ _ => zero_lt_one
    denominator_nonzero := R.denominator_nonzero
    actual := fun y hy => by simp only [one_mul, R.actual y hy] }
  have hjet (k : ℕ) : ‖iteratedDeriv k (B.extension (fun j => x (Fin.castAdd 2 j))
      (P.coordinate x).1) ((P.coordinate x).2 : ℂ)‖ = 0 := by
    rw [S.box_jet_norm_eq B hx k]
    change (1 : ℝ) * |iteratedDeriv k (fun t : ℝ => (R.numerator (clockBasePoint P x)).eval t /
      (R.denominator (clockBasePoint P x)).eval t) (P.coordinate x).2| = 0
    simp only [hzero, Polynomial.eval_zero, zero_div, iteratedDeriv_const, ite_self,
      abs_zero, mul_zero]
  have hpos := B.scale_positive x hx
  have hlow := (B.estimates x hx).2.2
  simp only [hjet, Finset.sum_const_zero] at hlow
  linarith

/-- A continuing box retains its actual analytic extension, its definable
rational scalar and pole-free disk data, and, when available, the absolute
bound on that same larger disk.
Source: 09-subdivision.tex:350–353,514–541. -/
structure ScalarBoxState (A : PolynomialFieldFamily d a) where
  piece : ScalarIdentityPiece A
  box : UniformBoxForm piece
  M : ℕ
  q : ℕ
  rationalData : RationalScalarData piece M q
  diskData : RationalDiskData rationalData box.radius
  rational_definable : rationalData.DefinableOn diskData.base
  order_le : box.order ≤ M
  bounded : Bool
  absolute_bound : bounded = true → ∃ M : ℝ, 0 < M ∧
    ∀ x ∈ piece.region, ∀ z ∈ Metric.ball (0 : ℂ) (2 * box.radius),
      ‖box.extension (fun i => x (Fin.castAdd 2 i)) (piece.coordinate x).1 z‖ ≤ M

theorem ScalarBoxState.numerator_ne_zero (s : ScalarBoxState A)
    {x : Space (a + 2)} (hx : x ∈ s.piece.region) :
    s.rationalData.numerator (clockBasePoint s.piece x) ≠ 0 :=
  s.rationalData.numerator_ne_of_box s.box hx

theorem ScalarBoxState.rational_definable_clockDomain (s : ScalarBoxState A) :
    s.rationalData.DefinableOn (scalarClockDomain s.piece) :=
  ⟨s.rational_definable.1.mono (scalarClockDomain_definable s.piece)
      s.diskData.clockDomain_subset_base,
    s.rational_definable.2.mono (scalarClockDomain_definable s.piece)
      s.diskData.clockDomain_subset_base⟩

def ScalarBoxState.rank (s : ScalarBoxState A) : ℕ :=
  2 * s.box.order + if s.bounded then 0 else 1

theorem ScalarBoxState.rank_lt_of_order_lt (s t : ScalarBoxState A)
    (h : t.box.order < s.box.order) : t.rank < s.rank := by
  unfold rank
  split <;> split <;> omega

theorem ScalarBoxState.rank_lt_of_new_bound (s t : ScalarBoxState A)
    (horder : t.box.order = s.box.order) (hs : s.bounded = false) (ht : t.bounded = true) :
    t.rank < s.rank := by
  simp only [rank, hs, ht, Bool.false_eq_true, ↓reduceIte, horder]
  omega

/-- Certified initial forms retain the rational scalar and pole-free disk
certificates produced by `rational_scalar_subdivision`. -/
def CertifiedInitialForms (S : ScalarCover A) (ε : ℝ) : Prop :=
  ∀ j : Fin S.count,
    (∀ x ∈ (S.piece j).region,
      (S.piece j).scalar (fun i => x (Fin.castAdd 2 i)) ((S.piece j).coordinate x) = 0) ∨
    (∃ s : ScalarBoxState A, s.piece = S.piece j) ∨
    Nonempty (AnnulusForm (S.piece j) ε)

theorem finite_scalar_box_induction_of_certified_step (S : ScalarCover A) (ε : ℝ)
    (hS : CertifiedInitialForms S ε)
    (step : ∀ s : ScalarBoxState A, ∃ D : ScalarPieceSubdivision s.piece,
      ∀ k, terminalScalarPiece (D.piece k) ε ∨
        ∃ t : ScalarBoxState A, t.piece = D.piece k ∧ t.rank < s.rank) :
    ∃ T : ScalarCover A, Nonempty (ScalarCoverRefinement S T) ∧ T.TerminalForms ε := by
  classical
  have hpieces (j : Fin S.count) : ∃ D : ScalarPieceSubdivision (S.piece j),
      ∀ k, terminalScalarPiece (D.piece k) ε := by
    rcases hS j with hz | ⟨s, hs⟩ | ha
    · exact ⟨identityPieceSubdivision _, fun _ => Or.inl hz⟩
    · rw [← hs]
      exact exists_terminalSubdivision_of_rank ScalarBoxState.piece ScalarBoxState.rank
        (fun P => terminalScalarPiece P ε) step s
    · exact ⟨identityPieceSubdivision _, fun _ => Or.inr (Or.inr ha)⟩
  choose D hD using hpieces
  refine ⟨assembledCover S D, ⟨assembledRefinement S D⟩, fun k => ?_⟩
  let e := Fintype.equivFin ((j : Fin S.count) × Fin (D j).count)
  exact hD (e.symm k).1 (e.symm k).2

/-- Every certified `UniformBoxForm` (as produced by `ScalarCover.InitialForms`)
defines an initial `ScalarBoxState` retaining its finite rational scalar and
pole-free disk data. Source: 09-subdivision.tex:350–353. -/
theorem exists_initial_scalarBoxState (P : ScalarIdentityPiece A) (B : UniformBoxForm P)
    (hB : B.Certified) :
    ∃ s : ScalarBoxState A, s.piece = P := by
  obtain ⟨M, q, numerator, denominator, base, horder, hNdeg, hDdeg, hDne, hact, hbase_def,
    hbase_act, hreg, hNdef, hDdef⟩ := hB
  let R : RationalScalarData P M q := {
    numerator := numerator
    denominator := denominator
    numerator_degree := hNdeg
    denominator_degree := hDdeg
    denominator_nonzero := fun x hx => by
      rw [clockBasePoint_eq]
      exact hDne x hx
    actual := fun x hx => by
      rw [clockBasePoint_eq]
      exact hact x hx }
  let D : RationalDiskData R B.radius := {
    base := base
    base_definable := hbase_def
    base_actual := fun x hx => by
      rw [clockBasePoint_eq]
      exact hbase_act x hx
    radius_positive := B.radius_positive
    state_small := fun x hx => (B.estimates x hx).1
    denominator_regular := hreg }
  refine ⟨{
    piece := P
    box := B
    M := M
    q := q
    rationalData := R
    diskData := D
    rational_definable := ⟨hNdef, hDdef⟩
    order_le := horder
    bounded := false
    absolute_bound := fun h => Bool.noConfusion h }, rfl⟩

/-- The analytic one-step construction is the only extra input needed to
assemble the full box induction, with the actual old boundaries retained.
Source: 09-subdivision.tex:343–555. -/
theorem finite_scalar_box_induction_of_step (S : ScalarCover A) (ε : ℝ)
    (hS : S.InitialForms ε)
    (step : ∀ s : ScalarBoxState A, ∃ D : ScalarPieceSubdivision s.piece,
      ∀ k, terminalScalarPiece (D.piece k) ε ∨
        ∃ t : ScalarBoxState A, t.piece = D.piece k ∧ t.rank < s.rank) :
    ∃ T : ScalarCover A, Nonempty (ScalarCoverRefinement S T) ∧ T.TerminalForms ε := by
  apply finite_scalar_box_induction_of_certified_step S ε _ step
  intro j
  rcases hS j with hz | ⟨B, hB⟩ | ha
  · exact Or.inl hz
  · exact Or.inr (Or.inl (exists_initial_scalarBoxState (S.piece j) B hB))
  · exact Or.inr (Or.inr ha)

#print axioms ScalarPieceSubdivision.exists_compose
#print axioms exists_terminalSubdivision_of_rank
#print axioms RationalScalarData.numerator_ne_of_box
#print axioms ScalarBoxState.numerator_ne_zero
#print axioms ScalarBoxState.rational_definable_clockDomain
#print axioms ScalarBoxState.rank_lt_of_order_lt
#print axioms ScalarBoxState.rank_lt_of_new_bound
#print axioms finite_scalar_box_induction_of_certified_step
#print axioms exists_initial_scalarBoxState
#print axioms finite_scalar_box_induction_of_step

end Hilbert16.ScalarSubdivision
