import Hilbert16.Blueprint.Subdivision.Covers.Regular
import Hilbert16.Blueprint.Subdivision.Covers.Regular2
import Hilbert16.Blueprint.Subdivision.Covers.RegularPieceSubdivision
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.DefinableArithmetic
import Hilbert16.Preparation.DefinableCoordinates
import Hilbert16.Preparation.Statements
import Hilbert16.ResonantRedo.ExponentMargins
import Hilbert16.ResonantRedo.Pending.WeightedDerivativeBound
import Hilbert16.ResonantRedo.RateMargins
import Hilbert16.ResonantRedo.RegularLaterFrame
import Hilbert16.ScalarSubdivision.BoxRecursion
import Hilbert16.ScalarSubdivision.CoverAssembly
import Hilbert16.ScalarSubdivision.DefinableCoefficients
import Hilbert16.ScalarSubdivision.DefinablePowers
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.ResonantWeighting
import Hilbert16.ScalarSubdivision.ScalarRestrictions
/-! # One weighted redo from regular terminal subdivisions

The pieces of a cover come with regular terminal subdivisions at every
smaller tolerance, whose exponent lists and amplitude bounds are fixed first,
and with regular subdivisions of every rationally weighted subpiece. The
finitely many new exponent lists fix the small-slope thresholds first; then
the resonance width, and last the tolerance. Linear zero-time annuli far from
every nonzero generator resonance keep a rate margin; near a resonance the
weighted field has small state derivative, so every new linear annulus lies in
its own small-slope regime.
Source: 09-subdivision.tex:597–657.
-/

noncomputable section

namespace Hilbert16.ResonantRedo

open Set
open Hilbert16.Blueprint
open Hilbert16.ScalarSubdivision

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- A linear zero-time annulus on a subpiece `Q` of `P` keeps the chart of `P`
and the amplitude bound `B`. -/
def LinearChildData (P Q : ScalarIdentityPiece A) {η : ℝ} (N : AnnulusForm Q η) (B : ℝ) :
    Prop :=
  N.statePower = 1 → N.clockPower = 0 →
    Q.coordinate = P.coordinate ∧ Q.scalar = P.scalar ∧
      ∀ x ∈ Q.region, |N.amplitude (fun i => x (Fin.castAdd 2 i))| ≤ B

/-- A regular terminal alternative on a subpiece `Q` of a weighted piece `W`;
every linear zero-time annulus has amplitude at most four times the state
derivative of the weighted field. Where the weighted field vanishes, the piece
keeps its unweighted chart as an exact linear annulus without generators and
with amplitude at most `Bz`. Source: 09-subdivision.tex:640–650. -/
def WeightedChildForm (W Q : ScalarIdentityPiece A) (L : Finset (ℚ × ℚ)) (η Bz : ℝ) : Prop :=
  ((∀ x ∈ Q.region, Q.scalar (fun i => x (Fin.castAdd 2 i)) (Q.coordinate x) = 0) ∧
      Q.HasLiteralStateAtlas) ∨
    (∃ N : TerminalBoxForm Q η, N.Regular ∧ Q.HasLiteralChartAtlas) ∨
    (∃ N : AnnulusForm Q η, N.Regular ∧ Q.HasLiteralChartAtlas ∧
      (N.statePower = 1 → N.clockPower = 0 →
        (∀ j, (N.profiles.clockPower j, N.profiles.statePower j) ∈ L) ∧ ∀ x ∈ Q.region,
          |N.amplitude (fun i => x (Fin.castAdd 2 i))| ≤
            4 * |deriv (fun U => W.scalar (fun i => x (Fin.castAdd 2 i)) ((W.coordinate x).1, U))
              (W.coordinate x).2|)) ∨
    ∃ N : AnnulusForm Q η, N.Regular ∧ Q.HasLiteralChartAtlas ∧ N.statePower = 1 ∧
      N.clockPower = 0 ∧ (∀ j : Fin N.profiles.count, False) ∧
      ∀ x ∈ Q.region, |N.amplitude (fun i => x (Fin.castAdd 2 i))| ≤ Bz

/-- For every rational weight, exponent pairs and a tolerance ceiling are fixed
first; every weighted subpiece then subdivides regularly at every smaller
tolerance. Source: 09-subdivision.tex:600–635. -/
def ParentWeightedSubdivisions (P : ScalarIdentityPiece A) : Prop :=
  ∀ α : ℚ, α ≠ 0 → ∃ (L : Finset (ℚ × ℚ)) (η₀ : ℝ), 0 < η₀ ∧ η₀ ≤ 1 / 2 ∧
    ∀ (W : ScalarIdentityPiece A), W.region ⊆ P.region →
      (∀ x ∈ W.region, W.coordinate x =
        ((P.coordinate x).1, (P.coordinate x).2 / Real.rpow (P.coordinate x).1 (α : ℝ))) →
      (∀ p τ U, 0 < τ → W.scalar p (τ, U) =
        P.scalar p (τ, Real.rpow τ (α : ℝ) * U) / Real.rpow τ (α : ℝ) - (α : ℝ) * U) →
      W.HasLiteralChartAtlas →
      ∀ η : ℝ, 0 < η → η ≤ η₀ →
        ∃ D : ScalarPieceSubdivision W, ∀ k, WeightedChildForm W (D.piece k) L η |(α : ℝ)|

/-- A finite conjunction of definable conditions is definable. -/
theorem globallySubanalytic_finset_forall {n : ℕ} {ι : Type*} (s : Finset ι)
    (S : ι → Set (Space n)) (hS : ∀ i ∈ s, Preparation.GloballySubanalytic (S i)) :
    Preparation.GloballySubanalytic {p | ∀ i ∈ s, p ∈ S i} := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using globallySubanalytic_univ n
  | @insert i s hi ih =>
    have h := (hS i (Finset.mem_insert_self i s)).inter
      (ih fun j hj => hS j (Finset.mem_insert_of_mem hj))
    convert h using 1
    ext p
    simp only [Finset.mem_insert, forall_eq_or_imp, mem_setOf_eq, mem_inter_iff]

/-- The subpiece of `Q` over a definable set of parameters. -/
def paramCutPiece (Q : ScalarIdentityPiece A) (C : Set (Space a))
    (hC : Preparation.GloballySubanalytic C) : ScalarIdentityPiece A :=
  restrictScalarPiece Q {x | x ∈ Q.region ∧ (fun i => x (Fin.castAdd 2 i)) ∈ C}
    (fun _ hx => hx.1)
    (fun p => by
      by_cases hp : p ∈ C
      · convert Q.region_fiber_open p using 1
        ext z
        simp only [mem_setOf_eq, Fin.append_left, hp, and_true]
      · convert isOpen_empty (X := Plane) using 1
        ext z
        simp only [mem_setOf_eq, Fin.append_left, hp, and_false, mem_empty_iff_false])
    (Q.region_definable.inter (hC.coordinatePreimage (fun i => Fin.castAdd 2 i)))

theorem paramCutPiece_region (Q : ScalarIdentityPiece A) (C : Set (Space a))
    (hC : Preparation.GloballySubanalytic C) :
    (paramCutPiece Q C hC).region = {x | x ∈ Q.region ∧ (fun i => x (Fin.castAdd 2 i)) ∈ C} :=
  rfl

theorem paramCutPiece_coordinate (Q : ScalarIdentityPiece A) (C : Set (Space a))
    (hC : Preparation.GloballySubanalytic C) :
    (paramCutPiece Q C hC).coordinate = Q.coordinate := rfl

theorem paramCutPiece_scalar (Q : ScalarIdentityPiece A) (C : Set (Space a))
    (hC : Preparation.GloballySubanalytic C) :
    (paramCutPiece Q C hC).scalar = Q.scalar := rfl

/-- A subdivision of a piece with the same region is a subdivision of the other. -/
def ScalarPieceSubdivision.ofRegionEq {P Q : ScalarIdentityPiece A}
    (D : ScalarPieceSubdivision P) (h : P.region = Q.region) : ScalarPieceSubdivision Q where
  count := D.count
  piece := D.piece
  subset j := h ▸ D.subset j
  dense p := h ▸ D.dense p

/-- On a child of a weighted near-resonance piece, a regular alternative whose
linear amplitude is at most four times the weighted state derivative lies in
the small-slope regime of its exponent list: the weighted state derivative is
at most the resonance distance plus `|A₀| η`.
Source: 09-subdivision.tex:600–650. -/
theorem weightedChild_regularPieceForm {Q : ScalarIdentityPiece A} {η : ℝ}
    (N : AnnulusForm Q η) (hs : N.statePower = 1) (ht : N.clockPower = 0)
    (α : ℚ) {L : Finset (ℚ × ℚ)} {Q' : ScalarIdentityPiece A}
    (hsub : Q'.region ⊆ Q.region)
    {w B c m δ B' : ℝ}
    (hnear : ∀ x ∈ Q'.region, |N.amplitude (fun i => x (Fin.castAdd 2 i)) - (α : ℝ)| < 2 * w)
    (hB : ∀ x ∈ Q.region, |N.amplitude (fun i => x (Fin.castAdd 2 i))| ≤ B)
    (hsmall : 4 * (2 * w + B * η) < c) (hη : 0 ≤ η)
    (hthr : ∀ t : ℝ, |t| < c → ∀ q ∈ L, q.1 ≠ 0 → m ≤ |(q.1 : ℝ) + (q.2 : ℝ) * t|)
    (hδ : δ ≤ m) (hcB : c ≤ B') (hβ : ∀ q ∈ L, |(q.2 : ℝ)| * c ≤ B') {Bz : ℝ} (hBz : Bz ≤ B')
    (h : WeightedChildForm (weightedScalarPiece Q α) Q' L η Bz) :
    RegularPieceForm Q' η δ B' := by
  rcases h with hz | hb | ⟨M, hM, hMat, hMlin⟩ | ⟨M, hM, hMat, -, -, hnone, hMamp⟩
  · exact Or.inl hz
  · exact Or.inr (Or.inl hb)
  rotate_left
  · refine Or.inr (Or.inr ⟨M, hM, hMat, fun _ _ x hx => ⟨fun q => (hnone q).elim,
      (hMamp x hx).trans hBz, fun q => (hnone q).elim⟩⟩)
  refine Or.inr (Or.inr ⟨M, hM, hMat, fun hs' ht' x hx => ?_⟩)
  obtain ⟨hML, hMamp⟩ := hMlin hs' ht'
  have hxQ := hsub hx
  set p : Space a := fun i => x (Fin.castAdd 2 i)
  have hτ : 0 < (Q.coordinate x).1 := Q.positive_clock x hxQ
  have hcoordW : (weightedScalarPiece Q α).coordinate x =
      ((Q.coordinate x).1, (Q.coordinate x).2 / Real.rpow (Q.coordinate x).1 (α : ℝ)) :=
    weightedScalarPiece_coordinate Q α x
  have hfun : (fun U => (weightedScalarPiece Q α).scalar p
      (((weightedScalarPiece Q α).coordinate x).1, U)) =
      fun U : ℝ => Q.scalar p ((Q.coordinate x).1, Real.rpow (Q.coordinate x).1 (α : ℝ) * U) /
        Real.rpow (Q.coordinate x).1 (α : ℝ) - (α : ℝ) * U := by
    funext U
    rw [hcoordW]
    exact weightedScalarPiece_scalar Q α p hτ U
  have hEU := linearAnnulus_weighted_deriv_bound N hs ht (α : ℝ) hxQ
  have hA' := hMamp x hx
  rw [hfun, hcoordW] at hA'
  have hEUb : |deriv (fun U : ℝ => Q.scalar p ((Q.coordinate x).1,
      Real.rpow (Q.coordinate x).1 (α : ℝ) * U) / Real.rpow (Q.coordinate x).1 (α : ℝ) -
        (α : ℝ) * U) ((Q.coordinate x).2 / Real.rpow (Q.coordinate x).1 (α : ℝ))| <
      2 * w + B * η := by
    have h1 := hnear x hx
    have h2 : |N.amplitude p| * η ≤ B * η := mul_le_mul_of_nonneg_right (hB x hxQ) hη
    have h3 := abs_sub_abs_le_abs_sub
      (deriv (fun U : ℝ => Q.scalar p ((Q.coordinate x).1,
        Real.rpow (Q.coordinate x).1 (α : ℝ) * U) / Real.rpow (Q.coordinate x).1 (α : ℝ) -
          (α : ℝ) * U) ((Q.coordinate x).2 / Real.rpow (Q.coordinate x).1 (α : ℝ)))
      (N.amplitude p - (α : ℝ))
    linarith
  have hsmallA : |M.amplitude p| < c := by
    have := mul_lt_mul_of_pos_left hEUb (by norm_num : (0 : ℝ) < 4)
    linarith
  refine ⟨fun q hq => hδ.trans (hthr _ hsmallA _ (hML q) hq), hcB.trans' hsmallA.le, ?_⟩
  intro q _
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left hsmallA.le (abs_nonneg _)).trans (hβ _ (hML q))

/-- A definable strict comparison of parameter-only functions is definable. -/
theorem globallySubanalytic_param_lt {f g : Space a → ℝ}
    (hf : Preparation.GloballySubanalyticOn univ f) (hg : Preparation.GloballySubanalyticOn univ g) :
    Preparation.GloballySubanalytic {p : Space a | f p < g p} := by
  have h := globallySubanalytic_lt hf hg
  convert h using 1
  ext p
  simp only [mem_setOf_eq, mem_univ, true_and]

/-- A subdivision of a piece by finitely many subpieces covering its region. -/
def ScalarPieceSubdivision.ofCover (Q : ScalarIdentityPiece A) {n : ℕ}
    (pieces : Fin n → ScalarIdentityPiece A) (hsub : ∀ k, (pieces k).region ⊆ Q.region)
    (hcov : ∀ x ∈ Q.region, ∃ k, x ∈ (pieces k).region) : ScalarPieceSubdivision Q where
  count := n
  piece := pieces
  subset := hsub
  dense p z hz := by
    obtain ⟨k, hk⟩ := hcov _ hz
    exact mem_iUnion.mpr ⟨k, subset_closure hk⟩

/-- A linear zero-time annulus child keeping the parent chart splits into a
piece far from every nonzero generator resonance, which keeps the annulus and
a rate margin, and pieces near one resonance, which are weighted by that
resonance and subdivided into regular alternatives in the small-slope regime.
Source: 09-subdivision.tex:597–650. -/
theorem linearChild_regularPieces {P Q : ScalarIdentityPiece A} {η : ℝ} (hη : 0 ≤ η)
    (N : AnnulusForm Q η) (hN : N.Regular) {L : Finset (ℚ × ℚ)}
    (hL : ∀ j, (N.profiles.clockPower j, N.profiles.statePower j) ∈ L)
    (hs : N.statePower = 1) (ht : N.clockPower = 0)
    (hcoord : Q.coordinate = P.coordinate) (hscalar : Q.scalar = P.scalar)
    (hsubP : Q.region ⊆ P.region) (hQat : Q.HasLiteralChartAtlas)
    {B w mfar c m δ B' : ℝ} (hw : 0 < w)
    (hB : ∀ x ∈ Q.region, |N.amplitude (fun i => x (Fin.castAdd 2 i))| ≤ B)
    (hfar : ∀ t : ℝ, (∀ q ∈ L, q.1 ≠ 0 → q.2 ≠ 0 → w ≤ |t + (q.1 : ℝ) / (q.2 : ℝ)|) →
      ∀ q ∈ L, q.1 ≠ 0 → mfar ≤ |(q.1 : ℝ) + (q.2 : ℝ) * t|)
    (Lw : ℚ × ℚ → Finset (ℚ × ℚ))
    (hthr : ∀ q ∈ L, ∀ t : ℝ, |t| < c → ∀ q' ∈ Lw q, q'.1 ≠ 0 →
      m ≤ |(q'.1 : ℝ) + (q'.2 : ℝ) * t|)
    (hsmall : 4 * (2 * w + B * η) < c)
    (hW : ∀ q ∈ L, q.1 ≠ 0 → q.2 ≠ 0 → ∀ W : ScalarIdentityPiece A, W.region ⊆ P.region →
      (∀ x ∈ W.region, W.coordinate x = ((P.coordinate x).1,
        (P.coordinate x).2 / Real.rpow (P.coordinate x).1 (((-q.1 / q.2 : ℚ)) : ℝ))) →
      (∀ p τ U, 0 < τ → W.scalar p (τ, U) =
        P.scalar p (τ, Real.rpow τ ((-q.1 / q.2 : ℚ) : ℝ) * U) /
          Real.rpow τ ((-q.1 / q.2 : ℚ) : ℝ) - ((-q.1 / q.2 : ℚ) : ℝ) * U) →
      W.HasLiteralChartAtlas →
      ∃ D : ScalarPieceSubdivision W, ∀ k,
        WeightedChildForm W (D.piece k) (Lw q) η |(((-q.1 / q.2 : ℚ)) : ℝ)|)
    (hδm : δ ≤ m) (hδf : δ ≤ mfar) (hBB : B ≤ B') (hβB : ∀ q ∈ L, |(q.2 : ℝ)| * B ≤ B')
    (hcB : c ≤ B') (hβc : ∀ q ∈ L, ∀ q' ∈ Lw q, |(q'.2 : ℝ)| * c ≤ B')
    (hαB : ∀ q ∈ L, |(((-q.1 / q.2 : ℚ)) : ℝ)| ≤ B') :
    ∃ E : ScalarPieceSubdivision Q, ∀ k, RegularPieceForm (E.piece k) η δ B' := by
  classical
  let Res : Finset (ℚ × ℚ) := L.filter (fun q => q.1 ≠ 0 ∧ q.2 ≠ 0)
  let amp := N.amplitude
  have hamp : Preparation.GloballySubanalyticOn univ amp := hN.2.2
  have hlt (r v : ℝ) : Preparation.GloballySubanalytic {p : Space a | v < |amp p + r|} :=
    globallySubanalytic_param_lt (Preparation.GloballySubanalyticOn.const (globallySubanalytic_univ _) v)
      (globallySubanalyticOn_abs (globallySubanalyticOn_add hamp
        (Preparation.GloballySubanalyticOn.const (globallySubanalytic_univ _) r)))
  have hgt (r v : ℝ) : Preparation.GloballySubanalytic {p : Space a | |amp p + r| < v} :=
    globallySubanalytic_param_lt (globallySubanalyticOn_abs (globallySubanalyticOn_add hamp
        (Preparation.GloballySubanalyticOn.const (globallySubanalytic_univ _) r)))
      (Preparation.GloballySubanalyticOn.const (globallySubanalytic_univ _) v)
  let farSet : Set (Space a) :=
    {p | ∀ q ∈ Res, p ∈ {p : Space a | w < |amp p + (q.1 : ℝ) / (q.2 : ℝ)|}}
  have hfarSet : Preparation.GloballySubanalytic farSet :=
    globallySubanalytic_finset_forall Res _ fun q _ => hlt _ _
  let nearSet (q : ℚ × ℚ) : Set (Space a) := {p | |amp p + (q.1 : ℝ) / (q.2 : ℝ)| < 2 * w}
  let farPiece := paramCutPiece Q farSet hfarSet
  let nearPiece (q : ℚ × ℚ) := paramCutPiece Q (nearSet q) (hgt _ _)
  let pieceOf : Option Res → ScalarIdentityPiece A := fun o =>
    match o with
    | none => farPiece
    | some q => nearPiece q
  have hpieceSub : ∀ o, (pieceOf o).region ⊆ Q.region := by
    intro o x hx
    cases o with
    | none => exact hx.1
    | some q => exact hx.1
  let e := Fintype.equivFin (Option Res)
  have hcov : ∀ x ∈ Q.region, ∃ k, x ∈ (pieceOf (e.symm k)).region := by
    intro x hx
    by_cases hfx : (fun i => x (Fin.castAdd 2 i)) ∈ farSet
    · refine ⟨e none, ?_⟩
      rw [Equiv.symm_apply_apply]
      exact ⟨hx, hfx⟩
    · simp only [farSet, mem_setOf_eq, not_forall, not_lt] at hfx
      obtain ⟨q, hq, hle⟩ := hfx
      refine ⟨e (some ⟨q, hq⟩), ?_⟩
      rw [Equiv.symm_apply_apply]
      exact ⟨hx, show |amp _ + _| < 2 * w by linarith⟩
  let D0 : ScalarPieceSubdivision Q :=
    ScalarPieceSubdivision.ofCover Q (fun k => pieceOf (e.symm k))
      (fun k => hpieceSub _) hcov
  have hstep : ∀ o, ∃ E : ScalarPieceSubdivision (pieceOf o),
      ∀ l, RegularPieceForm (E.piece l) η δ B' := by
    intro o
    cases o with
    | none =>
      refine ⟨identityPieceSubdivision farPiece, fun _ => ?_⟩
      let N' : AnnulusForm farPiece η := AnnulusForm.restrict N (fun x hx => hx.1) rfl rfl
      have hat' : farPiece.HasLiteralChartAtlas :=
        hQat.mono (fun x hx => hx.1) (fun _ _ => rfl)
      refine Or.inr (Or.inr ⟨N', hN, hat', fun _ _ x hx => ?_⟩)
      have hfx : ∀ q ∈ L, q.1 ≠ 0 → q.2 ≠ 0 →
          w ≤ |amp (fun i => x (Fin.castAdd 2 i)) + (q.1 : ℝ) / (q.2 : ℝ)| := by
        intro q hq h1 h2
        exact (hx.2 q (Finset.mem_filter.mpr ⟨hq, h1, h2⟩)).le
      have hbd := hB x hx.1
      refine ⟨fun j hj => hδf.trans (hfar _ hfx _ (hL j) hj), hbd.trans hBB, fun j _ => ?_⟩
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hbd (abs_nonneg _)).trans (hβB _ (hL j))
    | some q =>
      obtain ⟨q, hq⟩ := q
      obtain ⟨hqL, hq1, hq2⟩ := Finset.mem_filter.mp hq
      let α : ℚ := -q.1 / q.2
      let Wn := nearPiece q
      let W := weightedScalarPiece Wn α
      obtain ⟨D, hD⟩ := hW q hqL hq1 hq2 W (fun x hx => hsubP hx.1)
        (fun x _ => by
          rw [weightedScalarPiece_coordinate]
          change ((Q.coordinate x).1, (Q.coordinate x).2 /
            Real.rpow (Q.coordinate x).1 ((α : ℚ) : ℝ)) = _
          rw [hcoord])
        (fun p τ U hτ => by
          rw [weightedScalarPiece_scalar Wn α p hτ U]
          change Q.scalar _ _ / _ - _ = _
          rw [hscalar])
        (ScalarIdentityPiece.HasLiteralChartAtlas.of_state_scaling (P := Q)
          (fun x hx => hx.1) (fun _ => 1) α (fun x _ => by
            rw [weightedScalarPiece_coordinate, one_mul]
            rfl) hQat)
      refine ⟨ScalarPieceSubdivision.ofRegionEq D rfl, fun l => ?_⟩
      let N' : AnnulusForm Wn η := AnnulusForm.restrict N (fun x hx => hx.1) rfl rfl
      have hαr : ((α : ℚ) : ℝ) = -((q.1 : ℝ) / (q.2 : ℝ)) := by
        simp only [α]
        push_cast
        ring
      refine weightedChild_regularPieceForm N' hs ht α (D.subset l) (w := w) (B := B)
        (fun x hx => ?_) (fun x hx => hB x hx.1) hsmall hη (hthr q hqL) hδm hcB
        (hβc q hqL) (hαB q hqL) (hD l)
      have h := (D.subset l hx).2
      change |amp _ + _| < 2 * w at h
      change |amp _ - ((α : ℚ) : ℝ)| < 2 * w
      rw [hαr, sub_neg_eq_add]
      exact h
  choose E hE using hstep
  obtain ⟨R, hR⟩ := D0.exists_compose (fun k => E (e.symm k))
  refine ⟨R, fun k => ?_⟩
  obtain ⟨j, l, heq⟩ := hR k
  rw [heq]
  exact hE _ l

/-- A regular piece subdivision is a physical piece subdivision. -/
def RegularPieceSubdivision.toScalar {P : ScalarIdentityPiece A}
    (D : RegularPieceSubdivision P) : ScalarPieceSubdivision P where
  count := D.count
  piece := D.piece
  subset := D.subset
  dense := D.dense

end Hilbert16.ResonantRedo
