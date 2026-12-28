import Mathlib.Order.WellFounded
import Hilbert16.Preparation.DefinableCoordinates
import Hilbert16.Preparation.DefinableLogic
import Hilbert16.Preparation.Statements
/-!
# Definability of ordered finite fiber graphs

A strictly increasing enumeration of the finite scalar fibers of a definable
relation has definable individual graph functions. A finite ordered tuple
and its fiber coverage characterize the enumeration uniquely.
-/

namespace Hilbert16.Preparation

open Set

/-- The functions in an ordered enumeration of definable finite scalar fibers are definable. -/
theorem globallySubanalyticOn_of_ordered_fibers {n c : ℕ}
    {R : Set (Space (n + 1))} {S : Set (Space n)}
    (hS : GloballySubanalytic S) (hR : GloballySubanalytic R)
    (g : Fin c → Space n → ℝ)
    (hmono : ∀ x ∈ S, StrictMono (fun j => g j x))
    (hfibers : ∀ x ∈ S, ∀ t : ℝ,
      Fin.snoc x t ∈ R ↔ ∃ j, g j x = t)
    (i : Fin c) : GloballySubanalyticOn S (g i) := by
  classical
  let N := n + 1 + c
  let xidx : Fin n → Fin N := fun j => j.castSucc.castAdd c
  let tidx : Fin N := (Fin.last n).castAdd c
  let yidx : Fin c → Fin N := fun j => j.natAdd (n + 1)
  have hpair (j k : Fin c) : GloballySubanalytic
      {w : Space N | j < k → w (yidx j) < w (yidx k)} := by
    by_cases hjk : j < k
    · simpa only [hjk, true_implies, MvPolynomial.eval_X] using
        GloballySubanalytic.polynomial_lt (MvPolynomial.X (yidx j))
          (MvPolynomial.X (yidx k))
    · simpa only [hjk, false_implies, ofPred_true] using
        (GloballySubanalytic.univ (n := N))
  have hordered : GloballySubanalytic
      {w : Space N | StrictMono (w ∘ yidx)} := by
    have hfinite := GloballySubanalytic.forall_finset (Finset.univ : Finset (Fin c))
      (fun j _ => GloballySubanalytic.forall_finset (Finset.univ : Finset (Fin c))
        (fun k _ => hpair j k))
    simpa only [Finset.mem_univ, forall_const, StrictMono, Function.comp_apply] using hfinite
  have hroots : GloballySubanalytic
      {w : Space N | ∀ j : Fin c, Fin.snoc (w ∘ xidx) (w (yidx j)) ∈ R} := by
    simpa only [Finset.mem_univ, forall_const] using
      GloballySubanalytic.forall_finset (Finset.univ : Finset (Fin c))
        (fun j _ => hR.snocCoordinatePreimage xidx (yidx j))
  have hrootExt : GloballySubanalytic
      {w : Space (N + 1) | Fin.snoc (fun j => w ((xidx j).castSucc))
        (w (Fin.last N)) ∈ R} :=
    hR.snocCoordinatePreimage (fun j => (xidx j).castSucc) (Fin.last N)
  have heqExt (j : Fin c) : GloballySubanalytic
      {w : Space (N + 1) | w ((yidx j).castSucc) = w (Fin.last N)} := by
    simpa only [MvPolynomial.eval_X] using
      GloballySubanalytic.polynomial_eq (MvPolynomial.X ((yidx j).castSucc))
        (MvPolynomial.X (Fin.last N))
  have hsomeExt : GloballySubanalytic
      {w : Space (N + 1) | ∃ j : Fin c, w ((yidx j).castSucc) = w (Fin.last N)} := by
    convert GloballySubanalytic.iUnion heqExt using 1
    ext w
    simp
  have hcoverageExt : GloballySubanalytic
      {w : Space (N + 1) | Fin.snoc (fun j => w ((xidx j).castSucc))
        (w (Fin.last N)) ∉ R ∨ ∃ j : Fin c, w ((yidx j).castSucc) = w (Fin.last N)} :=
    hrootExt.compl.union hsomeExt
  have hcoverage : GloballySubanalytic
      {w : Space N | ∀ t : ℝ, Fin.snoc (w ∘ xidx) t ∈ R →
        ∃ j : Fin c, w (yidx j) = t} := by
    convert hcoverageExt.compl.projection.compl using 1
    ext w
    simp [Function.comp_def, or_iff_not_imp_left]
  have hselected : GloballySubanalytic
      {w : Space N | w tidx = w (yidx i)} := by
    simpa only [MvPolynomial.eval_X] using
      GloballySubanalytic.polynomial_eq (MvPolynomial.X tidx) (MvPolynomial.X (yidx i))
  let T : Set (Space N) := {w | StrictMono (w ∘ yidx) ∧
    (∀ j : Fin c, Fin.snoc (w ∘ xidx) (w (yidx j)) ∈ R) ∧
    (∀ t : ℝ, Fin.snoc (w ∘ xidx) t ∈ R → ∃ j : Fin c, w (yidx j) = t) ∧
    w tidx = w (yidx i)}
  have hT : GloballySubanalytic T :=
    hordered.inter (hroots.inter (hcoverage.inter hselected))
  have hTappend (z : Space (n + 1)) (y : Space c) :
      Fin.append z y ∈ T ↔ StrictMono y ∧
        (∀ j : Fin c, Fin.snoc (Fin.init z) (y j) ∈ R) ∧
        (∀ t : ℝ, Fin.snoc (Fin.init z) t ∈ R → ∃ j : Fin c, y j = t) ∧
        z (Fin.last n) = y i := by
    change (StrictMono ((Fin.append z y) ∘ yidx) ∧ _) ↔ _
    simp only [Function.comp_def, xidx, tidx, yidx,
      Fin.append_left, Fin.append_right]
    rfl
  have hdomain : GloballySubanalytic {z : Space (n + 1) | Fin.init z ∈ S} :=
    hS.coordinatePreimage Fin.castSucc
  have hgraph : GloballySubanalytic {z : Space (n + 1) |
      Fin.init z ∈ S ∧ ∃ y : Space c, Fin.append z y ∈ T} :=
    hdomain.inter (hT.exists_block (n := n + 1) (m := c))
  unfold GloballySubanalyticOn
  convert hgraph using 1
  ext z
  constructor
  · rintro ⟨hx, hzi⟩
    refine ⟨hx, (fun j => g j (Fin.init z)), (hTappend z _).mpr ?_⟩
    exact ⟨hmono _ hx, (fun j => (hfibers _ hx _).mpr ⟨j, rfl⟩),
      (fun t ht => (hfibers _ hx t).mp ht), hzi⟩
  · rintro ⟨hx, y, hy⟩
    obtain ⟨hymono, hyroots, hycover, hyval⟩ := (hTappend z y).mp hy
    have hrange : Set.range y = Set.range (fun j => g j (Fin.init z)) := by
      ext t
      constructor
      · rintro ⟨j, rfl⟩
        exact (hfibers _ hx _).mp (hyroots j)
      · intro ht
        exact hycover t ((hfibers _ hx t).mpr ht)
    have hyeq : y = fun j => g j (Fin.init z) :=
      (hymono.range_inj_of_wellFoundedLT (hmono _ hx)).mp hrange
    refine ⟨hx, ?_⟩
    rw [hyeq] at hyval
    exact hyval

end Hilbert16.Preparation
